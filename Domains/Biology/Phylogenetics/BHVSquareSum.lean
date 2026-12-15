/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.SampleSplits
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The square-sum condition for the BHV Fréchet mean

The proof uses the original segmented-path distance. A schedule assigns times to the disappearance
and appearance of splits. Incompatible splits cannot be present in the same orthant, so the
corresponding departure must precede or coincide with the arrival. Minimizing the resulting path
energy gives the square-sum bound at a non-star mean.

## References

- [M. Anaya et al., *Properties for the Fréchet Mean in Billera–Holmes–Vogtmann Treespace*
  (arXiv v1, §3.2, Theorem 6, Corollary 2 and Corollary 3, pp. 21–25)][anaya2019frechetTreespace].
-/

namespace WantedExt.Biology.SquareSumDiffWanted

open Filter Set Topology
open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted
open WantedExt.Biology.SplitSumWanted

private def AdmissibleOdds {α β : Type*} (I : α → β → Prop)
    (z : α ⊕ β → ℝ) : Prop :=
  (∀ k, 0 ≤ z k) ∧ ∀ i j, I i j → 1 ≤ z (.inl i) * z (.inr j)

private theorem isClosed_admissibleOdds {α β : Type*} (I : α → β → Prop) :
    IsClosed {z : α ⊕ β → ℝ | AdmissibleOdds I z} := by
  have hcoord (k : α ⊕ β) : IsClosed {z : α ⊕ β → ℝ | 0 ≤ z k} :=
    isClosed_le continuous_const (continuous_apply k)
  have hp (i : α) (j : β) :
      IsClosed {z : α ⊕ β → ℝ | I i j → 1 ≤ z (.inl i) * z (.inr j)} := by
    by_cases hij : I i j
    · have hm : Continuous (fun z : α ⊕ β → ℝ => z (.inl i) * z (.inr j)) := by
        fun_prop
      simpa only [hij, true_implies] using
        (isClosed_le (f := fun _ : α ⊕ β → ℝ => (1 : ℝ)) continuous_const hm)
    · simp [hij]
  rw [show {z : α ⊕ β → ℝ | AdmissibleOdds I z} =
      (⋂ k : α ⊕ β, {z : α ⊕ β → ℝ | 0 ≤ z k}) ∩
        (⋂ i : α, ⋂ j : β, {z : α ⊕ β → ℝ | I i j → 1 ≤ z (.inl i) * z (.inr j)}) by
    ext z
    simp [AdmissibleOdds]]
  exact (isClosed_iInter hcoord).inter (isClosed_iInter fun i => isClosed_iInter (hp i))

private noncomputable def oddsCost {α β : Type*} [Fintype α] [Fintype β]
    (w : α ⊕ β → ℝ) (z : α ⊕ β → ℝ) : ℝ :=
  ∑ k, w k * z k

-- Restrict to the cost of the all-ones witness to put the minimization in a compact box.
private theorem exists_min_odds {α β : Type*} [Fintype α] [Fintype β]
    (I : α → β → Prop) (w : α ⊕ β → ℝ) (hw : ∀ k, 0 < w k) :
    ∃ z, AdmissibleOdds I z ∧ ∀ z', AdmissibleOdds I z' → oddsCost w z ≤ oddsCost w z' := by
  classical
  let M : ℝ := ∑ k, w k
  let bounds : Set (α ⊕ β → ℝ) := Icc (fun _ => 0) (fun k => M / w k)
  let K : Set (α ⊕ β → ℝ) := bounds ∩ {z | AdmissibleOdds I z}
  have hk : IsCompact K := isCompact_Icc.inter_right (isClosed_admissibleOdds I)
  have h1 : (fun _ : α ⊕ β => (1 : ℝ)) ∈ K := by
    refine ⟨⟨fun _ => zero_le_one, ?_⟩, ?_⟩
    · intro k
      apply (le_div_iff₀ (hw k)).mpr
      simpa only [one_mul] using
        (Finset.single_le_sum (s := Finset.univ) (fun j _ => (hw j).le) (Finset.mem_univ k))
    · exact ⟨fun _ => zero_le_one, by intro i j _; norm_num⟩
  have hcost : Continuous (oddsCost w) := by
    unfold oddsCost
    fun_prop
  obtain ⟨z, hz, hmin⟩ := hk.exists_isMinOn ⟨_, h1⟩ hcost.continuousOn
  have hM : oddsCost w z ≤ M := by simpa [oddsCost, M] using hmin h1
  refine ⟨z, hz.2, fun z' hz' => ?_⟩
  by_cases hsmall : oddsCost w z' ≤ M
  · refine hmin ⟨⟨hz'.1, fun k => (le_div_iff₀ (hw k)).mpr ?_⟩, hz'⟩
    rw [mul_comm]
    exact (Finset.single_le_sum (s := Finset.univ)
      (fun j _ => mul_nonneg (hw j).le (hz'.1 j)) (Finset.mem_univ k)).trans hsmall
  · exact hM.trans (le_of_lt (lt_of_not_ge hsmall))

private theorem odds_inr_pos {α β : Type*} {I : α → β → Prop} {z : α ⊕ β → ℝ}
    (hz : AdmissibleOdds I z) {j : β} (hj : ∃ i, I i j) : 0 < z (.inr j) := by
  obtain ⟨i, hi⟩ := hj
  refine lt_of_le_of_ne (hz.1 _) fun he => ?_
  have hc : (1 : ℝ) ≤ 0 := by simpa only [← he, mul_zero] using hz.2 i j hi
  exact (not_le.mpr zero_lt_one) hc

-- Translate the arrival odds and reciprocally adjust the departure odds. The
-- inequalities for incompatible pairs are preserved in both directions near zero.
private theorem odds_balance {α β : Type*} [Fintype α] [Fintype β]
    (I : α → β → Prop) [∀ j, Decidable (∃ i, I i j)]
    (a : α → ℝ) (b : β → ℝ) {z : α ⊕ β → ℝ}
    (hz : AdmissibleOdds I z)
    (hmin : ∀ y, AdmissibleOdds I y →
      oddsCost (Sum.elim (fun i => a i ^ 2) (fun j => b j ^ 2)) z ≤
        oddsCost (Sum.elim (fun i => a i ^ 2) (fun j => b j ^ 2)) y) :
    ∑ i, (a i * z (.inl i)) ^ 2 = ∑ j, if (∃ i, I i j) then b j ^ 2 else 0 := by
  classical
  let inc (j : β) : ℝ := if (∃ i, I i j) then 1 else 0
  let w : α ⊕ β → ℝ := Sum.elim (fun i => a i ^ 2) (fun j => b j ^ 2)
  let move (t : ℝ) : α ⊕ β → ℝ := Sum.elim
    (fun i => z (.inl i) / (1 + t * z (.inl i)))
    (fun j => z (.inr j) + inc j * t)
  have hmove : move 0 = z := by
    funext k
    cases k <;> simp [move]
  have hden : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < 1 + t * z (.inl i) := by
    refine Filter.eventually_all.mpr fun i => ?_
    have h : ContinuousAt (fun t : ℝ => 1 + t * z (.inl i)) 0 := by fun_prop
    exact h.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 + 0 * z (.inl i) by simp))
  have hright : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, 0 ≤ z (.inr j) + inc j * t := by
    refine Filter.eventually_all.mpr fun j => ?_
    by_cases hj : ∃ i, I i j
    · have h : ContinuousAt (fun t : ℝ => z (.inr j) + inc j * t) 0 := by fun_prop
      have hp : 0 < z (.inr j) + inc j * 0 := by simpa using odds_inr_pos hz hj
      exact (h.eventually (Ioi_mem_nhds hp)).mono fun _ ht => le_of_lt ht
    · exact Eventually.of_forall fun t => by simpa [inc, hj] using hz.1 (.inr j)
  have hfeas : ∀ᶠ t : ℝ in 𝓝 0, AdmissibleOdds I (move t) := by
    filter_upwards [hden, hright] with t hd hr
    refine ⟨?_, fun i j hij => ?_⟩
    · intro k
      cases k with
      | inl i => exact div_nonneg (hz.1 _) (hd i).le
      | inr j => exact hr j
    · change 1 ≤ (z (.inl i) / (1 + t * z (.inl i))) * (z (.inr j) + inc j * t)
      have hn : ∃ a, I a j := ⟨i, hij⟩
      rw [show inc j = 1 by simp [inc, hn], one_mul,
        div_mul_eq_mul_div, le_div_iff₀ (hd i), one_mul]
      nlinarith only [hz.2 i j hij]
  have hlocal : IsLocalMin (fun t => oddsCost w (move t)) 0 := by
    filter_upwards [hfeas] with t ht
    simpa only [hmove] using hmin (move t) ht
  let slope : α ⊕ β → ℝ := Sum.elim (fun i => -(z (.inl i) ^ 2)) inc
  have hder (k : α ⊕ β) : HasDerivAt (fun t => move t k) (slope k) 0 := by
    cases k with
    | inl i =>
      let c := z (Sum.inl i)
      have hd : HasDerivAt (fun t : ℝ => 1 + t * c) c 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add 1
      have h0 : 1 + (0 : ℝ) * c ≠ 0 := by simp
      have hh := (hasDerivAt_const (x := (0 : ℝ)) c).div hd h0
      change HasDerivAt (fun t : ℝ => c / (1 + t * c)) (-(c ^ 2)) 0
      convert hh using 1
      simp [pow_two]
    | inr j =>
      change HasDerivAt (fun t : ℝ => z (.inr j) + inc j * t) (inc j) 0
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (inc j)).const_add (z (.inr j))
  have hd : HasDerivAt (fun t => oddsCost w (move t)) (∑ k, w k * slope k) 0 :=
    HasDerivAt.fun_sum fun k _ => (hder k).const_mul (w k)
  have he := hlocal.hasDerivAt_eq_zero hd
  rw [Fintype.sum_sum_type] at he
  have hl (i : α) : w (.inl i) * slope (.inl i) = -((a i * z (.inl i)) ^ 2) := by
    simp only [w, slope, Sum.elim_inl]
    ring
  have hr (j : β) : w (.inr j) * slope (.inr j) =
      (if (∃ i, I i j) then b j ^ 2 else 0) := by
    by_cases hj : ∃ i, I i j <;> simp [w, slope, inc, hj]
  simp only [hl, hr, Finset.sum_neg_distrib] at he
  linarith only [he]

private abbrev Split (n : ℕ) := Finset (Fin (n + 1))

-- Natural indexing for sums over initial and final parts of a segmented path.
private structure SegmentedPath {n : ℕ} (x y : TreeSpace n) where
  legs : ℕ
  point : ℕ → TreeSpace n
  start : point 0 = x
  finish : point legs = y
  compatible : ∀ j < legs, SameOrthant (point j) (point (j + 1))

private noncomputable def SegmentedPath.length {n : ℕ} {x y : TreeSpace n}
    (p : SegmentedPath x y) : ℝ :=
  ∑ j ∈ Finset.range p.legs, segmentLength (p.point j) (p.point (j + 1))

private theorem sum_fin_steps (f : ℕ → ℝ) (k : ℕ) :
    (∑ i : Fin k, f i) = ∑ j ∈ Finset.range k, f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Finset.sum_range_succ]
    simpa only [Fin.val_castSucc, Fin.val_last] using congrArg (fun x => x + f k) ih

private theorem pathLengths_eq {n : ℕ} (x y : TreeSpace n) :
    {L : ℝ | ∃ (k : ℕ) (p : Fin (k + 1) → TreeSpace n), p 0 = x ∧ p (Fin.last k) = y ∧
      (∀ i : Fin k, SameOrthant (p i.castSucc) (p i.succ)) ∧
      L = ∑ i : Fin k, segmentLength (p i.castSucc) (p i.succ)} =
      {L | ∃ p : SegmentedPath x y, L = p.length} := by
  ext L
  constructor
  · rintro ⟨k, p, hzero, hlast, hstep, rfl⟩
    let q (j : ℕ) := p ⟨min j k, Nat.lt_succ_of_le (min_le_right _ _)⟩
    have hq {j : ℕ} (hj : j ≤ k) : q j = p ⟨j, Nat.lt_succ_of_le hj⟩ := by
      dsimp only [q]
      congr 1
      exact Fin.ext (min_eq_left hj)
    let P : SegmentedPath x y := ⟨k, q, (hq (Nat.zero_le _)).trans hzero,
      (hq le_rfl).trans hlast, fun j hj => by
        rw [hq hj.le, hq (Nat.succ_le_of_lt hj)]
        exact hstep ⟨j, hj⟩⟩
    refine ⟨P, ?_⟩
    change (∑ i : Fin k, segmentLength (p i.castSucc) (p i.succ)) =
      ∑ j ∈ Finset.range k, segmentLength (q j) (q (j + 1))
    rw [← sum_fin_steps _ k]
    apply Finset.sum_congr rfl
    intro j _
    rw [hq j.isLt.le, hq (Nat.succ_le_of_lt j.isLt)]
    rfl
  · rintro ⟨p, rfl⟩
    refine ⟨p.legs, fun j => p.point j, p.start, p.finish, fun j => p.compatible j j.isLt, ?_⟩
    exact (sum_fin_steps (fun j => segmentLength (p.point j) (p.point (j + 1))) p.legs).symm

-- The cone path through the star tree witnesses nonemptiness of the set of lengths.
private theorem path_exists {n : ℕ} (x y : TreeSpace n) : Nonempty (SegmentedPath x y) := by
  let star : TreeSpace n := ⟨fun _ => 0, fun _ => le_rfl,
    fun _ hs => (lt_irrefl _ hs).elim, fun _ _ hs _ => (lt_irrefl _ hs).elim⟩
  let p (k : ℕ) := if k = 0 then x else if k = 1 then star else y
  have hleft : SameOrthant x star := by
    intro a b ha hb
    exact x.2.2.2 a b (ha.resolve_right (lt_irrefl _)) (hb.resolve_right (lt_irrefl _))
  have hright : SameOrthant star y := by
    intro a b ha hb
    exact y.2.2.2 a b (ha.resolve_left (lt_irrefl _)) (hb.resolve_left (lt_irrefl _))
  refine ⟨2, p, by simp [p], by simp [p], fun j hj => ?_⟩
  have h : j = 0 ∨ j = 1 := by omega
  rcases h with rfl | rfl
  · simpa [p] using hleft
  · simpa [p] using hright

private theorem length_nonneg {n : ℕ} {x y : TreeSpace n} (p : SegmentedPath x y) :
    0 ≤ p.length :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

private theorem bhvDist_eq_inf_lengths {n : ℕ} (x y : TreeSpace n) :
    bhvDist x y = sInf {L : ℝ | ∃ p : SegmentedPath x y, L = p.length} := by
  unfold bhvDist
  rw [pathLengths_eq]

private theorem bhvDist_le_length {n : ℕ} {x y : TreeSpace n} (p : SegmentedPath x y) :
    bhvDist x y ≤ p.length := by
  rw [bhvDist_eq_inf_lengths]
  exact csInf_le ⟨0, by rintro _ ⟨q, rfl⟩; exact length_nonneg q⟩ ⟨p, rfl⟩

private structure PathClock (k : ℕ) where
  time : ℕ → ℝ
  start : time 0 = 0
  finish : time k = 1
  lt_succ : ∀ j < k, time j < time (j + 1)

private theorem PathClock.lt {k : ℕ} (c : PathClock k) {u v : ℕ}
    (huv : u < v) (hv : v ≤ k) : c.time u < c.time v := by
  induction v generalizing u with
  | zero => omega
  | succ v ih =>
    by_cases h : u = v
    · subst u
      exact c.lt_succ v (by omega)
    · exact (ih (by omega) (by omega)).trans (c.lt_succ v (by omega))

private theorem PathClock.le {k : ℕ} (c : PathClock k) {u v : ℕ}
    (huv : u ≤ v) (hv : v ≤ k) : c.time u ≤ c.time v := by
  rcases lt_or_eq_of_le huv with h | rfl
  · exact (c.lt h hv).le
  · exact le_rfl

private theorem telescoping (f : ℕ → ℝ) (l m : ℕ) :
    (∑ j ∈ Finset.range m, (f (l + (j + 1)) - f (l + j))) = f (l + m) - f l := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private theorem sq_sum_div_le_steps {k l r : ℕ} (c : PathClock k)
    (hlr : l < r) (hr : r ≤ k) (f : ℕ → ℝ) :
    (f r - f l) ^ 2 / (c.time r - c.time l) ≤
      ∑ j ∈ Finset.range k, (f (j + 1) - f j) ^ 2 / (c.time (j + 1) - c.time j) := by
  let m := r - l
  have hm : l + m = r := by omega
  let s := Finset.range m
  let δ (j : ℕ) := c.time (j + 1) - c.time j
  let E (j : ℕ) := (f (j + 1) - f j) ^ 2 / δ j
  have hδ (j : ℕ) (hj : j ∈ s) : 0 < δ (l + j) := by
    have hj' := Finset.mem_range.mp hj
    exact sub_pos.mpr (c.lt_succ _ (by omega))
  have h := Finset.sq_sum_div_le_sum_sq_div s (fun j => f (l + (j + 1)) - f (l + j)) hδ
  change (∑ j ∈ Finset.range m, (f (l + (j + 1)) - f (l + j))) ^ 2 /
    (∑ j ∈ Finset.range m, (c.time (l + (j + 1)) - c.time (l + j))) ≤
      ∑ j ∈ s, E (l + j) at h
  rw [telescoping f, telescoping c.time, hm] at h
  let e : ℕ ↪ ℕ := ⟨fun j => l + j, fun _ _ hh => Nat.add_left_cancel hh⟩
  have hes : s.map e ⊆ Finset.range k := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    have hi' := Finset.mem_range.mp hi
    exact Finset.mem_range.mpr (show l + i < k by omega)
  change _ ≤ ∑ j ∈ Finset.range k, E j
  refine h.trans ?_
  change (∑ j ∈ s, E (e j)) ≤ _
  rw [← Finset.sum_map s e E]
  exact Finset.sum_le_sum_of_subset_of_nonneg hes fun j hj _ =>
    div_nonneg (sq_nonneg _) (sub_nonneg.mpr (c.lt_succ _ (Finset.mem_range.mp hj)).le)

private noncomputable def SegmentedPath.pad {n : ℕ} {x y : TreeSpace n}
    (p : SegmentedPath x y) : SegmentedPath x y where
  legs := p.legs + 1
  point j := p.point (min j p.legs)
  start := by simpa using p.start
  finish := by simpa [min_eq_right (Nat.le_succ _)] using p.finish
  compatible j hj := by
    by_cases h : j < p.legs
    · simpa [min_eq_left h.le, min_eq_left (Nat.succ_le_of_lt h)] using p.compatible j h
    · have he : j = p.legs := by omega
      subst j
      simp only [min_self, min_eq_right (Nat.le_succ _)]
      exact fun a b ha hb => (p.point p.legs).2.2.2 a b (ha.elim id id) (hb.elim id id)

private theorem length_pad {n : ℕ} {x y : TreeSpace n} (p : SegmentedPath x y) :
    p.pad.length = p.length := by
  unfold SegmentedPath.length
  change (∑ j ∈ Finset.range (p.legs + 1),
    segmentLength (p.point (min j p.legs)) (p.point (min (j + 1) p.legs))) = _
  rw [Finset.sum_range_succ]
  have hz : segmentLength (p.point p.legs) (p.point p.legs) = 0 := by
    simp [segmentLength]
  simp only [min_self, min_eq_right (Nat.le_succ _), hz, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [min_eq_left hj'.le, min_eq_left (Nat.succ_le_of_lt hj')]

private noncomputable def coordEnergy {n : ℕ} {x y : TreeSpace n}
    (p : SegmentedPath x y) (c : PathClock p.legs) (s : Split n) : ℝ :=
  ∑ j ∈ Finset.range p.legs,
    ((p.point (j + 1)).1 s - (p.point j).1 s) ^ 2 / (c.time (j + 1) - c.time j)

private noncomputable def pathEnergy {n : ℕ} {x y : TreeSpace n}
    (p : SegmentedPath x y) (c : PathClock p.legs) : ℝ :=
  ∑ s : Split n, coordEnergy p c s

private theorem energy_as_leg_sum {n : ℕ} {x y : TreeSpace n}
    (p : SegmentedPath x y) (c : PathClock p.legs) :
    pathEnergy p c = ∑ j ∈ Finset.range p.legs,
      segmentLength (p.point j) (p.point (j + 1)) ^ 2 / (c.time (j + 1) - c.time j) := by
  unfold pathEnergy coordEnergy
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [div_eq_mul_inv, ← Finset.sum_mul, segmentLength,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  ring

private theorem length_sq_le_energy {n : ℕ} {x y : TreeSpace n}
    (p : SegmentedPath x y) (c : PathClock p.legs) : p.length ^ 2 ≤ pathEnergy p c := by
  rw [energy_as_leg_sum]
  have ht : (∑ j ∈ Finset.range p.legs, (c.time (j + 1) - c.time j)) = 1 := by
    simpa [c.start, c.finish] using telescoping c.time 0 p.legs
  have h := Finset.sq_sum_div_le_sum_sq_div (Finset.range p.legs)
    (fun j => segmentLength (p.point j) (p.point (j + 1)))
    (fun j hj => sub_pos.mpr (c.lt_succ j (Finset.mem_range.mp hj)))
  simpa only [ht, div_one, SegmentedPath.length] using h

-- Adding a small constant to the clock speeds also handles zero-length legs.
private theorem exists_regular_clock {n : ℕ} {x y : TreeSpace n}
    (p : SegmentedPath x y) (hk : 0 < p.legs) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : PathClock p.legs, pathEnergy p c ≤ (p.length + (p.legs : ℝ) * ε) * p.length := by
  let d (j : ℕ) := segmentLength (p.point j) (p.point (j + 1))
  have hd (j : ℕ) : 0 ≤ d j := Real.sqrt_nonneg _
  let W := p.length + (p.legs : ℝ) * ε
  have hW : 0 < W := add_pos_of_nonneg_of_pos (length_nonneg p)
    (mul_pos (by exact_mod_cast hk) hε)
  let clock (j : ℕ) : ℝ := (∑ i ∈ Finset.range j, (d i + ε)) / W
  have hstep (j : ℕ) : clock (j + 1) - clock j = (d j + ε) / W := by
    simp only [clock, Finset.sum_range_succ]
    ring
  let c : PathClock p.legs := ⟨clock, by simp [clock], by
      rw [show clock p.legs = W / W by
        simp [clock, Finset.sum_add_distrib, SegmentedPath.length, d, W, nsmul_eq_mul]]
      exact div_self hW.ne', fun j _ => by
      apply sub_pos.mp
      rw [hstep]
      exact div_pos (add_pos_of_nonneg_of_pos (hd j) hε) hW⟩
  refine ⟨c, ?_⟩
  rw [energy_as_leg_sum, SegmentedPath.length, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  change d j ^ 2 / (clock (j + 1) - clock j) ≤ W * d j
  rw [hstep, div_div_eq_mul_div, div_le_iff₀ (add_pos_of_nonneg_of_pos (hd j) hε)]
  have hd' : 0 ≤ d j * ε := mul_nonneg (hd j) hε.le
  calc
    d j ^ 2 * W = W * (d j ^ 2) := mul_comm _ _
    _ ≤ W * (d j * (d j + ε)) := mul_le_mul_of_nonneg_left (by nlinarith only [hd']) hW.le
    _ = W * d j * (d j + ε) := (mul_assoc _ _ _).symm

private abbrev Leaves {n : ℕ} (x y : TreeSpace n) :=
  {s : Split n // 0 < x.1 s ∧ y.1 s = 0}

private abbrev Enters {n : ℕ} (x y : TreeSpace n) := Leaves y x

private def IncompatiblePair {n : ℕ} {x y : TreeSpace n}
    (i : Leaves x y) (j : Enters x y) : Prop := ¬ Compatible i.1 j.1

private structure Schedule {n : ℕ} (x y : TreeSpace n) where
  leave : Leaves x y → ℝ
  enter : Enters x y → ℝ
  leave_pos : ∀ i, 0 < leave i
  leave_le : ∀ i, leave i ≤ 1
  enter_nonneg : ∀ j, 0 ≤ enter j
  enter_lt : ∀ j, enter j < 1
  ordered : ∀ i j, IncompatiblePair i j → leave i ≤ enter j

private noncomputable def Schedule.odds {n : ℕ} {x y : TreeSpace n} (s : Schedule x y) :
    Leaves x y ⊕ Enters x y → ℝ :=
  Sum.elim (fun i => (1 - s.leave i) / s.leave i) (fun j => s.enter j / (1 - s.enter j))

private theorem odds_of_schedule {n : ℕ} {x y : TreeSpace n} (s : Schedule x y) :
    AdmissibleOdds IncompatiblePair s.odds := by
  constructor
  · intro k
    cases k with
    | inl i => exact div_nonneg (sub_nonneg.mpr (s.leave_le i)) (s.leave_pos i).le
    | inr j => exact div_nonneg (s.enter_nonneg j) (sub_nonneg.mpr (s.enter_lt j).le)
  · intro i j hij
    have hp := mul_pos (s.leave_pos i) (sub_pos.mpr (s.enter_lt j))
    change 1 ≤ ((1 - s.leave i) / s.leave i) * (s.enter j / (1 - s.enter j))
    rw [div_mul_div_comm, le_div_iff₀ hp, one_mul]
    nlinarith only [s.ordered i j hij]

private noncomputable def scheduleOfOdds {n : ℕ} {x y : TreeSpace n}
    {z : Leaves x y ⊕ Enters x y → ℝ} (hz : AdmissibleOdds IncompatiblePair z) :
    Schedule x y where
  leave i := 1 / (1 + z (.inl i))
  enter j := z (.inr j) / (1 + z (.inr j))
  leave_pos i := div_pos zero_lt_one (by linarith only [hz.1 (.inl i)])
  leave_le i := (div_le_iff₀ (by linarith only [hz.1 (.inl i)])).mpr (by
    linarith only [hz.1 (.inl i)])
  enter_nonneg j := div_nonneg (hz.1 (.inr j)) (by linarith only [hz.1 (.inr j)])
  enter_lt j := (div_lt_iff₀ (by linarith only [hz.1 (.inr j)])).mpr (by linarith)
  ordered i j hij := by
    apply (div_le_div_iff₀ (by linarith only [hz.1 (.inl i)])
      (by linarith only [hz.1 (.inr j)])).mpr
    nlinarith only [hz.2 i j hij]

private theorem scheduleOfOdds_odds {n : ℕ} {x y : TreeSpace n}
    {z : Leaves x y ⊕ Enters x y → ℝ} (hz : AdmissibleOdds IncompatiblePair z) :
    (scheduleOfOdds hz).odds = z := by
  funext k
  have hc : 1 + z k ≠ 0 := by linarith only [hz.1 k]
  cases k with
  | inl i =>
    change (1 - 1 / (1 + z (.inl i))) / (1 / (1 + z (.inl i))) = z (.inl i)
    field_simp
    ring
  | inr j =>
    change (z (.inr j) / (1 + z (.inr j))) /
      (1 - z (.inr j) / (1 + z (.inr j))) = z (.inr j)
    field_simp
    ring

private theorem exit_zero_exists {n : ℕ} {x y : TreeSpace n} (p : SegmentedPath x y)
    (i : Leaves x y) : ∃ j : ℕ, (p.point j).1 i.1 = 0 :=
  ⟨p.legs, by rw [p.finish]; exact i.2.2⟩

private theorem before_entry_zero_exists {n : ℕ} {x y : TreeSpace n} (p : SegmentedPath x y)
    (i : Enters x y) : ∃ j : ℕ, (p.point (p.legs - j)).1 i.1 = 0 :=
  ⟨p.legs, by rw [Nat.sub_self, p.start]; exact i.2.2⟩

private noncomputable def leaveIndex {n : ℕ} {x y : TreeSpace n} (p : SegmentedPath x y)
    (i : Leaves x y) : ℕ := Nat.find (exit_zero_exists p i)

private noncomputable def enterIndex {n : ℕ} {x y : TreeSpace n} (p : SegmentedPath x y)
    (j : Enters x y) : ℕ := p.legs - Nat.find (before_entry_zero_exists p j)

private theorem leaveIndex_spec {n : ℕ} {x y : TreeSpace n} (p : SegmentedPath x y)
    (i : Leaves x y) : 0 < leaveIndex p i ∧ leaveIndex p i ≤ p.legs ∧
      (p.point (leaveIndex p i)).1 i.1 = 0 := by
  have hz := Nat.find_spec (exit_zero_exists p i)
  refine ⟨?_, Nat.find_min' _ (by rw [p.finish]; exact i.2.2), hz⟩
  by_contra! h
  have h0 : leaveIndex p i = 0 := by omega
  change (p.point (leaveIndex p i)).1 i.1 = 0 at hz
  rw [h0, p.start] at hz
  exact i.2.1.ne' hz

private theorem enterIndex_spec {n : ℕ} {x y : TreeSpace n} (p : SegmentedPath x y)
    (j : Enters x y) : enterIndex p j < p.legs ∧ (p.point (enterIndex p j)).1 j.1 = 0 := by
  have hz := Nat.find_spec (before_entry_zero_exists p j)
  refine ⟨?_, hz⟩
  by_contra! h
  have he : enterIndex p j = p.legs := Nat.le_antisymm (Nat.sub_le ..) h
  change (p.point (enterIndex p j)).1 j.1 = 0 at hz
  rw [he, p.finish] at hz
  exact j.2.1.ne' hz

private theorem indices_ordered {n : ℕ} {x y : TreeSpace n} (p : SegmentedPath x y)
    (i : Leaves x y) (j : Enters x y) (hij : IncompatiblePair i j) :
    leaveIndex p i ≤ enterIndex p j := by
  by_contra! hbad
  let e := enterIndex p j
  have hel : e < p.legs := (enterIndex_spec p j).1
  have ha : 0 < (p.point e).1 i.1 :=
    lt_of_le_of_ne ((p.point e).2.1 i.1) fun he =>
      Nat.find_min (exit_zero_exists p i) hbad he.symm
  have hb : 0 < (p.point (e + 1)).1 j.1 := by
    refine lt_of_le_of_ne ((p.point (e + 1)).2.1 j.1) fun he => ?_
    have hf : Nat.find (before_entry_zero_exists p j) ≤ p.legs :=
      Nat.find_min' _ (by rw [Nat.sub_self, p.start]; exact j.2.2)
    have hsmall : p.legs - (e + 1) < Nat.find (before_entry_zero_exists p j) := by
      dsimp only [e, enterIndex] at hel ⊢
      omega
    have hh := Nat.find_min (before_entry_zero_exists p j) hsmall
    apply hh
    rw [show p.legs - (p.legs - (e + 1)) = e + 1 by omega]
    exact he.symm
  exact hij (p.compatible e hel i.1 j.1 (Or.inl ha) (Or.inr hb))

private noncomputable def scheduleOfPath {n : ℕ} {x y : TreeSpace n}
    (p : SegmentedPath x y) (c : PathClock p.legs) : Schedule x y where
  leave i := c.time (leaveIndex p i)
  enter j := c.time (enterIndex p j)
  leave_pos i := by
    rw [← c.start]
    exact c.lt (leaveIndex_spec p i).1 (leaveIndex_spec p i).2.1
  leave_le i := by
    rw [← c.finish]
    exact c.le (leaveIndex_spec p i).2.1 le_rfl
  enter_nonneg j := by
    rw [← c.start]
    exact c.le (Nat.zero_le _) (enterIndex_spec p j).1.le
  enter_lt j := by
    rw [← c.finish]
    exact c.lt (enterIndex_spec p j).1 le_rfl
  ordered i j hij := c.le (indices_ordered p i j hij) (enterIndex_spec p j).1.le

private noncomputable def scheduleTerm {n : ℕ} {x y : TreeSpace n}
    (q : Schedule x y) (s : Split n) : ℝ :=
  if h : 0 < x.1 s ∧ y.1 s = 0 then x.1 s ^ 2 / q.leave ⟨s, h⟩
  else if h : 0 < y.1 s ∧ x.1 s = 0 then y.1 s ^ 2 / (1 - q.enter ⟨s, h⟩)
  else (x.1 s - y.1 s) ^ 2

private noncomputable def scheduleEnergy {n : ℕ} {x y : TreeSpace n}
    (q : Schedule x y) : ℝ :=
  ∑ s : Split n, scheduleTerm q s

private theorem scheduled_energy_le_path_energy {n : ℕ} {x y : TreeSpace n}
    (p : SegmentedPath x y) (c : PathClock p.legs) :
    scheduleEnergy (scheduleOfPath p c) ≤ pathEnergy p c := by
  unfold scheduleEnergy pathEnergy
  apply Finset.sum_le_sum
  intro s _
  unfold scheduleTerm
  by_cases h : 0 < x.1 s ∧ y.1 s = 0
  · rw [dite_eq_left h]
    let i : Leaves x y := ⟨s, h⟩
    have hi := leaveIndex_spec p i
    have he := sq_sum_div_le_steps c hi.1 hi.2.1 (fun j => (p.point j).1 s)
    change (x.1 s) ^ 2 / c.time (leaveIndex p i) ≤ _
    have hz : (p.point (leaveIndex p i)).1 s = 0 := hi.2.2
    simpa only [hz, p.start, c.start, sub_zero, zero_sub, neg_sq, coordEnergy] using he
  · rw [dite_eq_right h]
    by_cases h' : 0 < y.1 s ∧ x.1 s = 0
    · rw [dite_eq_left h']
      let i : Enters x y := ⟨s, h'⟩
      have hi := enterIndex_spec p i
      have he := sq_sum_div_le_steps c hi.1 le_rfl (fun j => (p.point j).1 s)
      change (y.1 s) ^ 2 / (1 - c.time (enterIndex p i)) ≤ _
      have hz : (p.point (enterIndex p i)).1 s = 0 := hi.2
      simpa only [hz, p.finish, c.finish, sub_zero, coordEnergy] using he
    · rw [dite_eq_right h']
      have hk : 0 < p.legs := by
        by_contra! hn
        have hh : p.legs = 0 := by omega
        have ht := congrArg c.time hh
        rw [c.finish, c.start] at ht
        norm_num at ht
      have he := sq_sum_div_le_steps c hk le_rfl (fun j => (p.point j).1 s)
      have hab : (y.1 s - x.1 s) ^ 2 = (x.1 s - y.1 s) ^ 2 := by ring
      simpa only [p.finish, p.start, c.finish, c.start, sub_zero, div_one, hab,
        coordEnergy] using he

private noncomputable def scheduledCoord {n : ℕ} {x y : TreeSpace n}
    (q : Schedule x y) (t : ℝ) (s : Split n) : ℝ :=
  if h : 0 < x.1 s ∧ y.1 s = 0 then x.1 s * max (q.leave ⟨s, h⟩ - t) 0 / q.leave ⟨s, h⟩
  else if h : 0 < y.1 s ∧ x.1 s = 0 then
    y.1 s * max (t - q.enter ⟨s, h⟩) 0 / (1 - q.enter ⟨s, h⟩)
  else (1 - t) * x.1 s + t * y.1 s

private theorem scheduledCoord_pos_imp {n : ℕ} {x y : TreeSpace n}
    (q : Schedule x y) {t : ℝ} {s : Split n} (ht : 0 < scheduledCoord q t s) :
    0 < x.1 s ∨ 0 < y.1 s := by
  by_contra! hn
  have hx : x.1 s = 0 := le_antisymm hn.1 (x.2.1 s)
  have hy : y.1 s = 0 := le_antisymm hn.2 (y.2.1 s)
  simp [scheduledCoord, hx, hy] at ht

private theorem scheduledCoord_nonneg {n : ℕ} {x y : TreeSpace n}
    (q : Schedule x y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (s : Split n) :
    0 ≤ scheduledCoord q t s := by
  unfold scheduledCoord
  split
  · rename_i h
    exact div_nonneg (mul_nonneg h.1.le (le_max_right ..)) (q.leave_pos _).le
  · split
    · rename_i h
      exact div_nonneg (mul_nonneg h.1.le (le_max_right ..)) (sub_pos.mpr (q.enter_lt _)).le
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (x.2.1 s))
        (mul_nonneg ht.1 (y.2.1 s))

private theorem scheduledCoord_leave_pos {n : ℕ} {x y : TreeSpace n}
    (q : Schedule x y) (i : Leaves x y) {t : ℝ} (hp : 0 < scheduledCoord q t i.1) :
    t < q.leave i := by
  by_contra! h
  simp [scheduledCoord, i.2, max_eq_right (sub_nonpos.mpr h)] at hp

private theorem scheduledCoord_enter_pos {n : ℕ} {x y : TreeSpace n}
    (q : Schedule x y) (i : Enters x y) {t : ℝ} (hp : 0 < scheduledCoord q t i.1) :
    q.enter i < t := by
  by_contra! h
  simp [scheduledCoord, i.2, max_eq_right (sub_nonpos.mpr h)] at hp

private theorem scheduledCoord_compatible {n : ℕ} {x y : TreeSpace n}
    (q : Schedule x y) {u v : ℝ} (huv : u ≤ v)
    (hnocross : ∀ i j, IncompatiblePair i j → ¬ (u < q.leave i ∧ q.enter j < v))
    (a b : Split n) (ha : 0 < scheduledCoord q u a ∨ 0 < scheduledCoord q v a)
    (hb : 0 < scheduledCoord q u b ∨ 0 < scheduledCoord q v b) : Compatible a b := by
  by_contra h
  have he (a b : Split n) (hxa : 0 < x.1 a) (hyb : 0 < y.1 b) (hab : ¬ Compatible a b)
      (ha : 0 < scheduledCoord q u a ∨ 0 < scheduledCoord q v a)
      (hb : 0 < scheduledCoord q u b ∨ 0 < scheduledCoord q v b) : False := by
    have hya : y.1 a = 0 := le_antisymm
      (le_of_not_gt fun hh => hab (y.2.2.2 a b hh hyb)) (y.2.1 a)
    have hxb : x.1 b = 0 := le_antisymm
      (le_of_not_gt fun hh => hab (x.2.2.2 a b hxa hh)) (x.2.1 b)
    let i : Leaves x y := ⟨a, hxa, hya⟩
    let j : Enters x y := ⟨b, hyb, hxb⟩
    exact hnocross i j hab
      ⟨ha.elim (scheduledCoord_leave_pos q i)
          (fun hh => huv.trans_lt (scheduledCoord_leave_pos q i hh)),
        hb.elim (fun hh => (scheduledCoord_enter_pos q j hh).trans_le huv)
          (scheduledCoord_enter_pos q j)⟩
  rcases ha.elim (scheduledCoord_pos_imp q) (scheduledCoord_pos_imp q) with hxa | hya <;>
    rcases hb.elim (scheduledCoord_pos_imp q) (scheduledCoord_pos_imp q) with hxb | hyb
  · exact h (x.2.2.2 _ _ hxa hxb)
  · exact he a b hxa hyb h ha hb
  · exact he b a hxb hya (fun hh => h hh.symm) hb ha
  · exact h (y.2.2.2 _ _ hya hyb)

private noncomputable def scheduledPoint {n : ℕ} {x y : TreeSpace n}
    (q : Schedule x y) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : TreeSpace n := by
  refine ⟨scheduledCoord q t, scheduledCoord_nonneg q ht, ?_, ?_⟩
  · intro s hs
    exact (scheduledCoord_pos_imp q hs).elim (x.2.2.1 s) (y.2.2.1 s)
  · intro a b ha hb
    exact scheduledCoord_compatible q (u := t) (v := t) le_rfl
      (fun i j hij h => (h.1.trans_le (q.ordered i j hij)).not_gt h.2)
      a b (Or.inl ha) (Or.inl hb)

private theorem scheduledPoint_zero {n : ℕ} {x y : TreeSpace n}
    (q : Schedule x y) : scheduledPoint q 0 ⟨le_rfl, zero_le_one⟩ = x := by
  apply Subtype.ext
  funext s
  change scheduledCoord q 0 s = x.1 s
  unfold scheduledCoord
  split
  · rw [sub_zero, max_eq_left (q.leave_pos _).le, mul_div_cancel_right₀ _ (q.leave_pos _).ne']
  · split
    · rename_i h
      have hp : 0 - q.enter ⟨s, h⟩ ≤ 0 := sub_nonpos.mpr (q.enter_nonneg _)
      rw [max_eq_right hp, mul_zero, zero_div, h.2]
    · ring

private theorem scheduledPoint_one {n : ℕ} {x y : TreeSpace n}
    (q : Schedule x y) : scheduledPoint q 1 ⟨zero_le_one, le_rfl⟩ = y := by
  apply Subtype.ext
  funext s
  change scheduledCoord q 1 s = y.1 s
  unfold scheduledCoord
  split
  · rename_i h
    simp [h.2, max_eq_right (sub_nonpos.mpr (q.leave_le _))]
  · split
    · rename_i h
      have hp : 0 < 1 - q.enter ⟨s, h⟩ := sub_pos.mpr (q.enter_lt _)
      rw [max_eq_left hp.le, mul_div_cancel_right₀ _ hp.ne']
    · ring

-- A finite set of breakpoints supplies a clock with no breakpoint inside a leg.
private theorem exists_breakpoint_clock (B : Finset ℝ) (h0 : 0 ∈ B) (h1 : 1 ∈ B)
    (hB : ∀ t ∈ B, t ∈ Icc (0 : ℝ) 1) :
    ∃ k : ℕ, ∃ c : PathClock k, (∀ j, c.time j ∈ Icc (0 : ℝ) 1) ∧
      ∀ j < k, ∀ t ∈ B, ¬ (c.time j < t ∧ t < c.time (j + 1)) := by
  let k := B.card - 1
  have hcard : B.card = k + 1 := by
    have hn := Finset.card_pos.mpr ⟨0, h0⟩
    omega
  let e := B.orderEmbOfFin hcard
  let F (j : ℕ) : Fin (k + 1) := ⟨min j k, Nat.lt_succ_of_le (min_le_right _ _)⟩
  let t (j : ℕ) : ℝ := e (F j)
  have hF {j : ℕ} (hj : j ≤ k) : (F j).val = j := min_eq_left hj
  have hmem (j : ℕ) : t j ∈ B := B.orderEmbOfFin_mem hcard (F j)
  have hex {a : ℝ} (ha : a ∈ B) : ∃ i, e i = a := by
    have he : a ∈ Set.range e := by
      change a ∈ Set.range (B.orderEmbOfFin hcard)
      rw [Finset.range_orderEmbOfFin]
      exact ha
    exact he
  have hstart : t 0 = 0 := by
    obtain ⟨i, hi⟩ := hex h0
    apply le_antisymm _ (hB _ (hmem 0)).1
    rw [← hi]
    apply e.monotone
    change (F 0).val ≤ i.val
    rw [hF (Nat.zero_le _)]
    exact Nat.zero_le _
  have hend : t k = 1 := by
    obtain ⟨i, hi⟩ := hex h1
    apply le_antisymm (hB _ (hmem k)).2
    rw [← hi]
    apply e.monotone
    change i.val ≤ (F k).val
    rw [hF le_rfl]
    exact Nat.le_of_lt_succ i.isLt
  let c : PathClock k := ⟨t, hstart, hend, fun j hj => by
    apply e.strictMono
    change (F j).val < (F (j + 1)).val
    rw [hF hj.le, hF (Nat.succ_le_of_lt hj)]
    exact Nat.lt_succ_self _⟩
  refine ⟨k, c, fun j => hB _ (hmem j), fun j hj a ha hh => ?_⟩
  obtain ⟨i, rfl⟩ := hex ha
  have hl := e.strictMono.lt_iff_lt.mp hh.1
  have hr := e.strictMono.lt_iff_lt.mp hh.2
  change (F j).val < i.val at hl
  change i.val < (F (j + 1)).val at hr
  rw [hF hj.le] at hl
  rw [hF (Nat.succ_le_of_lt hj)] at hr
  omega

private theorem coord_energy_from_slope {k : ℕ} (c : PathClock k) (f : ℕ → ℝ) (σ : ℝ)
    (h : ∀ j < k, f (j + 1) - f j = 0 ∨
      f (j + 1) - f j = σ * (c.time (j + 1) - c.time j)) :
    (∑ j ∈ Finset.range k, (f (j + 1) - f j) ^ 2 / (c.time (j + 1) - c.time j)) =
      σ * (f k - f 0) := by
  have ht : (∑ j ∈ Finset.range k, (f (j + 1) - f j)) = f k - f 0 := by
    simpa only [Nat.zero_add] using telescoping f 0 k
  rw [← ht, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  obtain hz | ha := h j (Finset.mem_range.mp hj)
  · simp [hz]
  · have hp := sub_pos.mpr (c.lt_succ j (Finset.mem_range.mp hj))
    rw [ha]
    field_simp

private theorem exists_scheduled_path {n : ℕ} {x y : TreeSpace n} (q : Schedule x y) :
    ∃ p : SegmentedPath x y, ∃ c : PathClock p.legs, pathEnergy p c = scheduleEnergy q := by
  classical
  let B : Finset ℝ := insert 0 (insert 1
    ((Finset.univ.image q.leave) ∪ (Finset.univ.image q.enter)))
  have hl (i : Leaves x y) : q.leave i ∈ B := by
    simp only [B, Finset.mem_insert, Finset.mem_union]
    exact Or.inr (Or.inr (Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
  have hr (j : Enters x y) : q.enter j ∈ B := by
    simp only [B, Finset.mem_insert, Finset.mem_union]
    exact Or.inr (Or.inr (Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)))
  have hB : ∀ t ∈ B, t ∈ Icc (0 : ℝ) 1 := by
    intro t ht
    simp only [B, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at ht
    rcases ht with rfl | rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨(q.leave_pos i).le, q.leave_le i⟩
    · exact ⟨q.enter_nonneg j, (q.enter_lt j).le⟩
  obtain ⟨k, c, hIcc, hgap⟩ := exists_breakpoint_clock B (by simp [B]) (by simp [B]) hB
  let p : SegmentedPath x y := ⟨k, fun j => scheduledPoint q (c.time j) (hIcc j), by
      simp only [c.start, scheduledPoint_zero], by simp only [c.finish, scheduledPoint_one], by
      intro j hj
      apply scheduledCoord_compatible q (c.lt_succ j hj).le
      exact fun i l hil h => hgap j hj _ (hl i) ⟨h.1, (q.ordered i l hil).trans_lt h.2⟩⟩
  refine ⟨p, c, ?_⟩
  unfold pathEnergy scheduleEnergy
  apply Finset.sum_congr rfl
  intro s _
  let f (j : ℕ) := scheduledCoord q (c.time j) s
  have h0 : f 0 = x.1 s := congrArg (fun z : TreeSpace n => z.1 s) p.start
  have h1 : f k = y.1 s := congrArg (fun z : TreeSpace n => z.1 s) p.finish
  unfold scheduleTerm
  by_cases ha : 0 < x.1 s ∧ y.1 s = 0
  · rw [dite_eq_left ha]
    let i : Leaves x y := ⟨s, ha⟩
    have hstep (j : ℕ) (hj : j < k) : f (j + 1) - f j = 0 ∨
        f (j + 1) - f j = (-x.1 s / q.leave i) * (c.time (j + 1) - c.time j) := by
      dsimp only [f, scheduledCoord]
      rw [dite_eq_left ha, dite_eq_left ha]
      by_cases hp : q.leave i ≤ c.time j
      · left
        change x.1 s * max (q.leave i - c.time (j + 1)) 0 / q.leave i -
          x.1 s * max (q.leave i - c.time j) 0 / q.leave i = 0
        rw [max_eq_right (sub_nonpos.mpr (hp.trans (c.lt_succ j hj).le)),
          max_eq_right (sub_nonpos.mpr hp), mul_zero, zero_div, sub_self]
      · have hs : c.time (j + 1) ≤ q.leave i :=
          le_of_not_gt fun h => hgap j hj _ (hl i) ⟨lt_of_not_ge hp, h⟩
        right
        rw [max_eq_left (sub_nonneg.mpr hs),
          max_eq_left (sub_nonneg.mpr ((c.lt_succ j hj).le.trans hs))]
        ring
    change _ = (x.1 s) ^ 2 / q.leave i
    rw [show coordEnergy p c s = _ by exact coord_energy_from_slope c f _ hstep,
      h0, h1, ha.2]
    ring
  · rw [dite_eq_right ha]
    by_cases hb : 0 < y.1 s ∧ x.1 s = 0
    · rw [dite_eq_left hb]
      let i : Enters x y := ⟨s, hb⟩
      have hstep (j : ℕ) (hj : j < k) : f (j + 1) - f j = 0 ∨
          f (j + 1) - f j = (y.1 s / (1 - q.enter i)) * (c.time (j + 1) - c.time j) := by
        dsimp only [f, scheduledCoord]
        rw [dite_eq_right ha, dite_eq_left hb, dite_eq_right ha, dite_eq_left hb]
        by_cases hp : c.time (j + 1) ≤ q.enter i
        · left
          change y.1 s * max (c.time (j + 1) - q.enter i) 0 / (1 - q.enter i) -
            y.1 s * max (c.time j - q.enter i) 0 / (1 - q.enter i) = 0
          rw [max_eq_right (sub_nonpos.mpr hp),
            max_eq_right (sub_nonpos.mpr ((c.lt_succ j hj).le.trans hp)),
            mul_zero, zero_div, sub_self]
        · have hs : q.enter i ≤ c.time j :=
            le_of_not_gt fun h => hgap j hj _ (hr i) ⟨h, lt_of_not_ge hp⟩
          right
          rw [max_eq_left (sub_nonneg.mpr (hs.trans (c.lt_succ j hj).le)),
            max_eq_left (sub_nonneg.mpr hs)]
          ring
      change _ = (y.1 s) ^ 2 / (1 - q.enter i)
      rw [show coordEnergy p c s = _ by exact coord_energy_from_slope c f _ hstep,
        h0, h1, hb.2]
      ring
    · rw [dite_eq_right hb]
      have hstep (j : ℕ) (_ : j < k) : f (j + 1) - f j = 0 ∨
          f (j + 1) - f j = (y.1 s - x.1 s) * (c.time (j + 1) - c.time j) := by
        right
        simp only [f, scheduledCoord, dite_eq_right ha, dite_eq_right hb]
        ring
      rw [show coordEnergy p c s = _ by exact coord_energy_from_slope c f _ hstep, h0, h1]
      ring


private theorem sum_over_subtype {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (f : Subtype P → ℝ) :
    ∑ i : Subtype P, f i = ∑ i : ι, if h : P i then f ⟨i, h⟩ else 0 := by
  classical
  let g (i : ι) := if h : P i then f ⟨i, h⟩ else 0
  let e : Subtype P ↪ ι := Function.Embedding.subtype P
  have he : (Finset.univ : Finset (Subtype P)).map e = Finset.univ.filter P := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
    · intro hi
      have hp := (Finset.mem_filter.mp hi).2
      exact Finset.mem_map.mpr ⟨⟨i, hp⟩, Finset.mem_univ _, rfl⟩
  change _ = ∑ i : ι, g i
  calc
    ∑ i : Subtype P, f i = ∑ i ∈ (Finset.univ : Finset (Subtype P)).map e, g i := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro i _
      simp [e, g, i.2]
    _ = _ := by
      rw [he, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : P i <;> simp [g, hi]

private noncomputable def oddsWeights {n : ℕ} (x y : TreeSpace n) :
    Leaves x y ⊕ Enters x y → ℝ :=
  Sum.elim (fun i => (x.1 i.1) ^ 2) (fun j => (y.1 j.1) ^ 2)

private theorem scheduleEnergy_eq_cost {n : ℕ} {x y : TreeSpace n} (q : Schedule x y) :
    scheduleEnergy q = (∑ s : Split n, (x.1 s - y.1 s) ^ 2) +
      oddsCost (oddsWeights x y) q.odds := by
  unfold scheduleEnergy oddsCost
  rw [Fintype.sum_sum_type]
  simp only [oddsWeights, Schedule.odds, Sum.elim_inl, Sum.elim_inr]
  rw [sum_over_subtype (fun s : Split n => 0 < x.1 s ∧ y.1 s = 0),
    sum_over_subtype (fun s : Split n => 0 < y.1 s ∧ x.1 s = 0),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  unfold scheduleTerm
  by_cases ha : 0 < x.1 s ∧ y.1 s = 0
  · have hb : ¬ (0 < y.1 s ∧ x.1 s = 0) := by simp [ha.2]
    have hd : (x.1 s - y.1 s) ^ 2 = x.1 s ^ 2 := by rw [ha.2, sub_zero]
    rw [dite_eq_left ha, dite_eq_left ha, dite_eq_right hb, hd, add_zero]
    let t := q.leave ⟨s, ha⟩
    have hp : t ≠ 0 := (q.leave_pos ⟨s, ha⟩).ne'
    change x.1 s ^ 2 / t = x.1 s ^ 2 + x.1 s ^ 2 * ((1 - t) / t)
    field_simp
    ring
  · by_cases hb : 0 < y.1 s ∧ x.1 s = 0
    · have hd : (x.1 s - y.1 s) ^ 2 = y.1 s ^ 2 := by rw [hb.2, zero_sub, neg_sq]
      rw [dite_eq_right ha, dite_eq_right ha, dite_eq_left hb, dite_eq_left hb, hd, zero_add]
      let t := q.enter ⟨s, hb⟩
      have hp : 1 - t ≠ 0 := (sub_pos.mpr (q.enter_lt ⟨s, hb⟩)).ne'
      change y.1 s ^ 2 / (1 - t) = y.1 s ^ 2 + y.1 s ^ 2 * (t / (1 - t))
      field_simp
      ring
    · simp only [dite_eq_right ha, dite_eq_right hb, add_zero]

private theorem scheduleEnergy_nonneg {n : ℕ} {x y : TreeSpace n} (q : Schedule x y) :
    0 ≤ scheduleEnergy q := by
  unfold scheduleEnergy
  apply Finset.sum_nonneg
  intro s _
  unfold scheduleTerm
  split
  · exact div_nonneg (sq_nonneg _) (q.leave_pos _).le
  · split
    · exact div_nonneg (sq_nonneg _) (sub_pos.mpr (q.enter_lt _)).le
    · exact sq_nonneg _

private theorem distance_sq_le_scheduleEnergy {n : ℕ} {x y : TreeSpace n}
    (q : Schedule x y) : bhvDist x y ^ 2 ≤ scheduleEnergy q := by
  obtain ⟨p, c, he⟩ := exists_scheduled_path q
  have hnonneg : 0 ≤ bhvDist x y := by
    rw [bhvDist_eq_inf_lengths]
    exact Real.sInf_nonneg (by rintro L ⟨r, rfl⟩; exact length_nonneg r)
  have hle : bhvDist x y ≤ Real.sqrt (scheduleEnergy q) := (bhvDist_le_length p).trans
    ((Real.le_sqrt (length_nonneg p) (scheduleEnergy_nonneg q)).mpr
      (he ▸ length_sq_le_energy p c))
  rw [← Real.sq_sqrt (scheduleEnergy_nonneg q)]
  exact (sq_le_sq₀ hnonneg (Real.sqrt_nonneg _)).mpr hle

private theorem scheduleEnergy_le_pathLength_sq {n : ℕ} {x y : TreeSpace n}
    (q : Schedule x y) (hmin : ∀ q' : Schedule x y, scheduleEnergy q ≤ scheduleEnergy q')
    (p : SegmentedPath x y) : scheduleEnergy q ≤ p.length ^ 2 := by
  by_contra! h
  let C : ℝ := (p.pad.legs : ℝ) * p.length
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (length_nonneg p)
  have hC1 : 0 < C + 1 := by linarith only [hC]
  let ε := (scheduleEnergy q - p.length ^ 2) / (C + 1)
  have hε : 0 < ε := div_pos (sub_pos.mpr h) hC1
  have hid : ε * (C + 1) = scheduleEnergy q - p.length ^ 2 :=
    div_mul_cancel₀ _ hC1.ne'
  obtain ⟨c, hc⟩ := exists_regular_clock p.pad (by change 0 < p.legs + 1; omega) hε
  have hbound := (hmin (scheduleOfPath p.pad c)).trans
    ((scheduled_energy_le_path_energy p.pad c).trans hc)
  rw [length_pad] at hbound
  have he : (p.length + (p.pad.legs : ℝ) * ε) * p.length = p.length ^ 2 + ε * C := by
    dsimp only [C]
    ring
  rw [he] at hbound
  nlinarith only [hbound, hid, hε]

private theorem distance_sq_eq_min_scheduleEnergy {n : ℕ} {x y : TreeSpace n}
    (q : Schedule x y) (hmin : ∀ q' : Schedule x y, scheduleEnergy q ≤ scheduleEnergy q') :
    bhvDist x y ^ 2 = scheduleEnergy q := by
  apply le_antisymm (distance_sq_le_scheduleEnergy q)
  have hlow : Real.sqrt (scheduleEnergy q) ≤ bhvDist x y := by
    rw [bhvDist_eq_inf_lengths]
    obtain ⟨p⟩ := path_exists x y
    have hn : ({L : ℝ | ∃ q : SegmentedPath x y, L = q.length}).Nonempty :=
      ⟨p.length, ⟨p, rfl⟩⟩
    apply le_csInf hn
    rintro L ⟨p, rfl⟩
    exact (Real.sqrt_le_left (length_nonneg p)).mpr (scheduleEnergy_le_pathLength_sq q hmin p)
  rw [← Real.sq_sqrt (scheduleEnergy_nonneg q)]
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hlow)).mpr hlow

private theorem exists_optimal_odds {n : ℕ} (x y : TreeSpace n) :
    ∃ (z : Leaves x y ⊕ Enters x y → ℝ) (hz : AdmissibleOdds IncompatiblePair z),
      (∀ z', AdmissibleOdds IncompatiblePair z' →
        oddsCost (oddsWeights x y) z ≤ oddsCost (oddsWeights x y) z') ∧
      bhvDist x y ^ 2 = scheduleEnergy (scheduleOfOdds hz) := by
  have hw (k : Leaves x y ⊕ Enters x y) : 0 < oddsWeights x y k := by
    cases k with
    | inl i => exact sq_pos_of_pos i.2.1
    | inr j => exact sq_pos_of_pos j.2.1
  obtain ⟨z, hz, hmin⟩ := exists_min_odds IncompatiblePair (oddsWeights x y) hw
  refine ⟨z, hz, hmin, distance_sq_eq_min_scheduleEnergy (scheduleOfOdds hz) fun q' => ?_⟩
  rw [scheduleEnergy_eq_cost, scheduleEnergy_eq_cost, scheduleOfOdds_odds hz]
  exact add_le_add le_rfl (hmin q'.odds (odds_of_schedule q'))

private noncomputable def withLength {n : ℕ} (x : TreeSpace n) (s : Split n) (t : ℝ)
    (hs : 0 < x.1 s) (ht : 0 < t) : TreeSpace n := by
  classical
  let w := Function.update x.1 s t
  have hpos (a : Split n) : 0 < w a ↔ 0 < x.1 a := by
    by_cases h : a = s
    · subst a
      simp [w, hs, ht]
    · simp [w, Function.update_of_ne h]
  refine ⟨w, fun a => ?_, fun a ha => x.2.2.1 a ((hpos a).mp ha), fun a b ha hb =>
    x.2.2.2 a b ((hpos a).mp ha) ((hpos b).mp hb)⟩
  by_cases h : a = s
  · subst a
    simpa [w] using ht.le
  · simpa [w, Function.update_of_ne h] using x.2.1 a

private theorem withLength_same_support {n : ℕ} {x : TreeSpace n} {s : Split n} {t : ℝ}
    (hs : 0 < x.1 s) (ht : 0 < t) (a : Split n) :
    0 < (withLength x s t hs ht).1 a ↔ 0 < x.1 a := by
  change 0 < Function.update x.1 s t a ↔ 0 < x.1 a
  by_cases h : a = s
  · subst a
    simp [hs, ht]
  · rw [Function.update_of_ne h]

private theorem eq_zero_iff_of_pos_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 0 < a ↔ 0 < b) : a = 0 ↔ b = 0 := by
  have h' : a ≤ 0 ↔ b ≤ 0 := by simpa only [not_lt] using not_congr h
  exact ⟨fun he => le_antisymm (h'.mp (by simp [he])) hb,
    fun he => le_antisymm (h'.mpr (by simp [he])) ha⟩

private def keepSchedule {n : ℕ} {x x' y : TreeSpace n} (q : Schedule x y)
    (h : ∀ a, 0 < x'.1 a ↔ 0 < x.1 a) : Schedule x' y := by
  let L (a : Leaves x' y) : Leaves x y := ⟨a.1, (h a.1).mp a.2.1, a.2.2⟩
  let R (b : Enters x' y) : Enters x y := ⟨b.1, b.2.1,
    (eq_zero_iff_of_pos_iff (x'.2.1 b.1) (x.2.1 b.1) (h b.1)).mp b.2.2⟩
  exact ⟨q.leave ∘ L, q.enter ∘ R, fun a => q.leave_pos (L a), fun a => q.leave_le (L a),
    fun b => q.enter_nonneg (R b), fun b => q.enter_lt (R b),
    fun a b hab => q.ordered (L a) (R b) hab⟩

private noncomputable def variedTerm {n : ℕ} {x y : TreeSpace n}
    (q : Schedule x y) (s : Split n) (t : ℝ) : ℝ :=
  if h : 0 < x.1 s ∧ y.1 s = 0 then t ^ 2 / q.leave ⟨s, h⟩ else (t - y.1 s) ^ 2

private noncomputable def conflictLoad {n : ℕ} {x y : TreeSpace n}
    (q : Schedule x y) (s : Split n) : ℝ :=
  if h : 0 < x.1 s ∧ y.1 s = 0 then x.1 s * q.odds (.inl ⟨s, h⟩) else 0

private theorem conflictLoad_nonneg {n : ℕ} {x y : TreeSpace n}
    (q : Schedule x y) (s : Split n) : 0 ≤ conflictLoad q s := by
  unfold conflictLoad
  split
  · rename_i h
    exact mul_nonneg h.1.le ((odds_of_schedule q).1 _)
  · exact le_rfl

private theorem derivative_variedTerm {n : ℕ} {x y : TreeSpace n}
    (q : Schedule x y) (s : Split n) :
    HasDerivAt (variedTerm q s) (2 * (x.1 s - y.1 s + conflictLoad q s)) (x.1 s) := by
  unfold variedTerm conflictLoad
  by_cases h : 0 < x.1 s ∧ y.1 s = 0
  · simp only [dite_eq_left h]
    let t := q.leave ⟨s, h⟩
    change HasDerivAt (fun u => u ^ 2 / t)
      (2 * (x.1 s - y.1 s + x.1 s * ((1 - t) / t))) (x.1 s)
    have hd : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x.1 s) (x.1 s) := by
      simpa using (hasDerivAt_id (x.1 s)).fun_pow 2
    have hEq : 2 * (x.1 s - y.1 s + x.1 s * ((1 - t) / t)) = (2 * x.1 s) / t := by
      have hd : t ≠ 0 := (q.leave_pos ⟨s, h⟩).ne'
      rw [h.2, sub_zero]
      field_simp
      ring
    rw [hEq]
    exact hd.div_const t
  · simp only [dite_eq_right h, add_zero]
    simpa using ((hasDerivAt_id (x.1 s)).sub_const (y.1 s)).fun_pow 2

private theorem term_withLength {n : ℕ} {x y : TreeSpace n} (q : Schedule x y)
    (s : Split n) (t : ℝ) (hs : 0 < x.1 s) (ht : 0 < t) :
    let q' := keepSchedule q (withLength_same_support hs ht)
    (∀ a, a ≠ s → scheduleTerm q' a = scheduleTerm q a) ∧
      scheduleTerm q' s = variedTerm q s t ∧ scheduleTerm q s = variedTerm q s (x.1 s) := by
  classical
  let x' := withLength x s t hs ht
  let H := withLength_same_support hs ht
  let q' := keepSchedule q H
  have hx (a : Split n) (ha : a ≠ s) : x'.1 a = x.1 a := by
    change Function.update x.1 s t a = x.1 a
    rw [Function.update_of_ne ha]
  have ht' : x'.1 s = t := by
    change Function.update x.1 s t s = t
    simp
  change (∀ a, a ≠ s → scheduleTerm q' a = scheduleTerm q a) ∧
    scheduleTerm q' s = variedTerm q s t ∧ scheduleTerm q s = variedTerm q s (x.1 s)
  refine ⟨fun a ha => ?_, ?_, ?_⟩
  · unfold scheduleTerm
    by_cases hxa : 0 < x.1 a ∧ y.1 a = 0
    · have hxa' : 0 < x'.1 a ∧ y.1 a = 0 := by simpa only [hx a ha] using hxa
      rw [dite_eq_left hxa', dite_eq_left hxa]
      change x'.1 a ^ 2 / q.leave ⟨a, hxa⟩ = x.1 a ^ 2 / q.leave ⟨a, hxa⟩
      rw [hx a ha]
    · have hxa' : ¬ (0 < x'.1 a ∧ y.1 a = 0) := by simpa only [hx a ha] using hxa
      rw [dite_eq_right hxa', dite_eq_right hxa]
      by_cases hya : 0 < y.1 a ∧ x.1 a = 0
      · have hya' : 0 < y.1 a ∧ x'.1 a = 0 := by simpa only [hx a ha] using hya
        rw [dite_eq_left hya', dite_eq_left hya]
        rfl
      · have hya' : ¬ (0 < y.1 a ∧ x'.1 a = 0) := by simpa only [hx a ha] using hya
        rw [dite_eq_right hya', dite_eq_right hya, hx a ha]
  · unfold scheduleTerm variedTerm
    by_cases he : y.1 s = 0
    · have h : 0 < x.1 s ∧ y.1 s = 0 := ⟨hs, he⟩
      have h' : 0 < x'.1 s ∧ y.1 s = 0 := ⟨by simpa only [ht'] using ht, he⟩
      rw [dite_eq_left h', dite_eq_left h]
      change x'.1 s ^ 2 / q.leave ⟨s, h⟩ = t ^ 2 / q.leave ⟨s, h⟩
      rw [ht']
    · have h : ¬ (0 < x.1 s ∧ y.1 s = 0) := fun ha => he ha.2
      have h' : ¬ (0 < x'.1 s ∧ y.1 s = 0) := fun ha => he ha.2
      have h'' : ¬ (0 < y.1 s ∧ x'.1 s = 0) := fun ha => ht.ne' (ht' ▸ ha.2)
      rw [dite_eq_right h', dite_eq_right h'', dite_eq_right h, ht']
  · unfold scheduleTerm variedTerm
    split
    · rfl
    · rw [dite_eq_right (fun ha : 0 < y.1 s ∧ x.1 s = 0 => hs.ne' ha.2)]

private theorem energy_withLength {n : ℕ} {x y : TreeSpace n} (q : Schedule x y)
    (s : Split n) (t : ℝ) (hs : 0 < x.1 s) (ht : 0 < t) :
    let q' := keepSchedule q (withLength_same_support hs ht)
    scheduleEnergy q' = scheduleEnergy q - variedTerm q s (x.1 s) + variedTerm q s t := by
  let q' := keepSchedule q (withLength_same_support hs ht)
  obtain ⟨hother, hs', hself⟩ := term_withLength q s t hs ht
  have h : (∑ a : Split n, (scheduleTerm q' a - scheduleTerm q a)) =
      variedTerm q s t - variedTerm q s (x.1 s) := by
    rw [Finset.sum_eq_single s, hs', hself]
    · intro a _ ha
      rw [hother a ha, sub_self]
    · simp
  unfold scheduleEnergy
  rw [Finset.sum_sub_distrib] at h
  linarith only [h]

private theorem mean_coordinate_balance {n r : ℕ} (sample : Fin (r + 1) → TreeSpace n)
    (x : TreeSpace n)
    (hmin : IsMinOn (fun y : TreeSpace n => ∑ i, bhvDist y (sample i) ^ 2) Set.univ x)
    (q : ∀ i, Schedule x (sample i)) (heq : ∀ i, bhvDist x (sample i) ^ 2 = scheduleEnergy (q i))
    (s : Split n) (hs : 0 < x.1 s) :
    (r + 1 : ℕ) * x.1 s + (∑ i, conflictLoad (q i) s) = ∑ i, (sample i).1 s := by
  let f (t : ℝ) : ℝ := ∑ i, (scheduleEnergy (q i) - variedTerm (q i) s (x.1 s) +
    variedTerm (q i) s t)
  have hf₀ : f (x.1 s) = ∑ i, bhvDist x (sample i) ^ 2 := by
    simp only [f, sub_add_cancel, heq]
  have hlocal : IsLocalMin f (x.1 s) := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    let x' := withLength x s t hs ht
    have hdist : (∑ i, bhvDist x' (sample i) ^ 2) ≤ f t := by
      apply Finset.sum_le_sum
      intro i _
      rw [← energy_withLength (q i) s t hs ht]
      exact distance_sq_le_scheduleEnergy (keepSchedule (q i) (withLength_same_support hs ht))
    exact hf₀.le.trans ((hmin (Set.mem_univ x')).trans hdist)
  have hderiv : HasDerivAt f
      (∑ i, 2 * (x.1 s - (sample i).1 s + conflictLoad (q i) s)) (x.1 s) :=
    HasDerivAt.fun_sum fun i _ => (derivative_variedTerm (q i) s).const_add _
  have h := hlocal.hasDerivAt_eq_zero hderiv
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith only [h]

@[expose] public section

/-- Splits with positive length in `μ`: the interior edges of the mean tree. -/
noncomputable def meanSplits {n : ℕ} (μ : TreeSpace n) :
    Finset (Finset (Fin (n + 1))) := by
  classical
  exact Finset.univ.filter (fun s => 0 < μ.1 s)

/-- Sample splits incompatible with at least one split of `S`: `E(𝒯) ∩ X(S)`. -/
noncomputable def incompatSplits {n r : ℕ} (sample : Fin r → TreeSpace n)
    (S : Finset (Finset (Fin (n + 1)))) : Finset (Finset (Fin (n + 1))) := by
  classical
  exact (sampleSplits sample).filter (fun x => ∃ s ∈ S, ¬ Compatible s x)

/-- Square-sum difference of a split set `S` for a sample: the sum over `S` of squared
total lengths, minus the sum over the sample splits incompatible with `S` of the summed
squared lengths. -/
noncomputable def squareSumDiff {n r : ℕ} (sample : Fin r → TreeSpace n)
    (S : Finset (Finset (Fin (n + 1)))) : ℝ := by
  classical
  exact (∑ s ∈ S, (∑ i, (sample i).1 s) ^ 2) -
    ∑ x ∈ incompatSplits sample S, ∑ i, ((sample i).1 x) ^ 2

end

private theorem sample_load_balance {n r : ℕ} (μ : TreeSpace n) (sample : Fin r → TreeSpace n)
    (i : Fin r) (z : Leaves μ (sample i) ⊕ Enters μ (sample i) → ℝ)
    (hz : AdmissibleOdds IncompatiblePair z)
    (hm : ∀ y, AdmissibleOdds IncompatiblePair y →
      oddsCost (oddsWeights μ (sample i)) z ≤ oddsCost (oddsWeights μ (sample i)) y) :
    (∑ s ∈ meanSplits μ, (conflictLoad (scheduleOfOdds hz) s) ^ 2) =
      ∑ s ∈ incompatSplits sample (meanSplits μ), ((sample i).1 s) ^ 2 := by
  classical
  let T := sample i
  have hbalance := odds_balance IncompatiblePair (fun a : Leaves μ T => μ.1 a.1)
    (fun b : Enters μ T => T.1 b.1) hz hm
  rw [sum_over_subtype (fun s : Split n => 0 < μ.1 s ∧ T.1 s = 0),
    sum_over_subtype (fun s : Split n => 0 < T.1 s ∧ μ.1 s = 0)] at hbalance
  trans ∑ s : Split n, if ha : 0 < μ.1 s ∧ T.1 s = 0 then (μ.1 s * z (.inl ⟨s, ha⟩)) ^ 2 else 0
  · rw [meanSplits, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s _
    unfold conflictLoad
    rw [scheduleOfOdds_odds hz]
    by_cases hμ : 0 < μ.1 s <;> by_cases hT : T.1 s = 0 <;>
      simp [hμ, hT, T]
  · rw [hbalance, incompatSplits, Finset.sum_filter, sampleSplits, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hp : 0 < T.1 s
    · have hsamp : ∃ j, 0 < (sample j).1 s := ⟨i, hp⟩
      by_cases hbad : ∃ a ∈ meanSplits μ, ¬ Compatible a s
      · obtain ⟨a, ha, hac⟩ := hbad
        have ha' : 0 < μ.1 a := (Finset.mem_filter.mp ha).2
        have hx : μ.1 s = 0 := le_antisymm
          (le_of_not_gt fun hh => hac (μ.2.2.2 a s ha' hh)) (μ.2.1 s)
        have hy : T.1 a = 0 := le_antisymm
          (le_of_not_gt fun hh => hac (T.2.2.2 a s hh hp)) (T.2.1 a)
        have hv : 0 < T.1 s ∧ μ.1 s = 0 := ⟨hp, hx⟩
        have hn : ∃ a' : Leaves μ T, IncompatiblePair a' (⟨s, hv⟩ : Enters μ T) :=
          ⟨⟨a, ha', hy⟩, hac⟩
        have hbad' : ∃ a ∈ meanSplits μ, ¬ Compatible a s := ⟨a, ha, hac⟩
        simp [dite_eq_left hv, hn, hsamp, hbad', T]
      · by_cases hv : 0 < T.1 s ∧ μ.1 s = 0
        · have hn : ¬ ∃ a' : Leaves μ T, IncompatiblePair a' (⟨s, hv⟩ : Enters μ T) := by
            rintro ⟨a, ha⟩
            exact hbad ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2.1⟩, ha⟩
          simp [dite_eq_left hv, hn, hsamp, hbad, T]
        · simp [dite_eq_right hv, hsamp, hbad, T]
    · have hz : T.1 s = 0 := le_antisymm (le_of_not_gt hp) (T.2.1 s)
      simp [hz, T] at *

private theorem sum_sq_le_sq_sum_nonneg {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) : (∑ i ∈ S, a i ^ 2) ≤ (∑ i ∈ S, a i) ^ 2 := by
  calc
    ∑ i ∈ S, a i ^ 2 ≤ ∑ i ∈ S, a i * (∑ j ∈ S, a j) :=
      Finset.sum_le_sum fun i hi => by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum ha hi) (ha i hi)
    _ = _ := by rw [← Finset.sum_mul, pow_two]

private theorem sq_sum_le_card_mul_sum_sq {r : ℕ} (a : Fin (r + 1) → ℝ) :
    (∑ i, a i) ^ 2 ≤ (r + 1 : ℕ) * ∑ i, a i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => (1 : ℝ)) a
  simpa [nsmul_eq_mul] using h

public section

/-- For a finite nonempty sample of BHV trees with `r + 1` indexed observations and a
Fréchet mean `μ` that is not the star tree, write `S` for the mean's positive-weight splits,
`X` for the sample splits incompatible with at least one split of `S`, and `ℓᵢ` for the
length function of observation `i`. Then the square-sum difference of `S` is positive,
`(r + 1) * ∑ s ∈ S, ∑ i, ℓᵢ s ^ 2 > ∑ x ∈ X, ∑ i, ℓᵢ x ^ 2`, and
`(r + 1) * ∑ s ∈ S, (∑ i, ℓᵢ s) ^ 2 > ∑ x ∈ X, (∑ i, ℓᵢ x) ^ 2`.
`hμ` expresses minimization of the sum of squared BHV distances.

The source states Theorem 6, Corollary 2 and Corollary 3 without the hypothesis `hm`.

Source: M. Anaya et al., "Properties for the Fréchet mean in Billera-Holmes-Vogtmann treespace",
arXiv:1907.05937 (2019), Section 3.2 (Theorem 6, Corollary 2, Definition 9, Corollary 3),
https://doi.org/10.48550/arXiv.1907.05937. -/
theorem squareSumDiff_frechetMean (n r : ℕ)
    (sample : Fin (r + 1) → TreeSpace n) (μ : TreeSpace n)
    (hμ : IsMinOn (fun T : TreeSpace n => ∑ i, bhvDist T (sample i) ^ 2) Set.univ μ)
    (hm : (meanSplits μ).Nonempty) :
    0 < squareSumDiff sample (meanSplits μ) ∧
      (((r + 1 : ℕ) : ℝ) * ∑ s ∈ meanSplits μ, ∑ i, ((sample i).1 s) ^ 2 >
        ∑ x ∈ incompatSplits sample (meanSplits μ), ∑ i, ((sample i).1 x) ^ 2) ∧
      (((r + 1 : ℕ) : ℝ) * ∑ s ∈ meanSplits μ, (∑ i, (sample i).1 s) ^ 2 >
        ∑ x ∈ incompatSplits sample (meanSplits μ), (∑ i, (sample i).1 x) ^ 2) := by
  classical
  choose z hz hopt heq using fun i => exists_optimal_odds μ (sample i)
  let q i := scheduleOfOdds (hz i)
  let S := meanSplits μ
  let X := incompatSplits sample S
  have coeff (s : Split n) (hs : s ∈ S) :
      (∑ i, conflictLoad (q i) s) < ∑ i, (sample i).1 s := by
    have hp : 0 < μ.1 s := (Finset.mem_filter.mp hs).2
    have h := mean_coordinate_balance sample μ hμ q heq s hp
    exact (lt_add_of_pos_left _ (mul_pos (by positivity) hp)).trans_eq h
  have hterm (s : Split n) (hs : s ∈ S) :
      (∑ i, conflictLoad (q i) s ^ 2) < (∑ i, (sample i).1 s) ^ 2 := by
    apply (sum_sq_le_sq_sum_nonneg Finset.univ _ fun i _ => conflictLoad_nonneg (q i) s).trans_lt
    exact (sq_lt_sq₀ (Finset.sum_nonneg fun i _ => conflictLoad_nonneg (q i) s)
      (Finset.sum_nonneg fun i _ => (sample i).2.1 s)).mpr (coeff s hs)
  have hstrict : (∑ s ∈ X, ∑ i, ((sample i).1 s) ^ 2) <
      ∑ s ∈ S, (∑ i, (sample i).1 s) ^ 2 := calc
    (∑ s ∈ X, ∑ i, ((sample i).1 s) ^ 2) = ∑ i, ∑ s ∈ X, ((sample i).1 s) ^ 2 :=
      Finset.sum_comm
    _ = ∑ i, ∑ s ∈ S, conflictLoad (q i) s ^ 2 :=
      Finset.sum_congr rfl fun i _ => (sample_load_balance μ sample i (z i) (hz i) (hopt i)).symm
    _ = ∑ s ∈ S, ∑ i, conflictLoad (q i) s ^ 2 := Finset.sum_comm
    _ < ∑ s ∈ S, (∑ i, (sample i).1 s) ^ 2 := by
      obtain ⟨s, hs⟩ := hm
      exact Finset.sum_lt_sum (fun a ha => (hterm a ha).le) ⟨s, hs, hterm s hs⟩
  have hcs (T : Finset (Split n)) :
      (∑ s ∈ T, (∑ i, (sample i).1 s) ^ 2) ≤ (r + 1 : ℕ) * ∑ s ∈ T, ∑ i, ((sample i).1 s) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun s _ => sq_sum_le_card_mul_sum_sq (fun i => (sample i).1 s)
  exact ⟨sub_pos.mpr hstrict, hstrict.trans_le (hcs S),
      (hcs X).trans_lt (mul_lt_mul_of_pos_left hstrict (by positivity))⟩

end

end WantedExt.Biology.SquareSumDiffWanted

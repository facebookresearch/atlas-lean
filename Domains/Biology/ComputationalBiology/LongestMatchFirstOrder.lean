/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SequenceComparisonShared
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Lattice.Nat
import MathlibExt.Probability.Combinatorics.SecondMomentMethod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Longest common contiguous matches of two independent words

Use all pairs of starts for the upper estimate and disjoint blocks within each word
for the lower estimate. No independence between overlapping windows is assumed.

Source: Arratia and Waterman (1985), equation (3) (not read; unverified). Proof derived here.
-/

namespace WantedExt.Biology.ComputationalBiology.LongestMatchShiftsWanted

open MeasureTheory ProbabilityTheory Filter
open WantedExt.Biology.ComputationalBiology.SequenceComparisonShared (IIDLetters)
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

@[expose] public section

/-- The letters `X_{i+1}, …, X_{i+m}` and `Y_{j+1}, …, Y_{j+m}` agree. -/
def MatchAt (X Y : ℕ → α) (i j m : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ m → X (i + k) = Y (j + k)

/-- The **longest exact match with shifts** `M_n`: the largest `m` such that the letters
`X_{i+1}, …, X_{i+m}` and `Y_{j+1}, …, Y_{j+m}` agree for some `i, j` with `i + m ≤ n` and
`j + m ≤ n` (equation (2)). -/
noncomputable def longestMatch (X Y : ℕ → α) (n : ℕ) : ℕ :=
  sSup {m | ∃ i j, i + m ≤ n ∧ j + m ≤ n ∧ MatchAt X Y i j m}

/-- **Match probability.** `p = P(X₁ = Y₁)`: `P.real` of the set of outcomes at which the first
letters agree. When the first letters are measurable and the alphabet is countable with measurable
singletons, that set is an event, and under a probability measure this is its probability, as in
the theorems below (`IIDLetters` makes the letters measurable). Otherwise the set need not be
measurable, and `P.real` of a set that is not measurable is its outer measure, not the probability
of an event. -/
noncomputable def matchProb (P : Measure Ω) (Z : ℕ ⊕ ℕ → Ω → α) : ℝ :=
  P.real {ω | Z (Sum.inl 1) ω = Z (Sum.inr 1) ω}

/-- The longest match with shifts between the first `n` letters of `X` and `Y` at the outcome
`ω`. -/
noncomputable def M (Z : ℕ ⊕ ℕ → Ω → α) (n : ℕ) (ω : Ω) : ℕ :=
  longestMatch (fun i => Z (Sum.inl i) ω) (fun j => Z (Sum.inr j) ω) n

end

namespace ShiftLaw

open Set Finset Topology
open MathlibExt.Probability.Combinatorics.SecondMomentMethod
open scoped ENNReal

private abbrev Pos := ℕ ⊕ ℕ
private abbrev readAt (Z : Pos → Ω → α) {ι : Type*} (f : ι → Pos) (ω : Ω) (k : ι) :=
  Z (Sum.map Nat.succ Nat.succ (f k)) ω

private def left (i m : ℕ) (k : Fin m) : Pos := .inl (i + k.val)
private def right (j m : ℕ) (k : Fin m) : Pos := .inr (j + k.val)
private def diag (ι β : Type*) : Set ((ι ⊕ ι) → β) := {x | ∀ k, x (.inl k) = x (.inr k)}
private abbrev hit (Z : Pos → Ω → α) (i j m : ℕ) :=
  readAt Z (Sum.elim (left i m) (right j m)) ⁻¹' diag (Fin m) α

omit [MeasurableSpace Ω] [MeasurableSpace α] in
private lemma hit_iff (Z : Pos → Ω → α) (i j m : ℕ) (ω : Ω) :
    ω ∈ hit Z i j m ↔ MatchAt (fun k => Z (.inl k) ω) (fun k => Z (.inr k) ω) i j m := by
  change (∀ k : Fin m, Z (.inl (i + k.val + 1)) ω = Z (.inr (j + k.val + 1)) ω) ↔ _
  constructor
  · intro h k hk km; obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using h ⟨l, by omega⟩
  · intro h k; simpa only [← Nat.add_assoc] using h (k.val + 1) (by omega) k.isLt

private lemma read_meas (P : Measure Ω) (Z : Pos → Ω → α) (hZ : IIDLetters P Z)
    {ι : Type*} (f : ι → Pos) : Measurable (readAt Z f) :=
  measurable_pi_iff.mpr fun k => hZ.measurable (f k)

private lemma independent (P : Measure Ω) (Z : Pos → Ω → α) (hZ : IIDLetters P Z)
    {ι κ : Type*} {f : ι → Pos} {g : κ → Pos} (dis : ∀ i j, f i ≠ g j) :
    IndepFun (readAt Z f) (readAt Z g) P := by
  have hd : Disjoint (Set.range f) (Set.range g) :=
    Set.disjoint_left.mpr fun _ ⟨i, ei⟩ ⟨j, ej⟩ => dis i j (ei.trans ej.symm)
  have ind := hZ.indep.indepFun_set _ _ hd hZ.measurable
  exact ind.comp (measurable_pi_iff.mpr fun i => measurable_pi_apply (⟨f i, i, rfl⟩ : Set.range f))
    (measurable_pi_iff.mpr fun j => measurable_pi_apply (⟨g j, j, rfl⟩ : Set.range g))

private lemma same_law (P : Measure Ω) (Z : Pos → Ω → α) (hZ : IIDLetters P Z)
    {ι : Type*} [Finite ι] {f g : ι → Pos} (hf : Function.Injective f) (hg : Function.Injective g) :
    IdentDistrib (readAt Z f) (readAt Z g) P P := by
  let _ := Fintype.ofFinite ι
  have law (u : ι → Pos) (hu : Function.Injective u) :
      P.map (readAt Z u) = Measure.pi (fun _ => P.map (Z (.inl 1))) := by
    refine ((hZ.indep.precomp hu).map_fun_eq_pi_map
      (fun k => (hZ.measurable (u k)).aemeasurable)).trans ?_
    congr 1; funext k; exact (hZ.identDistrib (u k)).map_eq
  exact ⟨(read_meas P Z hZ _).aemeasurable, (read_meas P Z hZ _).aemeasurable,
    (law f hf).trans (law g hg).symm⟩

variable [Countable α] [MeasurableSingletonClass α]

private lemma hit_meas (P : Measure Ω) (Z : Pos → Ω → α) (hZ : IIDLetters P Z) (i j m : ℕ) :
    MeasurableSet (hit Z i j m) := (read_meas P Z hZ _) (Set.to_countable _).measurableSet

private lemma pair_inj (i j m : ℕ) : Function.Injective (Sum.elim (left i m) (right j m)) := by
  intro a b e
  cases a <;> cases b <;> simp_all only [Sum.elim_inl, Sum.elim_inr, left, right,
    Sum.inl.injEq, Sum.inr.injEq, Nat.add_right_inj, Fin.val_inj, reduceCtorEq]

private lemma hit_single (P : Measure Ω) (Z : Pos → Ω → α) (hZ : IIDLetters P Z) (i j : ℕ) :
    P.real (hit Z i j 1) = matchProb P Z := by
  have h := (same_law P Z hZ (pair_inj i j 1) (pair_inj 0 0 1)).measure_mem_eq
    (Set.to_countable (diag (Fin 1) α)).measurableSet
  have eq : hit Z 0 0 1 = {ω | Z (.inl 1) ω = Z (.inr 1) ω} := by
    ext ω; change (∀ k : Fin 1, _) ↔ _; rw [Unique.forall_iff]; rfl
  exact congrArg ENNReal.toReal (h.trans (congrArg P eq))

private lemma hit_prob (P : Measure Ω) [IsProbabilityMeasure P] (Z : Pos → Ω → α)
    (hZ : IIDLetters P Z) (i j m : ℕ) : P.real (hit Z i j m) = matchProb P Z ^ m := by
  induction m with
  | zero => have he : hit Z i j 0 = Set.univ := by ext ω; simp [hit, diag]
            rw [he, probReal_univ, pow_zero]
  | succ m ih =>
    let f := Sum.elim (left i m) (right j m)
    let g := Sum.elim (left (i + m) 1) (right (j + m) 1)
    have dis : ∀ x y, f x ≠ g y := by
      intro x y; cases x <;> cases y <;> simp [f, g, left, right] <;> omega
    have h := (independent P Z hZ dis).measure_inter_preimage_eq_mul (diag (Fin m) α)
      (diag (Fin 1) α) (Set.to_countable _).measurableSet (Set.to_countable _).measurableSet
    have eq : hit Z i j (m + 1) = hit Z i j m ∩ hit Z (i + m) (j + m) 1 := by
      ext ω; simp only [Set.mem_inter_iff, hit_iff, MatchAt]
      constructor
      · intro h; refine ⟨fun k hk km => h k hk (by omega), ?_⟩
        intro k hk km; have : k = 1 := by omega
        subst k; simpa only [Nat.add_assoc] using h (m + 1) (by omega) le_rfl
      · rintro ⟨h, t⟩ k hk km
        by_cases le : k ≤ m
        · exact h k hk le
        · have : k = m + 1 := by omega
          subst k; simpa only [Nat.add_assoc] using t 1 le_rfl le_rfl
    change P (hit Z i j m ∩ hit Z (i + m) (j + m) 1) =
      P (hit Z i j m) * P (hit Z (i + m) (j + m) 1) at h
    rw [eq, measureReal_def, h, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ih,
      hit_single P Z hZ, pow_succ]

omit [MeasurableSpace Ω] [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] in
private lemma words_eq (Z : Pos → Ω → α) (i j m : ℕ) (ω : Ω) : ω ∈ hit Z i j m ↔
    readAt Z (left i m) ω = readAt Z (right j m) ω := ⟨funext, congrFun⟩

-- A fixed word of probability q occurs twice independently with probability q².
-- That event is contained in a match, so q ≤ √(pᵐ), even for nonuniform alphabets.
private lemma atom_cap (P : Measure Ω) [IsProbabilityMeasure P] (Z : Pos → Ω → α)
    (hZ : IIDLetters P Z) (m : ℕ) {f : Fin m → Pos} (hf : Function.Injective f) (v : Fin m → α) :
    P (readAt Z f ⁻¹' {v}) ≤ ENNReal.ofReal (Real.sqrt (matchProb P Z ^ m)) := by
  let l := left 0 m; let r := right 0 m
  have h₁ : Function.Injective l := by intro a b h; simpa [l, left, Fin.ext_iff] using h
  have h₂ : Function.Injective r := by intro a b h; simpa [r, right, Fin.ext_iff] using h
  have e₁ := (same_law P Z hZ hf h₁).measure_mem_eq (measurableSet_singleton v)
  have e₂ := (same_law P Z hZ hf h₂).measure_mem_eq (measurableSet_singleton v)
  have ind := independent P Z hZ (show ∀ a b, l a ≠ r b by intros; simp [l, r, left, right])
  have e := ind.measure_inter_preimage_eq_mul {v} {v}
    (measurableSet_singleton _) (measurableSet_singleton _)
  have sub : readAt Z l ⁻¹' {v} ∩ readAt Z r ⁻¹' {v} ⊆ hit Z 0 0 m := by
    intro ω ⟨hl, hr⟩; exact (words_eq ..).mpr (hl.trans hr.symm)
  rw [← e₁, ← e₂] at e
  have le := measureReal_mono (μ := P) sub
  rw [measureReal_def, e, ENNReal.toReal_mul, ← sq] at le
  rw [hit_prob P Z hZ] at le
  rw [← ENNReal.ofReal_toReal (measure_ne_top P (readAt Z f ⁻¹' {v}))]
  exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le le)

-- Adjoin a fresh independent word and require it to equal a word selected by the old sample.
-- On each fiber of the selected word the new condition costs at most the largest atom.
private lemma extension {γ β : Type*} [MeasurableSpace γ] [MeasurableSpace β] [Countable β]
    [MeasurableSingletonClass β] {P : Measure Ω} {U : Ω → γ} {V : Ω → β} (ind : IndepFun U V P)
    (hu : Measurable U) {A : Set γ} (ha : MeasurableSet A) (π : γ → β) (hm : Measurable π)
    {c : ℝ≥0∞} (cap : ∀ v, P (V ⁻¹' {v}) ≤ c) :
    P {ω | U ω ∈ A ∧ π (U ω) = V ω} ≤ P (U ⁻¹' A) * c := by
  let B (v : β) := A ∩ π ⁻¹' {v}
  have mb (v : β) : MeasurableSet (B v) := ha.inter (hm (measurableSet_singleton v))
  have dis : Pairwise (Function.onFun Disjoint fun v => U ⁻¹' B v) := by
    intro i j ne; exact Set.disjoint_left.mpr fun _ hi hj => ne (hi.2.symm.trans hj.2)
  have union : (⋃ v, U ⁻¹' B v) = U ⁻¹' A := by ext ω; simp [B]
  have sub : {ω | U ω ∈ A ∧ π (U ω) = V ω} ⊆ ⋃ v, (U ⁻¹' B v) ∩ (V ⁻¹' {v}) := by
    intro ω ⟨a, h⟩; exact Set.mem_iUnion.mpr ⟨V ω, ⟨a, h⟩, rfl⟩
  apply ((measure_mono sub).trans (measure_iUnion_le _)).trans
  calc
    _ ≤ ∑' v, P (U ⁻¹' B v) * c := by
      apply tsum_le_tsum; intro v
      change P (U ⁻¹' B v ∩ V ⁻¹' {v}) ≤ P (U ⁻¹' B v) * c
      rw [ind.measure_inter_preimage_eq_mul _ _ (mb v) (measurableSet_singleton v)]
      exact mul_le_mul_right (cap v) _
    _ = _ := by rw [ENNReal.tsum_mul_right, ← measure_iUnion dis (fun v => hu (mb v)), union]

private lemma block_ne {m i j : ℕ} (h : i ≠ j) (a b : Fin m) : m * i + a.val ≠ m * j + b.val := by
  have pos : 0 < m := Nat.zero_lt_of_lt a.isLt
  intro eq; apply h
  simpa [Nat.mul_add_div pos, Nat.div_eq_of_lt a.isLt, Nat.div_eq_of_lt b.isLt] using
    congrArg (· / m) eq

private abbrev blockEvent (Z : Pos → Ω → α) (m : ℕ) (a : ℕ × ℕ) := hit Z (m * a.1) (m * a.2) m

private lemma separate (P : Measure Ω) (Z : Pos → Ω → α) (hZ : IIDLetters P Z)
    (m : ℕ) (a b : ℕ × ℕ) (hl : a.1 ≠ b.1) (hr : a.2 ≠ b.2) :
    P.real (blockEvent Z m a ∩ blockEvent Z m b) =
      P.real (blockEvent Z m a) * P.real (blockEvent Z m b) := by
  let f (a : ℕ × ℕ) := Sum.elim (left (m * a.1) m) (right (m * a.2) m)
  have hd : ∀ i j, f a i ≠ f b j := by
    intro i j; cases i <;> cases j <;> simp [f, left, right, block_ne hl, block_ne hr]
  have eq := (independent P Z hZ hd).measure_inter_preimage_eq_mul (diag (Fin m) α) _
    (Set.to_countable _).measurableSet (Set.to_countable (diag (Fin m) α)).measurableSet
  exact (congrArg ENNReal.toReal eq).trans ENNReal.toReal_mul

private lemma shared (P : Measure Ω) [IsProbabilityMeasure P] (Z : Pos → Ω → α)
    (hZ : IIDLetters P Z)
    (m : ℕ) (a b : ℕ × ℕ) (ne : a ≠ b) : P.real (blockEvent Z m a ∩ blockEvent Z m b) ≤
      matchProb P Z ^ m * Real.sqrt (matchProb P Z ^ m) := by
  let f := Sum.elim (left (m * a.1) m) (right (m * a.2) m)
  let L := left (m * b.1) m
  let R := right (m * b.2) m
  let A := diag (Fin m) α
  let u := readAt Z f
  have transfer (g : Fin m → Pos) (hg : Function.Injective g) (hd : ∀ i j, f i ≠ g j)
      (π : ((Fin m ⊕ Fin m) → α) → Fin m → α)
      (incl : blockEvent Z m a ∩ blockEvent Z m b ⊆ {ω | u ω ∈ A ∧ π (u ω) = readAt Z g ω}) :
      P.real (blockEvent Z m a ∩ blockEvent Z m b) ≤
        matchProb P Z ^ m * Real.sqrt (matchProb P Z ^ m) := by
    have h := extension (independent P Z hZ hd) (read_meas P Z hZ f)
      (Set.to_countable A).measurableSet π
      (measurable_of_countable _) (atom_cap P Z hZ m hg)
    have le := (measure_mono incl).trans h
    apply (ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top)
      le).trans_eq
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    exact congrArg (· * _) (hit_prob P Z hZ (m * a.1) (m * a.2) m)
  by_cases eq : a.1 = b.1
  · have hr : a.2 ≠ b.2 := fun e => ne (Prod.ext eq e)
    apply transfer R (by intro i j h; simpa [R, right, Fin.ext_iff] using h)
      (by intro x y; cases x <;> simp [R, f, left, right, block_ne hr]) (fun x k => x (.inl k))
    rintro ω ⟨h₁, h₂⟩; refine ⟨h₁, ?_⟩
    simpa only [u, f, R, eq, readAt, Sum.elim_inl] using (words_eq ..).mp h₂
  · by_cases e : a.2 = b.2
    · apply transfer L (by intro i j h; simpa [L, left, Fin.ext_iff] using h)
        (by intro x y; cases x <;> simp [L, f, left, right, block_ne eq]) (fun x k => x (.inr k))
      rintro ω ⟨h₁, h₂⟩; refine ⟨h₁, ?_⟩
      simpa only [u, f, L, e, readAt, Sum.elim_inr] using ((words_eq ..).mp h₂).symm
    · rw [separate P Z hZ m a b eq e]; simp only [blockEvent, hit_prob P Z hZ]
      have h : matchProb P Z ^ m ≤ 1 := (hit_prob P Z hZ 0 0 m) ▸ measureReal_le_one
      have nn : 0 ≤ matchProb P Z ^ m := (hit_prob P Z hZ 0 0 m) ▸ measureReal_nonneg
      apply mul_le_mul_of_nonneg_left _ nn
      exact Real.le_sqrt_of_sq_le (by nlinarith [mul_le_mul_of_nonneg_left h nn])

omit [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] in
private lemma attained {X Y : ℕ → α} (n : ℕ) :
    ∃ i j, i + longestMatch X Y n ≤ n ∧ j + longestMatch X Y n ≤ n ∧
      MatchAt X Y i j (longestMatch X Y n) := by
  apply Nat.sSup_mem (s := {m | ∃ i j, i + m ≤ n ∧ j + m ≤ n ∧ MatchAt X Y i j m})
  · exact ⟨0, 0, 0, by omega, by omega, fun _ hk he => by omega⟩
  · exact ⟨n, fun _ ⟨_, _, h, _, _⟩ => by omega⟩

omit [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] in
private lemma witnessed {X Y : ℕ → α} {n m i j : ℕ} (hi : i + m ≤ n) (hj : j + m ≤ n)
    (h : MatchAt X Y i j m) : m ≤ longestMatch X Y n := by
  exact le_csSup (show BddAbove {l | ∃ i j, i + l ≤ n ∧ j + l ≤ n ∧ MatchAt X Y i j l} from
    ⟨n, fun _ ⟨_, _, h, _, _⟩ => by omega⟩) ⟨i, j, hi, hj, h⟩

omit [MeasurableSpace Ω] [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] in
private lemma monoM (Z : Pos → Ω → α) (ω : Ω) : Monotone (fun n => M Z n ω) := by
  intro n n' le
  obtain ⟨i, j, hi, hj, h⟩ := attained (X := fun k => Z (.inl k) ω) (Y := fun k => Z (.inr k) ω) n
  exact witnessed (hi.trans le) (hj.trans le) h

private lemma upper (P : Measure Ω) [IsProbabilityMeasure P] (Z : Pos → Ω → α) (hZ : IIDLetters P Z)
    (n m : ℕ) : P.real {ω | m ≤ M Z n ω} ≤ ((n : ℝ) + 1) ^ 2 * matchProb P Z ^ m := by
  let A (u : Fin (n + 1) × Fin (n + 1)) := hit Z u.1 u.2 m
  have sub : {ω | m ≤ M Z n ω} ⊆ ⋃ u, A u := by
    intro ω hm
    obtain ⟨i, j, hi, hj, h⟩ := attained (X := fun k => Z (.inl k) ω) (Y := fun k => Z (.inr k) ω) n
    change m ≤ longestMatch _ _ n at hm
    exact Set.mem_iUnion.mpr ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), (hit_iff ..).mpr
      (fun k hk km => h k hk (km.trans hm))⟩
  apply ((measureReal_mono sub).trans (measureReal_iUnion_fintype_le A)).trans_eq
  simp only [A, hit_prob P Z hZ, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring

private lemma lower (P : Measure Ω) [IsProbabilityMeasure P] (Z : Pos → Ω → α) (hZ : IIDLetters P Z)
    (hp : 0 < matchProb P Z) {m r n : ℕ} (hr : 0 < r) (fits : m * r ≤ n) :
    let x := (r : ℝ) * Real.sqrt (matchProb P Z ^ m)
    P.real {ω | M Z n ω < m} ≤ x⁻¹ ^ 2 + 2 * x⁻¹ := by
  classical
  let I := Fin r × Fin r
  let pos (i : I) : ℕ × ℕ := (i.1.val, i.2.val)
  let A (i : I) := blockEvent Z m (pos i)
  -- The only dependent comparisons share a row or column in the block-pair grid.
  let G : SimpleGraph I := {
    Adj := fun i j => i ≠ j ∧ (i.1 = j.1 ∨ i.2 = j.2)
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩
    loopless := ⟨fun i h => h.1 rfl⟩ }
  let t := matchProb P Z ^ m
  let v := Real.sqrt t
  have ht : 0 < t := pow_pos hp _
  have hv : 0 < v := Real.sqrt_pos.mpr ht
  have v2 : v ^ 2 = t := Real.sq_sqrt ht.le
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have count : expectedCount P A = (r : ℝ) ^ 2 * t := by
    simp only [expectedCount, A, blockEvent,
      hit_prob P Z hZ, I, t, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]; ring
  have ind (i j : I) (ne : i ≠ j) (no : ¬ G.Adj i j) :
      P.real (A i ∩ A j) = P.real (A i) * P.real (A j) := by
    apply separate P Z hZ m (pos i) (pos j)
    · intro e; apply no; exact ⟨ne, Or.inl (Fin.ext e)⟩
    · intro e; apply no; exact ⟨ne, Or.inr (Fin.ext e)⟩
  have pair (i j : I) : (if G.Adj i j then P.real (A i ∩ A j) else 0) ≤
      (if i.1 = j.1 then t * v else 0) + (if i.2 = j.2 then t * v else 0) := by
    by_cases h : G.Adj i j
    · rw [ite_eq_left h]; apply (shared P Z hZ m (pos i) (pos j) (fun e => h.1
        (Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e))))).trans
      rcases h.2 with he | he <;> simp [he] <;> split_ifs <;> nlinarith only [mul_pos ht hv]
    · rw [ite_eq_right h]; split_ifs <;> positivity
  have corr : dependentPairSum P A G ≤
      2 * (r : ℝ) ^ 3 * t * v := by
    apply (sum_le_sum (s := univ) (fun i _ =>
      sum_le_sum (s := univ) (fun j _ => pair i j))).trans_eq
    have row (i : I) : (∑ j : I, if i.1 = j.1 then t * v else 0) = r * (t * v) := by
      rw [Fintype.sum_prod_type, sum_comm]; simp
    have col (i : I) : (∑ j : I, if i.2 = j.2 then t * v else 0) = r * (t * v) := by
      rw [Fintype.sum_prod_type]; simp
    simp only [sum_add_distrib, row, col, sum_const, card_univ, I, Fintype.card_prod,
      Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]; ring
  have sub : {ω | M Z n ω < m} ⊆ {ω | ∀ i, ω ∉ A i} := by
    intro ω hm i h; change M Z n ω < m at hm; apply (not_le_of_gt hm)
    have fits' (x : Fin r) : m * x.val + m ≤ n := by
      rw [← Nat.mul_succ]; exact (Nat.mul_le_mul_left m x.isLt).trans fits
    exact witnessed (fits' i.1) (fits' i.2) ((hit_iff ..).mp h)
  have bound := measureReal_forall_not_mem_le A
    (fun i => hit_meas P Z hZ _ _ _) G ind (by rw [count]; positivity)
  apply ((measureReal_mono sub).trans bound).trans
  rw [count]
  apply (div_le_iff₀ (sq_pos_of_pos (mul_pos (sq_pos_of_pos hr') ht))).mpr
  change _ ≤ (((r : ℝ) * v)⁻¹ ^ 2 + 2 * ((r : ℝ) * v)⁻¹) * _
  calc
    _ ≤ (r : ℝ) ^ 2 * t + 2 * (r : ℝ) ^ 3 * t * v := add_le_add le_rfl corr
    _ = _ := by rw [← v2]; field_simp

section Limits

private lemma eventually_avoid (P : Measure Ω) [IsProbabilityMeasure P] (E : ℕ → Set Ω)
    {C d : ℝ} (hd : d < 0) (bound : ∀ᶠ j : ℕ in atTop, P.real (E j) ≤ C * Real.exp (j * d)) :
    ∀ᵐ ω ∂P, ∀ᶠ j : ℕ in atTop, ω ∉ E j := by
  have su : Summable (fun j : ℕ => P.real (E j)) :=
    ((Real.summable_exp_nat_mul_iff.mpr hd).mul_left C).of_norm_bounded_eventually_nat
      (by simpa only [Real.norm_of_nonneg measureReal_nonneg] using bound)
  apply ae_eventually_notMem
  convert su.tsum_ofReal_lt_top.ne using 2
  simp [measureReal_def, ENNReal.ofReal_toReal, measure_ne_top]

private lemma pow_exp (p : ℝ) (hp : 0 < p) (m : ℕ) :
    p ^ m = Real.exp (Real.log p * m) := by rw [mul_comm, Real.exp_nat_mul, Real.exp_log hp]

-- Sample prefix lengths 2^j. Above the limiting slope the all-starts union bound
-- is geometrically summable, even though many of those windows overlap.
private lemma dyadic_upper (P : Measure Ω) [IsProbabilityMeasure P] (Z : Pos → Ω → α)
    (hZ : IIDLetters P Z) {p : ℝ} (ep : matchProb P Z = p) (hp : 0 < p) (hp' : p < 1)
    (c : ℝ) (hc : 2 * Real.log 2 / (-Real.log p) < c) :
    ∀ᵐ ω ∂P, ∀ᶠ j : ℕ in atTop, (M Z (2 ^ j) ω : ℝ) / j < c := by
  let L := -Real.log p
  have hL : 0 < L := neg_pos.mpr (Real.log_neg hp hp')
  have cp : 0 < c := (div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) hL).trans hc
  let m (j : ℕ) := ⌈c * j⌉₊
  let E (j : ℕ) := {ω | m j ≤ M Z (2 ^ j) ω}
  have decay : 2 * Real.log 2 - L * c < 0 := by
    have := (div_lt_iff₀ hL).mp hc; linarith
  have tail (j : ℕ) : P.real (E j) ≤ 4 * Real.exp (j * (2 * Real.log 2 - L * c)) := by
    apply (upper P Z hZ (2 ^ j) (m j)).trans
    rw [ep, Nat.cast_pow, Nat.cast_ofNat, pow_exp p hp]
    have e : Real.exp (Real.log p * m j) ≤ Real.exp (-L * (c * j)) := by
      apply Real.exp_le_exp.mpr; dsimp only [L]; linarith only [mul_le_mul_of_nonpos_left
        (Nat.le_ceil (c * j)) (Real.log_neg hp hp').le]
    have size : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    calc
      _ ≤ (2 * (2 : ℝ) ^ j) ^ 2 * Real.exp (-L * (c * j)) := by gcongr; linarith
      _ = _ := by
        rw [pow_exp 2 (by norm_num) j, mul_pow, ← Real.exp_nat_mul,
          mul_assoc, ← Real.exp_add]
        norm_num; ring
  filter_upwards [eventually_avoid P E decay (Eventually.of_forall tail)] with ω hω
  filter_upwards [hω, eventually_gt_atTop 0] with j hj pos
  apply (div_lt_iff₀ (Nat.cast_pos.mpr pos)).mpr
  exact Nat.lt_ceil.mp (not_le.mp hj)

-- For a lower slope c, take floor(cj) letters per block and ceil(exp(bj)) blocks,
-- where c log(1/p)/2 < b < log 2. They fit eventually; the expected count grows
-- exponentially and the shared-row/shared-column error is geometrically summable.
private lemma dyadic_lower (P : Measure Ω) [IsProbabilityMeasure P] (Z : Pos → Ω → α)
    (hZ : IIDLetters P Z) {p : ℝ} (ep : matchProb P Z = p) (hp : 0 < p) (hp' : p < 1)
    (c : ℝ) (cp : 0 < c) (hc : c < 2 * Real.log 2 / (-Real.log p)) :
    ∀ᵐ ω ∂P, ∀ᶠ j : ℕ in atTop, c < (M Z (2 ^ j) ω : ℝ) / j := by
  let L := -Real.log p
  have hL : 0 < L := neg_pos.mpr (Real.log_neg hp hp')
  obtain ⟨d, cd, ds⟩ := exists_between hc
  have dp := cp.trans cd
  have mid : L * d / 2 < Real.log 2 := by linarith only [(lt_div_iff₀ hL).mp ds]
  obtain ⟨b, lb, ub⟩ := exists_between mid
  have bp : 0 < b := (by positivity : 0 < L * d / 2).trans lb
  let m (j : ℕ) := ⌊d * j⌋₊
  let r (j : ℕ) := ⌈Real.exp (b * j)⌉₊
  let E (j : ℕ) := {ω | M Z (2 ^ j) ω < m j}
  have fit : ∀ᶠ j : ℕ in atTop, m j * r j ≤ 2 ^ j := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (Real.log 2 - b)
      (sub_pos.mpr ub)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h' : Tendsto (fun j : ℕ => 2 * d * ((j : ℝ) * Real.exp (-(Real.log 2 - b) * j)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.rpow_one, mul_zero] using h.const_mul (2 * d)
    filter_upwards [h'.eventually_lt_const zero_lt_one] with j hj
    have ex : 1 ≤ Real.exp (b * j) := Real.one_le_exp (by positivity)
    have rle : (r j : ℝ) ≤ 2 * Real.exp (b * j) := by
      linarith [Nat.ceil_lt_add_one (Real.exp_pos (b * j)).le]
    have mle : (m j : ℝ) ≤ d * j := Nat.floor_le (by positivity)
    suffices h : (m j : ℝ) * r j ≤ (2 : ℝ) ^ j by exact_mod_cast h
    apply (mul_le_mul mle rle (Nat.cast_nonneg _) (by positivity)).trans
    rw [pow_exp 2 (by norm_num)]
    have mult := mul_le_mul_of_nonneg_right hj.le (Real.exp_pos (Real.log 2 * j)).le
    have ee : Real.exp (-(Real.log 2 - b) * j) * Real.exp (Real.log 2 * j) = Real.exp (b * j) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination (norm := ring_nf) mult - 2 * d * j * ee
    exact le_rfl
  have decay : -(b - L * d / 2) < 0 := neg_neg_of_pos (sub_pos.mpr lb)
  have bound : ∀ᶠ j : ℕ in atTop, P.real (E j) ≤ 3 * Real.exp (j * -(b - L * d / 2)) := by
    filter_upwards [fit] with j hj
    have rp : 0 < r j := Nat.ceil_pos.mpr (Real.exp_pos _)
    have h := lower P Z hZ (ep.symm ▸ hp) rp hj
    dsimp only at h; rw [ep] at h; apply h.trans
    have sqrt : Real.sqrt (p ^ (m j)) = Real.exp (-(L * (m j)) / 2) := by
      apply (Real.sqrt_eq_iff_eq_sq (pow_nonneg hp.le _) (Real.exp_pos _).le).mpr
      rw [pow_exp p hp, sq, ← Real.exp_add]; dsimp only [L]; congr 1; ring
    have ge : Real.exp ((b - L * d / 2) * j) ≤ (r j : ℝ) * Real.sqrt (p ^ (m j)) := by
      rw [sqrt]; calc
        _ = Real.exp (b * j) * Real.exp (-(L * (d * j)) / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := by
          apply mul_le_mul (Nat.le_ceil _) _ (Real.exp_pos _).le (Nat.cast_nonneg _)
          apply Real.exp_le_exp.mpr
          linarith only [mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ d * j)) hL.le]
    let x := ((r j : ℝ) * Real.sqrt (p ^ (m j)))⁻¹
    have small : x ≤ Real.exp (j * -(b - L * d / 2)) := by
      rw [show (j : ℝ) * -(b - L * d / 2) = -((b - L * d / 2) * j) by ring, Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) ge
    have le : x ≤ 1 := small.trans (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) decay.le))
    have nn : 0 ≤ x := by dsimp [x]; positivity
    change x ^ 2 + 2 * x ≤ _; nlinarith only [small, mul_le_mul_of_nonneg_left le nn]
  filter_upwards [eventually_avoid P E decay bound] with ω hω
  have grow := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 / (d - c))
  filter_upwards [grow, hω, eventually_gt_atTop 0] with j hj good jpos
  have margin := (div_le_iff₀ (sub_pos.mpr cd)).mp hj
  have lo : m j ≤ M Z (2 ^ j) ω := le_of_not_gt good
  apply (lt_div_iff₀ (Nat.cast_pos.mpr jpos)).mpr
  have q : (m j : ℝ) ≤ M Z (2 ^ j) ω := by exact_mod_cast lo
  linarith only [q, Nat.lt_floor_add_one (d * j), margin]

end Limits

-- Between two consecutive dyadic prefixes both the match length and the logarithm
-- are monotone. The extra one in the dyadic exponent has asymptotically no effect.
private lemma interpolate (u : ℕ → ℕ) (mono : Monotone u) {B : ℝ} (hb : 1 < B)
    (lim : Tendsto (fun j : ℕ => (u (2 ^ j) : ℝ) / j) atTop (𝓝 (2 * Real.logb B 2))) :
    Tendsto (fun n : ℕ => (u n : ℝ) / Real.logb B n) atTop (𝓝 2) := by
  let a := Real.logb B 2
  have ha : 0 < a := Real.logb_pos hb (by norm_num)
  let J := Nat.log 2
  have Jlim : Tendsto J atTop atTop := tendsto_atTop.mpr fun j => by
    filter_upwards [eventually_ge_atTop (2 ^ j), eventually_gt_atTop 0] with n hn hp
    exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) hp.ne').mpr hn
  have ratio := tendsto_natCast_div_add_atTop (1 : ℝ)
  have lo := ((lim.mul ratio).div_const a).comp Jlim
  have hi := (((lim.comp (tendsto_add_atTop_nat 1)).mul (ratio.inv₀ one_ne_zero)).div_const a).comp
    Jlim
  have val : 2 * a / a = 2 := mul_div_cancel_right₀ _ ha.ne'
  simp only [mul_one, inv_one, ← show a = Real.logb B 2 from rfl, val] at lo hi
  apply lo.squeeze' hi
  · filter_upwards [eventually_ge_atTop 2] with n hn
    let j := J n
    have jp : (0 : ℝ) < j := Nat.cast_pos.mpr (Nat.log_pos (by decide) hn)
    have h₁ := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have lp : 0 < Real.logb B n := Real.logb_pos hb (by exact_mod_cast (show 1 < n by omega))
    have ub := Real.logb_le_logb_of_le hb (by positivity : 0 < (n : ℝ))
      (by exact_mod_cast h₂.le : (n : ℝ) ≤ (2 : ℝ) ^ (j + 1))
    rw [Real.logb_pow, Nat.cast_succ] at ub
    change (u (2 ^ j) : ℝ) / j * (j / (j + 1 : ℝ)) / a ≤ _
    calc
      _ = (u (2 ^ j) : ℝ) / (((j : ℝ) + 1) * a) := by field_simp
      _ ≤ (u n : ℝ) / Real.logb B n := by gcongr; exact_mod_cast mono h₁
  · filter_upwards [eventually_ge_atTop 2] with n hn
    let j := J n
    have jp : (0 : ℝ) < j := Nat.cast_pos.mpr (Nat.log_pos (by decide) hn)
    have h₁ := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have lb := Real.logb_le_logb_of_le hb (by positivity : 0 < (2 : ℝ) ^ j)
      (by exact_mod_cast h₁ : (2 : ℝ) ^ j ≤ n)
    rw [Real.logb_pow] at lb
    change _ ≤ (u (2 ^ (j + 1)) : ℝ) / ((j + 1 : ℕ) : ℝ) * ((j : ℝ) / (j + 1 : ℝ))⁻¹ / a
    calc
      _ ≤ (u (2 ^ (j + 1)) : ℝ) / ((j : ℝ) * a) := by gcongr; exact_mod_cast mono h₂.le
      _ = _ := by push_cast; field_simp

end ShiftLaw

open ShiftLaw Topology

/-- **The Erdős–Rényi law with shifts.** Let $X$ and $Y$ be sequences of jointly i.i.d. letters
from a countable alphabet with measurable singletons, under a probability measure. Write
$p=P(X_1=Y_1)$ and let $M_n$ be the length of the longest common contiguous block in their first
$n$ letters, allowing different starting positions. If $0<p<1$, then almost surely
$M_n/\log_{1/p} n \to 2$.

Source: Arratia and Waterman (1985), equation (3) and Theorem 2 (not read; unverified).
Proof derived here. -/
public theorem ae_tendsto_longestMatch_div_log [Countable α] [MeasurableSingletonClass α]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z)
    (hp₀ : 0 < matchProb P Z) (hp₁ : matchProb P Z < 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (M Z n ω : ℝ) / Real.logb (matchProb P Z)⁻¹ n) atTop
      (nhds 2) := by
  let p := matchProb P Z
  let s := 2 * Real.log 2 / (-Real.log p)
  have sp : 0 < s := div_pos (by positivity) (neg_pos.mpr (Real.log_neg hp₀ hp₁))
  have high : ∀ᵐ ω ∂P, ∀ q : ℚ, s < (q : ℝ) →
      ∀ᶠ j : ℕ in atTop, (M Z (2 ^ j) ω : ℝ) / j < q := by
    apply ae_all_iff.mpr; intro q
    by_cases h : s < (q : ℝ)
    · exact (dyadic_upper P Z hZ rfl hp₀ hp₁ q h).mono fun _ v _ => v
    · exact Filter.Eventually.of_forall fun _ hh => (h hh).elim
  have low : ∀ᵐ ω ∂P, ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < s →
      ∀ᶠ j : ℕ in atTop, (q : ℝ) < (M Z (2 ^ j) ω : ℝ) / j := by
    apply ae_all_iff.mpr; intro q
    by_cases h : 0 < (q : ℝ) ∧ (q : ℝ) < s
    · exact (dyadic_lower P Z hZ rfl hp₀ hp₁ q h.1 h.2).mono fun _ v _ _ => v
    · exact Filter.Eventually.of_forall fun _ h₁ h₂ => (h ⟨h₁, h₂⟩).elim
  filter_upwards [low, high] with ω hl hu
  apply interpolate _ (monoM Z ω) ((one_lt_inv₀ hp₀).mpr hp₁)
  rw [show 2 * Real.logb p⁻¹ 2 = s by simp [Real.logb, s, mul_div_assoc]]
  apply tendsto_order.mpr; constructor
  · intro c hc
    obtain ⟨q, l, r⟩ := exists_rat_btwn (max_lt hc sp)
    exact (hl q ((le_max_right _ _).trans_lt l) r).mono fun _ h =>
      ((le_max_left _ _).trans_lt l).trans h
  · intro c hc
    obtain ⟨q, l, r⟩ := exists_rat_btwn hc
    exact (hu q l).mono fun _ h => h.trans r

end WantedExt.Biology.ComputationalBiology.LongestMatchShiftsWanted

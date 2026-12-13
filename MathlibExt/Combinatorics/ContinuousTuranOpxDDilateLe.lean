/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuran
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Real
import MathlibExt.Algebra.Order.Floor.DivStep

/-!
# Dilation of continuous Turán numbers

`opxD_dilate_le` bounds the continuous Turán number of a dilated finite pattern with bounded
consecutive coordinate gaps. The proof compresses residue classes of cells by translations,
lifts pattern containment through the cell maps, and sums the preserved volumes.

## References

* Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Lemma 5.10
  (`integers-2024-A1-lem-5-10`).
-/

namespace MetaMathlibExt

@[expose] public section

open Set

private theorem monotoneOn_of_adjacent {s : Set ℝ} (hs : s.Finite) (f : ℝ → ℝ)
    (hf : ∀ x ∈ s, ∀ y ∈ s, x < y →
      (∀ z ∈ s, ¬ (x < z ∧ z < y)) → f x ≤ f y) : MonotoneOn f s := by
  classical
  let := hs.fintype
  let : LocallyFiniteOrder s := Fintype.toLocallyFiniteOrder
  have hm : Monotone (fun x : s => f x) := by
    apply (monotone_iff_forall_wcovBy _).2
    intro x y hxy
    rcases hxy.eq_or_covBy with rfl | hxy
    · exact le_rfl
    · apply hf x x.property y y.property hxy.1
      intro z hz hbetween
      exact hxy.2 (c := ⟨z, hz⟩) hbetween.1 hbetween.2
  exact fun x hx y hy hxy => hm (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) hxy

private theorem opxD_subsingleton {d : ℕ} (n : ℝ) {P : Set (Fin d → ℝ)}
    (hP : P.Subsingleton) : opxD d n P = 0 := by
  classical
  rcases hP.eq_empty_or_singleton with rfl | ⟨p, rfl⟩
  · exact opxD_empty d n
  refine le_antisymm ((opxD_le_iff le_rfl).2 ?_)
    (opxD_nonneg ..)
  intro S _ _ hfree
  have hS : S = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    apply hfree
    refine ⟨fun i _ => x i, ?_, ?_⟩
    · intro i a ha b hb hba
      simp only [Set.mem_singleton_iff] at ha hb
      subst a; subst b
      exact False.elim (lt_irrefl _ hba)
    · intro a ha
      simpa only [Set.mem_singleton_iff.mp ha] using hx
  simp [hS]

private theorem coordinate_gap {d : ℕ} {P : Set (Fin d → ℝ)} (hP : P.Finite)
    {c₁ c₂ : ℝ}
    (hgap : ∀ i, ∀ p ∈ P, ∀ p' ∈ P, p i < p' i →
      (∀ r ∈ P, ¬ (p i < r i ∧ r i < p' i)) →
        c₁ ≤ p' i - p i ∧ p' i - p i ≤ c₂)
    (i : Fin d) {p p' : Fin d → ℝ} (hp : p ∈ P) (hp' : p' ∈ P)
    (hlt : p i < p' i) : c₁ ≤ p' i - p i ∧ c₁ ≤ c₂ := by
  let T := ((fun r => r i) '' P) ∩ Set.Ioc (p i) (p' i)
  have hT : T.Finite := (hP.image fun r => r i).inter_of_left _
  have hTne : T.Nonempty := ⟨p' i, ⟨Set.mem_image_of_mem _ hp', hlt, le_rfl⟩⟩
  obtain ⟨⟨⟨r, hr, heq⟩, hpr, hrp'⟩, hmin⟩ := hTne.isLeast_csInf hT
  change r i = sInf T at heq
  rw [← heq] at hpr hrp'
  have hnone : ∀ z ∈ P, ¬ (p i < z i ∧ z i < r i) := by
    intro z hz hbetween
    have hzT : z i ∈ T := ⟨Set.mem_image_of_mem _ hz, hbetween.1,
      hbetween.2.le.trans hrp'⟩
    have := hmin hzT
    rw [← heq] at this
    exact this.not_gt hbetween.2
  have h := hgap i p hp r hr hpr hnone
  constructor
  · linarith
  · exact h.1.trans h.2

private noncomputable def liftCell (c m r x : ℝ) : ℝ :=
  x + ((m - 1) * (⌊x / c⌋₊ : ℝ) + r) * c

private theorem liftCell_gap {c m q c₂ r x y : ℝ} (hc : 0 < c)
    (hm : 1 ≤ m) (hbound : q * c₂ ≤ (m - 1) * c)
    (hx : 0 ≤ x) (hxy : x + c ≤ y) :
    q * c₂ ≤ liftCell c m r y - liftCell c m r x := by
  have hfloor := Nat.floor_div_lt_floor_div_of_add_le hc hx hxy
  have hfloor' : (⌊x / c⌋₊ : ℝ) + 1 ≤ (⌊y / c⌋₊ : ℝ) := by
    exact_mod_cast hfloor
  have hmul := mul_le_mul_of_nonneg_left hfloor' (sub_nonneg.mpr hm)
  unfold liftCell
  nlinarith

private theorem containsPatternD_lift {d : ℕ} {P S T : Set (Fin d → ℝ)}
    (hP : P.Finite) {c₁ c₂ q m : ℝ} (hc : 0 < c₁) (hq : 0 < q)
    (hm : 1 ≤ m) (hbound : q * c₂ ≤ (m - 1) * c₁)
    (hgap : ∀ i, ∀ p ∈ P, ∀ p' ∈ P, p i < p' i →
      (∀ r ∈ P, ¬ (p i < r i ∧ r i < p' i)) →
        c₁ ≤ p' i - p i ∧ p' i - p i ≤ c₂)
    (r : Fin d → ℝ) (hT : ∀ x ∈ T, ∀ i, 0 ≤ x i)
    (hTS : Set.MapsTo (fun x i => liftCell c₁ m (r i) (x i)) T S)
    (hcontains : ContainsPatternD T P) :
    ContainsPatternD S ((fun p => q • p) '' P) := by
  obtain ⟨f, hf, hfT⟩ := hcontains
  have hmono (i : Fin d) :
      MonotoneOn (fun x => liftCell c₁ m (r i) (f i x) - q * x)
        ((fun p => p i) '' P) := by
    apply monotoneOn_of_adjacent (hP.image _) _
    rintro x ⟨p, hp, rfl⟩ y ⟨p', hp', rfl⟩ hlt hnone
    have hgap' := hgap i p hp p' hp' hlt
      (fun z hz => hnone (z i) (Set.mem_image_of_mem _ hz))
    have hstep : f i (p i) + c₁ ≤ f i (p' i) := by
      linarith [hf i p' hp' p hp hlt]
    have hlift := liftCell_gap (r := r i) hc hm hbound (hT _ (hfT p hp) i) hstep
    have hqgap := mul_le_mul_of_nonneg_left hgap'.2 hq.le
    linarith
  refine ⟨fun i x => liftCell c₁ m (r i) (f i (x / q)), ?_, ?_⟩
  · rintro i _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ hlt
    simp only [Pi.smul_apply, smul_eq_mul] at hlt ⊢
    have hlt' : p' i < p i := by nlinarith
    have h := hmono i (Set.mem_image_of_mem _ hp')
      (Set.mem_image_of_mem _ hp) hlt'.le
    simp only [mul_div_cancel_left₀ _ hq.ne']
    linarith
  · rintro _ ⟨p, hp, rfl⟩
    simpa only [Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hq.ne']
      using hTS (hfT p hp)

private def cell {d : ℕ} (c : ℝ) (k : Fin d → ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi (fun i => Set.Ioo (k i * c) ((k i + 1) * c))

private theorem cell_nonneg {d : ℕ} {c : ℝ} (hc : 0 < c)
    {k : Fin d → ℕ} {x : Fin d → ℝ} (hx : x ∈ cell c k) (i : Fin d) :
    0 ≤ x i := by
  exact (mul_nonneg (Nat.cast_nonneg _) hc.le).trans (hx i (Set.mem_univ _)).1.le

private theorem cell_floor {d : ℕ} {c : ℝ} (hc : 0 < c)
    {k : Fin d → ℕ} {x : Fin d → ℝ} (hx : x ∈ cell c k) (i : Fin d) :
    ⌊x i / c⌋₊ = k i := by
  apply (Nat.floor_eq_iff (div_nonneg (cell_nonneg hc hx i) hc.le)).2
  have hi := hx i (Set.mem_univ _)
  exact ⟨(le_div_iff₀ hc).2 hi.1.le, (div_lt_iff₀ hc).2 hi.2⟩

private theorem cell_disjoint {d : ℕ} {c : ℝ} (hc : 0 < c)
    {k l : Fin d → ℕ} (hkl : k ≠ l) : Disjoint (cell c k) (cell c l) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  apply hkl
  ext i
  exact (cell_floor hc hx i).symm.trans (cell_floor hc hx' i)

private theorem cell_translate {d : ℕ} {c : ℝ}
    (M : ℕ) (r k : Fin d → ℕ) {y : Fin d → ℝ}
    (hy : y ∈ cell c (fun i => M * k i + r i)) :
    (fun i => y i - (((M : ℝ) - 1) * k i + r i) * c) ∈ cell c k := by
  intro i _
  have hi := hy i (Set.mem_univ _)
  simp only [Nat.cast_add, Nat.cast_mul] at hi
  constructor <;> dsimp <;> nlinarith [hi.1, hi.2]

private theorem cell_cover_ae {d : ℕ} {c n : ℝ} (hc : 0 < c)
    {B : ℕ} (hB : n ≤ B * c) :
    ∀ᵐ x : Fin d → ℝ ∂MeasureTheory.volume,
      x ∈ Set.Icc 0 (fun _ => n) → ∃ k : Fin d → Fin B,
        x ∈ cell c (fun i => k i) := by
  have hae : ∀ᵐ x : Fin d → ℝ ∂MeasureTheory.volume,
      ∀ i : Fin d, ∀ b : ℕ, x i ≠ b * c := by
    apply MeasureTheory.ae_all_iff.2
    intro i
    apply MeasureTheory.ae_all_iff.2
    intro b
    have hnull : MeasureTheory.volume {x : Fin d → ℝ | x i = b * c} = 0 := by
      rw [MeasureTheory.volume_pi]
      exact MeasureTheory.Measure.pi_hyperplane (α := fun _ : Fin d => ℝ)
        (fun _ => MeasureTheory.volume) i (b * c)
    exact MeasureTheory.measure_eq_zero_iff_ae_notMem.1 hnull
  filter_upwards [hae] with x hx hxn
  have hidx (i : Fin d) : ⌊x i / c⌋₊ < B := by
    apply (Nat.floor_lt (div_nonneg (hxn.1 i) hc.le)).2
    apply (div_lt_iff₀ hc).2
    have hne := hx i B
    exact lt_of_le_of_ne ((hxn.2 i).trans hB) hne
  refine ⟨fun i => ⟨⌊x i / c⌋₊, hidx i⟩, ?_⟩
  intro i _
  have hfloor := Nat.floor_le (div_nonneg (hxn.1 i) hc.le)
  have hlt := Nat.lt_floor_add_one (x i / c)
  refine ⟨?_, ?_⟩
  · apply lt_of_le_of_ne ((le_div_iff₀ hc).mp hfloor)
    exact Ne.symm (hx i ⌊x i / c⌋₊)
  · exact (div_lt_iff₀ hc).mp hlt

open Set MeasureTheory in
private theorem residue_volume_bound {d : ℕ} {P S : Set (Fin d → ℝ)}
    (hP : P.Finite) {c₁ c₂ q n : ℝ} (hc : 0 < c₁) (hq : 0 < q)
    (hgap : ∀ i, ∀ p ∈ P, ∀ p' ∈ P, p i < p' i →
      (∀ r ∈ P, ¬ (p i < r i ∧ r i < p' i)) →
        c₁ ≤ p' i - p i ∧ p' i - p i ≤ c₂)
    (M K : ℕ) (hM : 1 ≤ M) (hbound : q * c₂ ≤ ((M : ℝ) - 1) * c₁)
    (hcover : n ≤ (M * K : ℕ) * c₁) (hS : IsOpen S)
    (hSn : S ⊆ Icc 0 (fun _ => n))
    (hfree : ¬ ContainsPatternD S ((fun p => q • p) '' P)) :
    volume.real S ≤ (M : ℝ) ^ d * opxD d (K * c₁) P := by
  classical
  let shift (r : Fin d → Fin M) (k : Fin d → Fin K) : Fin d → ℝ :=
    fun i => (((M : ℝ) - 1) * (k i : ℕ) + (r i : ℕ)) * c₁
  let A (r : Fin d → Fin M) (k : Fin d → Fin K) :=
    S ∩ cell c₁ (fun i => M * (k i : ℕ) + (r i : ℕ))
  let C (r : Fin d → Fin M) (k : Fin d → Fin K) :=
    (fun x => x - shift r k) '' A r k
  let T (r : Fin d → Fin M) := ⋃ k, C r k
  have hCcell (r : Fin d → Fin M) (k : Fin d → Fin K) :
      C r k ⊆ cell c₁ (fun i => k i) := by
    rintro x ⟨y, hy, rfl⟩
    exact cell_translate M (fun i => r i) (fun i => k i) hy.2
  have hCbox (r : Fin d → Fin M) (k : Fin d → Fin K) :
      C r k ⊆ Icc 0 (fun _ => K * c₁) := by
    intro x hx
    have hcell := hCcell r k hx
    refine ⟨cell_nonneg hc hcell, fun i => ?_⟩
    have hki : (k i : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast (k i).isLt
    exact (hcell i (mem_univ _)).2.le.trans (mul_le_mul_of_nonneg_right hki hc.le)
  have hAopen (r : Fin d → Fin M) (k : Fin d → Fin K) : IsOpen (A r k) :=
    hS.inter (isOpen_set_pi (toFinite _) (fun _ _ => isOpen_Ioo))
  have hCopen (r : Fin d → Fin M) (k : Fin d → Fin K) : IsOpen (C r k) :=
    isOpenMap_sub_right _ _ (hAopen r k)
  have hTbox (r : Fin d → Fin M) : T r ⊆ Icc 0 (fun _ => K * c₁) :=
    iUnion_subset fun k => hCbox r k
  have hTle (r : Fin d → Fin M) :
      volume.real (T r) ≤ opxD d (K * c₁) P := by
    apply volumeReal_le_opxD (isOpen_iUnion (hCopen r)) (hTbox r)
    intro hcontains
    apply hfree
    apply containsPatternD_lift hP hc hq (by exact_mod_cast hM) hbound hgap
      (fun i => (r i : ℕ)) (fun x hx i => (hTbox r hx).1 i) ?_ hcontains
    intro x hx
    obtain ⟨k, y, hy, hxy⟩ := mem_iUnion.mp hx
    have hcell := hCcell r k ⟨y, hy, hxy⟩
    have heq : (fun i => liftCell c₁ M (r i) (x i)) = y := by
      ext i
      have hcoord := congrFun hxy i
      simp only [Pi.sub_apply] at hcoord
      unfold liftCell
      rw [cell_floor hc hcell i]
      change x i + (((M : ℝ) - 1) * (k i : ℕ) + (r i : ℕ)) * c₁ = y i
      dsimp [shift] at hcoord
      linarith
    simpa only [heq] using hy.1
  have hCvol (r : Fin d → Fin M) (k : Fin d → Fin K) :
      volume.real (C r k) = volume.real (A r k) := by
    have heq : C r k = (fun x => x + shift r k) ⁻¹' A r k := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
      · intro hx
        exact ⟨x + shift r k, hx, by simp⟩
    rw [heq, measureReal_def, measureReal_def, measure_preimage_add_right]
  have hTvol (r : Fin d → Fin M) :
      volume.real (T r) = ∑ k, volume.real (A r k) := by
    have hd : Pairwise (fun k l => Disjoint (C r k) (C r l)) := by
      intro k l hkl
      have hkl' : (fun i => (k i : ℕ)) ≠ (fun i => (l i : ℕ)) := by
        intro heq
        apply hkl
        funext i
        exact Fin.ext (congrFun heq i)
      exact (cell_disjoint hc hkl').mono (hCcell r k) (hCcell r l)
    change volume.real (⋃ k, C r k) = _
    rw [measureReal_iUnion_fintype hd (fun k => (hCopen r k).measurableSet)
        (fun k => measure_ne_top_of_subset (hCbox r k) isCompact_Icc.measure_ne_top)]
    exact Finset.sum_congr rfl (fun k _ => hCvol r k)
  have hAE : S =ᵐ[volume] ⋃ r, ⋃ k, A r k := by
    filter_upwards [cell_cover_ae hc hcover] with x hx
    constructor
    · intro hxS
      obtain ⟨b, hb⟩ := hx (hSn hxS)
      have hMpos : 0 < M := by omega
      let r : Fin d → Fin M := fun i => ⟨(b i : ℕ) % M, Nat.mod_lt _ hMpos⟩
      let k : Fin d → Fin K := fun i => ⟨(b i : ℕ) / M,
        (Nat.div_lt_iff_lt_mul hMpos).2 (lt_of_lt_of_eq (b i).isLt (Nat.mul_comm M K))⟩
      apply mem_iUnion.mpr
      refine ⟨r, mem_iUnion.mpr ⟨k, hxS, ?_⟩⟩
      have heq : (fun i => M * (k i : ℕ) + (r i : ℕ)) = (fun i => (b i : ℕ)) := by
        funext i
        exact Nat.div_add_mod (b i) M
      simpa only [heq] using hb
    · intro hx
      obtain ⟨r, hxr⟩ := mem_iUnion.mp hx
      obtain ⟨k, hxk⟩ := mem_iUnion.mp hxr
      exact hxk.1
  calc
    volume.real S = volume.real (⋃ r, ⋃ k, A r k) := measureReal_congr hAE
    _ ≤ ∑ r, volume.real (⋃ k, A r k) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ r, ∑ k, volume.real (A r k) :=
      Finset.sum_le_sum (fun r _ => measureReal_iUnion_fintype_le _)
    _ = ∑ r, volume.real (T r) := Finset.sum_congr rfl (fun r _ => (hTvol r).symm)
    _ ≤ ∑ _r : Fin d → Fin M, opxD d (K * c₁) P :=
      Finset.sum_le_sum (fun r _ => hTle r)
    _ = (M : ℝ) ^ d * opxD d (K * c₁) P := by simp

/-- **Dilation bound for the d-dimensional continuous Turán number.** Let $d$ be a natural
number, let $P \subseteq \mathbb{R}^d$ be finite and let $c_1, c_2, q, n$ be real numbers with
$c_1 > 0$, $q > 1$ and $n > 0$. Suppose that for every coordinate $i$ and all $p, p' \in P$ with
$p_i < p'_i$ such that no $r \in P$ has $p_i < r_i < p'_i$, we have
$c_1 \le p'_i - p_i \le c_2$. Let $qP = \{q p : p \in P\}$ and
$m = \lceil q c_2 / c_1 \rceil + 1$. Then the $d$-dimensional continuous Turán number
$\mathrm{opx}$ satisfies
$$
\mathrm{opx}(n, qP, d) \le
m^d \, \mathrm{opx}(\lceil \lceil n / c_1 \rceil / m \rceil \, c_1, P, d).
$$

When $m = 0$, the quotient $\lceil n / c_1 \rceil / m$ is interpreted as zero.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Lemma 5.10
(`integers-2024-A1-lem-5-10`). -/
public theorem opxD_dilate_le {d : ℕ} {P : Set (Fin d → ℝ)} (hP : P.Finite)
    {c₁ c₂ q n : ℝ} (hc : 0 < c₁) (hq : 1 < q) (hn : 0 < n)
    (hgap : ∀ i, ∀ p ∈ P, ∀ p' ∈ P, p i < p' i → (∀ r ∈ P, ¬ (p i < r i ∧ r i < p' i)) →
      c₁ ≤ p' i - p i ∧ p' i - p i ≤ c₂) :
    opxD d n ((fun p => q • p) '' P) ≤
      ((⌈q * c₂ / c₁⌉ : ℝ) + 1) ^ d *
        opxD d ((⌈(⌈n / c₁⌉ : ℝ) / ((⌈q * c₂ / c₁⌉ : ℝ) + 1)⌉ : ℝ) * c₁) P
    := by
  classical
  by_cases hss : P.Subsingleton
  · rw [opxD_subsingleton _ (hss.image _), opxD_subsingleton _ hss, mul_zero]
  have hc₂ : 0 < c₂ := by
    obtain ⟨p, hp, p', hp', hne⟩ := Set.not_subsingleton_iff.mp hss
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    rcases lt_or_gt_of_ne hi with hi | hi
    · exact hc.trans_le (coordinate_gap hP hgap i hp hp' hi).2
    · exact hc.trans_le (coordinate_gap hP hgap i hp' hp hi).2
  let m : ℝ := (⌈q * c₂ / c₁⌉ : ℝ) + 1
  have hq₀ : 0 < q := lt_trans zero_lt_one hq
  have hz : 0 < ⌈q * c₂ / c₁⌉ := Int.ceil_pos.mpr (div_pos (mul_pos hq₀ hc₂) hc)
  let M : ℕ := (⌈q * c₂ / c₁⌉).toNat + 1
  have hM : 1 ≤ M := Nat.le_add_left 1 _
  have hMm : (M : ℝ) = m := by
    dsimp [M, m]
    rw [Nat.cast_add, Nat.cast_one]
    congr 1
    exact_mod_cast Int.toNat_of_nonneg hz.le
  have hm : 0 < m := by
    rw [← hMm]
    have hMpos : 0 < M := by omega
    exact_mod_cast hMpos
  have hbound : q * c₂ ≤ ((M : ℝ) - 1) * c₁ := by
    rw [hMm]
    have h := (div_le_iff₀ hc).mp (Int.le_ceil (q * c₂ / c₁))
    simpa [m] using h
  let L : ℝ := (⌈(⌈n / c₁⌉ : ℝ) / m⌉ : ℝ)
  have hLpos : 0 < L := by
    have hnceil : 0 < (⌈n / c₁⌉ : ℝ) := by
      exact_mod_cast (Int.ceil_pos.mpr (div_pos hn hc))
    dsimp [L]
    exact_mod_cast (Int.ceil_pos.mpr (div_pos hnceil hm))
  let K : ℕ := (⌈(⌈n / c₁⌉ : ℝ) / m⌉).toNat
  have hKL : (K : ℝ) = L := by
    have hzL : 0 ≤ ⌈(⌈n / c₁⌉ : ℝ) / m⌉ := by
      dsimp [L] at hLpos
      exact_mod_cast hLpos.le
    dsimp [K, L]
    exact_mod_cast Int.toNat_of_nonneg hzL
  have hcover : n ≤ (M * K : ℕ) * c₁ := by
    have hn' := (div_le_iff₀ hc).mp (Int.le_ceil (n / c₁))
    have hL := (div_le_iff₀ hm).mp (Int.le_ceil ((⌈n / c₁⌉ : ℝ) / m))
    rw [Nat.cast_mul, hMm, hKL]
    calc n ≤ (⌈n / c₁⌉ : ℝ) * c₁ := hn'
      _ ≤ (L * m) * c₁ := mul_le_mul_of_nonneg_right hL hc.le
      _ = (m * L) * c₁ := by ring
  change opxD d n ((fun p => q • p) '' P) ≤ m ^ d * opxD d (L * c₁) P
  apply (opxD_le_iff (mul_nonneg (pow_nonneg hm.le _) (opxD_nonneg ..))).2
  intro S hS hSn hfree
  have h := residue_volume_bound hP hc hq₀ hgap M K hM hbound hcover hS hSn hfree
  simpa only [hMm, hKL] using h

end

end MetaMathlibExt

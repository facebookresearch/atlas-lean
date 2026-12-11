/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuran
import MathlibExt.Algebra.Order.Floor.DivStep
import MathlibExt.Combinatorics.ContinuousTuranAvoidance
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.NumberTheory.Bertrand


/-!
# Continuous Turán numbers of two-column grids

A grid with two columns and at least two rows has continuous Turán number of order
$n^{3/2}$. The upper bound thickens a planar set to a cylinder and uses the bound for two
stacked plus signs, `opxD_plus_stack_isTheta`. For the lower bound, open squares on the
point-line incidences of `𝔽_p²` avoid every grid of this size when their width is smaller
than the coordinate gaps.

## References

* Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1,
  https://math.colgate.edu/~integers/y1/y1.pdf. Corollary 3.7, first sentence.
-/

namespace MetaMathlibExt
namespace opx_grid_two_columns_isTheta

open MeasureTheory Set
open scoped ENNReal

private abbrev stack (r c : ℝ) : Set (Fin 3 → ℝ) :=
  {v | |v 0| ≤ r ∧ |v 1| ≤ r ∧ (v 0 = 0 ∨ v 1 = 0) ∧
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ 2 ∧ v 2 = i * c}

private theorem cylinder_free {X Y : Finset ℝ} (hX : X.card = 2) {r c : ℝ}
    (hr : 0 ≤ r) (hY : ∀ y ∈ Y, |y| ≤ r) (hc : 0 < c)
    (hgap : ∀ x ∈ X, ∀ x' ∈ X, x' - x ≤ c) {n : ℝ} {S : Set (ℝ × ℝ)}
    (hfree : ¬ PointSetContainsPattern S ((X : Set ℝ) ×ˢ (Y : Set ℝ))) :
    ¬ ContainsPatternD {v : Fin 3 → ℝ | (v 2, v 0) ∈ S ∧ v 1 ∈ Ioo 0 n} (stack r c) := by
  classical
  rintro ⟨f, hf, hmem⟩
  let rank (x : ℝ) : Fin 2 := if hx : x ∈ X then (X.orderIsoOfFin hX).symm ⟨x, hx⟩ else 0
  let z (x : ℝ) := ((rank x : ℕ) + 1 : ℝ) * c
  let v (x y : ℝ) : Fin 3 → ℝ := ![y, 0, z x]
  have hv (x : ℝ) {y : ℝ} (hy : y ∈ Y) : v x y ∈ stack r c := by
    refine ⟨hY y hy, by simpa [v] using hr, Or.inr rfl, (rank x : ℕ) + 1, by omega, ?_, ?_⟩
    · have := (rank x).isLt
      omega
    · simp [v, z]
  apply hfree
  refine ⟨fun x => f 2 (z x), f 0, ?_, ?_, ?_⟩
  · intro p hp q hq hlt
    have hpX : p.1 ∈ X := hp.1
    have hqX : q.1 ∈ X := hq.1
    have hlt' : rank q.1 < rank p.1 := by
      simpa [rank, hpX, hqX] using hlt
    have hstep : ((rank q.1 : ℕ) : ℝ) + 1 ≤ (rank p.1 : ℕ) := by exact_mod_cast hlt'
    have hsep : c ≤ z p.1 - z q.1 := by
      dsimp [z]
      nlinarith [mul_le_mul_of_nonneg_right hstep hc.le]
    exact (hgap _ hqX _ hpX).trans (hsep.trans
      (hf 2 _ (hv p.1 hp.2) _ (hv q.1 hq.2) (show z q.1 < z p.1 by linarith)))
  · intro p hp q hq hlt
    exact hf 0 _ (hv p.1 hp.2) _ (hv q.1 hq.2) hlt
  · intro p hp
    exact (hmem _ (hv p.1 hp.2)).1

-- The cylinder over a grid-free planar set avoids two stacked plus signs, so the bound
-- `opx(n, Q_{P,2,c}, 3) = O(n^{5/2})` of `opxD_plus_stack_isTheta` bounds its volume.
private theorem upper {X Y : Finset ℝ} (hX : X.card = 2) :
    (fun n : ℕ => opx n ((X : Set ℝ) ×ˢ (Y : Set ℝ))) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  classical
  let r := 1 + ∑ a ∈ X ∪ Y, |a|
  have hr : 0 < r := by dsimp [r]; positivity
  have hR {a : ℝ} (ha : a ∈ X ∪ Y) : |a| ≤ r := by
    have := Finset.single_le_sum (f := abs) (fun b _ => abs_nonneg b) ha
    dsimp [r]
    linarith
  let c := 2 * r
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨C, hC0, hC⟩ := ((opxD_plus_stack_isTheta hr hc).1.isBigO.comp_tendsto
    tendsto_natCast_atTop_atTop).exists_pos
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hC.bound, Filter.eventually_ge_atTop 1] with n hCn hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hstack : opxD 3 n (stack r c) ≤ C * (n : ℝ) ^ (5 / 2 : ℝ) := by
    simpa only [Function.comp_apply, Real.norm_of_nonneg (opxD_nonneg _ _ _),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (5 / 2 : ℝ))] using hCn
  rw [Real.norm_of_nonneg (opx_nonneg _ _), Real.norm_of_nonneg (by positivity)]
  refine (opx_le_iff (mul_nonneg hC0.le (by positivity))).2 fun S hS hSn hfree => ?_
  let T := {v : Fin 3 → ℝ | (v 2, v 0) ∈ S ∧ v 1 ∈ Ioo 0 (n : ℝ)}
  have hT : IsOpen T := (hS.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop))
  have hTn : T ⊆ Icc 0 (fun _ => (n : ℝ)) := by
    intro v hv
    obtain ⟨h2, h0⟩ := hSn hv.1
    have h1 := hv.2
    exact ⟨fun i => by fin_cases i <;> first | exact h0.1 | exact h1.1.le | exact h2.1,
      fun i => by fin_cases i <;> first | exact h0.2 | exact h1.2.le | exact h2.2⟩
  have hfreeT : ¬ ContainsPatternD T (stack r c) := by
    apply cylinder_free hX hr.le (fun y hy => hR (Finset.mem_union_right X hy)) hc _ hfree
    intro x hx x' hx'
    have h1 := (abs_le.mp (hR (Finset.mem_union_left Y hx))).1
    have h2 := (abs_le.mp (hR (Finset.mem_union_left Y hx'))).2
    dsimp [c]
    linarith
  have hvol : volume.real T = (volume S).toReal * n := by
    have hvec3 : MeasurePreserving (fun q : (ℝ × ℝ) × ℝ => ![q.1.1, q.1.2, q.2]) volume volume := by
      have hm : Measurable (fun q : (ℝ × ℝ) × ℝ => ![q.1.1, q.1.2, q.2]) := by
        refine measurable_pi_iff.2 fun i => ?_
        fin_cases i
        · exact measurable_fst.fst
        · exact measurable_fst.snd
        · exact measurable_snd
      refine ⟨hm, ?_⟩
      rw [volume_pi]
      refine (Measure.pi_eq fun s hs => ?_).symm
      rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
      have : (fun q : (ℝ × ℝ) × ℝ => ![q.1.1, q.1.2, q.2]) ⁻¹' univ.pi s = (s 0 ×ˢ s 1) ×ˢ s 2 := by
        ext q
        simp [Fin.forall_fin_succ, and_assoc]
      rw [this, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod,
        Measure.prod_prod, Fin.prod_univ_three]
    have hrot : MeasurePreserving (fun q : (ℝ × ℝ) × ℝ => ![q.1.2, q.2, q.1.1]) volume volume :=
      hvec3.comp (Measure.measurePreserving_swap.comp
        (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)))
    rw [Measure.real,
      ← hrot.measure_preimage hT.measurableSet.nullMeasurableSet]
    change (volume (S ×ˢ Ioo 0 (n : ℝ))).toReal = _
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, sub_zero, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hn0.le]
  have h := (volumeReal_le_opxD hT hTn hfreeT).trans hstack
  have hpow : (n : ℝ) ^ (5 / 2 : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) * n := by
    rw [← Real.rpow_add_one hn0.ne']; norm_num
  rw [hvol, hpow, ← mul_assoc] at h
  exact le_of_mul_le_mul_right h hn0

-- One cell width works for all distinct coordinates of the finite pattern.
private theorem exists_width_two (A : Finset ℝ) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 / 16 ∧ ∀ a ∈ A, ∀ b ∈ A, a < b → u ≤ b - a := by
  classical
  let gaps := ((A ×ˢ A).image fun p => p.2 - p.1).filter (0 < ·)
  let D := insert (1 / 16 : ℝ) gaps
  have hD : D.Nonempty := Finset.insert_nonempty _ _
  refine ⟨D.min' hD, ?_, D.min'_le _ (Finset.mem_insert_self ..), ?_⟩
  · rcases Finset.mem_insert.mp (D.min'_mem hD) with h | h
    · rw [h]; norm_num
    · exact (Finset.mem_filter.mp h).2
  · intro a ha b hb hab
    apply D.min'_le
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩, sub_pos.mpr hab⟩)

-- An expanding copy of the grid in the union of open cells would use distinct cell
-- indices for two columns and two rows.
private theorem cells_lower {X Y : Finset ℝ} (hX : X.card = 2) (hY : 2 ≤ Y.card)
    {u : ℝ} (hu : 0 < u) (hgap : ∀ a ∈ X ∪ Y, ∀ b ∈ X ∪ Y, a < b → u ≤ b - a)
    {M : ℕ} {E : Finset (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < M ∧ e.2 < M)
    (hfree : ∀ I J : Finset ℕ, I.card = 2 → J.card = 2 → ¬ I ×ˢ J ⊆ E) :
    E.card * u ^ 2 ≤ opx (M * u) ((X : Set ℝ) ×ˢ (Y : Set ℝ)) := by
  classical
  let cell (k : ℕ) := Ioo ((k : ℝ) * u) ((k + 1 : ℝ) * u)
  let box (e : ℕ × ℕ) := cell e.1 ×ˢ cell e.2
  let S := ⋃ e ∈ E, box e
  have hbox (e : ℕ × ℕ) : IsOpen (box e) := isOpen_Ioo.prod isOpen_Ioo
  have hS : IsOpen S := isOpen_biUnion fun e _ => hbox e
  have hbound {k : ℕ} (hk : k < M) : cell k ⊆ Icc 0 ((M : ℝ) * u) := by
    intro x hx
    have hk' : (k : ℝ) + 1 ≤ M := by exact_mod_cast hk
    exact ⟨(mul_nonneg (Nat.cast_nonneg k) hu.le).trans hx.1.le,
      hx.2.le.trans (mul_le_mul_of_nonneg_right hk' hu.le)⟩
  have hSn : S ⊆ Icc 0 ((M : ℝ) * u) ×ˢ Icc 0 ((M : ℝ) * u) := by
    rintro p hp
    obtain ⟨e, he, hp⟩ := mem_iUnion₂.mp hp
    exact ⟨hbound (hE e he).1 hp.1, hbound (hE e he).2 hp.2⟩
  let idx (x : ℝ) := ⌊x / u⌋₊
  have hidx {k : ℕ} {x : ℝ} (hx : x ∈ cell k) : idx x = k := by
    have h0 := (mul_nonneg (Nat.cast_nonneg k) hu.le).trans hx.1.le
    exact (Nat.floor_eq_iff (div_nonneg h0 hu.le)).mpr
      ⟨(le_div_iff₀ hu).mpr hx.1.le, (div_lt_iff₀ hu).mpr hx.2⟩
  have hdisj : (E : Set (ℕ × ℕ)).PairwiseDisjoint box := by
    intro e _ e' _ hne
    refine disjoint_left.mpr fun p hp hp' => hne ?_
    exact Prod.ext ((hidx hp.1).symm.trans (hidx hp'.1)) ((hidx hp.2).symm.trans (hidx hp'.2))
  have hvol : volume.real S = E.card * u ^ 2 := by
    have hcell (k : ℕ) : volume (cell k) = ENNReal.ofReal u := by
      change volume (Ioo _ _) = _
      rw [Real.volume_Ioo]
      congr 1
      ring
    have hvolbox (e : ℕ × ℕ) : volume (box e) = ENNReal.ofReal u ^ 2 := by
      change volume (cell e.1 ×ˢ cell e.2) = _
      rw [Measure.volume_eq_prod, Measure.prod_prod, hcell, hcell, sq]
    rw [Measure.real, measure_biUnion_finset hdisj fun e _ => (hbox e).measurableSet]
    simp [hvolbox, ENNReal.toReal_mul, ENNReal.toReal_pow, hu.le]
  have hfreeS : ¬ PointSetContainsPattern S ((X : Set ℝ) ×ˢ (Y : Set ℝ)) := by
    rintro ⟨f, g, hf, hg, himg⟩
    have hcell {x y : ℝ} (hx : x ∈ X) (hy : y ∈ Y) : (idx (f x), idx (g y)) ∈ E := by
      obtain ⟨e, he, hp⟩ := mem_iUnion₂.mp (himg (x, y) ⟨hx, hy⟩)
      rwa [hidx hp.1, hidx hp.2]
    obtain ⟨Y', hsub, hY'⟩ := Finset.exists_subset_card_eq hY
    obtain ⟨x₀, hx₀⟩ : X.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨y₀, hy₀⟩ : Y.Nonempty := Finset.card_pos.mp (by omega)
    have hcol : StrictMonoOn (idx ∘ f) (X : Set ℝ) := by
      intro x hx x' hx' hlt
      have he := hf (x', y₀) ⟨hx', hy₀⟩ (x, y₀) ⟨hx, hy₀⟩ hlt
      have hd := hgap x (Finset.mem_union_left _ hx) x' (Finset.mem_union_left _ hx') hlt
      exact Nat.floor_div_lt_floor_div_of_add_le hu (hSn (himg (x, y₀) ⟨hx, hy₀⟩)).1.1
        (by linarith)
    have hrow : StrictMonoOn (idx ∘ g) (Y' : Set ℝ) := by
      intro y hy y' hy' hlt
      have he := hg (x₀, y') ⟨hx₀, hsub hy'⟩ (x₀, y) ⟨hx₀, hsub hy⟩ hlt
      have hd := hgap y (Finset.mem_union_right _ (hsub hy)) y'
        (Finset.mem_union_right _ (hsub hy')) hlt
      exact Nat.floor_div_lt_floor_div_of_add_le hu (hSn (himg (x₀, y) ⟨hx₀, hsub hy⟩)).2.1
        (by linarith)
    apply hfree (X.image (idx ∘ f)) (Y'.image (idx ∘ g))
      ((Finset.card_image_of_injOn hcol.injOn).trans hX)
      ((Finset.card_image_of_injOn hrow.injOn).trans hY')
    rintro ⟨i, j⟩ hij
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp hij).1
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp hij).2
    exact hcell hx (hsub hy)
  exact hvol ▸ volume_real_le_opx_of_avoids hS hSn hfreeS

/-- A relation on a finite type without `2 × 2` grids gives a set of cells of the same size,
inside `{0, …, |V| - 1}²`, without `2 × 2` grids. -/
private theorem exists_cells_two {V : Type*} [Fintype V] (R : V → V → Prop)
    [DecidableRel R]
    (hR : ∀ A B : Finset V, A.card = 2 → B.card = 2 → ¬ ∀ a ∈ A, ∀ b ∈ B, R a b) :
    ∃ E : Finset (ℕ × ℕ), (∀ e ∈ E, e.1 < Fintype.card V ∧ e.2 < Fintype.card V) ∧
      E.card = (Finset.univ.filter fun ab : V × V => R ab.1 ab.2).card ∧
      ∀ I J : Finset ℕ, I.card = 2 → J.card = 2 → ¬ I ×ˢ J ⊆ E := by
  classical
  let enc : V → ℕ := fun a => (Fintype.equivFin V a : ℕ)
  have henc : Function.Injective enc := fun a b h => (Fintype.equivFin V).injective (Fin.ext h)
  let encp : V × V → ℕ × ℕ := fun ab => (enc ab.1, enc ab.2)
  have hencp : Function.Injective encp := fun x y h =>
    Prod.ext (henc (congrArg Prod.fst h)) (henc (congrArg Prod.snd h))
  refine ⟨(Finset.univ.filter fun ab : V × V => R ab.1 ab.2).image encp, ?_,
    Finset.card_image_of_injective _ hencp, ?_⟩
  · intro e he
    obtain ⟨ab, -, rfl⟩ := Finset.mem_image.1 he
    exact ⟨(Fintype.equivFin V ab.1).2, (Fintype.equivFin V ab.2).2⟩
  · intro I J hI hJ hIJ
    obtain ⟨i₁, i₂, hii, rfl⟩ := Finset.card_eq_two.1 hI
    obtain ⟨j₁, j₂, hjj, rfl⟩ := Finset.card_eq_two.1 hJ
    have mem_of : ∀ i ∈ ({i₁, i₂} : Finset ℕ), ∀ j ∈ ({j₁, j₂} : Finset ℕ),
        ∃ ab : V × V, R ab.1 ab.2 ∧ encp ab = (i, j) := by
      intro i hi j hj
      have hmem : (i, j) ∈ ({i₁, i₂} : Finset ℕ) ×ˢ ({j₁, j₂} : Finset ℕ) :=
        Finset.mem_product.mpr ⟨hi, hj⟩
      obtain ⟨ab, hab, heq⟩ := Finset.mem_image.1 (hIJ hmem)
      exact ⟨ab, (Finset.mem_filter.mp hab).2, heq⟩
    obtain ⟨ab₁₁, hR₁₁, he₁₁⟩ := mem_of i₁ (by simp) j₁ (by simp)
    obtain ⟨ab₁₂, hR₁₂, he₁₂⟩ := mem_of i₁ (by simp) j₂ (by simp)
    obtain ⟨ab₂₁, hR₂₁, he₂₁⟩ := mem_of i₂ (by simp) j₁ (by simp)
    obtain ⟨ab₂₂, hR₂₂, he₂₂⟩ := mem_of i₂ (by simp) j₂ (by simp)
    have g₁₁ : enc ab₁₁.1 = i₁ := congrArg Prod.fst he₁₁
    have g₁₂ : enc ab₁₂.1 = i₁ := congrArg Prod.fst he₁₂
    have g₂₁ : enc ab₂₁.1 = i₂ := congrArg Prod.fst he₂₁
    have h₁₁ : enc ab₁₁.2 = j₁ := congrArg Prod.snd he₁₁
    have h₁₂ : enc ab₁₂.2 = j₂ := congrArg Prod.snd he₁₂
    have h₂₁ : enc ab₂₁.2 = j₁ := congrArg Prod.snd he₂₁
    have h₂₂ : enc ab₂₂.2 = j₂ := congrArg Prod.snd he₂₂
    have a1 : ab₁₁.1 = ab₁₂.1 := henc (g₁₁.trans g₁₂.symm)
    have a2 : ab₂₁.1 = ab₂₂.1 := henc (g₂₁.trans (congrArg Prod.fst he₂₂).symm)
    have b1 : ab₁₁.2 = ab₂₁.2 := henc (h₁₁.trans h₂₁.symm)
    have b2 : ab₁₂.2 = ab₂₂.2 := henc (h₁₂.trans h₂₂.symm)
    have ha : ab₁₁.1 ≠ ab₂₁.1 := by
      intro h
      apply hii
      calc i₁ = enc ab₁₁.1 := g₁₁.symm
        _ = enc ab₂₁.1 := by rw [h]
        _ = i₂ := g₂₁
    have hb : ab₁₁.2 ≠ ab₁₂.2 := by
      intro h
      apply hjj
      calc j₁ = enc ab₁₁.2 := h₁₁.symm
        _ = enc ab₁₂.2 := by rw [h]
        _ = j₂ := h₁₂
    apply hR {ab₁₁.1, ab₂₁.1} {ab₁₁.2, ab₁₂.2}
      (Finset.card_eq_two.mpr ⟨ab₁₁.1, ab₂₁.1, ha, rfl⟩)
      (Finset.card_eq_two.mpr ⟨ab₁₁.2, ab₁₂.2, hb, rfl⟩)
    intro a haA b hbB
    simp only [Finset.mem_insert, Finset.mem_singleton] at haA hbB
    rcases haA with rfl | rfl <;> rcases hbB with rfl | rfl
    · exact hR₁₁
    · rw [a1]; exact hR₁₂
    · rw [b1]; exact hR₂₁
    · rw [a2, b2]; exact hR₂₂

/-- Points and non-vertical lines of `𝔽_p²`: two points lie on at most one common line. -/
private theorem lines_free (p : ℕ) [Fact p.Prime] :
    ∀ A B : Finset (ZMod p × ZMod p), A.card = 2 → B.card = 2 →
      ¬ ∀ a ∈ A, ∀ b ∈ B, a.2 = b.1 * a.1 + b.2 := by
  intro A B hA hB h
  obtain ⟨a₁, a₂, ha, rfl⟩ := Finset.card_eq_two.1 hA
  obtain ⟨b₁, b₂, hb, rfl⟩ := Finset.card_eq_two.1 hB
  have h₁₁ := h a₁ (by simp) b₁ (by simp)
  have h₁₂ := h a₁ (by simp) b₂ (by simp)
  have h₂₁ := h a₂ (by simp) b₁ (by simp)
  have h₂₂ := h a₂ (by simp) b₂ (by simp)
  have key : (b₁.1 - b₂.1) * (a₁.1 - a₂.1) = 0 := by
    linear_combination h₁₂ - h₁₁ - h₂₂ + h₂₁
  rcases mul_eq_zero.mp key with hcol | hrow
  · have hslope : b₁.1 = b₂.1 := sub_eq_zero.mp hcol
    rw [hslope] at h₁₁
    have hinter : b₁.2 = b₂.2 := (add_left_cancel (h₁₂.symm.trans h₁₁)).symm
    exact hb (Prod.ext hslope hinter)
  · have hfirst : a₁.1 = a₂.1 := sub_eq_zero.mp hrow
    rw [hfirst] at h₁₁
    have hsecond : a₁.2 = a₂.2 := h₁₁.trans h₂₁.symm
    exact ha (Prod.ext hfirst hsecond)

/-- The point-line incidence relation of `𝔽_p²` has at least `p³` incidences. -/
private theorem card_lines (p : ℕ) [Fact p.Prime] :
    p ^ 3 ≤ (Finset.univ.filter fun ab : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
      ab.1.2 = ab.2.1 * ab.1.1 + ab.2.2).card := by
  classical
  let φ : ZMod p × ZMod p × ZMod p → (ZMod p × ZMod p) × (ZMod p × ZMod p) :=
    fun xmb => ((xmb.1, xmb.2.1 * xmb.1 + xmb.2.2), (xmb.2.1, xmb.2.2))
  have hφ : Function.Injective φ := by
    rintro ⟨x, m, b⟩ ⟨x', m', b'⟩ h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, -⟩, rfl, rfl⟩ := h
    rfl
  have hcard : Fintype.card (ZMod p × ZMod p × ZMod p) = p ^ 3 := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card]; ring
  calc p ^ 3 = Fintype.card (ZMod p × ZMod p × ZMod p) := hcard.symm
    _ = Finset.univ.card := Finset.card_univ.symm
    _ = (Finset.univ.image φ).card := (Finset.card_image_of_injective _ hφ).symm
    _ ≤ _ := Finset.card_le_card fun ab hab => by
        obtain ⟨xmb, -, rfl⟩ := Finset.mem_image.1 hab
        simp [φ]

-- Bertrand's postulate supplies point-line incidences with between n and 16n vertices
-- on each side.
private theorem lower {X Y : Finset ℝ} (hX : X.card = 2) (hY : 2 ≤ Y.card) :
    (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => opx n ((X : Set ℝ) ×ˢ (Y : Set ℝ))) := by
  classical
  obtain ⟨u, hu, hu16, hgap⟩ := exists_width_two (X ∪ Y)
  refine Asymptotics.IsBigO.of_bound (u ^ 2)⁻¹ ?_
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn
  let s := (n : ℝ) ^ (1 / 2 : ℝ)
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hs2 : s ^ 2 = n := by
    dsimp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hs1 : 2 ≤ s :=
    le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) hs (by rw [hs2]; norm_num; exact hn)
  obtain ⟨p, hp, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈s⌉₊
    (Nat.ceil_pos.2 (by linarith)).ne'
  have := Fact.mk hp
  have hps : s ≤ p := (Nat.le_ceil s).trans (by exact_mod_cast hmp.le)
  have hp4 : (p : ℝ) ≤ 4 * s := by
    have h : (p : ℝ) ≤ 2 * ⌈s⌉₊ := by exact_mod_cast hp2m
    linarith [Nat.ceil_lt_add_one hs]
  obtain ⟨E, hE, hEcard, hEfree⟩ := exists_cells_two (V := ZMod p × ZMod p)
    (fun a b => a.2 = b.1 * a.1 + b.2) (lines_free p)
  have hcardV : Fintype.card (ZMod p × ZMod p) = p ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]; ring
  rw [hcardV] at hE
  have hfit : ((p ^ 2 : ℕ) : ℝ) * u ≤ n := by
    push_cast
    calc (p : ℝ) ^ 2 * u ≤ (4 * s) ^ 2 * (1 / 16) := by gcongr
      _ = (n : ℝ) := by rw [← hs2]; ring
  have harea := (cells_lower hX hY hu hgap hE hEfree).trans (opx_mono_left _ hfit)
  have hcount : (p : ℝ) ^ 3 ≤ E.card := by
    rw [hEcard]
    have h := card_lines p
    calc (p : ℝ) ^ 3 = ((p ^ 3 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ _ := by exact_mod_cast h
  have hpow : (n : ℝ) ^ (3 / 2 : ℝ) = s ^ 3 := by
    dsimp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hcard : s ^ 3 ≤ E.card := (by gcongr : s ^ 3 ≤ (p : ℝ) ^ 3).trans hcount
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (opx_nonneg _ _), hpow,
    inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hu)]
  exact (mul_le_mul_of_nonneg_right hcard (sq_nonneg u)).trans harea

end opx_grid_two_columns_isTheta

/-- **Continuous Turán number of a grid with two columns.** Let $X$ and $Y$ be finite sets of real
numbers with $|X| = 2$ and $|Y| \ge 2$, and let $P = X \times Y$ be the grid with $2$ columns and
$|Y|$ rows. Then $\operatorname{opx}(n, P) = \Theta(n^{3/2})$ as the natural number $n$ tends to
infinity.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Corollary 3.7
(`integers-2024-A1-cor-3-7`), first sentence. -/
public theorem opx_grid_two_columns_isTheta {X Y : Finset ℝ} (hX : X.card = 2)
    (hY : 2 ≤ Y.card) :
    (fun n : ℕ => opx n ((X : Set ℝ) ×ˢ (Y : Set ℝ))) =Θ[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ))
    := ⟨opx_grid_two_columns_isTheta.upper hX, opx_grid_two_columns_isTheta.lower hX hY⟩

end MetaMathlibExt

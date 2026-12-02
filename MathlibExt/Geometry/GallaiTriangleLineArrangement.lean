/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Line arrangements without Gallai triangles

Following J. García Escudero, [*Gallai triangles in configurations of lines in the projective
plane*](https://doi.org/10.1016/j.crma.2016.03.003), Lemma 1 and Theorem 1 (pp. 552–554),
we use a coset of the complex roots of unity to parametrize real affine lines. A point lies on
a line precisely when its parameter is a root of a cubic. An ordinary intersection forces one
parameter to be the inverse square of the other. The choice of coset rules out a three-cycle.
-/

@[expose] public section

namespace MathlibExt.Geometry.GallaiTriangleLineArrangementErdosProblem209Wanted

/-- `L` is a line: an affine subspace of `ℝ²` with one-dimensional direction. -/
def IsLine (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  Module.finrank ℝ L.direction = 1

open Classical in
/-- The number of lines of `A` through `p`. -/
noncomputable def lineMultiplicity (A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (p : EuclideanSpace ℝ (Fin 2)) : ℕ :=
  (A.filter (fun L => p ∈ L)).card

/-- `A` has a Gallai triangle: three distinct lines of `A` meeting pairwise in three distinct
points, each of which lies on exactly two lines of `A`. -/
def HasGallaiTriangle (A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) : Prop :=
  ∃ L₁ ∈ A, ∃ L₂ ∈ A, ∃ L₃ ∈ A, L₁ ≠ L₂ ∧ L₂ ≠ L₃ ∧ L₁ ≠ L₃ ∧
    ∃ p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2), p₁ ≠ p₂ ∧ p₂ ≠ p₃ ∧ p₁ ≠ p₃ ∧
      p₁ ∈ L₂ ∧ p₁ ∈ L₃ ∧ p₂ ∈ L₁ ∧ p₂ ∈ L₃ ∧ p₃ ∈ L₁ ∧ p₃ ∈ L₂ ∧
      lineMultiplicity A p₁ = 2 ∧ lineMultiplicity A p₂ = 2 ∧ lineMultiplicity A p₃ = 2

/-- Erdős Problem 209, stated for some `d ≥ 4`: every family of `d` pairwise non-parallel lines in
`ℝ²` with no point on four or more of them has a Gallai triangle. -/
def lineArrangementHasGallaiTriangle : Prop :=
  ∃ d : ℕ, 4 ≤ d ∧ ∀ A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))), A.card = d →
    (∀ L ∈ A, IsLine L) → (∀ L₁ ∈ A, ∀ L₂ ∈ A, L₁ ≠ L₂ → ¬ L₁.Parallel L₂) →
    (∀ p, lineMultiplicity A p ≤ 3) → HasGallaiTriangle A

open Complex Polynomial
open scoped ComplexConjugate

-- The twist is needed precisely when the untwisted coset contains primitive ninth roots.
private noncomputable def twist (d : ℕ) : ℂ :=
  if 9 ∣ d then exp (2 * Real.pi * I / 3) else 1

private lemma twist_cube (d : ℕ) : twist d ^ 3 = 1 := by
  unfold twist
  split
  · exact (Complex.isPrimitiveRoot_exp 3 (by decide)).pow_eq_one
  · exact one_pow _

private lemma twist_ne_zero (d : ℕ) : twist d ≠ 0 := by
  intro h
  simpa [h] using twist_cube d

private noncomputable def labels (d : ℕ) := nthRootsFinset d (twist d)

private lemma card_labels {d : ℕ} (hd : 0 < d) : (labels d).card = d := by
  classical
  have h := Complex.isPrimitiveRoot_exp d hd.ne'
  rw [labels, nthRootsFinset_def,
    Multiset.toFinset_card_of_nodup (h.nthRoots_nodup (twist_ne_zero d)), h.card_nthRoots,
    ite_eq_left (IsAlgClosed.exists_pow_nat_eq _ hd)]

private lemma norm_label {d : ℕ} (hd : 0 < d) {r : ℂ} (hr : r ∈ labels d) : ‖r‖ = 1 := by
  apply Complex.norm_eq_one_of_pow_eq_one (n := d * 3) _ (by positivity)
  rw [pow_mul, (mem_nthRootsFinset hd _).mp hr, twist_cube]

private lemma third_mem {d : ℕ} (hd : 0 < d) {r s : ℂ} (hr : r ∈ labels d)
    (hs : s ∈ labels d) : (r * s)⁻¹ ∈ labels d := by
  apply (mem_nthRootsFinset hd _).mpr
  rw [inv_pow, mul_pow, (mem_nthRootsFinset hd _).mp hr, (mem_nthRootsFinset hd _).mp hs]
  field_simp [twist_ne_zero]
  linear_combination -twist_cube d

private lemma ninth_root_fixed {d : ℕ} (hd : 0 < d) {r : ℂ} (hr : r ∈ labels d)
    (h9 : r ^ 9 = 1) : r ^ 3 = 1 := by
  have h := (mem_nthRootsFinset hd _).mp hr
  by_cases hdiv : 9 ∣ d
  · have h1 : r ^ d = 1 := by
      obtain ⟨k, hk⟩ := hdiv
      rw [hk, pow_mul, h9, one_pow]
    rw [twist, ite_eq_left hdiv, h1] at h
    exact False.elim ((Complex.isPrimitiveRoot_exp 3 (by decide)).ne_one (by decide) h.symm)
  · rw [twist, ite_eq_right hdiv] at h
    have horder := orderOf_dvd_of_pow_eq_one h9
    obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3) (m := 2)).mp horder
    apply orderOf_dvd_iff_pow_eq_one.mp
    have hrd := orderOf_dvd_of_pow_eq_one h
    rw [e] at hrd ⊢
    interval_cases k <;> norm_num at *
    exact hdiv hrd

private noncomputable def nextLabel (r : ℂ) : ℂ := (r ^ 2)⁻¹

private lemma no_cycle {d : ℕ} (hd : 0 < d) {r : ℂ} (hr : r ∈ labels d)
    (hcycle : nextLabel (nextLabel (nextLabel r)) = r) : nextLabel r = r := by
  have hr0 : r ≠ 0 := by intro e; simpa [e] using norm_label hd hr
  have h9 : r ^ 9 = 1 := by
    simp only [nextLabel, ← inv_pow, inv_inv, ← pow_mul] at hcycle
    change (r⁻¹) ^ 8 = r at hcycle
    rw [inv_pow, inv_eq_one_div] at hcycle
    field_simp [hr0] at hcycle
    linear_combination -hcycle
  have h3 := ninth_root_fixed hd hr h9
  unfold nextLabel
  field_simp [hr0]
  linear_combination -h3

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev planeEquiv := Complex.orthonormalBasisOneI.repr

private noncomputable def rootDir (r : ℂ) : ℂ :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq r (by decide : 0 < 2))

private lemma sq_rootDir (r : ℂ) : rootDir r ^ 2 = r :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq r (by decide : 0 < 2))

private lemma norm_rootDir {r : ℂ} (hu : ‖r‖ = 1) : ‖rootDir r‖ = 1 := by
  have h := congrArg norm (sq_rootDir r)
  rw [norm_pow, hu] at h
  nlinarith [norm_nonneg (rootDir r)]

private noncomputable def planeLine (r : ℂ) : AffineSubspace ℝ Plane :=
  AffineSubspace.mk' (planeEquiv r⁻¹) (ℝ ∙ planeEquiv (rootDir r))

private lemma rootDir_ne {r : ℂ} (hr : ‖r‖ = 1) : rootDir r ≠ 0 := by
  intro h; simpa [h] using norm_rootDir hr

private lemma line_rank {r : ℂ} (hr : ‖r‖ = 1) : IsLine (planeLine r) := by
  rw [IsLine, planeLine, AffineSubspace.direction_mk']
  exact finrank_span_singleton (by simpa using rootDir_ne hr)

private lemma rootDir_fixed {r : ℂ} (hr : ‖r‖ = 1) : rootDir r = r * conj (rootDir r) := by
  rw [← Complex.inv_eq_conj (norm_rootDir hr)]
  field_simp [rootDir_ne hr]
  linear_combination sq_rootDir r

private lemma in_direction {r v : ℂ} (hr : ‖r‖ = 1) :
    planeEquiv v ∈ (ℝ ∙ planeEquiv (rootDir r)) ↔ v = r * conj v := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, ha⟩
    have e : a • rootDir r = v :=
      planeEquiv.injective ((planeEquiv.map_smul a (rootDir r)).trans ha)
    rw [← e, Complex.real_smul, map_mul, Complex.conj_ofReal]
    linear_combination (a : ℂ) * rootDir_fixed hr
  · intro h
    have hreal : conj (v / rootDir r) = v / rootDir r := by
      rw [map_div₀, ← Complex.inv_eq_conj (norm_rootDir hr)]
      field_simp [rootDir_ne hr]
      linear_combination (conj v) * sq_rootDir r - h
    obtain ⟨a, ha⟩ := Complex.conj_eq_iff_real.mp hreal
    refine ⟨a, ?_⟩
    rw [← map_smul, Complex.real_smul, ← ha, div_mul_cancel₀ _ (rootDir_ne hr)]

private lemma norm_one_ne {r : ℂ} (hr : ‖r‖ = 1) : r ≠ 0 := by
  intro h; simp [h] at hr

private lemma mem_line_iff {r : ℂ} (hr : ‖r‖ = 1) (z : ℂ) :
    planeEquiv z ∈ planeLine r ↔ z - r * conj z = r⁻¹ - r ^ 2 := by
  change planeEquiv z - planeEquiv r⁻¹ ∈ (ℝ ∙ planeEquiv (rootDir r)) ↔ _
  rw [← map_sub, in_direction hr, map_sub, map_inv₀, ← Complex.inv_eq_conj hr, inv_inv]
  constructor <;> intro h <;> linear_combination h

private lemma parameter_eq_of_parallel {r s : ℂ} (hr : ‖r‖ = 1) (hs : ‖s‖ = 1)
    (h : (planeLine r).Parallel (planeLine s)) : r = s := by
  have he := h.direction_eq
  simp only [planeLine, AffineSubspace.direction_mk'] at he
  have hm : planeEquiv (rootDir r) ∈ (ℝ ∙ planeEquiv (rootDir s)) :=
    he ▸ Submodule.mem_span_singleton_self _
  have e := (in_direction hs).mp hm
  apply mul_right_cancel₀ (show conj (rootDir r) ≠ 0 by simp [rootDir_ne hr])
  exact (rootDir_fixed hr).symm.trans e

-- Subtracting the two line equations fixes the conjugate of their common point.
private lemma intersection_sum {r s z : ℂ} (hr : ‖r‖ = 1) (hs : ‖s‖ = 1) (hrs : r ≠ s)
    (h₁ : planeEquiv z ∈ planeLine r) (h₂ : planeEquiv z ∈ planeLine s) :
    conj z = r + s + (r * s)⁻¹ := by
  have e₁ := (mem_line_iff hr z).mp h₁
  have e₂ := (mem_line_iff hs z).mp h₂
  apply mul_left_cancel₀ (sub_ne_zero.mpr hrs : r - s ≠ 0)
  have hinv : (r - s) * (r * s)⁻¹ = s⁻¹ - r⁻¹ := by
    field_simp [norm_one_ne hr, norm_one_ne hs]
  rw [mul_add, hinv]
  linear_combination e₂ - e₁

private lemma intersection_value {r s z : ℂ} (hr : ‖r‖ = 1) (hs : ‖s‖ = 1) (hrs : r ≠ s)
    (h₁ : planeEquiv z ∈ planeLine r) (h₂ : planeEquiv z ∈ planeLine s) :
    z = r⁻¹ + s⁻¹ + r * s := by
  have e := congrArg (conj : ℂ → ℂ) (intersection_sum hr hs hrs h₁ h₂)
  simpa only [RingHomCompTriple.comp_apply, RingHom.id_apply, map_add, map_inv₀, map_mul,
    ← Complex.inv_eq_conj hr, ← Complex.inv_eq_conj hs, ← mul_inv, inv_inv] using e

-- At the intersection of r and s, the only possible labels are r, s and (rs)⁻¹.
private lemma incident_iff {r s t z : ℂ} (hr : ‖r‖ = 1) (hs : ‖s‖ = 1) (ht : ‖t‖ = 1)
    (hrs : r ≠ s) (h₁ : planeEquiv z ∈ planeLine r) (h₂ : planeEquiv z ∈ planeLine s) :
    planeEquiv z ∈ planeLine t ↔ t = r ∨ t = s ∨ t = (r * s)⁻¹ := by
  have cubic : planeEquiv z ∈ planeLine t ↔
      t ^ 3 - conj z * t ^ 2 + z * t - 1 = 0 := by
    rw [mem_line_iff ht]
    field_simp [norm_one_ne ht]
    constructor <;> intro h <;> linear_combination h
  have factor : t ^ 3 - conj z * t ^ 2 + z * t - 1 =
      (t - r) * (t - s) * (t - (r * s)⁻¹) := by
    rw [intersection_sum hr hs hrs h₁ h₂, intersection_value hr hs hrs h₁ h₂]
    field_simp [norm_one_ne hr, norm_one_ne hs]
    ring
  rw [cubic, factor]
  simp only [mul_eq_zero, sub_eq_zero, or_assoc]

open Classical in
private noncomputable def arrangement (d : ℕ) := (labels d).image planeLine

private lemma label_inj {d : ℕ} (hd : 0 < d) : Set.InjOn planeLine (labels d : Set ℂ) := by
  intro r hr s hs e
  apply parameter_eq_of_parallel (norm_label hd hr) (norm_label hd hs)
  rw [e]

private lemma multiplicity_bound {d : ℕ} (hd : 0 < d) (p : Plane) :
    lineMultiplicity (arrangement d) p ≤ 3 := by
  classical
  let F := ((arrangement d).filter (fun L ↦ p ∈ L))
  change F.card ≤ 3
  by_contra! h
  obtain ⟨L, hL, M, hM, _, _, hLM, -, -⟩ := Finset.two_lt_card.mp (by omega : 2 < F.card)
  obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
  obtain ⟨hMA, hpM⟩ := Finset.mem_filter.mp hM
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hLA
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hMA
  let z := planeEquiv.symm p
  have ez : planeEquiv z = p := planeEquiv.apply_symm_apply p
  rw [← ez] at hpL hpM
  have sub : F ⊆ {planeLine r, planeLine s, planeLine (r * s)⁻¹} := by
    intro N hN
    obtain ⟨hNA, hpN⟩ := Finset.mem_filter.mp hN
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hNA
    rw [← ez] at hpN
    rcases (incident_iff (norm_label hd hr) (norm_label hd hs) (norm_label hd ht)
      (fun e ↦ hLM (congrArg planeLine e)) hpL hpM).mp hpN with e | e | e <;> simp [e]
  exact (not_lt_of_ge ((Finset.card_le_card sub).trans Finset.card_le_three)) h

private lemma ordinary_pair {d : ℕ} (hd : 0 < d) {r s : ℂ} (hr : r ∈ labels d)
    (hs : s ∈ labels d) (hrs : r ≠ s) {p : Plane} (hp₁ : p ∈ planeLine r)
    (hp₂ : p ∈ planeLine s) (hc : lineMultiplicity (arrangement d) p = 2) :
    nextLabel r = s ∨ nextLabel s = r := by
  classical
  let t := (r * s)⁻¹
  have ht : t ∈ labels d := third_mem hd hr hs
  have hpr := norm_one_ne (norm_label hd hr)
  have hps := norm_one_ne (norm_label hd hs)
  have htL : p ∈ planeLine t := by
    rw [← planeEquiv.apply_symm_apply p] at hp₁ hp₂ ⊢
    exact (incident_iff (norm_label hd hr) (norm_label hd hs) (norm_label hd ht) hrs hp₁ hp₂).mpr
      (Or.inr (Or.inr rfl))
  have he : t = r ∨ t = s := by
    by_contra! hn
    let F := (arrangement d).filter (fun L ↦ p ∈ L)
    have memF {a : ℂ} (ha : a ∈ labels d) (hpa : p ∈ planeLine a) : planeLine a ∈ F :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem planeLine ha, hpa⟩
    have hlt : 2 < F.card := Finset.two_lt_card.mpr
      ⟨_, memF hr hp₁, _, memF hs hp₂, _, memF ht htL,
       fun e ↦ hrs (label_inj hd hr hs e), fun e ↦ hn.1 (label_inj hd ht hr e.symm),
       fun e ↦ hn.2 (label_inj hd ht hs e.symm)⟩
    exact (not_lt_of_ge hc.le) hlt
  change (r * s)⁻¹ = r ∨ (r * s)⁻¹ = s at he
  rcases he with e | e
  · left; unfold nextLabel; field_simp [hpr, hps] at e ⊢; linear_combination e
  · right; unfold nextLabel; field_simp [hpr, hps] at e ⊢; linear_combination e

private theorem no_gallai {d : ℕ} (hd : 0 < d) : ¬ HasGallaiTriangle (arrangement d) := by
  classical
  rintro ⟨L, hL, M, hM, N, hN, hLM, hMN, hLN, p, q, v, -, -, -, hpM, hpN, hqL, hqN,
    hvL, hvM, hcp, hcq, hcv⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hL
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hM
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hN
  have hab : a ≠ b := fun e ↦ hLM (congrArg planeLine e)
  have hbc : b ≠ c := fun e ↦ hMN (congrArg planeLine e)
  have hac : a ≠ c := fun e ↦ hLN (congrArg planeLine e)
  have ab := ordinary_pair hd ha hb hab hvL hvM hcv
  have bc := ordinary_pair hd hb hc hbc hpM hpN hcp
  have ca := ordinary_pair hd hc ha hac.symm hqN hqL hcq
  have cycle (x y z : ℂ) (hx : x ∈ labels d) (hxy : x ≠ y) (e : nextLabel x = y)
      (f : nextLabel y = z) (g : nextLabel z = x) : False := by
    have h3 : nextLabel (nextLabel (nextLabel x)) = x := by rw [e, f, g]
    exact hxy ((no_cycle hd hx h3).symm.trans e)
  rcases ab with ab | ba <;> rcases bc with bc | cb <;> rcases ca with ca | ac
  · exact cycle a b c ha hab ab bc ca
  · exact hbc (ab.symm.trans ac)
  · exact hab (ca.symm.trans cb)
  · exact hbc (ab.symm.trans ac)
  · exact hac (ba.symm.trans bc)
  · exact hac (ba.symm.trans bc)
  · exact hab (ca.symm.trans cb)
  · exact cycle a c b ha hac ac cb ba

/--
Resolved false: Füredi and Palásti constructed, for `d ≥ 4` not divisible by `9`, arrangements of
`d` lines with no point on four lines and no Gallai triangle. Escudero's configurations of `d` lines
in the plane, any two of which meet and no four of which are concurrent (Lemma 1), have no Gallai
triangle (Theorem 1), which answers the question negatively for every `d ≥ 4`; erdosproblems.com/209
lists the problem as disproved. Source: T. F. Bloom, Erdős Problems, Problem #209,
https://www.erdosproblems.com/209 (status DISPROVED (LEAN)); resolution: Z. Füredi and I. Palásti,
Arrangements of lines with a large number of triangles, Proc. Amer. Math. Soc. 92 (1984), 561-566 (d
not divisible by 9); J. García Escudero, Gallai triangles in configurations of lines in the
projective plane, C. R. Math. Acad. Sci. Paris 354 (2016), 551-554 (all d ≥ 4), Lemma 1 and Theorem
1: for each d ≥ 4, configurations of d lines in the plane, any two meeting, with no vertex on more
than three lines and no Gallai triangle; erdosproblems.com/209: false when 9 ∤ d (Füredi-Palásti)
and for all d ≥ 4 (Escudero), https://doi.org/10.1016/j.crma.2016.03.003.
-/
theorem lineArrangementHasGallaiTriangle_refuted : ¬ lineArrangementHasGallaiTriangle := by
  classical
  rintro ⟨d, hd, hall⟩
  have hd₀ : 0 < d := by omega
  apply no_gallai hd₀
  apply hall (arrangement d)
  · rw [arrangement, (Finset.card_image_iff.mpr (label_inj hd₀)), card_labels hd₀]
  · intro L hL
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hL
    exact line_rank (norm_label hd₀ hr)
  · intro L hL M hM hne hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hM
    exact hne (congrArg planeLine (parameter_eq_of_parallel (norm_label hd₀ hr)
      (norm_label hd₀ hs) hp))
  · exact multiplicity_bound hd₀

end MathlibExt.Geometry.GallaiTriangleLineArrangementErdosProblem209Wanted

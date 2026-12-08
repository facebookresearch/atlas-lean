/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.Crystallography.MillerIndices
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-!
# Equivalence of the Laue condition and Bragg's law

For elastic scattering by a Bravais lattice, the change of wavevector is a
reciprocal-lattice vector exactly when it is normal to a family of lattice planes and the
glancing angle satisfies Bragg's law for that family's spacing and a positive integer order.
The normal bisects the incident and scattered directions and reflects one to the other.

## Main results

- `WantedExt.Physics.laue_iff_bragg` : the Laue condition is equivalent to Bragg's law for a
  primitive Miller index and a positive reflection order, with the bisection, reflection and
  spacing consequences.

## References

* W. H. Bragg and W. L. Bragg, *The reflection of X-rays by crystals*, Proceedings of the
  Royal Society of London A 88(605), 428–438 (1913), https://doi.org/10.1098/rspa.1913.0040.
* TU Delft, *Open Solid State Notes*, “X-ray diffraction”, “The Laue condition” and the derivation
  of Bragg's law, https://solidstate.quantumtinkerer.tudelft.nl/10_xray/.
-/

namespace PhyslibExt.Physics

open Real InnerProductGeometry

private lemma reciprocalVector_ne_zero_of_ne_zero (Λ : Crystallography.BravaisLattice)
    (h : Fin 3 → ℤ) (h0 : h ≠ 0) : Λ.reciprocalVector h ≠ 0 := by
  intro hcon
  apply h0
  have h0' : Λ.reciprocalVector h = Λ.reciprocalVector 0 := by
    rw [hcon, Crystallography.BravaisLattice.reciprocalVector_zero]
  exact Crystallography.BravaisLattice.reciprocalVector_injective Λ h0'

open scoped RealInnerProductSpace in
private lemma norm_sub_eq_of_angle {θ : ℝ} {k k' : EuclideanSpace ℝ (Fin 3)}
    (hk : ‖k‖ = ‖k'‖) (hθ : 2 * θ ∈ Set.Ioc 0 π) (hangle : angle k k' = 2 * θ) :
    ‖k' - k‖ = 2 * ‖k‖ * sin θ := by
  obtain ⟨hlo, hhi⟩ := hθ
  have hθpos : 0 < θ := by linarith
  have hθlt : θ < π := by
    have hpi : 0 < π := pi_pos
    linarith
  have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθpos hθlt
  have hcos : cos (angle k k') * (‖k‖ * ‖k'‖) = ⟪k, k'⟫ :=
    cos_angle_mul_norm_mul_norm k k'
  rw [hangle, ← hk] at hcos
  have hinner : ⟪k, k'⟫ = cos (2 * θ) * (‖k‖ * ‖k‖) := hcos.symm
  have hnorm : ‖k' - k‖ ^ 2 = ‖k'‖ ^ 2 - 2 * ⟪k', k⟫ + ‖k‖ ^ 2 :=
    norm_sub_sq_real k' k
  have hcomm : ⟪k', k⟫ = ⟪k, k'⟫ := real_inner_comm k k'
  rw [← hk, hcomm, hinner] at hnorm
  have hcos2 : cos (2 * θ) = 1 - 2 * sin θ ^ 2 := cos_two_mul_eq_one_sub θ
  rw [hcos2] at hnorm
  have hsq : ‖k' - k‖ ^ 2 = (2 * ‖k‖ * sin θ) ^ 2 := by
    rw [hnorm]
    ring
  have hn : 0 ≤ ‖k' - k‖ := norm_nonneg _
  have hr : 0 ≤ 2 * ‖k‖ * sin θ := by positivity
  exact (sq_eq_sq₀ hn hr).mp hsq

open scoped RealInnerProductSpace in
private lemma inner_sub_add_eq_zero {k k' : EuclideanSpace ℝ (Fin 3)}
    (hkk : ‖k‖ = ‖k'‖) : ⟪k' - k, k + k'⟫ = 0 := by
  have hexpand : ⟪k' - k, k + k'⟫ = ⟪k', k'⟫ - ⟪k, k⟫ := by
    rw [inner_sub_left, inner_add_right, inner_add_right]
    rw [real_inner_comm k k']
    ring
  rw [hexpand, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hkk, sub_self]

private lemma factor_of_ne_zero (h : Fin 3 → ℤ) (h0 : h ≠ 0) :
    ∃ (h₀ : Fin 3 → ℤ) (n : ℤ), Finset.univ.gcd h₀ = 1 ∧ 1 ≤ n ∧ h = n • h₀ := by
  have hne_univ : (Finset.univ : Finset (Fin 3)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨g, hg_eq, hg_gcd⟩ := Finset.extract_gcd h hne_univ
  refine ⟨g, Finset.univ.gcd h, hg_gcd, ?_, ?_⟩
  · have hn0 : 0 ≤ Finset.univ.gcd h := Finset.Int.finsetGcd_nonneg
    have hex : ∃ x ∈ (Finset.univ : Finset (Fin 3)), h x ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp h0
      exact ⟨i, Finset.mem_univ i, by simpa using hi⟩
    have hne_n : Finset.univ.gcd h ≠ 0 := Finset.gcd_ne_zero_iff.mpr hex
    have hpos : 0 < Finset.univ.gcd h := lt_of_le_of_ne hn0 (Ne.symm hne_n)
    have h1 := Int.add_one_le_of_lt hpos
    simpa using h1
  · funext i
    have hi := hg_eq i (Finset.mem_univ i)
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith [hi]
private lemma nonzero_of_gcd_eq_one (h₀ : Fin 3 → ℤ) (hgcd : Finset.univ.gcd h₀ = 1) :
    h₀ ≠ 0 := by
  intro hcon
  have hzero : Finset.univ.gcd h₀ = 0 := by
    rw [Finset.gcd_eq_zero_iff]
    intro x _
    rw [hcon]
    rfl
  rw [hgcd] at hzero
  exact one_ne_zero hzero
private lemma smul_ne_zero_of_ne_zero (n : ℤ) (h₀ : Fin 3 → ℤ) (hn : n ≠ 0)
    (h0 : h₀ ≠ 0) : n • h₀ ≠ 0 := by
  intro hcon
  apply h0
  funext i
  have hi := congrFun hcon i
  simp only [Pi.smul_apply, Pi.zero_apply] at hi
  rw [smul_eq_mul] at hi
  have hmul : n * h₀ i = 0 := hi
  have hcases := mul_eq_zero.mp hmul
  cases hcases with
  | inl hln => exact absurd hln hn
  | inr hrn => exact hrn
open scoped RealInnerProductSpace in
private lemma midpoint_algebra {k k' : EuclideanSpace ℝ (Fin 3)} (c : ℝ)
    (G : EuclideanSpace ℝ (Fin 3)) (hsub : k' - k = c • G) :
    k - (2⁻¹ : ℝ) • (k + k') = (-(2⁻¹) * c) • G := by
  have h2 : (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1 := by
    field_simp
    ring
  have h1k : k = (2⁻¹ : ℝ) • k + (2⁻¹ : ℝ) • k := by
    have h1 : (1 : ℝ) • k = k := one_smul ℝ k
    have h2' : ((2⁻¹ : ℝ) + (2⁻¹ : ℝ)) • k = (1 : ℝ) • k := by rw [h2]
    rw [add_smul] at h2'
    rw [h1] at h2'
    exact h2'.symm
  have hmid : k - (2⁻¹ : ℝ) • (k + k') = (2⁻¹ : ℝ) • k - (2⁻¹ : ℝ) • k' := by
    nth_rewrite 1 [h1k]
    rw [smul_add]
    abel
  rw [hmid, ← smul_sub]
  have hkk : k - k' = -(k' - k) := by abel
  rw [hkk, hsub, smul_neg, ← smul_smul, ← neg_smul]
open scoped RealInnerProductSpace in
private lemma reflection_eq_of_sub_smul {k k' G : EuclideanSpace ℝ (Fin 3)} {c : ℝ}
    (hc : 0 < c) (hsub : k' - k = c • G) (hkk : ‖k‖ = ‖k'‖) :
    (ℝ ∙ G)ᗮ.reflection k = k' := by
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hinner0 : ⟪k' - k, k + k'⟫ = 0 := inner_sub_add_eq_zero hkk
  rw [hsub, real_inner_smul_left] at hinner0
  have hGkk : ⟪G, k + k'⟫ = 0 := by
    have hcases := mul_eq_zero.mp hinner0
    cases hcases with
    | inl hlc => exact absurd hlc hc0
    | inr hrc => exact hrc
  have hm_mem : (2⁻¹ : ℝ) • (k + k') ∈ (ℝ ∙ G)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    rw [real_inner_smul_right, hGkk, mul_zero]
  have hmid_alg : k - (2⁻¹ : ℝ) • (k + k') = (-(2⁻¹) * c) • G :=
    midpoint_algebra c G hsub
  have hproj : (ℝ ∙ G)ᗮ.starProjection k = (2⁻¹ : ℝ) • (k + k') := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hm_mem
    intro w hw
    have hGw : ⟪G, w⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw
    have hkm : k - (2⁻¹ : ℝ) • (k + k') = (-(2⁻¹) * c) • G := hmid_alg
    rw [hkm, real_inner_smul_left, hGw, mul_zero]
  have hrefl : (ℝ ∙ G)ᗮ.reflection k = 2 • (2⁻¹ : ℝ) • (k + k') - k := by
    rw [Submodule.reflection_apply, hproj]
  rw [hrefl]
  have h2inv : (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1 := by
    field_simp
    ring
  have h2smul : 2 • (2⁻¹ : ℝ) • (k + k') = k + k' := by
    rw [two_smul, ← add_smul, h2inv, one_smul]
  rw [h2smul]
  abel
open scoped RealInnerProductSpace in
private lemma angle_sub_right_eq {θ : ℝ} {k k' : EuclideanSpace ℝ (Fin 3)}
    (hk : ‖k‖ = ‖k'‖) (hkpos : 0 < ‖k‖) (hθ : 2 * θ ∈ Set.Ioc 0 π)
    (hangle : angle k k' = 2 * θ) (hne : k' ≠ k) :
    angle (k' - k) k' = π / 2 - θ := by
  obtain ⟨hlo, hhi⟩ := hθ
  have hθpos : 0 < θ := by linarith
  have hpi : 0 < π := pi_pos
  have hθlt : θ < π := by linarith
  have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθpos hθlt
  have hk0 : ‖k‖ ≠ 0 := ne_of_gt hkpos
  have hk'pos : 0 < ‖k'‖ := by rw [← hk]; exact hkpos
  have hsub0 : k' - k ≠ 0 := sub_ne_zero.mpr hne
  have hcos : cos (angle k k') * (‖k‖ * ‖k'‖) = ⟪k, k'⟫ :=
    cos_angle_mul_norm_mul_norm k k'
  rw [hangle, ← hk] at hcos
  have hinner : ⟪k, k'⟫ = cos (2 * θ) * (‖k‖ * ‖k‖) := hcos.symm
  have hcos2 : cos (2 * θ) = 1 - 2 * sin θ ^ 2 := cos_two_mul_eq_one_sub θ
  have hnorm_sub : ‖k' - k‖ = 2 * ‖k‖ * sin θ := by
    have hnorm : ‖k' - k‖ ^ 2 = ‖k'‖ ^ 2 - 2 * ⟪k', k⟫ + ‖k‖ ^ 2 :=
      norm_sub_sq_real k' k
    have hcomm : ⟪k', k⟫ = ⟪k, k'⟫ := real_inner_comm k k'
    rw [← hk, hcomm, hinner] at hnorm
    rw [hcos2] at hnorm
    have hsq : ‖k' - k‖ ^ 2 = (2 * ‖k‖ * sin θ) ^ 2 := by
      rw [hnorm]
      ring
    have hn : 0 ≤ ‖k' - k‖ := norm_nonneg _
    have hr : 0 ≤ 2 * ‖k‖ * sin θ := by positivity
    exact (sq_eq_sq₀ hn hr).mp hsq
  have hnum : ⟪k' - k, k'⟫ = 2 * ‖k‖ ^ 2 * sin θ ^ 2 := by
    have hexpand : ⟪k' - k, k'⟫ = ⟪k', k'⟫ - ⟪k, k'⟫ := by
      rw [inner_sub_left]
    rw [hexpand, real_inner_self_eq_norm_sq, hinner, hcos2]
    rw [← hk]
    ring
  have hden : ‖k' - k‖ * ‖k'‖ = 2 * ‖k‖ ^ 2 * sin θ := by
    rw [hnorm_sub, ← hk]
    ring
  have hcos_eq : cos (angle (k' - k) k') = sin θ := by
    rw [cos_angle, hnum, hden]
    field_simp
  have hcos_target : cos (π / 2 - θ) = sin θ := cos_pi_div_two_sub θ
  have hmem1 : angle (k' - k) k' ∈ Set.Icc 0 π := ⟨angle_nonneg _ _, angle_le_pi _ _⟩
  have hmem2 : π / 2 - θ ∈ Set.Icc 0 π := by
    constructor
    · have hθle : θ ≤ π / 2 := by linarith
      linarith
    · have hθge : 0 < θ := hθpos
      linarith [hpi]
  have heq := (Real.injOn_cos.eq_iff hmem1 hmem2).mp (by rw [hcos_eq, hcos_target])
  exact heq
open scoped RealInnerProductSpace in
private lemma angle_neg_left_eq {θ : ℝ} {k k' : EuclideanSpace ℝ (Fin 3)}
    (hk : ‖k‖ = ‖k'‖) (hkpos : 0 < ‖k‖) (hθ : 2 * θ ∈ Set.Ioc 0 π)
    (hangle : angle k k' = 2 * θ) (hne : k' ≠ k) :
    angle (-k) (k' - k) = π / 2 - θ := by
  obtain ⟨hlo, hhi⟩ := hθ
  have hθpos : 0 < θ := by linarith
  have hpi : 0 < π := pi_pos
  have hθlt : θ < π := by linarith
  have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθpos hθlt
  have hk0 : ‖k‖ ≠ 0 := ne_of_gt hkpos
  have hsub0 : k' - k ≠ 0 := sub_ne_zero.mpr hne
  have hcos : cos (angle k k') * (‖k‖ * ‖k'‖) = ⟪k, k'⟫ :=
    cos_angle_mul_norm_mul_norm k k'
  rw [hangle, ← hk] at hcos
  have hinner : ⟪k, k'⟫ = cos (2 * θ) * (‖k‖ * ‖k‖) := hcos.symm
  have hcos2 : cos (2 * θ) = 1 - 2 * sin θ ^ 2 := cos_two_mul_eq_one_sub θ
  have hnorm_sub : ‖k' - k‖ = 2 * ‖k‖ * sin θ := by
    have hnorm : ‖k' - k‖ ^ 2 = ‖k'‖ ^ 2 - 2 * ⟪k', k⟫ + ‖k‖ ^ 2 :=
      norm_sub_sq_real k' k
    have hcomm : ⟪k', k⟫ = ⟪k, k'⟫ := real_inner_comm k k'
    rw [← hk, hcomm, hinner] at hnorm
    rw [hcos2] at hnorm
    have hsq : ‖k' - k‖ ^ 2 = (2 * ‖k‖ * sin θ) ^ 2 := by
      rw [hnorm]
      ring
    have hn : 0 ≤ ‖k' - k‖ := norm_nonneg _
    have hr : 0 ≤ 2 * ‖k‖ * sin θ := by positivity
    exact (sq_eq_sq₀ hn hr).mp hsq
  have hnum : ⟪-k, k' - k⟫ = 2 * ‖k‖ ^ 2 * sin θ ^ 2 := by
    have hexpand : ⟪-k, k' - k⟫ = -⟪k, k'⟫ + ⟪k, k⟫ := by
      rw [inner_sub_right, inner_neg_left, inner_neg_left]
      ring
    rw [hexpand, hinner, real_inner_self_eq_norm_sq, hcos2]
    ring
  have hden : ‖-k‖ * ‖k' - k‖ = 2 * ‖k‖ ^ 2 * sin θ := by
    rw [norm_neg, hnorm_sub]
    ring
  have hcos_eq : cos (angle (-k) (k' - k)) = sin θ := by
    rw [cos_angle, hnum, hden]
    field_simp
  have hcos_target : cos (π / 2 - θ) = sin θ := cos_pi_div_two_sub θ
  have hmem1 : angle (-k) (k' - k) ∈ Set.Icc 0 π := ⟨angle_nonneg _ _, angle_le_pi _ _⟩
  have hmem2 : π / 2 - θ ∈ Set.Icc 0 π := by
    constructor
    · have hθle : θ ≤ π / 2 := by linarith
      linarith
    · have hθge : 0 < θ := hθpos
      linarith [hpi]
  have heq := (Real.injOn_cos.eq_iff hmem1 hmem2).mp (by rw [hcos_eq, hcos_target])
  exact heq
private lemma smul_cancel_of_ne_zero {X Y : EuclideanSpace ℝ (Fin 3)} {a : ℝ}
    (ha : a ≠ 0) (heq : a • X = a • Y) : X = Y := by
  have h1 : a⁻¹ • (a • X) = a⁻¹ • (a • Y) := by rw [heq]
  simp only [smul_smul, inv_mul_cancel₀ ha, one_smul] at h1
  exact h1
private lemma norm_mul_spacing_eq_one (Λ : Crystallography.BravaisLattice) (h : Fin 3 → ℤ)
    (h0 : h ≠ 0) : ‖Λ.reciprocalVector h‖ * Λ.interplanarSpacing h = 1 := by
  have hG0 : Λ.reciprocalVector h ≠ 0 := reciprocalVector_ne_zero_of_ne_zero Λ h h0
  have hn0 : ‖Λ.reciprocalVector h‖ ≠ 0 := norm_ne_zero_iff.mpr hG0
  rw [Crystallography.BravaisLattice.interplanarSpacing]
  field_simp

/-- For nontrivial elastic scattering in a Bravais lattice, with wavelength `lam > 0`, wavevector
norms `2π / lam`, and scattering angle `2θ ∈ (0, π]`, the Laue condition is equivalent to Bragg's
law for a primitive Miller index and a positive integer reflection order. Reciprocal vectors use
the crystallographic convention without `2π`; the Laue condition includes this factor, as in
`Crystallography.BravaisLattice.reciprocalVector_eq_phys_smul`. Primitivity means that the gcd of
the three integer components is one, and the reciprocal normal has the orientation of `k' - k`.

For any matching Laue index `h` and Bragg witnesses `h₀, n`, one has `h = n • h₀`. The normal
`G_h₀` bisects the angle between `-k` and `k'`, with both angles equal to `π / 2 - θ`. Reflection
across its orthogonal plane sends `k` to `k'`. The spacing of `n • h₀` is `d_h₀ / n`; the same
scattering is first order for this unreduced index. Backscattering is included. These are
geometric statements and do not determine diffraction intensities.

Sources: W. H. Bragg and W. L. Bragg, *The reflection of X-rays by crystals*, Proceedings of the
Royal Society of London A 88(605), 428–438 (1913), https://doi.org/10.1098/rspa.1913.0040;
TU Delft, *Open Solid State Notes*, “X-ray diffraction”, “The Laue condition” and the derivation
of Bragg's law, https://solidstate.quantumtinkerer.tudelft.nl/10_xray/. -/
public theorem laue_iff_bragg (Λ : Crystallography.BravaisLattice) {lam θ : ℝ}
    (hlam : 0 < lam) (k k' : EuclideanSpace ℝ (Fin 3))
    (hk : ‖k‖ = 2 * π / lam) (hk' : ‖k'‖ = 2 * π / lam) (hne : k' ≠ k)
    (hθ : 2 * θ ∈ Set.Ioc 0 π) (hangle : angle k k' = 2 * θ) :
    let laue : (Fin 3 → ℤ) → Prop := fun h =>
      h ≠ 0 ∧ k' - k = (2 * π) • Λ.reciprocalVector h
    let bragg : (Fin 3 → ℤ) → ℤ → Prop := fun h₀ n =>
      Finset.univ.gcd h₀ = 1 ∧ 1 ≤ n ∧
        (∃ c : ℝ, 0 < c ∧ k' - k = c • Λ.reciprocalVector h₀) ∧
        2 * Λ.interplanarSpacing h₀ * sin θ = (n : ℝ) * lam
    ((∃ h : Fin 3 → ℤ, laue h) ↔ ∃ (h₀ : Fin 3 → ℤ) (n : ℤ), bragg h₀ n) ∧
    (∀ (h h₀ : Fin 3 → ℤ) (n : ℤ), laue h → bragg h₀ n →
      h = n • h₀ ∧
      angle (-k) (Λ.reciprocalVector h₀) = π / 2 - θ ∧
      angle (Λ.reciprocalVector h₀) k' = π / 2 - θ ∧
      (ℝ ∙ Λ.reciprocalVector h₀)ᗮ.reflection k = k' ∧
      Λ.interplanarSpacing (n • h₀) = Λ.interplanarSpacing h₀ / (n : ℝ) ∧
      laue (n • h₀) ∧
      2 * Λ.interplanarSpacing (n • h₀) * sin θ = lam ∧
      (ℝ ∙ Λ.reciprocalVector (n • h₀))ᗮ.reflection k = k')
    := by
  have hpi : 0 < π := pi_pos
  have hpi0 : (π : ℝ) ≠ 0 := ne_of_gt hpi
  have hk_eq : ‖k‖ = ‖k'‖ := hk.trans hk'.symm
  have hkpos : 0 < ‖k‖ := by rw [hk]; positivity
  have hk0 : ‖k‖ ≠ 0 := ne_of_gt hkpos
  have hlam0 : lam ≠ 0 := ne_of_gt hlam
  have hlo : 0 < 2 * θ := hθ.1
  have hhi : 2 * θ ≤ π := hθ.2
  have hθpos : 0 < θ := by linarith
  have hθlt : θ < π := by linarith
  have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθpos hθlt
  have hsin0 : sin θ ≠ 0 := ne_of_gt hsin
  have hnorm_sub : ‖k' - k‖ = 2 * ‖k‖ * sin θ :=
    norm_sub_eq_of_angle hk_eq hθ hangle
  have hnorm_sub' : ‖k' - k‖ = 4 * π * sin θ / lam := by rw [hnorm_sub, hk]; ring
  have h2pi_pos : 0 < (2 * π : ℝ) := by positivity
  have h2pi0 : (2 * π : ℝ) ≠ 0 := ne_of_gt h2pi_pos
  constructor
  · constructor
    · rintro ⟨h, hh0, hlaue⟩
      obtain ⟨h₀, n, hgcd, hn1, hhn⟩ := factor_of_ne_zero h hh0
      have h0_ne : h₀ ≠ 0 := nonzero_of_gcd_eq_one h₀ hgcd
      have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn1
      have hn0 : n ≠ 0 := ne_of_gt hn_pos
      have hnR_pos : 0 < (n : ℝ) := Int.cast_pos.mpr hn_pos
      have hnR0 : (n : ℝ) ≠ 0 := ne_of_gt hnR_pos
      have hd0_pos : 0 < Λ.interplanarSpacing h₀ :=
        Crystallography.BravaisLattice.interplanarSpacing_pos Λ h₀ h0_ne
      have hd0_0 : Λ.interplanarSpacing h₀ ≠ 0 := ne_of_gt hd0_pos
      have hd_pos : 0 < Λ.interplanarSpacing h :=
        Crystallography.BravaisLattice.interplanarSpacing_pos Λ h hh0
      have hd0 : Λ.interplanarSpacing h ≠ 0 := ne_of_gt hd_pos
      have hG_eq : Λ.reciprocalVector h = (n : ℝ) • Λ.reciprocalVector h₀ := by
        rw [hhn, Crystallography.BravaisLattice.reciprocalVector_smul]
      have hc_pos : 0 < (2 * π) * (n : ℝ) := by positivity
      refine ⟨h₀, n, hgcd, hn1, ⟨(2 * π) * (n : ℝ), hc_pos, ?_⟩, ?_⟩
      · rw [hlaue, hG_eq, smul_smul]
      · have hnorm_laue : ‖k' - k‖ = (2 * π) * ‖Λ.reciprocalVector h‖ := by
          rw [hlaue, norm_smul, Real.norm_eq_abs, abs_of_pos h2pi_pos]
        have hGnorm : ‖Λ.reciprocalVector h‖ * Λ.interplanarSpacing h = 1 :=
          norm_mul_spacing_eq_one Λ h hh0
        have hnorm_d : ‖k' - k‖ = 2 * π / Λ.interplanarSpacing h := by
          rw [hnorm_laue]
          field_simp
          linarith [hGnorm]
        have hbragg_h : 2 * Λ.interplanarSpacing h * sin θ = lam := by
          have heq : 2 * π / Λ.interplanarSpacing h = 4 * π * sin θ / lam := by
            rw [← hnorm_d, hnorm_sub']
          field_simp at heq
          field_simp
          linarith [heq]
        have hsp : Λ.interplanarSpacing h = Λ.interplanarSpacing h₀ / (n : ℝ) := by
          rw [hhn]
          rw [Crystallography.BravaisLattice.interplanarSpacing_smul Λ n h₀ hn0 h0_ne]
          rw [abs_of_pos hnR_pos]
        rw [hsp] at hbragg_h
        field_simp at hbragg_h ⊢
        linarith [hbragg_h]
    · rintro ⟨h₀, n, hgcd, hn1, ⟨c, hc, hsub⟩, hbragg⟩
      have h0_ne : h₀ ≠ 0 := nonzero_of_gcd_eq_one h₀ hgcd
      have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn1
      have hn0 : n ≠ 0 := ne_of_gt hn_pos
      have hnR_pos : 0 < (n : ℝ) := Int.cast_pos.mpr hn_pos
      have hnR0 : (n : ℝ) ≠ 0 := ne_of_gt hnR_pos
      have hd0_pos : 0 < Λ.interplanarSpacing h₀ :=
        Crystallography.BravaisLattice.interplanarSpacing_pos Λ h₀ h0_ne
      have hd0_0 : Λ.interplanarSpacing h₀ ≠ 0 := ne_of_gt hd0_pos
      have hnh0 : n • h₀ ≠ 0 := smul_ne_zero_of_ne_zero n h₀ hn0 h0_ne
      refine ⟨n • h₀, hnh0, ?_⟩
      have hnorm_c : ‖k' - k‖ = c * ‖Λ.reciprocalVector h₀‖ := by
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      have hGnorm : ‖Λ.reciprocalVector h₀‖ * Λ.interplanarSpacing h₀ = 1 :=
        norm_mul_spacing_eq_one Λ h₀ h0_ne
      have hnorm_cd : ‖k' - k‖ = c / Λ.interplanarSpacing h₀ := by
        rw [hnorm_c]
        field_simp
        linarith [hGnorm]
      have hc_eq : c = 2 * π * (n : ℝ) := by
        have heq1 : c / Λ.interplanarSpacing h₀ = 4 * π * sin θ / lam := by
          rw [← hnorm_cd, hnorm_sub']
        field_simp at heq1
        field_simp
        nlinarith [heq1, hbragg]
      rw [hsub, hc_eq]
      conv_lhs => rw [← smul_smul]
      rw [← Crystallography.BravaisLattice.reciprocalVector_smul]
  · intro h h₀ n hlaue hbragg
    obtain ⟨hh0, hlaue_eq⟩ := hlaue
    obtain ⟨hgcd, hn1, ⟨c, hc, hsub⟩, hbragg_eq⟩ := hbragg
    have h0_ne : h₀ ≠ 0 := nonzero_of_gcd_eq_one h₀ hgcd
    have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn1
    have hn0 : n ≠ 0 := ne_of_gt hn_pos
    have hnR_pos : 0 < (n : ℝ) := Int.cast_pos.mpr hn_pos
    have hnR0 : (n : ℝ) ≠ 0 := ne_of_gt hnR_pos
    have hd0_pos : 0 < Λ.interplanarSpacing h₀ :=
      Crystallography.BravaisLattice.interplanarSpacing_pos Λ h₀ h0_ne
    have hd0_0 : Λ.interplanarSpacing h₀ ≠ 0 := ne_of_gt hd0_pos
    have hnh0 : n • h₀ ≠ 0 := smul_ne_zero_of_ne_zero n h₀ hn0 h0_ne
    have hnorm_c : ‖k' - k‖ = c * ‖Λ.reciprocalVector h₀‖ := by
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    have hGnorm : ‖Λ.reciprocalVector h₀‖ * Λ.interplanarSpacing h₀ = 1 :=
      norm_mul_spacing_eq_one Λ h₀ h0_ne
    have hnorm_cd : ‖k' - k‖ = c / Λ.interplanarSpacing h₀ := by
      rw [hnorm_c]
      field_simp
      linarith [hGnorm]
    have hc_eq : c = 2 * π * (n : ℝ) := by
      have heq1 : c / Λ.interplanarSpacing h₀ = 4 * π * sin θ / lam := by
        rw [← hnorm_cd, hnorm_sub']
      field_simp at heq1
      field_simp
      nlinarith [heq1, hbragg_eq]
    have hG_eq : Λ.reciprocalVector h = Λ.reciprocalVector (n • h₀) := by
      have heq : (2 * π : ℝ) • Λ.reciprocalVector h =
          (2 * π : ℝ) • Λ.reciprocalVector (n • h₀) := by
        have h1 : (2 * π : ℝ) • Λ.reciprocalVector h = k' - k := hlaue_eq.symm
        have h2 : k' - k = (2 * π : ℝ) • Λ.reciprocalVector (n • h₀) := by
          rw [hsub, hc_eq]
          conv_lhs => rw [← smul_smul]
          rw [← Crystallography.BravaisLattice.reciprocalVector_smul]
        exact h1.trans h2
      exact smul_cancel_of_ne_zero h2pi0 heq
    have hh_eq : h = n • h₀ :=
      Crystallography.BravaisLattice.reciprocalVector_injective Λ hG_eq
    have hlaue_nh : k' - k = (2 * π : ℝ) • Λ.reciprocalVector (n • h₀) := by
      rw [hsub, hc_eq]
      conv_lhs => rw [← smul_smul]
      rw [← Crystallography.BravaisLattice.reciprocalVector_smul]
    refine ⟨hh_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hang : angle (-k) (k' - k) = π / 2 - θ :=
        angle_neg_left_eq hk_eq hkpos hθ hangle hne
      have hsmul : angle (-k) (k' - k) = angle (-k) (Λ.reciprocalVector h₀) := by
        rw [hsub, angle_smul_right_of_pos _ _ hc]
      rw [← hsmul, hang]
    · have hang : angle (k' - k) k' = π / 2 - θ :=
        angle_sub_right_eq hk_eq hkpos hθ hangle hne
      have hsmul : angle (k' - k) k' = angle (Λ.reciprocalVector h₀) k' := by
        rw [hsub, angle_smul_left_of_pos _ _ hc]
      rw [← hsmul, hang]
    · exact reflection_eq_of_sub_smul hc hsub hk_eq
    · rw [Crystallography.BravaisLattice.interplanarSpacing_smul Λ n h₀ hn0 h0_ne,
        abs_of_pos hnR_pos]
    · exact ⟨hnh0, hlaue_nh⟩
    · have hsp : Λ.interplanarSpacing (n • h₀) =
          Λ.interplanarSpacing h₀ / (n : ℝ) := by
        rw [Crystallography.BravaisLattice.interplanarSpacing_smul Λ n h₀ hn0 h0_ne,
          abs_of_pos hnR_pos]
      rw [hsp]
      field_simp
      linarith [hbragg_eq]
    · exact reflection_eq_of_sub_smul h2pi_pos hlaue_nh hk_eq

end PhyslibExt.Physics

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KoszulComplex.Polynomial.Coordinates
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Coefficient maps for the original polynomial Koszul coordinates

A ring homomorphism acts on every polynomial coefficient of an ordered exterior coordinate.
The exterior subset is unchanged. The resulting additive map commutes with the original signed
Koszul differential, homogeneous projection and constant-coefficient evaluation. It preserves
the coefficient filtration even when the ring homomorphism kills nonzero coefficients.

The coefficient-ring, target-ring and variable universes are independent. The maps become
native integer-linear maps on the underlying additive groups. Their composition, differential
and scalar-intertwining laws therefore apply to native module endomorphisms without imposing
linearity over a coefficient ring that the homomorphism does not fix.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace KoszulComplex

universe u v w t

variable {R : Type u} [CommRing R] {S : Type w} [CommRing S]
variable {T : Type t} [CommRing T] {I : Type v}

/-- Apply the actual coefficient-ring map to each polynomial exterior coordinate. -/
def polynomialCoefficientBaseMap (f : R →+* S) (n : ℕ) :
    (Set.powersetCard I n →₀ MvPolynomial I R) →+ (Set.powersetCard I n →₀ MvPolynomial I S) :=
  Finsupp.mapRange.addMonoidHom (MvPolynomial.map f).toAddMonoidHom

@[simp]
theorem polynomialCoefficientBaseMap_apply (f : R →+* S) (n : ℕ)
    (c : (Set.powersetCard I n →₀ MvPolynomial I R))
    (s : Set.powersetCard I n) :
    polynomialCoefficientBaseMap f n c s = MvPolynomial.map f (c s) := rfl

/-- A single exterior coordinate retains its index and maps its original coefficient. -/
@[simp]
theorem polynomialCoefficientBaseMap_single (f : R →+* S) (n : ℕ)
    (s : Set.powersetCard I n) (p : MvPolynomial I R) :
    polynomialCoefficientBaseMap f n (Finsupp.single s p) =
      Finsupp.single s (MvPolynomial.map f p) := by
  classical
  ext q
  by_cases h : s = q <;> simp [polynomialCoefficientBaseMap_apply, Finsupp.single_apply, h]

/-- The constant coefficient of a single coordinate is the original ring-map value. -/
theorem polynomialCoefficientBaseMap_single_C (f : R →+* S) (n : ℕ)
    (s : Set.powersetCard I n) (r : R) :
    polynomialCoefficientBaseMap f n (Finsupp.single s (MvPolynomial.C r)) =
      Finsupp.single s (MvPolynomial.C (f r)) := by
  rw [polynomialCoefficientBaseMap_single, MvPolynomial.map_C]

/-- Coefficient identity acts identically on the original coordinate module. -/
theorem polynomialCoefficientBaseMap_id (n : ℕ) :
    polynomialCoefficientBaseMap (I := I) (RingHom.id R) n =
      AddMonoidHom.id ((Set.powersetCard I n →₀ MvPolynomial I R)) := by
  apply AddMonoidHom.ext; intro c
  apply Finsupp.ext; intro s
  exact MvPolynomial.map_id (c s)

/-- Source-first coefficient composition is ordinary native additive-map composition. -/
theorem polynomialCoefficientBaseMap_comp (f : R →+* S) (g : S →+* T) (n : ℕ) :
    (polynomialCoefficientBaseMap (I := I) g n).comp
        (polynomialCoefficientBaseMap f n) =
      polynomialCoefficientBaseMap (g.comp f) n := by
  apply AddMonoidHom.ext; intro c
  apply Finsupp.ext; intro s
  exact MvPolynomial.map_map f g (c s)

/-- Summing the original exterior coefficients commutes with their actual ring map. -/
theorem polynomialCoefficientBaseMap_sum (f : R →+* S) (n : ℕ)
    (c : (Set.powersetCard I n →₀ MvPolynomial I R)) :
    (polynomialCoefficientBaseMap f n c).sum (fun _ p => p) =
      MvPolynomial.map f (c.sum (fun _ p => p)) := by
  classical
  change (Finsupp.mapRange (MvPolynomial.map f) (map_zero _) c).sum (fun _ p => p) = _
  rw [Finsupp.sum_mapRange_index (fun _ => rfl)]
  simp only [Finsupp.sum, map_sum]

/-- Polynomial scalar multiplication is transported by the actual polynomial ring map. -/
theorem polynomialCoefficientBaseMap_polynomial_smul (f : R →+* S) (n : ℕ)
    (p : MvPolynomial I R) (c : (Set.powersetCard I n →₀ MvPolynomial I R)) :
    polynomialCoefficientBaseMap f n (p • c) =
      MvPolynomial.map f p • polynomialCoefficientBaseMap f n c := by
  ext s
  simp only [polynomialCoefficientBaseMap_apply, Finsupp.smul_apply, smul_eq_mul, map_mul]

/-- Original coefficient scalars are intertwined with their ring-map images. -/
theorem polynomialCoefficientBaseMap_smul (f : R →+* S) (n : ℕ) (r : R)
    (c : (Set.powersetCard I n →₀ MvPolynomial I R)) :
    polynomialCoefficientBaseMap f n (r • c) = f r • polynomialCoefficientBaseMap f n c := by
  ext s
  simp only [polynomialCoefficientBaseMap_apply, Finsupp.smul_apply,
    MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C]

/-- The coefficient map is natively semilinear over the original ring homomorphism. -/
def polynomialCoefficientBaseLinearMap (f : R →+* S) (n : ℕ) :
    (Set.powersetCard I n →₀ MvPolynomial I R) →ₛₗ[f] (Set.powersetCard I n →₀ MvPolynomial I S) :=
  { polynomialCoefficientBaseMap f n with
    map_smul' := fun r c => polynomialCoefficientBaseMap_smul f n r c }

@[simp]
theorem polynomialCoefficientBaseLinearMap_apply (f : R →+* S) (n : ℕ)
    (c : (Set.powersetCard I n →₀ MvPolynomial I R)) :
    polynomialCoefficientBaseLinearMap f n c = polynomialCoefficientBaseMap f n c := rfl

private theorem polynomialMap_homogeneousComponent (f : R →+* S) (d : ℕ)
    (p : MvPolynomial I R) :
    MvPolynomial.map f (MvPolynomial.homogeneousComponent d p) =
      MvPolynomial.homogeneousComponent d (MvPolynomial.map f p) := by
  ext e
  by_cases h : e.degree = d <;>
    simp [MvPolynomial.coeff_map, MvPolynomial.coeff_homogeneousComponent, h]

/-- Homogeneous coefficient projection commutes with the actual coefficient map. -/
theorem polynomialCoefficientBaseMap_homogeneousPart (f : R →+* S) (n d : ℕ)
    (c : (Set.powersetCard I n →₀ MvPolynomial I R)) :
    polynomialCoefficientBaseMap f n (polynomialCoefficientHomogeneousPart R n d c) =
      polynomialCoefficientHomogeneousPart S n d (polynomialCoefficientBaseMap f n c) := by
  apply Finsupp.ext; intro s
  simp only [polynomialCoefficientBaseMap_apply, polynomialCoefficientHomogeneousPart_apply]
  exact polynomialMap_homogeneousComponent f d (c s)

/-- Homogeneous original coordinates stay homogeneous under any coefficient-ring map. -/
theorem polynomialCoefficientBaseMap_isHomogeneous (f : R →+* S) (n d : ℕ)
    (c : (Set.powersetCard I n →₀ MvPolynomial I R))
    (hc : ∀ s, (c s).IsHomogeneous d) :
    ∀ s, (polynomialCoefficientBaseMap f n c s).IsHomogeneous d := by
  intro s
  simpa only [polynomialCoefficientBaseMap_apply] using (hc s).map f

/-- Injectivity of the original coefficient map is sufficient for homogeneous reflection. -/
theorem polynomialCoefficientBaseMap_isHomogeneous_iff (f : R →+* S)
    (hf : Function.Injective f) (n d : ℕ) (c : (Set.powersetCard I n →₀ MvPolynomial I R)) :
    (∀ s, (polynomialCoefficientBaseMap f n c s).IsHomogeneous d) ↔
      ∀ s, (c s).IsHomogeneous d := by
  constructor
  · intro h s
    apply MvPolynomial.IsHomogeneous.of_map hf
    simpa only [polynomialCoefficientBaseMap_apply] using h s
  · exact polynomialCoefficientBaseMap_isHomogeneous f n d c

private theorem polynomialMap_mem_restrictTotalDegree (f : R →+* S) (d : ℕ)
    (p : MvPolynomial I R) (hp : p ∈ MvPolynomial.restrictTotalDegree I R d) :
    MvPolynomial.map f p ∈ MvPolynomial.restrictTotalDegree I S d := by
  rw [MvPolynomial.restrictTotalDegree, MvPolynomial.mem_restrictSupport_iff] at hp ⊢
  intro e he
  apply hp
  apply MvPolynomial.mem_support_iff.mpr
  intro hz
  have hne := MvPolynomial.mem_support_iff.mp he
  apply hne
  rw [MvPolynomial.coeff_map, hz, map_zero]

/-- The original coefficient filtration is preserved without an injectivity hypothesis. -/
theorem polynomialCoefficientBaseMap_mem_filtration (f : R →+* S) (n p : ℕ)
    (c : (Set.powersetCard I n →₀ MvPolynomial I R))
    (hc : c ∈ polynomialCoefficientFiltration R n p) :
    polynomialCoefficientBaseMap f n c ∈ polynomialCoefficientFiltration S n p := by
  by_cases h : n ≤ p
  · have hc' := (polynomialCoefficientFiltration_mem_iff R n p h c).mp hc
    apply (polynomialCoefficientFiltration_mem_iff S n p h _).mpr
    intro s
    exact polynomialMap_mem_restrictTotalDegree f (p - n) (c s) (hc' s)
  · have hp : p < n := Nat.lt_of_not_ge h
    rw [polynomialCoefficientFiltration_eq_bot_of_lt R n p hp] at hc
    have hz : c = 0 := by simpa using hc
    subst c
    simpa only [map_zero] using (polynomialCoefficientFiltration (I := I) S n p).zero_mem

/-- The actual constant-coefficient augmentation commutes with the original coefficient map. -/
theorem polynomialCoefficientBaseMap_constantCoeff (f : R →+* S) (n : ℕ)
    (c : (Set.powersetCard I n →₀ MvPolynomial I R))
    (s : Set.powersetCard I n) :
    MvPolynomial.constantCoeff (polynomialCoefficientBaseMap f n c s) =
      f (MvPolynomial.constantCoeff (c s)) := by
  exact MvPolynomial.coeff_map f (c s) 0

/-- An injective original coefficient-ring map gives an injective coordinate map. -/
theorem polynomialCoefficientBaseMap_injective (f : R →+* S) (hf : Function.Injective f)
    (n : ℕ) : Function.Injective (polynomialCoefficientBaseMap (I := I) f n) := by
  intro c d h
  ext s e
  apply hf
  have he := congrArg (fun z : (Set.powersetCard I n →₀ MvPolynomial I S) => (z s).coeff e) h
  simpa only [polynomialCoefficientBaseMap_apply, MvPolynomial.coeff_map] using he

section Differential

variable [LinearOrder I]

/-- Coefficient change commutes with the original signed coordinate differential in all degrees. -/
theorem polynomialCoefficientBaseMap_differential (f : R →+* S) (n : ℕ)
    (c : (Set.powersetCard I (n + 1) →₀ MvPolynomial I R)) :
    polynomialCoefficientBaseMap f n (polynomialCoefficientDifferential R n c) =
      polynomialCoefficientDifferential S n (polynomialCoefficientBaseMap f (n + 1) c) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add c d hc hd => simp only [map_add, hc, hd]
  | single s p =>
      rw [polynomialCoefficientBaseMap_single, polynomialCoefficientDifferential_single,
        polynomialCoefficientDifferential_single, map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [polynomialCoefficientBaseMap_smul, polynomialCoefficientBaseMap_single,
        map_pow, map_neg, map_one, map_mul, MvPolynomial.map_X]

/-- The same differential square uses native integer-linear underlying module maps. -/
theorem polynomialCoefficientBaseMap_intLinear_differential (f : R →+* S) (n : ℕ) :
    ((polynomialCoefficientDifferential S n).toAddMonoidHom.toIntLinearMap).comp
        (polynomialCoefficientBaseMap (I := I) f (n + 1)).toIntLinearMap =
      (polynomialCoefficientBaseMap f n).toIntLinearMap.comp
        (polynomialCoefficientDifferential R n).toAddMonoidHom.toIntLinearMap := by
  apply LinearMap.ext; intro c
  exact (polynomialCoefficientBaseMap_differential f n c).symm

end Differential

/-- Native integer-linear identity does not require a common coefficient-ring universe. -/
theorem polynomialCoefficientBaseMap_intLinear_id (n : ℕ) :
    (polynomialCoefficientBaseMap (I := I) (RingHom.id R) n).toIntLinearMap =
      (LinearMap.id : Module.End ℤ ((Set.powersetCard I n →₀ MvPolynomial I R))) := by
  apply LinearMap.ext; intro c
  have h := AddMonoidHom.congr_fun (polynomialCoefficientBaseMap_id (R := R) (I := I) n) c
  exact h

/-- Underlying module maps retain source-first coefficient composition. -/
theorem polynomialCoefficientBaseMap_intLinear_comp (f : R →+* S) (g : S →+* T) (n : ℕ) :
    (polynomialCoefficientBaseMap (I := I) (g.comp f) n).toIntLinearMap =
      (polynomialCoefficientBaseMap g n).toIntLinearMap.comp
        (polynomialCoefficientBaseMap f n).toIntLinearMap := by
  apply LinearMap.ext; intro c
  exact (AddMonoidHom.congr_fun (polynomialCoefficientBaseMap_comp f g n) c).symm

/-- The literal coefficient-ring endomorphisms act in the native underlying module-end ring. -/
theorem polynomialCoefficientBaseMap_intLinear_mul (f g : R →+* R) (n : ℕ) :
    (polynomialCoefficientBaseMap (I := I) (f.comp g) n).toIntLinearMap =
      (polynomialCoefficientBaseMap f n).toIntLinearMap *
        (polynomialCoefficientBaseMap g n).toIntLinearMap :=
  polynomialCoefficientBaseMap_intLinear_comp g f n

/-- Coefficient scalar endomorphisms intertwine with their actual target-ring images. -/
theorem polynomialCoefficientBaseMap_moduleEnd_smul (f : R →+* S) (n : ℕ) (r : R) :
    (polynomialCoefficientBaseMap (I := I) f n).toIntLinearMap.comp
        ((r • (LinearMap.id : Module.End R ((Set.powersetCard I n →₀ MvPolynomial I R)))).restrictScalars ℤ) =
      ((f r • (LinearMap.id : Module.End S ((Set.powersetCard I n →₀ MvPolynomial I S)))).restrictScalars ℤ).comp
        (polynomialCoefficientBaseMap f n).toIntLinearMap := by
  apply LinearMap.ext; intro c
  change polynomialCoefficientBaseMap f n (r • c) =
    f r • polynomialCoefficientBaseMap f n c
  exact polynomialCoefficientBaseMap_smul f n r c

end KoszulComplex

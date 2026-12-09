/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AlgebraicWeightBundleModels
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# Characters of the complex multiplicative group are integer powers

For every algebraic character of the complex multiplicative group, `actual_integer_character`
gives an integer weight and the equation saying that the character pulls the universal coordinate
back to that power. The weight is unique: `gmUnit_zpow_injective` distinguishes the powers as
ordinary global sections.

The pulled-back coordinate is a unit of the Laurent polynomial ring. The lowest and highest
exponents in its product with its inverse show that it has just one term, `c * T ^ n`.
A character preserves the identity, so evaluation at `T = 1` gives `c = 1`.

For the bialgebra formulation, compare `AddMonoidAlgebra.mapDomainBialgHomEquiv`:
endomorphisms of the group algebra of `ℤ` over `ℂ` as a bialgebra correspond to additive
endomorphisms of `ℤ`. Here the calculation is made directly on global sections.
-/

public noncomputable section
namespace MathlibExt.AlgebraicGeometry.EquivariantCharacterSources
open _root_.AlgebraicGeometry _root_.CategoryTheory
open MathlibExt.AlgebraicGeometry AlgebraicWeightBundleModels

/-- A Laurent monomial normalized to one at the identity has scalar coefficient one. -/
private theorem normalized_laurent_monomial {K : Type*} [CommRing K]
    (ε : LaurentPolynomial K →+* K) (x : LaurentPolynomial K) (c : K) (n : ℤ)
    (hC : ε (LaurentPolynomial.C c) = c) (hT : ε (LaurentPolynomial.T n) = 1)
    (hx : x = LaurentPolynomial.C c * LaurentPolynomial.T n) (he : ε x = 1) :
    x = LaurentPolynomial.T n := by
  have hc : c = 1 := by
    simpa only [hx, map_mul, hC, hT, mul_one] using he
  simpa only [hc, map_one, one_mul] using hx

private noncomputable def laurentUnitHom : Multiplicative ℤ →* (LaurentPolynomial ℂ)ˣ where
  toFun m := (LaurentPolynomial.isUnit_T (R := ℂ) m.toAdd).unit
  map_one' := by
    apply Units.ext
    change ((LaurentPolynomial.isUnit_T (R := ℂ) 0).unit : LaurentPolynomial ℂ) = 1
    simp
  map_mul' a b := by
    apply Units.ext
    change ((LaurentPolynomial.isUnit_T (R := ℂ) (a.toAdd + b.toAdd)).unit :
      LaurentPolynomial ℂ) = _
    exact ((LaurentPolynomial.isUnit_T (R := ℂ) _).unit_spec).trans
      ((LaurentPolynomial.T_add a.toAdd b.toAdd).trans
        (congrArg₂ (· * ·) (LaurentPolynomial.isUnit_T (R := ℂ) a.toAdd).unit_spec.symm
          (LaurentPolynomial.isUnit_T (R := ℂ) b.toAdd).unit_spec.symm))

private theorem laurentUnit_zpow (n : ℤ) :
    ((laurentUnitHom (Multiplicative.ofAdd (1 : ℤ)) ^ n : (LaurentPolynomial ℂ)ˣ) :
      LaurentPolynomial ℂ) = LaurentPolynomial.T n := by
  rw [← map_zpow]
  change ((LaurentPolynomial.isUnit_T (R := ℂ) _).unit : LaurentPolynomial ℂ) = _
  simp

private theorem coeff_corner (p q : LaurentPolynomial ℂ) (a b : ℤ)
    (_ha : a ∈ p.coeff.support) (_hb : b ∈ q.coeff.support)
    (hu : ∀ i ∈ p.coeff.support, ∀ j ∈ q.coeff.support, i + j = a + b → i = a) :
    (p*q).coeff (a+b) = p.coeff a * q.coeff b := by
  apply AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd
  unfold UniqueAdd
  grind

private theorem laurent_unit_monomial (u : (LaurentPolynomial ℂ)ˣ) :
    ∃ (n : ℤ) (c : ℂ), (u : LaurentPolynomial ℂ) =
      LaurentPolynomial.C c * LaurentPolynomial.T n := by
  classical
  let p : LaurentPolynomial ℂ := u
  let q : LaurentPolynomial ℂ := ↑(u⁻¹)
  let P := p.coeff.support
  let Q := q.coeff.support
  have hp : P.Nonempty := by simp [P, Finsupp.support_nonempty_iff, p]
  have hq : Q.Nonempty := by simp [Q, Finsupp.support_nonempty_iff, q]
  let a := P.min' hp
  let b := Q.min' hq
  let A := P.max' hp
  let B := Q.max' hq
  have hpq : p*q = LaurentPolynomial.T 0 := by simp [p, q]
  have corner (s t : ℤ) (hs : s ∈ P) (ht : t ∈ Q)
      (hu : ∀ i ∈ P, ∀ j ∈ Q, i+j=s+t → i=s) : s+t=0 := by
    have e : (p*q).coeff (s+t) ≠ 0 := by
      rw [coeff_corner p q s t hs ht hu]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp hs) (Finsupp.mem_support_iff.mp ht)
    rw [hpq, LaurentPolynomial.T_apply] at e
    by_contra hn
    simp [Ne.symm hn] at e
  have ha : a ∈ P := P.min'_mem hp
  have hb : b ∈ Q := Q.min'_mem hq
  have hA : A ∈ P := P.max'_mem hp
  have hB : B ∈ Q := Q.max'_mem hq
  have hmin := corner a b ha hb (by
    intro i hi j hj he
    have h₁ : a ≤ i := P.min'_le i hi
    have h₂ : b ≤ j := Q.min'_le j hj
    omega)
  have hmax := corner A B hA hB (by
    intro i hi j hj he
    have h₁ : i ≤ A := P.le_max' i hi
    have h₂ : j ≤ B := Q.le_max' j hj
    omega)
  have hbB : b ≤ B := Q.min'_le B hB
  refine ⟨a, p.coeff a, ?_⟩
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  change p = AddMonoidAlgebra.single a (p.coeff a)
  ext k
  by_cases hk : k = a
  · subst k
    simp [-LaurentPolynomial.single_eq_C_mul_T]
  · have hn : k ∉ P := by
      intro h
      have h₁ : a ≤ k := P.min'_le k h
      have h₂ : k ≤ A := P.le_max' k h
      omega
    have hz : p.coeff k = 0 := Finsupp.notMem_support_iff.mp hn
    simp [hz, hk, -LaurentPolynomial.single_eq_C_mul_T]

private abbrev charCoord := Scheme.ΓSpecIso (.of (LaurentPolynomial ℂ))

private def pulledUnit (chi : Character Gm) : (LaurentPolynomial ℂ)ˣ :=
  Units.map (charCoord.hom.hom.comp chi.map.left.appTop.hom).toMonoidHom gmUnit

private theorem gmUnit_power_coord (n : ℤ) :
    charCoord.hom ((gmUnit ^ n : Γ(Gm.left, ⊤)ˣ) : Γ(Gm.left, ⊤)) = LaurentPolynomial.T n := by
  let u : (LaurentPolynomial ℂ)ˣ := (LaurentPolynomial.isUnit_T (R := ℂ) 1).unit
  let φ : (LaurentPolynomial ℂ)ˣ →* Γ(Gm.left, ⊤)ˣ :=
    Units.map charCoord.inv.hom.toMonoidHom
  have ez : φ (u ^ n) = (φ u) ^ n := map_zpow φ u n
  change charCoord.hom (((φ u) ^ n : Γ(Gm.left, ⊤)ˣ) : Γ(Gm.left, ⊤)) = _
  rw [← ez]
  change charCoord.hom (charCoord.inv ((u ^ n : (LaurentPolynomial ℂ)ˣ) : LaurentPolynomial ℂ)) = _
  rw [Iso.inv_hom_id_apply]
  exact laurentUnit_zpow n

private theorem pulledUnit_counit (chi : Character Gm) :
    (Bialgebra.counitAlgHom ℂ (LaurentPolynomial ℂ))
      (pulledUnit chi : LaurentPolynomial ℂ) = 1 := by
  let ε := Bialgebra.counitAlgHom ℂ (LaurentPolynomial ℂ)
  let εc : CommRingCat.of (LaurentPolynomial ℂ) ⟶ CommRingCat.of ℂ := CommRingCat.ofHom ε.toRingHom
  let e := Spec.map εc
  let z : Γ(Gm.left, ⊤) := gmUnit
  have he : e ≫ chi.map.left = e :=
    congrArg (fun j => j.left) (IsMonHom.one_hom chi.map)
  have heval : e.appTop (chi.map.left.appTop z) = e.appTop z := by
    have he' := congrArg (fun t : Spec (.of ℂ) ⟶ Gm.left => t.appTop) he
    have hh := (Scheme.Hom.comp_appTop e chi.map.left).symm.trans he'
    exact congrArg (fun t : Γ(Gm.left, ⊤) ⟶ Γ(Spec (.of ℂ), ⊤) => t z) hh
  have hnat (w : Γ(Gm.left, ⊤)) :
      ε (charCoord.hom w) = (Scheme.ΓSpecIso (.of ℂ)).hom (e.appTop w) := by
    exact (congrArg (fun t : Γ(Gm.left, ⊤) ⟶ CommRingCat.of ℂ => t w)
      (Scheme.ΓSpecIso_naturality εc)).symm
  have hcoord : charCoord.hom z = LaurentPolynomial.T 1 := by
    simpa only [zpow_one] using gmUnit_power_coord 1
  change ε (charCoord.hom (chi.map.left.appTop z)) = 1
  rw [hnat, heval, ← hnat z, hcoord]
  change Coalgebra.counit (R := ℂ) (LaurentPolynomial.T 1 : LaurentPolynomial ℂ) = 1
  exact LaurentPolynomial.counit_T (R := ℂ) 1

private theorem exists_weight (chi : Character Gm) : ∃ n : ℤ,
    chi.map.left.appTop (gmUnit : Γ(Gm.left, ⊤)) =
      ((gmUnit ^ n : Γ(Gm.left, ⊤)ˣ) : Γ(Gm.left, ⊤)) := by
  obtain ⟨n, c, h⟩ := laurent_unit_monomial (pulledUnit chi)
  let ε := (Bialgebra.counitAlgHom ℂ (LaurentPolynomial ℂ)).toRingHom
  have hC : ε (LaurentPolynomial.C c) = c := by
    change (Bialgebra.counitAlgHom ℂ (LaurentPolynomial ℂ)) (algebraMap ℂ _ c) = _
    exact (Bialgebra.counitAlgHom ℂ (LaurentPolynomial ℂ)).commutes c
  have hT : ε (LaurentPolynomial.T n) = 1 := LaurentPolynomial.counit_T (R := ℂ) n
  have hx := normalized_laurent_monomial ε _ c n hC hT h (pulledUnit_counit chi)
  refine ⟨n, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso charCoord.hom).injective
  rw [gmUnit_power_coord]
  exact hx

/-- The integer weight of `chi` together with the equation identifying the pullback of the
universal Laurent coordinate with its power of that weight. -/
noncomputable def actual_integer_character (chi : Character Gm) : IntegerCharacter chi :=
  ⟨(exists_weight chi).choose, (exists_weight chi).choose_spec⟩

/-- Distinct integer exponents give distinct powers of the coordinate unit `gmUnit` (the unit `T` of
`G_m = Spec ℂ[T, T⁻¹]`): equality of the two powers as global sections of `G_m` implies equality of
their exponents. -/
theorem gmUnit_zpow_injective :
    Function.Injective (fun n : ℤ => ((gmUnit ^ n : Γ(Gm.left, ⊤)ˣ) : Γ(Gm.left, ⊤))) := by
  intro m n h
  have e := congrArg (fun z : Γ(Gm.left, ⊤) => charCoord.hom z) h
  rw [gmUnit_power_coord, gmUnit_power_coord] at e
  have he := congrArg (fun z : LaurentPolynomial ℂ => z.coeff m) e
  by_contra hn
  simp [LaurentPolynomial.T_apply, Ne.symm hn] at he

end MathlibExt.AlgebraicGeometry.EquivariantCharacterSources

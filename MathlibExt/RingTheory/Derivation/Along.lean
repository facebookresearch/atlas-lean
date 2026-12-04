/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Derivation.Basic

/-!
# Derivations along algebra maps

For commutative semirings `R`, `B`, `A` in independent universes and an `R`-algebra map
`φ : B →ₐ[R] A`, `Derivation.Along φ` is Mathlib's `Derivation R B A` with the
`B`-action on `A` restricted along `φ`: `b • a = φ b * a`. Its linearity uses the
original `R`-action. No global `B`-module instance is installed on `A`.

Maps `B →ₐ[R] A[ε]` correspond to pairs consisting of a base map `φ : B →ₐ[R] A`
and an ordinary derivation with this restricted action. The forward map takes the
two coefficients; the inverse sends `b` to `(φ b, d b)`. Both inverse identities
hold. Taking first coefficients of dual-valued derivations gives a derivation
along the reduced map. When `A` is a ring, so does subtracting second
coefficients of derivations with equal first coefficients.
-/

@[expose] public section

noncomputable section

universe uR uB uA uC

namespace Derivation

variable {R : Type uR} {B : Type uB} {A : Type uA}
  [CommSemiring R] [CommSemiring B] [CommSemiring A] [Algebra R B] [Algebra R A]

/-- For commutative semiring `R`-algebras `B`, `A`, the native type `Derivation R B A`
with `Module B A` restricted along `φ`. Thus `d` is `R`-linear, `d 1 = 0`, and
`d (x * y) = φ x * d y + φ y * d x`. The original `R`-action is unchanged. -/
abbrev Along (φ : B →ₐ[R] A) :=
  letI := φ.toRingHom.toModule
  Derivation R B A

namespace Along

variable {φ : B →ₐ[R] A}

/-- For an `R`-derivation along `φ : B →ₐ[R] A`, the Leibniz equation in
multiplicative notation is `d (x*y) = φ x * d y + d x * φ y`. -/
lemma leibniz (d : Along φ) (x y : B) :
    d (x * y) = φ x * d y + d x * φ y := by
  let := φ.toRingHom.toModule
  have h := Derivation.leibniz d x y
  change d (x * y) = φ x * d y + φ y * d x at h
  simpa only [mul_comm (φ y)] using h

/-- Two derivations along `φ` are equal when they agree at every element. -/
@[ext]
lemma ext {d e : Along φ} (h : ∀ x, d x = e x) : d = e := by
  let := φ.toRingHom.toModule
  exact Derivation.ext h

/-- With the `B`-action on `A` restricted along `φ : B →ₐ[R] A`, so that
`b • a = φ b * a`, the tower `R → B → A` is a scalar tower:
`(r • b) • a = r • (b • a)`. -/
lemma isScalarTower (φ : B →ₐ[R] A) :
    letI := φ.toRingHom.toModule
    IsScalarTower R B A := by
  let := φ.toRingHom.toModule
  exact ⟨fun r b a ↦ by
    change φ (r • b) * a = r • (φ b * a)
    have h : φ (r • b) = r • φ b := φ.toLinearMap.map_smul r b
    rw [h, smul_mul_assoc]⟩

/-- For equal base maps `h : φ = ψ`, the derivation along `φ` obtained by transporting
a derivation along `ψ`; its values are those of the original (`rebase_apply`). -/
def rebase {ψ : B →ₐ[R] A} (h : φ = ψ) (d : Along ψ) : Along φ := h ▸ d

/-- Transport along equality of base maps does not change any derivation value. -/
@[simp]
lemma rebase_apply {ψ : B →ₐ[R] A} (h : φ = ψ) (d : Along ψ) (x : B) :
    rebase h d x = d x := by
  subst ψ
  rfl

/-- Postcomposition by `g : A →ₐ[R] C` sends an `R`-derivation along `φ`
to the derivation along `g.comp φ` with value `x ↦ g (d x)`. All three algebra
carriers and the scalar ring may have independent universes. -/
def map {C : Type uC} [CommSemiring C] [Algebra R C]
    (g : A →ₐ[R] C) (d : Along φ) : Along (g.comp φ) := by
  letI := φ.toRingHom.toModule
  letI := (g.comp φ).toRingHom.toModule
  exact
    { toLinearMap := g.toLinearMap.comp d.toLinearMap
      map_one_eq_zero' := by simp
      leibniz' x y := by
        change g (d (x * y)) = g (φ x) * g (d y) + g (φ y) * g (d x)
        rw [Derivation.leibniz]
        exact g.map_add _ _ |>.trans
          (congrArg₂ (· + ·) (g.map_mul _ _) (g.map_mul _ _)) }

/-- The value of a postcomposed derivation is `g (d x)`. -/
@[simp]
lemma map_apply {C : Type uC} [CommSemiring C] [Algebra R C]
    (g : A →ₐ[R] C) (d : Along φ) (x : B) : map g d x = g (d x) := rfl

end Along
end Derivation

namespace DualNumber

variable {R : Type uR} {B : Type uB} {A : Type uA}
  [CommSemiring R] [CommSemiring B] [CommSemiring A] [Algebra R B] [Algebra R A]

/-- For an `R`-algebra map `f : A →ₐ[R] B`, the `R`-algebra map
`A[ε] →ₐ[R] B[ε]` applying `f` to both coefficients: `(a, b) ↦ (f a, f b)`. -/
def mapAlgHom (f : A →ₐ[R] B) : DualNumber A →ₐ[R] DualNumber B :=
  lift ⟨((TrivSqZeroExt.inlAlgHom R B B).comp f, eps), eps_mul_eps,
    fun _ ↦ commute_eps_left _⟩

/-- The reduced coefficient of `mapAlgHom f z` is `f z.fst`. -/
@[simp]
lemma fst_mapAlgHom (f : A →ₐ[R] B) (z : DualNumber A) :
    (mapAlgHom f z).fst = f z.fst := by
  simp [mapAlgHom, lift_apply_apply]

/-- The infinitesimal coefficient of `mapAlgHom f z` is `f z.snd`. -/
@[simp]
lemma snd_mapAlgHom (f : A →ₐ[R] B) (z : DualNumber A) :
    (mapAlgHom f z).snd = f z.snd := by
  simp [mapAlgHom, lift_apply_apply]

/-- Mapping both dual coefficients by the identity is the identity algebra map. -/
@[simp]
lemma mapAlgHom_id : mapAlgHom (AlgHom.id R A) = AlgHom.id R (DualNumber A) := by
  ext z <;> simp

/-- Mapping both dual coefficients respects composition of algebra maps. -/
@[simp]
lemma mapAlgHom_comp {C : Type uC} [CommSemiring C] [Algebra R C]
    (f : A →ₐ[R] B) (g : B →ₐ[R] C) :
    mapAlgHom (g.comp f) = (mapAlgHom g).comp (mapAlgHom f) := by
  ext z <;> simp

/-- For `e : A ≃ₐ[R] B`, the `R`-algebra equivalence `A[ε] ≃ₐ[R] B[ε]` applying `e`
to both coefficients; its inverse applies `e.symm` to both coefficients. -/
def mapAlgEquiv (e : A ≃ₐ[R] B) : DualNumber A ≃ₐ[R] DualNumber B :=
  AlgEquiv.ofAlgHom (mapAlgHom e.toAlgHom) (mapAlgHom e.symm.toAlgHom)
    (by ext z <;> simp) (by ext z <;> simp)

/-- `mapAlgEquiv e` applies `e` to both coefficients. -/
@[simp]
lemma mapAlgEquiv_apply (e : A ≃ₐ[R] B) (z : DualNumber A) :
    mapAlgEquiv e z = mapAlgHom e.toAlgHom z := rfl

/-- The inverse of `mapAlgEquiv e` applies `e.symm` to both coefficients. -/
@[simp]
lemma mapAlgEquiv_symm_apply (e : A ≃ₐ[R] B) (z : DualNumber B) :
    (mapAlgEquiv e).symm z = mapAlgHom e.symm.toAlgHom z := rfl

/-- The reduction `b ↦ (F b).fst` of `F : B →ₐ[R] A[ε]`: the composite of `F` with
the first-coefficient algebra map `A[ε] →ₐ[R] A`. -/
def baseAlgHom (F : B →ₐ[R] DualNumber A) : B →ₐ[R] A :=
  (TrivSqZeroExt.fstHom R A A).comp F

/-- The second coefficient `b ↦ (F b).snd` of `F : B →ₐ[R] A[ε]`, as a derivation
along `baseAlgHom F`, the target `B`-action on `A` being restricted along that map. -/
def tangentDerivation (F : B →ₐ[R] DualNumber A) :
    Derivation.Along (baseAlgHom F) := by
  letI := (baseAlgHom F).toRingHom.toModule
  exact
    { toLinearMap := ((TrivSqZeroExt.sndHom A A).restrictScalars R).comp F.toLinearMap
      map_one_eq_zero' := by simp
      leibniz' x y := by
        change (F (x * y)).snd = (F x).fst * (F y).snd + (F y).fst * (F x).snd
        rw [map_mul, snd_mul, mul_comm (F y).fst] }

/-- For an `R`-algebra map `φ : B →ₐ[R] A` and a derivation `d` along `φ`,
the `R`-algebra map `B →ₐ[R] A[ε]` given by `b ↦ (φ b, d b)`. -/
def liftDerivation (φ : B →ₐ[R] A) (d : Derivation.Along φ) :
    B →ₐ[R] DualNumber A := by
  letI := φ.toRingHom.toModule
  exact
    { toFun x := (φ x, d x)
      map_one' := by ext <;> simp
      map_mul' x y := by
        apply TrivSqZeroExt.ext
        · exact φ.map_mul x y
        · exact Derivation.Along.leibniz d x y
      map_zero' := by ext <;> simp
      map_add' x y := by
        apply TrivSqZeroExt.ext
        · exact φ.map_add x y
        · exact d.map_add x y
      commutes' r := by
        apply TrivSqZeroExt.ext
        · exact φ.commutes r
        · exact d.map_algebraMap r }

/-- The equivalence `(B →ₐ[R] A[ε]) ≃ Σ φ : B →ₐ[R] A, Derivation.Along φ` sending `F`
to `⟨baseAlgHom F, tangentDerivation F⟩`, with inverse `⟨φ, d⟩ ↦ liftDerivation φ d`.
The commutative semirings `R`, `B`, `A` lie in independent universes. -/
def algHomEquivDerivation (R : Type uR) (B : Type uB) (A : Type uA)
    [CommSemiring R] [CommSemiring B] [CommSemiring A] [Algebra R B] [Algebra R A] :
    (B →ₐ[R] DualNumber A) ≃ Σ φ : B →ₐ[R] A, Derivation.Along φ where
  toFun F := ⟨baseAlgHom F, tangentDerivation F⟩
  invFun p := liftDerivation p.1 p.2
  left_inv F := by ext x <;> rfl
  right_inv p := by
    rcases p with ⟨φ, d⟩
    rfl

end DualNumber

namespace Derivation.Along

variable {R : Type uR} {B : Type uB} {A : Type uA}
  [CommSemiring R] [CommSemiring B] [CommSemiring A] [Algebra R B] [Algebra R A]
  {φ : B →ₐ[R] DualNumber A}

/-- For a derivation `d` along `φ : B →ₐ[R] A[ε]`, the derivation `b ↦ (d b).fst`
along `DualNumber.baseAlgHom φ`. -/
def fst (d : Derivation.Along φ) : Derivation.Along (DualNumber.baseAlgHom φ) :=
  map (TrivSqZeroExt.fstHom R A A) d

end Derivation.Along

namespace Derivation.Along

variable {R : Type uR} {B : Type uB} {A : Type uA}
  [CommSemiring R] [CommSemiring B] [CommRing A] [Algebra R B] [Algebra R A]
  {φ : B →ₐ[R] DualNumber A}

/-- For a commutative ring `A` and two derivations `d`, `e` along the same map
`φ : B →ₐ[R] A[ε]` with `fst d = fst e`, the difference of second coefficients
`b ↦ (d b).snd - (e b).snd` as a derivation along `DualNumber.baseAlgHom φ`. -/
def sndSub (d e : Derivation.Along φ) (hfst : fst d = fst e) :
    Derivation.Along (DualNumber.baseAlgHom φ) := by
  letI := φ.toRingHom.toModule
  letI := (DualNumber.baseAlgHom φ).toRingHom.toModule
  exact
    { toLinearMap := ((TrivSqZeroExt.sndHom A A).restrictScalars R).comp
        (d.toLinearMap - e.toLinearMap)
      map_one_eq_zero' := by simp
      leibniz' x y := by
        have hx : (d x).fst = (e x).fst := Derivation.congr_fun hfst x
        have hy : (d y).fst = (e y).fst := Derivation.congr_fun hfst y
        change (d (x * y)).snd - (e (x * y)).snd =
          (φ x).fst * ((d y).snd - (e y).snd) +
            (φ y).fst * ((d x).snd - (e x).snd)
        rw [leibniz d, leibniz e]
        simp only [TrivSqZeroExt.snd_add, DualNumber.snd_mul, hx, hy]
        ring }

end Derivation.Along

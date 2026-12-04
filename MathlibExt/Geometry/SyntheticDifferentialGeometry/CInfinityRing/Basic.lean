/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import MathlibExt.Geometry.SyntheticDifferentialGeometry.CInfinityRing.Operations

/-!
# C∞-rings and their induced real algebras

A C∞-ring has one operation for every smooth function `ℝⁿ → ℝ`, in every finite
arity, including zero. Its primitive laws are projection and substitution. Addition,
multiplication, negation, and real constants are interpretations of the corresponding
smooth operations. Homomorphisms preserve all smooth operations, not just polynomials.

Carriers may belong to any universe. No topology, nontriviality, finite generation,
or pre-existing real-algebra structure is part of the definition.

## References

* A. Kock, *Synthetic Differential Geometry*, second edition (2006), §III.5.
* I. Moerdijk and G. E. Reyes, *Models for Smooth Infinitesimal Analysis* (1991), §I.1.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped ContDiff Manifold

namespace SyntheticDifferentialGeometry

universe u v w

/-- A C∞-ring is a carrier with operations `eval f : Aⁿ → A` for every smooth
`f : ℝⁿ → ℝ`, for all `n ≥ 0`. The coordinate operations are projections, and
`eval (f[gᵢ]) a = eval f (fun i ↦ eval (g i) a)` for every substitution. -/
structure CInfinityRing where
  /-- The underlying set, in an arbitrary universe. -/
  Carrier : Type u
  /-- Interpretation of a smooth operation of any finite arity, including zero. -/
  eval {n : ℕ} : SmoothOperation n → (Fin n → Carrier) → Carrier
  /-- Interpretation of the `i`-th coordinate operation returns the `i`-th input. -/
  eval_proj {n : ℕ} (i : Fin n) (a : Fin n → Carrier) :
    eval (SmoothOperation.proj n i) a = a i
  /-- Interpretation commutes with substitution of all smooth finite-arity operations. -/
  eval_subst {n m : ℕ} (f : SmoothOperation n) (g : Fin n → SmoothOperation m)
      (a : Fin m → Carrier) :
    eval (f.subst g) a = eval f (fun i ↦ eval (g i) a)

namespace CInfinityRing

/-- A bundled C∞-ring is coerced to its underlying carrier. -/
instance : CoeSort CInfinityRing.{u} (Type u) := ⟨Carrier⟩

attribute [simp] eval_proj

/-- The element of a C∞-ring interpreting the nullary constant with real value `r`. -/
def scalar (R : CInfinityRing.{u}) (r : ℝ) : R :=
  R.eval (SmoothOperation.constant 0 r) Fin.elim0

/-- In every arity, interpreting the constant operation of value `r` gives the
same element as the nullary constant, independently of the inputs. -/
@[simp]
lemma eval_constant (R : CInfinityRing.{u}) {n : ℕ} (r : ℝ) (a : Fin n → R) :
    R.eval (SmoothOperation.constant n r) a = R.scalar r := by
  have h := R.eval_subst (SmoothOperation.constant 0 r)
    (fun i : Fin 0 ↦ Fin.elim0 i) a
  rw [SmoothOperation.constant_subst] at h
  refine h.trans ?_
  congr 1
  funext i
  exact Fin.elim0 i

/-- Every nullary smooth operation is interpreted as its real value at the
unique zero-dimensional point. -/
lemma eval_nullary (R : CInfinityRing.{u}) (f : SmoothOperation 0) (a : Fin 0 → R) :
    R.eval f a = R.scalar (f 0) := by
  have hf : f = SmoothOperation.constant 0 (f 0) := by
    ext x
    exact congrArg f (Subsingleton.elim x 0)
  rw [hf]
  simp only [R.eval_constant, SmoothOperation.constant_apply]

/-- Zero in a C∞-ring is the interpretation of the nullary real constant zero. -/
instance instZero (R : CInfinityRing.{u}) : Zero R := ⟨R.scalar 0⟩

/-- One in a C∞-ring is the interpretation of the nullary real constant one. -/
instance instOne (R : CInfinityRing.{u}) : One R := ⟨R.scalar 1⟩

/-- Addition in a C∞-ring is interpretation of the smooth operation `(x₀,x₁) ↦ x₀+x₁`. -/
instance instAdd (R : CInfinityRing.{u}) : Add R :=
  ⟨fun a b ↦ R.eval (SmoothOperation.proj 2 0 + SmoothOperation.proj 2 1) ![a, b]⟩

/-- Multiplication in a C∞-ring is interpretation of `(x₀,x₁) ↦ x₀*x₁`. -/
instance instMul (R : CInfinityRing.{u}) : Mul R :=
  ⟨fun a b ↦ R.eval (SmoothOperation.proj 2 0 * SmoothOperation.proj 2 1) ![a, b]⟩

/-- Negation in a C∞-ring is interpretation of the unary smooth operation `x₀ ↦ -x₀`. -/
instance instNeg (R : CInfinityRing.{u}) : Neg R :=
  ⟨fun a ↦ R.eval (-SmoothOperation.proj 1 0) ![a]⟩

/-- Interpreting the zero smooth function gives zero in the C∞-ring. -/
@[simp]
lemma eval_zero (R : CInfinityRing.{u}) {n : ℕ} (a : Fin n → R) :
    R.eval (0 : SmoothOperation n) a = 0 := R.eval_constant 0 a

/-- Interpreting the constant-one smooth function gives one in the C∞-ring. -/
@[simp]
lemma eval_one (R : CInfinityRing.{u}) {n : ℕ} (a : Fin n → R) :
    R.eval (1 : SmoothOperation n) a = 1 := R.eval_constant 1 a

/-- Interpretation preserves pointwise addition of smooth functions. -/
@[simp]
lemma eval_add (R : CInfinityRing.{u}) {n : ℕ} (f g : SmoothOperation n) (a : Fin n → R) :
    R.eval (f + g) a = R.eval f a + R.eval g a := by
  have h := R.eval_subst (SmoothOperation.proj 2 0 + SmoothOperation.proj 2 1) ![f, g] a
  simp only [SmoothOperation.add_subst, SmoothOperation.proj_subst, Matrix.cons_val] at h
  change R.eval (f + g) a =
    R.eval (SmoothOperation.proj 2 0 + SmoothOperation.proj 2 1) ![R.eval f a, R.eval g a]
  rw [h]
  congr 1
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun i ↦ Fin.elim0 i)) i

/-- Interpretation preserves pointwise multiplication of smooth functions. -/
@[simp]
lemma eval_mul (R : CInfinityRing.{u}) {n : ℕ} (f g : SmoothOperation n) (a : Fin n → R) :
    R.eval (f * g) a = R.eval f a * R.eval g a := by
  have h := R.eval_subst (SmoothOperation.proj 2 0 * SmoothOperation.proj 2 1) ![f, g] a
  simp only [SmoothOperation.mul_subst, SmoothOperation.proj_subst, Matrix.cons_val] at h
  change R.eval (f * g) a =
    R.eval (SmoothOperation.proj 2 0 * SmoothOperation.proj 2 1) ![R.eval f a, R.eval g a]
  rw [h]
  congr 1
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun i ↦ Fin.elim0 i)) i

/-- Interpretation preserves pointwise negation of smooth functions. -/
@[simp]
lemma eval_neg (R : CInfinityRing.{u}) {n : ℕ} (f : SmoothOperation n) (a : Fin n → R) :
    R.eval (-f) a = -R.eval f a := by
  have h := R.eval_subst (-SmoothOperation.proj 1 0) ![f] a
  simp only [SmoothOperation.neg_subst, SmoothOperation.proj_subst, Matrix.cons_val] at h
  change R.eval (-f) a = R.eval (-SmoothOperation.proj 1 0) ![R.eval f a]
  rw [h]
  congr 1
  funext i
  exact Fin.cases rfl (fun i ↦ Fin.elim0 i) i

/-- The commutative ring structure induced by interpreting the smooth ring operations.
The additive and multiplicative identities are the nullary constants zero and one. -/
instance instCommRing (R : CInfinityRing.{u}) : CommRing R where
  add_assoc a b c := by
    simpa only [eval_add, eval_mul, eval_neg, eval_zero, eval_one, eval_proj,
      Matrix.cons_val] using congrArg (fun f : SmoothOperation 3 ↦ R.eval f ![a, b, c])
      (add_assoc (SmoothOperation.proj 3 0) (SmoothOperation.proj 3 1)
        (SmoothOperation.proj 3 2))
  zero_add a := by
    simpa only [eval_add, eval_mul, eval_neg, eval_zero, eval_one, eval_proj,
      Matrix.cons_val] using congrArg (fun f : SmoothOperation 1 ↦ R.eval f ![a])
      (zero_add (SmoothOperation.proj 1 0))
  add_zero a := by
    simpa only [eval_add, eval_mul, eval_neg, eval_zero, eval_one, eval_proj,
      Matrix.cons_val] using congrArg (fun f : SmoothOperation 1 ↦ R.eval f ![a])
      (add_zero (SmoothOperation.proj 1 0))
  add_comm a b := by
    simpa only [eval_add, eval_mul, eval_neg, eval_zero, eval_one, eval_proj,
      Matrix.cons_val] using congrArg (fun f : SmoothOperation 2 ↦ R.eval f ![a, b])
      (add_comm (SmoothOperation.proj 2 0) (SmoothOperation.proj 2 1))
  neg_add_cancel a := by
    simpa only [eval_add, eval_mul, eval_neg, eval_zero, eval_one, eval_proj,
      Matrix.cons_val] using congrArg (fun f : SmoothOperation 1 ↦ R.eval f ![a])
      (neg_add_cancel (SmoothOperation.proj 1 0))
  mul_assoc a b c := by
    simpa only [eval_add, eval_mul, eval_neg, eval_zero, eval_one, eval_proj,
      Matrix.cons_val] using congrArg (fun f : SmoothOperation 3 ↦ R.eval f ![a, b, c])
      (mul_assoc (SmoothOperation.proj 3 0) (SmoothOperation.proj 3 1)
        (SmoothOperation.proj 3 2))
  one_mul a := by
    simpa only [eval_add, eval_mul, eval_neg, eval_zero, eval_one, eval_proj,
      Matrix.cons_val] using congrArg (fun f : SmoothOperation 1 ↦ R.eval f ![a])
      (one_mul (SmoothOperation.proj 1 0))
  mul_one a := by
    simpa only [eval_add, eval_mul, eval_neg, eval_zero, eval_one, eval_proj,
      Matrix.cons_val] using congrArg (fun f : SmoothOperation 1 ↦ R.eval f ![a])
      (mul_one (SmoothOperation.proj 1 0))
  mul_comm a b := by
    simpa only [eval_add, eval_mul, eval_neg, eval_zero, eval_one, eval_proj,
      Matrix.cons_val] using congrArg (fun f : SmoothOperation 2 ↦ R.eval f ![a, b])
      (mul_comm (SmoothOperation.proj 2 0) (SmoothOperation.proj 2 1))
  left_distrib a b c := by
    simpa only [eval_add, eval_mul, eval_neg, eval_zero, eval_one, eval_proj,
      Matrix.cons_val] using congrArg (fun f : SmoothOperation 3 ↦ R.eval f ![a, b, c])
      (mul_add (SmoothOperation.proj 3 0) (SmoothOperation.proj 3 1)
        (SmoothOperation.proj 3 2))
  right_distrib a b c := by
    simpa only [eval_add, eval_mul, eval_neg, eval_zero, eval_one, eval_proj,
      Matrix.cons_val] using congrArg (fun f : SmoothOperation 3 ↦ R.eval f ![a, b, c])
      (add_mul (SmoothOperation.proj 3 0) (SmoothOperation.proj 3 1)
        (SmoothOperation.proj 3 2))
  zero_mul a := by
    simpa only [eval_add, eval_mul, eval_neg, eval_zero, eval_one, eval_proj,
      Matrix.cons_val] using congrArg (fun f : SmoothOperation 1 ↦ R.eval f ![a])
      (zero_mul (SmoothOperation.proj 1 0))
  mul_zero a := by
    simpa only [eval_add, eval_mul, eval_neg, eval_zero, eval_one, eval_proj,
      Matrix.cons_val] using congrArg (fun f : SmoothOperation 1 ↦ R.eval f ![a])
      (mul_zero (SmoothOperation.proj 1 0))
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast := Nat.unaryCast
  intCast := @Int.castDef R ⟨Nat.unaryCast⟩ (instNeg R)

/-- The unital ring homomorphism `ℝ → R` given by nullary smooth constants. -/
def scalarHom (R : CInfinityRing.{u}) : ℝ →+* R where
  toFun := R.scalar
  map_zero' := rfl
  map_one' := rfl
  map_add' r s := R.eval_add (SmoothOperation.constant 0 r)
    (SmoothOperation.constant 0 s) Fin.elim0
  map_mul' r s := R.eval_mul (SmoothOperation.constant 0 r)
    (SmoothOperation.constant 0 s) Fin.elim0

/-- The real-algebra structure on a C∞-ring induced by its nullary constant homomorphism. -/
instance instAlgebra (R : CInfinityRing.{u}) : Algebra ℝ R := R.scalarHom.toAlgebra

/-- The induced real-algebra map takes `r` to the interpretation of the nullary constant `r`. -/
@[simp]
lemma algebraMap_eq_scalar (R : CInfinityRing.{u}) (r : ℝ) :
    algebraMap ℝ R r = R.scalar r := rfl

/-- Interpretation commutes with scalar multiplication of smooth functions by real constants. -/
@[simp]
lemma eval_smul (R : CInfinityRing.{u}) {n : ℕ} (r : ℝ)
    (f : SmoothOperation n) (a : Fin n → R) :
    R.eval (r • f) a = r • R.eval f a := by
  change R.eval (SmoothOperation.constant n r * f) a = R.scalar r * R.eval f a
  rw [R.eval_mul, R.eval_constant]

/-- The real C∞-ring: each smooth operation acts by its ordinary evaluation on real inputs. -/
def real : CInfinityRing.{0} where
  Carrier := ℝ
  eval f a := f (WithLp.toLp 2 a)
  eval_proj _ _ := rfl
  eval_subst _ _ _ := rfl

/-- The induced real algebra of the real C∞-ring is isomorphic to the ordinary real algebra
by the identity function in both directions. -/
def realAlgEquiv : real ≃ₐ[ℝ] ℝ where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- A homomorphism of C∞-rings is a function preserving every smooth operation,
including nullary constants: `h (R.eval f a) = S.eval f (fun i ↦ h (a i))`. -/
structure Hom (R : CInfinityRing.{u}) (S : CInfinityRing.{v}) where
  /-- The underlying function. -/
  toFun : R → S
  /-- Preservation of all smooth operations of all finite arities. -/
  map_eval {n : ℕ} (f : SmoothOperation n) (a : Fin n → R) :
    toFun (R.eval f a) = S.eval f (fun i ↦ toFun (a i))

namespace Hom

variable {R : CInfinityRing.{u}} {S : CInfinityRing.{v}} {T : CInfinityRing.{w}}

/-- C∞-ring homomorphisms are functions, with equality determined by their underlying functions. -/
instance : FunLike (Hom R S) R S where
  coe := toFun
  coe_injective h k hhk := by
    cases h
    cases k
    cases hhk
    rfl

/-- C∞-ring homomorphisms with the same value at every element are equal. -/
@[ext]
lemma ext {h k : Hom R S} (hhk : ∀ x, h x = k x) : h = k :=
  DFunLike.ext h k hhk

/-- The identity homomorphism of a C∞-ring. -/
def id (R : CInfinityRing.{u}) : Hom R R where
  toFun := _root_.id
  map_eval _ _ := rfl

/-- Composition of C∞-ring homomorphisms, with underlying function `k ∘ h`. -/
def comp (k : Hom S T) (h : Hom R S) : Hom R T where
  toFun := k.toFun ∘ h.toFun
  map_eval f a := by
    change k.toFun (h.toFun (R.eval f a)) = T.eval f (fun i ↦ k.toFun (h.toFun (a i)))
    rw [h.map_eval, k.map_eval]

/-- The composite of C∞-ring homomorphisms acts by function composition. -/
@[simp]
lemma comp_apply (k : Hom S T) (h : Hom R S) (x : R) : k.comp h x = k (h x) := rfl

/-- The identity C∞-ring homomorphism fixes every element. -/
@[simp]
lemma id_apply (R : CInfinityRing.{u}) (x : R) : id R x = x := rfl

/-- Every C∞-ring homomorphism preserves the real elements defined by nullary constants. -/
@[simp]
lemma map_scalar (h : Hom R S) (r : ℝ) : h (R.scalar r) = S.scalar r := by
  have hh := h.map_eval (SmoothOperation.constant 0 r) Fin.elim0
  rw [S.eval_constant] at hh
  exact hh

/-- The underlying real-algebra homomorphism of an operation-preserving homomorphism. -/
def toAlgHom (h : Hom R S) : R →ₐ[ℝ] S where
  toFun := h
  map_zero' := h.map_scalar 0
  map_one' := h.map_scalar 1
  map_add' a b := by
    change h.toFun (a + b) = h.toFun a + h.toFun b
    simpa only [eval_add, eval_proj, Matrix.cons_val] using
      h.map_eval (SmoothOperation.proj 2 0 + SmoothOperation.proj 2 1) ![a, b]
  map_mul' a b := by
    change h.toFun (a * b) = h.toFun a * h.toFun b
    simpa only [eval_mul, eval_proj, Matrix.cons_val] using
      h.map_eval (SmoothOperation.proj 2 0 * SmoothOperation.proj 2 1) ![a, b]
  commutes' := h.map_scalar

/-- Taking the underlying real-algebra homomorphism does not change the value
of a C∞-homomorphism. -/
@[simp]
lemma toAlgHom_apply (h : Hom R S) (x : R) : h.toAlgHom x = h x := rfl

/-- The underlying algebra homomorphisms of equal C∞-homomorphisms determine those homomorphisms. -/
lemma toAlgHom_injective : Function.Injective (toAlgHom : Hom R S → R →ₐ[ℝ] S) := by
  intro h k hhk
  exact ext (fun x ↦ DFunLike.congr_fun hhk x)

end Hom

/-- C∞-rings in one carrier universe form a category, with operation-preserving
homomorphisms, identity functions, and ordinary function composition. -/
instance : Category CInfinityRing.{u} where
  Hom R S := Hom R S
  id R := Hom.id R
  comp h k := k.comp h
  id_comp _ := by ext x; rfl
  comp_id _ := by ext x; rfl
  assoc _ _ _ := by ext x; rfl

/-- The concrete category of C∞-rings uses their carriers and the underlying functions
of their operation-preserving homomorphisms. -/
instance : ConcreteCategory.{u} CInfinityRing.{u} (fun R S ↦ Hom R S) where
  hom f := f
  ofHom f := f
  hom_ofHom _ := rfl
  ofHom_hom _ := rfl
  id_apply _ := rfl
  comp_apply _ _ _ := rfl

end CInfinityRing

end SyntheticDifferentialGeometry

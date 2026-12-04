/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.GradedAlgebra.AlgHom
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Data.ZMod.IntUnitsPower
import Mathlib.Tactic.FinCases

/-!
# Parity involutions and supercommutative algebras

A `SuperCommAlgebra R A` supplies an involutive `R`-algebra endomorphism of an
associative unital algebra. Its fixed elements are central, and elements negated
by parity anticommute. The scalar ring is commutative; the algebra need not be.

The homogeneous submodules are Mathlib eigenspaces, and grading-preserving maps
are native `GradedAlgHom`s. No invertibility of two is needed for the primitive
laws. The square of an odd element is zero only when multiplication by two can
be cancelled. A direct-sum grading is separate from the parity involution.
-/

@[expose] public section

universe u v w

variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]
variable {B : Type w} [Ring B] [Algebra R B]

/-- Additional supercommutative algebra data on an associative unital `R`-algebra `A`, for a
commutative ring `R`: an `R`-algebra map `parity` satisfying `parity (parity x) = x`,
`x*y = y*x` whenever `parity x = x`, and `x*y = -(y*x)` whenever both arguments
are negated by parity. Neither a splitting nor cancellation of two is assumed. -/
structure SuperCommAlgebra (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A] where
  /-- The parity endomorphism of the existing algebra. -/
  parity : A →ₐ[R] A
  /-- Parity applied twice is the identity. -/
  involutive : Function.Involutive parity
  /-- Fixed elements commute with all elements. -/
  even_central : ∀ x, parity x = x → ∀ y, x * y = y * x
  /-- Two elements negated by parity anticommute. -/
  odd_anticomm : ∀ x y, parity x = -x → parity y = -y → x * y = -(y * x)

namespace ZMod

/-- Every element of `ZMod 2` is zero or one. -/
theorem eq_zero_or_one (i : ZMod 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

end ZMod

namespace AlgHom

/-- For an endomorphism `p` of an `R`-algebra, the parity piece of degree `i : ZMod 2`
is its `+1` eigenspace if `i = 0`, and its `-1` eigenspace otherwise. This
submodule family does not itself assert involutivity or a direct-sum splitting. -/
def parityPiece (p : A →ₐ[R] A) (i : ZMod 2) : Submodule R A :=
  if i = 0 then Module.End.eigenspace p.toLinearMap 1
    else Module.End.eigenspace p.toLinearMap (-1)

/-- Membership in degree zero means that the algebra endomorphism fixes the element. -/
@[simp]
theorem mem_parityPiece_zero (p : A →ₐ[R] A) (x : A) :
    x ∈ p.parityPiece 0 ↔ p x = x := by
  simp [parityPiece]

/-- Membership in degree one means that the algebra endomorphism negates the element. -/
@[simp]
theorem mem_parityPiece_one (p : A →ₐ[R] A) (x : A) :
    x ∈ p.parityPiece 1 ↔ p x = -x := by
  simp [parityPiece]

/-- On a parity piece, the endomorphism acts by Mathlib's degree-sign action. -/
theorem apply_of_mem_parityPiece (p : A →ₐ[R] A) {i : ZMod 2} {x : A}
    (hx : x ∈ p.parityPiece i) : p x = (-1 : ℤˣ) ^ i • x := by
  rcases ZMod.eq_zero_or_one i with rfl | rfl
  · simpa using (p.mem_parityPiece_zero x).mp hx
  · simpa using (p.mem_parityPiece_one x).mp hx

/-- The eigenspaces of an algebra endomorphism satisfy the degree-zero unit and
sum-degree multiplication laws, without assuming a direct-sum decomposition. -/
instance parityPieceGradedMonoid (p : A →ₐ[R] A) : SetLike.GradedMonoid p.parityPiece where
  one_mem := by simp
  mul_mem i j x y hx hy := by
    have h11 : (1 + 1 : ZMod 2) = 0 := rfl
    rcases ZMod.eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.eq_zero_or_one j with rfl | rfl <;>
      simp_all [map_mul]

/-- A parity-commuting `R`-algebra map preserves the corresponding eigenspaces in
independent carrier universes. No involutivity or splitting is needed. -/
theorem map_mem_parityPiece (p : A →ₐ[R] A) (q : B →ₐ[R] B) (f : A →ₐ[R] B)
    (hf : ∀ x, f (p x) = q (f x)) {i : ZMod 2} {x : A}
    (hx : x ∈ p.parityPiece i) : f x ∈ q.parityPiece i := by
  rcases ZMod.eq_zero_or_one i with rfl | rfl
  · simp only [mem_parityPiece_zero, ← hf, (p.mem_parityPiece_zero x).mp hx]
  · simp only [mem_parityPiece_one, ← hf, (p.mem_parityPiece_one x).mp hx, map_neg]

/-- Regard a parity-commuting algebra map as a native graded map when both
`±1` eigenspace families have supplied direct-sum gradings. Those gradings
force both carriers to be two-torsion-free. Its underlying map is `f`; this
specialization does not replace arbitrary native gradings in characteristic two. -/
def toParityGradedHom (p : A →ₐ[R] A) (q : B →ₐ[R] B)
    [GradedAlgebra p.parityPiece] [GradedAlgebra q.parityPiece]
    (f : A →ₐ[R] B) (hf : ∀ x, f (p x) = q (f x)) :
    p.parityPiece →ₐᵍ[R] q.parityPiece where
  __ := f
  map_mem hx := map_mem_parityPiece p q f hf hx

/-- The parity-graded adaptation retains the original algebra map exactly. -/
@[simp]
theorem toParityGradedHom_toAlgHom (p : A →ₐ[R] A) (q : B →ₐ[R] B)
    [GradedAlgebra p.parityPiece] [GradedAlgebra q.parityPiece]
    (f : A →ₐ[R] B) (hf : ∀ x, f (p x) = q (f x)) :
    (toParityGradedHom p q f hf).toAlgHom = f := rfl

end AlgHom

namespace SuperCommAlgebra

/-- Two homogeneous elements in a supercommutative algebra commute with the Koszul sign
`(-1)^(i*j)`. This uses the primitive centrality and anticommutation laws only. -/
theorem mul_comm_of_mem (S : SuperCommAlgebra R A) {i j : ZMod 2}
    {x y : A} (hx : x ∈ S.parity.parityPiece i) (hy : y ∈ S.parity.parityPiece j) :
    x * y = (-1 : ℤˣ) ^ (i * j) • (y * x) := by
  rcases ZMod.eq_zero_or_one i with rfl | rfl <;>
    rcases ZMod.eq_zero_or_one j with rfl | rfl
  · simpa using S.even_central x ((S.parity.mem_parityPiece_zero x).mp hx) y
  · simpa using S.even_central x ((S.parity.mem_parityPiece_zero x).mp hx) y
  · simpa using (S.even_central y ((S.parity.mem_parityPiece_zero y).mp hy) x).symm
  · simpa using S.odd_anticomm x y
      ((S.parity.mem_parityPiece_one x).mp hx) ((S.parity.mem_parityPiece_one y).mp hy)

/-- In a supercommutative algebra over `R`, an odd element squares to zero if `2 • z = 0`
implies `z = 0` in the underlying algebra. Invertibility of two is not required. -/
theorem odd_sq_eq_zero (S : SuperCommAlgebra R A)
    (cancel_two : ∀ z : A, (2 : R) • z = 0 → z = 0) {x : A}
    (hx : S.parity x = -x) : x * x = 0 := by
  apply cancel_two
  rw [two_smul R]
  exact eq_neg_iff_add_eq_zero.mp (S.odd_anticomm x x hx hx)

/-- The fixed and negated eigenspaces of parity meet only in zero when `2 • z = 0`
implies `z = 0`. This assertion does not require a splitting or a field. -/
theorem eq_zero_of_fixed_of_negated (S : SuperCommAlgebra R A)
    (cancel_two : ∀ z : A, (2 : R) • z = 0 → z = 0) {x : A}
    (he : S.parity x = x) (ho : S.parity x = -x) : x = 0 := by
  apply cancel_two
  rw [two_smul R]
  exact eq_neg_iff_add_eq_zero.mp (he.symm.trans ho)

variable (R) (C : Type w) [CommRing C] [Algebra R C]

/-- A commutative `R`-algebra with identity parity. Every element is fixed; the
negated-element law follows directly from `x = -x`, even in characteristic two.
No splitting or cancellation assumption is imposed. -/
def ofCommRing : SuperCommAlgebra R C where
  parity := AlgHom.id R C
  involutive _ := rfl
  even_central x _ y := mul_comm x y
  odd_anticomm x y hx _ := by
    change x = -x at hx
    calc
      x * y = (-x) * y := congrArg (· * y) hx
      _ = -(y * x) := by rw [neg_mul, mul_comm]

end SuperCommAlgebra

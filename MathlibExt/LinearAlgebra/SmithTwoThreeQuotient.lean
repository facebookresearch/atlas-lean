/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Tactic.Module

/-!
# An explicit Smith transformation and its module quotient

For a module $V$ over any ring, the integer matrices
$U=\begin{pmatrix}-1&1\\-3&2\end{pmatrix}$ and
$W=\begin{pmatrix}1&-3\\1&-2\end{pmatrix}$ are invertible and satisfy
$U\operatorname{diag}(2,3)W=\operatorname{diag}(1,6)$. If $6V=0$, the quotient by
$\operatorname{diag}(2,3)$ is computed by the original reader $-3x+2y$, with
inverse class $[(-v,-v)]$. All transformations and round trips are computed.

Source: derived here.
-/

@[expose] public section

noncomputable section

universe u v

namespace LinearMap

variable (R : Type u) [Ring R] (V : Type v) [AddCommGroup V] [Module R V]

/-- **The original diagonal operator.** For an $R$-module $V$, the integer
matrix $\operatorname{diag}(2,3)$ is the $R$-linear map $(x,y)\mapsto(2x,3y)$ on
$V\oplus V$. Integer multiplication commutes with every original $R$ coefficient.

Source: derived here.
-/
def smithTwoThreeDiagonal : Module.End R (V × V) :=
  ((2 : ℤ) • LinearMap.fst R V V).prod ((3 : ℤ) • LinearMap.snd R V V)

/-- **The original Smith input transformation.** For an $R$-module $V$, use the
integer map $W(x,y)=(x-3y,x-2y)$ on $V\oplus V$.

Source: derived here.
-/
def smithTwoThreeInput : Module.End R (V × V) :=
  (LinearMap.fst R V V - (3 : ℤ) • LinearMap.snd R V V).prod
    (LinearMap.fst R V V - (2 : ℤ) • LinearMap.snd R V V)

/-- **The computed inverse input map.** For an $R$-module $V$, the inverse of
$W$ is the original integer map $(x,y)\mapsto(-2x+3y,-x+y)$.

Source: derived here.
-/
def smithTwoThreeInputInv : Module.End R (V × V) :=
  ((-2 : ℤ) • LinearMap.fst R V V + (3 : ℤ) • LinearMap.snd R V V).prod
    (-LinearMap.fst R V V + LinearMap.snd R V V)

/-- **The original Smith output transformation.** For an $R$-module $V$, use
$U(x,y)=(-x+y,-3x+2y)$ on $V\oplus V$.

Source: derived here.
-/
def smithTwoThreeOutput : Module.End R (V × V) :=
  (-LinearMap.fst R V V + LinearMap.snd R V V).prod
    ((-3 : ℤ) • LinearMap.fst R V V + (2 : ℤ) • LinearMap.snd R V V)

/-- **The computed inverse output map.** For an $R$-module $V$, the inverse of
$U$ is the original integer map $(x,y)\mapsto(2x-y,3x-y)$.

Source: derived here.
-/
def smithTwoThreeOutputInv : Module.End R (V × V) :=
  ((2 : ℤ) • LinearMap.fst R V V - LinearMap.snd R V V).prod
    ((3 : ℤ) • LinearMap.fst R V V - LinearMap.snd R V V)

/-- **The computed input linear equivalence.** For any $R$-module $V$, the actual
integer maps $W$ and $W^{-1}$ are inverse $R$-linear maps.

Source: derived here.
-/
def smithTwoThreeInputEquiv : (V × V) ≃ₗ[R] (V × V) :=
  LinearEquiv.ofLinearMap (smithTwoThreeInput R V) (smithTwoThreeInputInv R V)
    (by
      apply LinearMap.ext
      rintro ⟨x, y⟩
      apply Prod.ext <;> dsimp [smithTwoThreeInput, smithTwoThreeInputInv] <;> module)
    (by
      apply LinearMap.ext
      rintro ⟨x, y⟩
      apply Prod.ext <;> dsimp [smithTwoThreeInput, smithTwoThreeInputInv] <;> module)

/-- **The computed output linear equivalence.** For any $R$-module $V$, the actual
integer maps $U$ and $U^{-1}$ are inverse $R$-linear maps.

Source: derived here.
-/
def smithTwoThreeOutputEquiv : (V × V) ≃ₗ[R] (V × V) :=
  LinearEquiv.ofLinearMap (smithTwoThreeOutput R V) (smithTwoThreeOutputInv R V)
    (by
      apply LinearMap.ext
      rintro ⟨x, y⟩
      apply Prod.ext <;> dsimp [smithTwoThreeOutput, smithTwoThreeOutputInv] <;> module)
    (by
      apply LinearMap.ext
      rintro ⟨x, y⟩
      apply Prod.ext <;> dsimp [smithTwoThreeOutput, smithTwoThreeOutputInv] <;> module)

/-- **The literal Smith normalization.** For an $R$-module $V$, the original
computed maps satisfy $U\operatorname{diag}(2,3)W=\operatorname{diag}(1,6)$ on every
pair of original module elements.

Source: derived here.
-/
theorem smithTwoThree_normalization :
    (smithTwoThreeOutput R V).comp
        ((smithTwoThreeDiagonal R V).comp (smithTwoThreeInput R V)) =
      (LinearMap.fst R V V).prod ((6 : ℤ) • LinearMap.snd R V V) := by
  apply LinearMap.ext
  rintro ⟨x, y⟩
  apply Prod.ext <;>
    dsimp [smithTwoThreeOutput, smithTwoThreeDiagonal, smithTwoThreeInput] <;> module

/-- **The original Smith quotient reader.** For an $R$-module $V$, take the
second component of the actual output transformation: $(x,y)\mapsto-3x+2y$.

Source: derived here.
-/
def smithTwoThreeReader : (V × V) →ₗ[R] V :=
  (LinearMap.snd R V V).comp (smithTwoThreeOutput R V)

variable (h6 : ∀ x : V, (6 : ℤ) • x = 0)

/-- **The Smith reader kills the original diagonal image when $6V=0$.** For an
$R$-module $V$ annihilated by six, the original invertible input transformation
and computed Smith normalization show that $-3x+2y$ vanishes on
$\operatorname{diag}(2,3)V^2$.

Source: derived here.
-/
theorem smithTwoThreeReader_diagonal :
    (smithTwoThreeReader R V).comp (smithTwoThreeDiagonal R V) = 0 := by
  apply LinearMap.ext
  intro z
  obtain ⟨w, rfl⟩ := (smithTwoThreeInputEquiv R V).surjective z
  change ((LinearMap.snd R V V).comp
    ((smithTwoThreeOutput R V).comp
      ((smithTwoThreeDiagonal R V).comp (smithTwoThreeInput R V)))) w = 0
  rw [smithTwoThree_normalization]
  exact h6 w.2

/-- **The actual quotient map of the Smith reader.** For an $R$-module $V$ with
$6V=0$, descend the original reader $-3x+2y$ through the actual image of
$\operatorname{diag}(2,3)$ by the native quotient lift.

Source: derived here.
-/
def smithTwoThreeQuotientReader :
    (V × V) ⧸ LinearMap.range (smithTwoThreeDiagonal R V) →ₗ[R] V :=
  (LinearMap.range (smithTwoThreeDiagonal R V)).liftQ (smithTwoThreeReader R V) (by
    intro z hz
    rcases hz with ⟨w, rfl⟩
    exact congrArg (fun f => f w) (smithTwoThreeReader_diagonal R V h6))

/-- **The original inverse quotient representative.** For an $R$-module $V$, the
computed representative of a Smith quotient class $v$ is $(-v,-v)$, equal to
the original $U^{-1}(0,v)$.

Source: derived here.
-/
def smithTwoThreeQuotientInverse :
    V →ₗ[R] (V × V) ⧸ LinearMap.range (smithTwoThreeDiagonal R V) :=
  (LinearMap.range (smithTwoThreeDiagonal R V)).mkQ.comp
    ((-LinearMap.id : V →ₗ[R] V).prod (-LinearMap.id : V →ₗ[R] V))

/-- **The computed Smith quotient equivalence.** For an $R$-module $V$ with
$6V=0$, the original quotient by $\operatorname{diag}(2,3)$ is $R$-linearly equivalent
to $V$, with reader $[(x,y)]\mapsto-3x+2y$ and inverse $v\mapsto[(-v,-v)]$.
Both original quotient round trips are proved.

Source: derived here.
-/
def smithTwoThreeQuotientEquiv :
    ((V × V) ⧸ LinearMap.range (smithTwoThreeDiagonal R V)) ≃ₗ[R] V :=
  LinearEquiv.ofLinearMap (smithTwoThreeQuotientReader R V h6)
    (smithTwoThreeQuotientInverse R V)
    (by
      apply LinearMap.ext
      intro x
      dsimp [smithTwoThreeQuotientReader, smithTwoThreeQuotientInverse, smithTwoThreeReader,
        smithTwoThreeOutput]
      module)
    (by
      apply LinearMap.ext
      intro ξ
      obtain ⟨⟨x, y⟩, rfl⟩ := (LinearMap.range (smithTwoThreeDiagonal R V)).mkQ_surjective ξ
      change Submodule.Quotient.mk
        (-(smithTwoThreeReader R V (x, y)), -(smithTwoThreeReader R V (x, y))) =
          Submodule.Quotient.mk (x, y)
      apply Submodule.Quotient.eq.mpr
      refine ⟨(x - y, x - y), ?_⟩
      apply Prod.ext <;> dsimp [smithTwoThreeDiagonal, smithTwoThreeReader,
        smithTwoThreeOutput] <;> module)

/-- **The Smith chart reads the original representative.** For an $R$-module $V$
with $6V=0$, the computed quotient equivalence sends the class of $(x,y)$ to
its original Smith output coordinate $-3x+2y$.

Source: derived here.
-/
@[simp] theorem smithTwoThreeQuotientEquiv_mk (z : V × V) :
    smithTwoThreeQuotientEquiv R V h6
      ((LinearMap.range (smithTwoThreeDiagonal R V)).mkQ z) =
        smithTwoThreeReader R V z := rfl

end LinearMap

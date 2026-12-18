/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFiniteWordNormRefinement
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFiniteWordResidualQuotient
public import Mathlib.Algebra.Homology.ShortComplex.Preadditive

/-!
# Actual coefficient rows under repeated-word period refinement

Repeat the original finite letters of actual short exact coefficient data \(D\)
from length \(d>0\) to length \(dk\), keeping both rows and their endomorphism
unchanged. The native geometric norm is an endomorphism of the original
coefficient row. Its three components are the actual three geometric norms.

The ordinary finite-word factorization then proves an actual row-morphism
factorization. This supplies the native snake refinement with a proved square;
no relation or connecting-square result is part of the input data.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR vM

namespace CategoryTheory.Limits.PeriodicGeneral.FiniteExact

open NormRefinement

variable {R : Type uR} [Ring R] {d : ℕ}
  (D : CoefficientSequence.{uR, vM} R d) (hd : 0 < d) (k : ℕ)

/-- **The actual repeated coefficient data.** For original short exact
coefficient data \(D\), \(d>0\), and any number of blocks \(k\), retain
\(M_\bullet,N_\bullet,t\) and define
\[
w^{[k]}_i=w_{i\bmod d},\qquad i\in\operatorname{Fin}(dk).
\]
All original short exact hypotheses and natural coefficient squares remain
literal data; no new finite-word relation or boundary is assumed.

Source: derived here. -/
def refined : CoefficientSequence.{uR, vM} R (d * k) where
  M := D.M
  N := D.N
  hM := D.hM
  hN := D.hN
  t := D.t
  w := fun i => D.w ⟨i.val % d, Nat.mod_lt _ hd⟩

/-- **The actual geometric norm coefficient endomorphism.** For \(D,d,k\),
use the native endomorphism of the original first row:
\[
N_{d,k}(t):M_\bullet\to M_\bullet.
\]
Its row squares follow from its actual endomorphism-ring sum and powers.

Source: derived here. -/
def normRow : D.M ⟶ D.M := normMap D.t d k

/-- **The first norm-row component is the original first geometric norm.**
For \(D,d,k\),
\[
N_{d,k}(t).\tau_1=N_{d,k}(t_1).
\]

Source: derived here. -/
theorem normRow_τ₁ : (D.normRow k).τ₁ = normMap D.t.τ₁ d k :=
  map_normMap ShortComplex.π₁ D.t d k

/-- **The middle norm-row component is the original middle geometric norm.**
For \(D,d,k\),
\[
N_{d,k}(t).\tau_2=N_{d,k}(t_2).
\]

Source: derived here. -/
theorem normRow_τ₂ : (D.normRow k).τ₂ = normMap D.t.τ₂ d k :=
  map_normMap ShortComplex.π₂ D.t d k

/-- **The last norm-row component is the original last geometric norm.**
For \(D,d,k\),
\[
N_{d,k}(t).\tau_3=N_{d,k}(t_3).
\]

Source: derived here. -/
theorem normRow_τ₃ : (D.normRow k).τ₃ = normMap D.t.τ₃ d k :=
  map_normMap ShortComplex.π₃ D.t d k

/-- **The actual refined coefficient relation is the original relation followed by norm.**
For \(D\), \(d>0\), and \(k>0\), let \(D^{[k]}\) be the actual repeated data.
Then the original row morphisms satisfy
\[
\rho_{D^{[k]}}=\rho_DN_{d,k}(t).
\]
This is proved componentwise by the geometric block-sum theorem. It is not
an outcome square included in the coefficient data.

Source: derived here. -/
theorem refined_relationMap (hk : 0 < k) :
    (D.refined hd k).relationMap (Nat.mul_pos hd hk) = D.relationMap hd ≫ D.normRow k := by
  apply ShortComplex.Hom.ext
  · change finiteRelation D.M.X₁ D.N.X₁ D.t.τ₁ (d * k)
      (repeatedWord hd (fun i => (D.w i).τ₁) k) = D.relation₁ ≫ (D.normRow k).τ₁
    rw [D.normRow_τ₁ k]
    exact finiteRelation_repeatedWord _ _ _ _ hd _ k
  · change finiteRelation D.M.X₂ D.N.X₂ D.t.τ₂ (d * k)
      (repeatedWord hd (fun i => (D.w i).τ₂) k) = D.relation₂ ≫ (D.normRow k).τ₂
    rw [D.normRow_τ₂ k]
    exact finiteRelation_repeatedWord _ _ _ _ hd _ k
  · change finiteRelation D.M.X₃ D.N.X₃ D.t.τ₃ (d * k)
      (repeatedWord hd (fun i => (D.w i).τ₃) k) = D.relation₃ ≫ (D.normRow k).τ₃
    rw [D.normRow_τ₃ k]
    exact finiteRelation_repeatedWord _ _ _ _ hd _ k

end CategoryTheory.Limits.PeriodicGeneral.FiniteExact

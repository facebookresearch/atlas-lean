/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.InjectivityCriterionIsInjectiveIffJacobianDetNeZero

import Mathlib.Tactic.NormNum

/-!
# Tests of the injectivity criterion

These corollaries apply the criterion to the one-species reactions `2A → A` and `2A → 3A`,
each with a positive outflow rate. The first network is injective; the second has a positive
concentration and positive rates at which its Jacobian is singular and is not injective.

Sources: G. Craciun, M. Feinberg, "Multiple equilibria in complex chemical reaction networks:
I. The injectivity property", SIAM J. Appl. Math. 65 (2005) 1526–1546, Definitions 2.1–2.8,
Theorem 3.1.
-/

@[expose] public section

namespace DomainsTest.Biology.Biophysics.InjectivityCriterionIsInjectiveIffJacobianDetNeZero

open MathlibExt.Biology.Dynamics.ComplexBalanced MvPolynomial
open WantedExt.Biology.Biophysics.InjectivityCriterionWanted

private theorem dimer_decay_isInjective (N : ReactionNetwork Unit Unit)
    (hsrc : ∀ r s, N.src r s = 2)
    (hprod : ∀ r s, N.prod r s = 1) : IsInjective N := by
  have hloop : ∀ r, N.src r ≠ N.prod r := by
    intro r h
    have heq := congrArg (fun f => f ()) h
    simp [hsrc, hprod] at heq
  have hsimple : Function.Injective fun r => (N.src r, N.prod r) :=
    fun _ _ _ => Subsingleton.elim _ _
  apply (isInjective_iff_jacobianDet_ne_zero N hloop hsimple).mpr
  intro c k hc hk
  have hpos : 0 < k (.inl ()) * (2 * c ()) + k (.inr ()) :=
    add_pos (mul_pos (hk (.inl ())) (mul_pos (by norm_num) (hc ()))) (hk (.inr ()))
  simpa [jacobianDetPoly, formationPoly, hsrc, hprod] using ne_of_gt hpos

private theorem autocatalytic_singular (N : ReactionNetwork Unit Unit)
    (hsrc : ∀ r s, N.src r s = 2) (hprod : ∀ r s, N.prod r s = 3) :
    aeval (Sum.elim (fun _ : Unit => (1 : ℝ))
      (Sum.elim (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (2 : ℝ))))
      (jacobianDetPoly N) = 0 := by
  simp [jacobianDetPoly, formationPoly, hsrc, hprod]

private theorem autocatalysis_not_isInjective (N : ReactionNetwork Unit Unit)
    (hsrc : ∀ r s, N.src r s = 2)
    (hprod : ∀ r s, N.prod r s = 3) : ¬ IsInjective N := by
  have hloop : ∀ r, N.src r ≠ N.prod r := by
    intro r h
    have heq := congrArg (fun f => f ()) h
    simp [hsrc, hprod] at heq
  have hsimple : Function.Injective fun r => (N.src r, N.prod r) :=
    fun _ _ _ => Subsingleton.elim _ _
  intro hinj
  have hdet := (isInjective_iff_jacobianDet_ne_zero N hloop hsimple).mp hinj (fun _ => 1)
    (Sum.elim (fun _ => 1) (fun _ => 2)) (by intro s; norm_num)
    (by intro i; cases i <;> norm_num)
  exact hdet (autocatalytic_singular N hsrc hprod)

end DomainsTest.Biology.Biophysics.InjectivityCriterionIsInjectiveIffJacobianDetNeZero

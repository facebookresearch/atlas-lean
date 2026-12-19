/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RationalQuotientTor.Naturality
import MathlibExt.Algebra.Category.ModuleCat.TensorBifunctor.Exact
import MathlibExt.CategoryTheory.Abelian.LeftDerived.Exactness
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic

/-!
# A single test coefficient for integral flatness
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace ModuleCat.RationalQuotientTor
variable (A : ModuleCat.{0} ℤ)

/-- **One rational quotient coefficient detects torsion-freeness.** An abelian group $A$
is torsion-free if and only if its first Tor with $\mathbb Q/\mathbb Z$ vanishes. The test
does not require that $A$ be finitely generated or that its torsion have bounded exponent.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.A, Exercise 2, printed p. 267, for the isomorphism and the all-coefficients criterion.
The single-coefficient formulation follows from that isomorphism. -/
lemma single_test :
    IsZero (((Tor (ModuleCat.{0} ℤ) 1).obj A).obj (ModuleCat.of ℤ (AddCircle (1 : ℚ)))) ↔
    Module.IsTorsionFree ℤ A := by
  rw [ModuleCat.isZero_iff_subsingleton, Submodule.isTorsionFree_iff_torsion_eq_bot,
    ← Submodule.subsingleton_iff_eq_bot]
  exact (torsionEquiv A).toEquiv.subsingleton_congr

/-- **First integral Tor vanishes for every coefficient exactly for torsion-free groups.**
For an abelian group $A$, the vanishing of $\operatorname{Tor}^{\mathbb Z}_1(A,B)$ for
every abelian group $B$ is equivalent to $A$ being torsion-free. To deduce torsion-freeness
from vanishing, it suffices to take $B=\mathbb Q/\mathbb Z$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.A, Exercise 2, printed p. 267. -/
lemma all_coefficients : Module.IsTorsionFree ℤ A ↔
    ∀ B, IsZero (((Tor (ModuleCat.{0} ℤ) 1).obj A).obj B) := by
  constructor
  · intro h B
    let T := (ModuleCat.tensorBifunctorAt.{0, 0, 0} ℤ).obj A
    have : T.PreservesHomology := ModuleCat.tensorBifunctorAt_obj_preservesHomology ℤ A
    exact Functor.isZero_leftDerived_obj_succ_of_preservesHomology T B 0
  · intro h; exact (single_test A).mp (h _)

end ModuleCat.RationalQuotientTor

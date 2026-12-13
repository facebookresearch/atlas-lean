/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.ReciprocalCollapse
public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeBaseCases
public import MathlibExt.Topology.Hurewicz
public import Mathlib.Basic.Countable.Basic
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Data.Finsupp.Encodable

/-! # A relative first homology group that is not the reduced first homology of the quotient -/

public noncomputable section
open CategoryTheory Limits AlgebraicTopology Function Set unitInterval
namespace ReciprocalCollapse

/- Zeroth homology is free on the path components. Use the existing finite-support coproduct
model in integer modules, and transport it along the equivalence with abelian groups. -/
private lemma countable_h0 (X : TopCat.{0}) [Countable X] : Countable ↥(singularHomologyℤ 0 X) := by
  classical
  let J := ZerothHomotopy X
  have : Countable J := ZerothHomotopy.mk_surjective.countable
  let f := fun _ : J => ModuleCat.of ℤ ℤ
  let F := forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}
  let e := (coproductIsCoproduct f).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit ℤ ℤ J)
  let H := X.singularHomology₀Iso (AddCommGrpCat.of ℤ) ≪≫
    (PreservesCoproduct.iso F f).symm ≪≫ F.mapIso e
  let e₀ : ↥(singularHomologyℤ 0 X) ≃+ (J →₀ ℤ) := H.addCommGroupIsoToAddEquiv
  exact e₀.injective.countable

/-- **A countable subspace in a contractible ambient space has countable relative first homology.**
For a contractible space $X$ and a countable subspace $A$, the ordinary relative group
$H_1(X,A;\mathbb Z)$ is countable. The boundary embeds it into $H_0(A;\mathbb Z)$;
this latter group is free abelian on the at most countably many path components of $A$.
The subspace need not be discrete or closed.

Source: Derived here for the countability comparison posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.1, Exercise 26, printed p. 133. -/
theorem countable_relative_one (X : TopCat.{0}) [ContractibleSpace X] (A : Set X) [Countable A] :
    Countable ↥((relativeSingularHomologyFunctor AddCommGrpCat.{0} (AddCommGrpCat.of ℤ) 1).obj
      (TopPair.ofSubset (X := X) A)) := by
  let P := TopPair.ofSubset (X := X) A
  let h := ((singularHomologyFunctor AddCommGrpCat.{0} 0).obj (AddCommGrpCat.of ℤ)).map P.map
  have : ContractibleSpace P.fst := inferInstanceAs (ContractibleSpace X)
  have : Countable ↥(((singularHomologyFunctor AddCommGrpCat.{0} 0).obj (AddCommGrpCat.of ℤ)).obj
      P.snd) := countable_h0 (TopCat.of A)
  have : Countable ↥(kernel h) :=
    ((AddCommGrpCat.mono_iff_injective (kernel.ι h)).mp inferInstance).countable
  exact (relativeSingularHomologyKernelIsoOfContractibleAmbient _ (AddCommGrpCat.of ℤ) P 0)
    |>.addCommGroupIsoToAddEquiv.injective.countable

/-- **The reciprocal-sequence quotient has uncountable reduced first homology.**
Collapse $0,1,1/2,1/3,\ldots$ in the unit interval to one point. Its reduced integral
first homology group is uncountable. The binary loop choices are separated by winding
homomorphisms into abelian groups, so the distinctions persist after abelianization.
The argument does not identify the group with the product of all the winding groups.

Source: Derived here for the nonisomorphism posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.1, Exercise 26, printed p. 133, referring to Example 1.25, p. 49. -/
theorem uncountable_quotient_one :
    Uncountable ↥(reducedSingularHomologyℤ 1 (TopCat.of (Quotient collapse))) := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,by simp⟩
  have : PathConnectedSpace (Quotient collapse) := Quotient.mk_surjective.pathConnectedSpace
    (continuous_quotient_mk' (s := collapse))
  have : Uncountable (Set ℕ) := uncountable_iff_isEmpty_embedding.mpr
    ⟨fun e => Function.cantor_injective e e.injective⟩
  have h := selector_injective.uncountable
  obtain ⟨e⟩ := MathlibExt.Topology.HurewiczWanted.Topology.Hurewicz.hurewicz_h1_abelianization
    (Quotient collapse) base
  let H := reducedSingularHomologyℤIso 1 one_ne_zero (TopCat.of (Quotient collapse))
  let iso := (Additive.ofMul.trans e.toEquiv).trans H.addCommGroupIsoToAddEquiv.symm.toEquiv
  exact iso.uncountable_iff.mp h

/-- **Relative first homology need not be the reduced first homology of a point-collapse quotient.**
Let $A=\{0\}\cup\{1/(n+1): n\ge0\}$ in $I=[0,1]$. The integral relative homology
$H_1(I,A;\mathbb Z)$ is countable, whereas $\widetilde H_1(I/A;\mathbb Z)$ is uncountable.
There is not even an abstract abelian-group isomorphism between them.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.1, Exercise 26, printed p. 133. The cardinality distinction proves the assertion. -/
theorem relative_not_quotient :
    let R := (relativeSingularHomologyFunctor AddCommGrpCat.{0} (AddCommGrpCat.of ℤ) 1).obj
      (TopPair.ofSubset (X := TopCat.of I) marks)
    let Q := reducedSingularHomologyℤ 1 (TopCat.of (Quotient collapse))
    Countable R ∧ Uncountable Q ∧ IsEmpty (R ≅ Q) := by
  intro R Q
  have : Countable marks := ((countable_range endpoint).insert 0).to_subtype
  have : ContractibleSpace (TopCat.of I) := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,by simp⟩
  have hR : Countable R := countable_relative_one (TopCat.of I) marks
  have hQ : Uncountable Q := uncountable_quotient_one
  exact ⟨hR,hQ,⟨fun e => not_countable (e.addCommGroupIsoToAddEquiv.surjective.countable)⟩⟩

end ReciprocalCollapse

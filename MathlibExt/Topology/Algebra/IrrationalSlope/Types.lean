/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.IrrationalSlope.Classification
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic

/-!
# Separating abstract and topological isomorphism types
-/

public noncomputable section
open Set Function Topology
namespace Topology.IrrationalSlope

/-- **Slopes of the same topological type.** The irrational $a$ for which `groupAt a` and
`groupAt b` are isomorphic as topological additive groups. -/
@[expose]
def isomorphs (b : ℝ) : Set ℝ := {a | Irrational a ∧
  Nonempty (ContinuousAddEquiv (groupAt a) (groupAt b))}

/-- **Each isomorphism type of irrational-slope real subgroups occurs at countably many slopes.**
For any fixed irrational $b$, only countably many irrational $a$ give topological groups
$H_a$ isomorphic to $H_b$. All of the $H_a$ are nevertheless isomorphic as abstract additive
groups. This concerns group isomorphisms, not arbitrary homeomorphisms of the underlying spaces.

Source: Derived here for the direct-product problem posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §28, Problem 28.23x, printed p. 154.
-/
theorem countable_class {b : ℝ} (hb : Irrational b) : (isomorphs b).Countable ∧
    ∀ a, Irrational a → Nonempty (groupAt a ≃+ groupAt b) := by
  let F (s : (ℤ × ℤ) × (ℤ × ℤ)) : ℝ := (s.2.1+s.2.2*b)/(s.1.1+s.1.2*b)
  refine ⟨(countable_range F).mono ?_,fun a ha => ⟨(coordinates ha).symm.trans (coordinates hb)⟩⟩
  rintro a ⟨ha,iso⟩; obtain ⟨m,n,p,q,_,h⟩ := (slope_iff ha hb).mp iso
  exact ⟨((m,n),(p,q)),h.symm⟩

/-- **Irrational slopes outside any countable list of topological types are dense.**
Given countably many irrational slopes, every nonempty open real interval contains an irrational
slope whose additive subgroup is not isomorphic, as a topological group, to any listed subgroup.

Source: Derived here for the direct-product problem posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §28, Problem 28.23x, printed p. 154.
-/
theorem avoid_types {ι : Type*} [Countable ι] (b : ι → ℝ) (hb : ∀ i, Irrational (b i)) :
    Dense {a : ℝ | Irrational a ∧ ∀ i,
      IsEmpty (ContinuousAddEquiv (groupAt a) (groupAt (b i)))} := by
  have small := (countable_range ((↑) : ℚ → ℝ)).union
    (countable_iUnion fun i => (countable_class (hb i)).1)
  apply (small.dense_compl ℝ).mono; intro a ha
  have irr : Irrational a := fun rat => ha (Or.inl rat)
  refine ⟨irr,fun i => ⟨fun e => ha (Or.inr (mem_iUnion.mpr ⟨i,?_⟩))⟩⟩
  exact ⟨irr,⟨e⟩⟩

end Topology.IrrationalSlope

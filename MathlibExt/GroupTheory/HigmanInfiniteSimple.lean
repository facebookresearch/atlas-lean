/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.Subgroup.Simple
import MathlibExt.GroupTheory.HigmanInfiniteSimple.Faithful
import MathlibExt.GroupTheory.HigmanInfiniteSimple.Simple

/-!
# An infinite finitely presented simple group

Thompson's group `V` is an infinite, finitely presented, simple group. We present it on six
generators and thirty-four relators (`ThompsonV.relators`), identify the presented group with the
group `ThompsonV.V` of permutations of Cantor space acting by prefix replacement on the cones of
all words of some length (`ThompsonV.presEquivV`), and prove that this group is simple and
infinite (`ThompsonV.isSimpleGroup_V`, `ThompsonV.V_infinite`).

## References

* G. Higman, *Finitely Presented Infinite Simple Groups*, Notes on Pure Mathematics 8, Australian
  National University, 1974.
* J. W. Cannon, W. J. Floyd and W. R. Parry, *Introductory notes on Richard Thompson's groups*,
  L'Enseignement Math. 42 (1996), 215–256.
-/

public section

namespace MathlibExt.GroupTheory.HigmanInfiniteSimpleWanted
namespace GroupTheory
namespace HigmanInfiniteSimpleProblem

set_option linter.dupNamespace false in
/-- **Infinite finitely presented simple groups exist.** There exist a natural number $n$ and a
finite set $R$ of elements of the free group on generators $x_1, \dots, x_n$ such that the group
$\langle x_1, \dots, x_n \mid R \rangle$ presented by these generators and relators is simple
and infinite.

Source: G. Higman, 'A finitely generated infinite simple group', J. London Math. Soc. 26 (1951)
61–64; G. Higman, *Finitely Presented Infinite Simple Groups*, Notes on Pure Mathematics 8,
Australian National University, 1974. §122 in O. Knill, *Some Fundamental Theorems in Mathematics*
(https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf). Via
leanprover/lean-eval@38361be, problem `higman_infinite_simple`. -/
theorem higman_infinite_simple :
    ∃ (n : ℕ) (rels : Set (FreeGroup (Fin n))),
      rels.Finite ∧ IsSimpleGroup (PresentedGroup rels) ∧
        Infinite (PresentedGroup rels) := by
  refine ⟨6, ThompsonV.relators, ThompsonV.relators_finite, ?_, ?_⟩
  · have : IsSimpleGroup ThompsonV.V := ThompsonV.isSimpleGroup_V
      (ThompsonV.range_toModel ▸ ThompsonV.range_toModel_eq.ge)
    exact ThompsonV.presEquivV.isSimpleGroup
  · have : Infinite ThompsonV.V := ThompsonV.V_infinite
    exact Infinite.of_injective _ ThompsonV.presEquivV.symm.injective

end HigmanInfiniteSimpleProblem
end GroupTheory

end MathlibExt.GroupTheory.HigmanInfiniteSimpleWanted

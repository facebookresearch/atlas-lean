/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Existence of nonsofic groups
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import MathlibExt.GroupTheory.PermutationStability
public import MathlibExt.GroupTheory.SoficGroups
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.GroupTheory.ExistenceOfNonsoficGroupsWanted

/-- Existence question for nonsofic groups:
does there exist a group `G` with `¬ IsSofic G`? Stated as a proposition
only. -/
def NonsoficGroupExistence.{u} : Prop :=
  ∃ (G : Type u) (_ : Group G), ¬ IsSofic G
/--
**A nonsofic group in every type universe, as a statement.** This is the statement that in each
universe there is a group $G$ that is not sofic in the sense of `IsSofic`; no countability of $G$ is
required.

Pestov (2008) asked "Is every group sofic?" (Open question 3.8) and wrote that "it is still
unknown if every group is hyperlinear and/or sofic" (abstract).

OpenAI's preprint *Ten Advances in Mathematics and Theoretical Computer Science* (updated August 6,
2026), unrefereed, claims in Chapter 3 ("Nonsofic groups exist"), Theorem 1.1, that the
unit group of the binary Leavitt algebra $L_{\mathbb F_2}(1, 2)$ is not sofic. F. Fournier-Facio
(arXiv:2608.02025), G. Kun and A. Thom (arXiv:2608.06222), and H. Sandhu and A. Thom
(arXiv:2610.24836), in unrefereed preprints, claim further nonsofic groups.

Source: V. G. Pestov, *Hyperlinear and sofic groups: a brief guide*, Bull. Symbolic Logic 14
(2008), no. 4, 449–480, abstract and Open question 3.8; read in arXiv:0804.3968.
https://arxiv.org/abs/0804.3968

Source: OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science* (updated August 6,
2026), a preprint, Chapter 3, Theorem 1.1.
https://cdn.openai.com/pdf/ten-proofs-oai.pdf

Source: OpenAI's formal development `openai/ten-proofs` (revision 94bc0feb), an unrefereed
development.
-/
public theorem_wanted NonsoficGroupExistence_holds : NonsoficGroupExistence

end MathlibExt.GroupTheory.ExistenceOfNonsoficGroupsWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Finite additive convolution inequalities

The definitions `finiteAdditiveConvolution`, `Phi`, `FourProp` and `fourPropTwo`, and the
degree-2 case `fourPropTwo_holds`, are in `MathlibExt.Algebra.FiniteAdditiveConvolution`.
-/
module

public import MathlibExt.Algebra.FiniteAdditiveConvolution
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Algebra.FiniteAdditiveConvolutionWanted

open MathlibExt.Algebra.FiniteAdditiveConvolution

/-- The inequality holds for all degrees. -/
def fourPropAll : Prop :=
  ∀ (p q : Polynomial ℝ) (n : ℕ), FourProp p q n

/-- The inequality holds in degree 3. -/
def fourPropThree : Prop :=
  ∀ (p q : Polynomial ℝ), FourProp p q 3

/--
Claimed to hold (unrefereed): Theorem B.1 proves the inequality for every degree n and all monic real-rooted p,
q including repeated roots (Phi = infinity convention, matching Phi's ⊤ branch); degrees 2 and 3
are special cases. Lean degenerate cases n = 0, 1 give ⊤ ≤ ⊤ (Phi = 0, 1/0 = ⊤ in ENNReal) and
are trivially true. All three targets hold. This records external mathematics; no external Lean
proof was replayed or imported by this migration. This target is claimed to hold (unrefereed): Theorem B.1 of
arXiv:2602.05192v2 (Appendix B.4) proves the inequality for all monic real-rooted p, q of every
degree n, repeated roots included via Lemma B.2. Source: First Proof, arXiv:2602.05192v2,
Appendix B.4 (Garza Vargas, Srivastava, Stier), Theorem B.1,
https://arxiv.org/html/2602.05192v2. Moved from
`OpenConjectures/Algebra/FiniteAdditiveConvolution`.
-/
public theorem_wanted fourPropAll_holds : fourPropAll

/--
Claimed to hold (unrefereed): Theorem B.1 proves the inequality for every degree n and all monic real-rooted p,
q including repeated roots (Phi = infinity convention, matching Phi's ⊤ branch); degrees 2 and 3
are special cases. Lean degenerate cases n = 0, 1 give ⊤ ≤ ⊤ (Phi = 0, 1/0 = ⊤ in ENNReal) and
are trivially true. All three targets hold. This records external mathematics; no external Lean
proof was replayed or imported by this migration. This target is claimed to hold (unrefereed): Degree-3 instance of
Theorem B.1 of arXiv:2602.05192v2 (Appendix B.4). Source: First Proof, arXiv:2602.05192v2,
Appendix B.4 (Garza Vargas, Srivastava, Stier), Theorem B.1,
https://arxiv.org/html/2602.05192v2. Moved from
`OpenConjectures/Algebra/FiniteAdditiveConvolution`.
-/
public theorem_wanted fourPropThree_holds : fourPropThree

end MathlibExt.Algebra.FiniteAdditiveConvolutionWanted

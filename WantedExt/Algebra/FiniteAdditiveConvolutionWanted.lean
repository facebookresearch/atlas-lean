/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Finite additive convolution inequalities

The definitions `finiteAdditiveConvolution`, `Phi`, `FourProp`, `fourPropTwo` and
`fourPropThree`, and the degree-2 and degree-3 cases `fourPropTwo_holds` and
`fourPropThree_holds`, keep their names here but are in the module
`MathlibExt.Algebra.FiniteAdditiveConvolution`.
-/
module

public import MathlibExt.Algebra.FiniteAdditiveConvolution
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Algebra.FiniteAdditiveConvolutionWanted

/-- The statement that `FourProp p q n` holds for all real polynomials `p` and `q` and every
`n : ℕ`. Stated as a proposition only. -/
def fourPropAll : Prop :=
  ∀ (p q : Polynomial ℝ) (n : ℕ), FourProp p q n

/--
**The finite free Stam inequality.** The statement that for every natural number $n$ and all real
polynomials $p$ and $q$ that are monic of degree $n$ and each have $n$ real roots counted with
multiplicity, $1 / \Phi(p) + 1 / \Phi(q) \le 1 / \Phi(p \boxplus_n q)$, read in the extended
nonnegative reals, where $1/0 = \infty$ and $1/\infty = 0$.

J. Garza Vargas, N. Srivastava and Z. Stier state this inequality for any two monic real-rooted
polynomials of degree $n$ as Theorem B.1 of "The finite free Stam inequality", Appendix B.4 of the
unrefereed preprint M. Abouzaid et al., "First Proof", arXiv:2602.05192v2 (2026), and claim a proof
there; they describe it as "conjectured by D. Shlyakhtenko". Their unrefereed preprint "Finite Free
Information Inequalities", arXiv:2602.15822v2 (2026), states the finite free Stam inequality as
Theorem 1.4 and derives this form from it (Remark 1.5).

Source: J. Garza Vargas, N. Srivastava and Z. Stier, *The finite free Stam inequality*, Appendix B.4
of M. Abouzaid et al., *First Proof*, arXiv:2602.05192v2 (2026, unrefereed), Theorem B.1,
https://arxiv.org/abs/2602.05192v2; J. Garza-Vargas, N. Srivastava and Z. Stier, *Finite Free
Information Inequalities*, arXiv:2602.15822v2 (2026, unrefereed), Theorem 1.4 and Remark 1.5,
https://arxiv.org/abs/2602.15822v2.
-/
public theorem_wanted fourPropAll_holds : fourPropAll

end MathlibExt.Algebra.FiniteAdditiveConvolutionWanted

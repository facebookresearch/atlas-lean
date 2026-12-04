# A functional vanishing on a finite-coordinate kernel is a coordinate combination

Let U be a real vector space, \(q_i:U\to\mathbb R\), \(1\le i\le n\), and \(\Phi:U\to\mathbb R\) linear. If \(\bigcap_i\ker q_i\subseteq\ker\Phi\), then there are real \(a_i\) with \(\Phi(u)=\sum_i a_iq_i(u)\) for all u. For n=0 the conclusion is \(\Phi=0\).

## Proof outline

The coordinate map q:U→R^n factors Phi through its range because differences with the same coordinates lie in its kernel. Extend the resulting linear functional on that finite-dimensional range to R^n. Evaluate the extension on the standard basis to obtain the coefficients.

## Depends on



## Proof depends on

- [Hahn–Banach extension with the same norm](../../../../banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-norm-preserving-extension.md)
- [Every linear functional is continuous if and only if the space is finite-dimensional](../../../../banach-spaces/duality-and-weak-topologies/discontinuous-linear-functionals/forall-linear-map-continuous-iff-finite.md)

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842. [Source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Quotient/Basic.lean). Submodule.liftQ and its defining kernel factorization, with finite-dimensional linear extension.

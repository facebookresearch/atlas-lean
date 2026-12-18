# Root spacing under finite-difference convolution

Fix a real number $b>0$ and a nonnegative integer $n$. Let $p,r\in\mathbb R[x]$ have degree at most $n$ and only real roots. For each input, list its roots in increasing order with multiplicity, $\lambda_1\le\cdots\le\lambda_m$. Suppose every consecutive pair satisfies $\lambda_{i+1}-\lambda_i\ge b$. With fewer than two roots there is no pair to check.

Use the backward difference with step $b$,

$$
(\Delta_b f)(x)=\frac{f(x)-f(x-b)}{b},
$$

and write $\Delta_b^k$ for its $k$-fold iterate, with $\Delta_b^0 f=f$. In the unscaled convention of arXiv:1712.02499v1, the finite-difference convolution is

$$
H(x)=\sum_{k=0}^{n}(\Delta_b^k p)(x)\,(\Delta_b^{n-k}r)(0).
$$

If $H$ is not the zero polynomial, all its roots are real, and consecutive roots, counted with multiplicity, differ by at least $b$. The normalization $H/n!$ has the same roots with the same multiplicities.

## Depends on


- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) supplies the polynomial ring here with coefficients in $\mathbb R$.
- [Real-rooted polynomials](../../zeros-of-polynomials/real-rooted-polynomials/is-real-rooted.md) uses the multiset of roots; the spacing condition compares consecutive entries in its ordered real list (Definition 1.3, v1, p. 2).
- The difference on p. 2 of v1 uses the value at $x-b$, not at $x+b$; only the iterated difference of the second input is evaluated at zero.
- [Scaled backward difference of a polynomial](scaled-backward-difference.md)
- [Unscaled finite-difference convolution](unscaled-finite-difference-convolution.md)
- [Root mesh at least a prescribed step](real-root-mesh-at-least-step.md)

## Proof depends on


- Remark 3.1 (v1, p. 14) identifies the spacing condition with oriented interlacing of a real-rooted polynomial and its translate by $b$.
- For inputs of degree $n$ with all gaps greater than $b$, Theorem 1.8 and the proof of Corollary 1.4 (v1, p. 19) transfer that interlacing to the convolution because backward differences commute with translation.
- The authors pass to lower degrees by sending added roots to infinity (v1, p. 19) and to gaps equal to $b$ by taking limits (v1, p. 13); [Rouché's theorem on a disc](../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/rouch-s-theorem/rouche-closed-ball.md) supplies the local root-count continuity at each finite root of a nonzero limit.
- [Right translation of a finite-difference convolution](finite-difference-convolution-right-shift.md)

## Expansion

For positive-degree inputs of degree $n$ with all gaps strictly greater than $b$, establish the criterion relating spacing to oriented interlacing with the right translate (Remark 3.1) and the interlacing-preservation induction (Theorem 1.8), including its polar-difference and recursive convolution steps. Combine these with translation of the convolution to obtain the weak output bound in the full-degree case. For inputs of degree below $n$, justify adjoining separated roots that tend to infinity while scaling the augmented inputs so their coefficients converge to those of the original inputs. For inputs with gaps exactly $b$, justify approximation by inputs with strictly larger gaps. In both limiting arguments, show that real-rootedness and the weak gap bound pass to each nonzero output limit by local root counts with multiplicity. Nonzero outputs of degree at most one have no consecutive gap to check.

## Sources

- Jonathan Leake and Nick Ryder, [*Connecting the $q$-multiplicative convolution and the finite difference convolution*](https://doi.org/10.1016/j.aim.2020.107334), *Advances in Mathematics* **374** (2020), article 107334. Locators for [arXiv:1712.02499v1](https://arxiv.org/abs/1712.02499v1): the backward difference, unscaled sum, Definition 1.3 and Theorem 1.4, p. 2; the boundary argument, p. 13; Remark 3.1, p. 14; Theorem 1.8 and Corollary 1.4 with their proofs, p. 19.
- Mathlib, [`fwdDiff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/ForwardDiff.lean#L40) and [`fwdDiff_iter_comp_add`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/ForwardDiff.lean#L153-L155): on polynomial functions, $\Delta_b f=-\mathrm{fwdDiff}(-b,f)/b$, so the translation identity applies to these scaled differences.

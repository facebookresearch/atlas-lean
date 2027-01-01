# The scaled truncated mass-action intensities have bounded derivatives uniformly in the system size

Let $A^V_k$, for real $V \ge 1$ and $k = 1, \ldots, K$, be the scaled truncated mass-action intensities of [Euler tau-leaping under the classical scaling](euler-tau-leaping-under-classical-scaling.md), $A^V_k(x) = V^{-1}\lambda^V_k(Vx)$, built from a fixed network, fixed rate constants $d_k > 0$ and a fixed cutoff $\gamma$.

**Lemma.** Each $A^V_k$ is a $C^\infty$ function on $\mathbb R^d$ that vanishes outside the support of $\gamma$, and for every $k$ and every multi-index $\alpha \in \mathbb Z^d_{\ge 0}$ there is a constant $L_{k,\alpha} > 0$, independent of $V \ge 1$, such that

$$
\sup_{x \in \mathbb R^d} \bigl| D^\alpha A^V_k(x) \bigr| \le L_{k,\alpha}.
$$

In particular the functions $A^V_k$, $V \ge 1$, are bounded and Lipschitz with constants that do not depend on $V$.

## Depends on

- [Euler tau-leaping for a reaction network under the classical scaling](euler-tau-leaping-under-classical-scaling.md)

## Proof depends on

- [Bounding displacement by elapsed time](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/geometry-and-regularity-of-first-derivatives/mean-value-bound-on-a-segment/bounding-displacement-by-elapsed-time.md), for the Lipschitz bound.

## Expansion

A good expansion adds a page for the expansion of the shifted falling-factorial product $\prod_\ell \prod_{0 \le j \lt \nu^s_{k\ell}} (x_\ell - j/V)$ into monomials with coefficients bounded uniformly in $V \ge 1$. The Leibniz bound on the derivatives of a product is Mathlib's [`norm_iteratedFDeriv_mul_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ContDiff/Bounds.lean#L273 "norm_iteratedFDeriv_mul_le").

## Sources

- D. F. Anderson, A. Ganguly and T. G. Kurtz, "Error analysis of tau-leap simulation methods", *Ann. Appl. Probab.* 21 (2011), 2226–2262, <https://doi.org/10.1214/10-aap756>; read in the Institute of Mathematical Statistics' electronic reprint of the article, posted as arXiv:0909.4790v3, <https://arxiv.org/abs/0909.4790v3>, with the reprint's page numbers: the definitions of §2.1 and §2.2, pp. 6–9. The source states (2.7) with a single constant for all multi-indices and without proof (p. 9); this per-multi-index bound is derived here.

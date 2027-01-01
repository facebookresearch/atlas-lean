# IBD block lengths determine the ancestry times, but not in a stable way

Use the true and the observed block densities $n_\mu$ and $m_\mu$ of [Observed IBD block lengths with missed blocks and length errors](observed-ibd-block-lengths-with-missed-blocks-and-length-errors.md), for fixed $\gamma$, $c$, $r$ and $b$, and
let $T > 0$.

1. If $\mu$ and $\mu'$ are probability measures on $(0, T]$ with $n_\mu = n_{\mu'}$ on some nonempty open interval of lengths, then $\mu = \mu'$.
2. For $k \ge 1$ let $\mu_k$ be the probability measure on $(0, T]$ with the density $\frac1T \bigl(1 + \cos(2 \pi k t / T)\bigr)$, and let $\mu_0$ be the uniform one. The densities of $\mu_k$ and $\mu_0$ have the
   $L^1$ distance $2 / \pi$ for every $k$, but

    $$
    \int_0^\infty |m_{\mu_k}(y) - m_{\mu_0}(y)|\, dy \le \int_0^\infty |n_{\mu_k}(\ell) - n_{\mu_0}(\ell)|\, d\ell \le \frac{2 \gamma T}{k} .
    $$

So even without detection errors, with block densities known up to an arbitrarily small error in $L^1$, the law of the ancestry times is not determined up to a small error in $L^1$ without further
assumptions.

## Depends on

- [Observed IBD block lengths with missed blocks and length errors](observed-ibd-block-lengths-with-missed-blocks-and-length-errors.md)

## Proof depends on

- [Identity theorem for analytic functions](../../../../../Analysis/complex-analysis/cauchy-theory/identity-theorem-for-analytic-functions.md)
- [Hausdorff moment determinacy on [0, 1]](../../../../../Analysis/harmonic-analysis/integral-transforms/moment-problem-for-compactly-supported-measures/measure-eq-of-forall-integral-pow-eq.md)
- [Product rule in integral form](../../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/add-integral-mul-add-integral.md), for the integration by parts

## Expansion

A good expansion adds the rate at which the singular values of the map $\mu \mapsto n_\mu$ decrease on a space of square-integrable densities.

## Sources

- The result is derived here.

# Green function of the Λ-coalescent block-counting process

Let $\Lambda$ be a nonzero finite measure on $[0,1]$, and let $(Y_t)_{t\ge0}$ be the [block-counting process of the $\Lambda$-coalescent](../../coalescents/block-counting-generator.md). For integers $n\ge m\ge2$, define

$$
g(n,m):=\mathbb E_n\left[\int_0^\infty
\mathbf 1_{\{Y_s=m\}}\,ds\right].
$$

Here $\mathbb E_n$ denotes expectation for the process started at $Y_0=n$, and $\mathbf 1_{\{Y_s=m\}}$ is $1$ when $Y_s=m$ and $0$ otherwise. The definition includes $n=m$ and excludes $m=1$.

The source describes this as “the expected amount of time that $Y_t$, starting from $n$, spends in $m$” (arXiv:1305.6043, display defining $g(n,m)$ immediately before eq:grec).

## Depends on

- [Generator of the Λ-coalescent block-counting process](../../coalescents/block-counting-generator.md)

## Sources

- M. Birkner, J. Blath and B. Eldon, Statistical properties of the site-frequency spectrum associated with Λ-coalescents, Genetics 195 (2013), 1037–1053. <https://doi.org/10.1534/genetics.113.156612> Locator: the display defining $g(n,m)$ in the discussion of the expected site-frequency spectrum; arXiv:1305.6043, immediately before the display labeled eq:grec.

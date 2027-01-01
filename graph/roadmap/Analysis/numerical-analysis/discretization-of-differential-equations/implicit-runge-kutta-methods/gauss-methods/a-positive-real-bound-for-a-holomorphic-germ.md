# A positive real bound for a holomorphic germ

Let $m\ge1$ be an integer and let $F$ be holomorphic on a disc about $0$ in $\mathbb C$. Suppose there are $C,\delta>0$ such that

$$|F(h)|\le C h^m\quad\text{for all real }0<h<\delta$$

with $(0,\delta)$ in the disc. Then $F(z)=O(z^m)$ as $z\to0$ in $\mathbb C$: there are $C',\rho>0$ such that $|F(z)|\le C'|z|^m$ whenever $|z|<\rho$.

## Depends on

- [Holomorphic function](../../../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)
- [Eventual domination by one constant](../../../../asymptotic-analysis/big-o-along-a-filter/eventual-domination-by-one-constant.md)

## Proof depends on

- [Holomorphic functions are continuous](../../../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-implies-continuous.md)
- [Factorization at a zero of a holomorphic function](../../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/factorization-at-a-holomorphic-zero.md)

## Expansion

Separate the germ that is identically zero. Otherwise use the positive real bound to exclude a vanishing order smaller than $m$, then bound the remaining holomorphic factor on a smaller disc.

## Sources

Derived here from local factorization at a zero.

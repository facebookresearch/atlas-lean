# Bounded coordinate difference quotients give whole-space Sobolev membership

Let $n\ge 1$ be an integer, $1<p<\infty$, and $u\in L^p(\mathbb R^n)$ a real Lebesgue class. For each nonzero real $h$, define

$$
Q_hu(x)=\left(\frac{u(x+he_j)-u(x)}{h}\right)_{j=1}^n,
$$

where $e_j$ is the $j$th standard coordinate vector and any measurable representative of $u$ may be used. If a finite $A\ge 0$ bounds $\left(\int_{\mathbb R^n}|Q_hu(x)|^p\,dx\right)^{1/p}$ for every $h\ne 0$, then $u\in W^{1,p}(\mathbb R^n)$ and its weak gradient $Du=(D_1u,\ldots,D_nu)$ satisfies

$$
\left(\int_{\mathbb R^n}|Du(x)|^p\,dx\right)^{1/p}\le A.
$$

Both vector lengths are Euclidean, and integration is with respect to Lebesgue measure.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../sobolev-embedding-theorem/mem-sobolev-wk.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Bounded coordinate difference quotients give local weak derivatives](local-lp-difference-quotient-criterion.md)

## Sources

- Juha Kinnunen, Sobolev Spaces, Department of Mathematics, Aalto University, 2026 edition, https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf, §2.5, Definition 2.31, p. 51, and Theorem 2.32(3), p. 52; proof on p. 54.

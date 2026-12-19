# Sobolev-norm convergence under expanding-ball cutoffs

**Lemma (Kinnunen, proof of Lemma 1.28).** Let $n\ge 1$ be an integer, $1\le p<\infty$, and $u\in W^{1,p}(\mathbb R^n)$. Write $B(0,r)$ for the open Euclidean ball of radius $r$ centered at the origin in $\mathbb R^n$. For each integer $k\ge 1$, let $\eta_k$ be smooth with compact support contained in $B(0,k+1)$, equal to $1$ on $B(0,k)$, and valued in $[0,1]$. Assume the Euclidean length of its gradient satisfies $|\nabla\eta_k|\le C$ on $\mathbb R^n$ for a finite constant $C$ independent of $k$. Then $u\eta_k$ belongs to $W^{1,p}(\mathbb R^n)$, vanishes almost everywhere outside the compact support of $\eta_k$, and converges to $u$ in $W^{1,p}(\mathbb R^n)$ as $k\to\infty$.

## Proof

Write $D_j$ for the weak derivative in coordinate $j$, $\partial_j$ for the classical derivative in that coordinate, and $\|\cdot\|_p$ for the $L^p(\mathbb R^n)$ norm. The first-order case of the weak Leibniz rule puts $u\eta_k$ in $W^{1,p}(\mathbb R^n)$. The product vanishes almost everywhere outside $\operatorname{supp}\eta_k$ because $\eta_k$ vanishes there. Subtracting the weak derivative of the product from $D_j u$ gives, for $1\le j\le n$,

$$
D_j(u-u\eta_k)=(1-\eta_k)D_j u-u\,\partial_j\eta_k.
$$

The triangle inequality gives

$$
\|D_j(u-u\eta_k)\|_p
\le \|(1-\eta_k)D_j u\|_p+\|u\,\partial_j\eta_k\|_p.
$$

Every fixed point eventually lies in $B(0,k)$, where $1-\eta_k=0$. Thus $|(1-\eta_k)u|^p$ and $|(1-\eta_k)D_j u|^p$ tend to zero almost everywhere and are bounded by the integrable functions $|u|^p$ and $|D_j u|^p$, respectively. Also, $|u\,\partial_j\eta_k|^p$ vanishes off $B(0,k+1)\setminus B(0,k)$ and is bounded by $C^p|u|^p$. That annulus eventually misses every fixed point. Dominated convergence gives $\|u-u\eta_k\|_p\to 0$ and $\|D_j(u-u\eta_k)\|_p\to 0$ for each $j$. Convergence of the function and all finitely many weak partial derivatives in $L^p$ gives convergence in the first-order Sobolev norm.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../mem-sobolev-wk.md)
- [Euclidean space $\mathbb{R}^n$](../e.md)
- [Test function on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)

## Proof depends on

- [Multi-index Leibniz rule for a smooth compactly supported factor](../../../distributions/distributional-derivatives/higher-order-sobolev-differentiation/multi-index-leibniz-rule-for-a-smooth-compactly-supported-factor.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Triangle inequality for the $L^p$ seminorm](../../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§1.9, proof of Lemma 1.28, pp. 24–25](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=27) (cutoff error and convergence, written here coordinate by coordinate).
- Kinnunen, [§1.9, proof of Lemma 1.27, p. 24](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=27) (application of Lemma 1.14(5), the weak product rule for a smooth factor).

# Almost-everywhere limits of Sobolev two-point controls

Fix $n\ge1$ and $1<p<\infty$, and use Lebesgue measure on $\mathbb R^n$. A real measurable function $u$ belongs to $W^{1,p}(\mathbb R^n)$ if and only if $u\in L^p(\mathbb R^n)$ and there exist real $u_i\in L^p(\mathbb R^n)$, nonnegative $g_i\in L^p(\mathbb R^n)$, and $g\in L^p(\mathbb R^n)$ with the following two properties:

1. $u_i\to u$ and $g_i\to g$ almost everywhere.
2. For each $i$ there is a null set $N_i\subseteq\mathbb R^n$ such that for all distinct $x,y\notin N_i$,

    $$
     |u_i(x)-u_i(y)|\le |x-y|\bigl(g_i(x)+g_i(y)\bigr).
    $$

For **every** such pair of sequences, the particular limit $g$ is itself a two-point control for $u$ up to null sets: there is one null set $N$ such that, for all distinct $x,y\notin N$,

$$
 |u(x)-u(y)|\le |x-y|\bigl(g(x)+g(y)\bigr).
$$

For fixed approximating sequences, $N$ may contain the exceptional sets of both limits and every $N_i$; it then works for all point pairs outside $N$. The limit $g$ is nonnegative there. Distances are Euclidean.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Euclidean space $\mathbb{R}^n$](../sobolev-embedding-theorem/e.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Comparison of the control norm with the Sobolev norm](comparison-of-the-control-norm-with-the-sobolev-norm.md), for both inclusions between the Sobolev and two-point-control spaces.
- [Countable subadditivity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md): the countable union of the exceptional sets is still null. At two fixed points outside this union, pass to the limit in the scalar inequality.

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§5.4, Lemma 5.45, (5.46) and its proof, p. 148](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=151); [Definition 5.39 and Theorem 5.41, pp. 145–146](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=148) (two-point controls and the range of exponents).

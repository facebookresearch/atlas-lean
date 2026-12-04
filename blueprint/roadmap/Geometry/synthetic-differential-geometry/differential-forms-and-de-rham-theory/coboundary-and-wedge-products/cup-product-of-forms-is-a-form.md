# The cup product of simplicial forms is a form

Let $\mathcal E$ be a topos and $R$ a commutative ring object containing $\mathbb Q$ and satisfying the
KL axioms for $D_k(V)$ and $\tilde D(m,n)$, with an openness notion as in the definition of manifolds.
Let $M$ be a manifold, $W_1$, $W_2$ and $W_3$ KL vector spaces, $*:W_1\times W_2\to W_3$ bilinear,
$\omega$ a simplicial $W_1$-valued $k$-form and $\theta$ a simplicial $W_2$-valued $l$-form on $M$.

1. In $(\omega\cup_*\theta)(x_0,\dots,x_{k+l})$ the vertex $x_k$ of the second factor may be replaced by
   any $x_j$ with $j\leq k$ without changing the value, and the expression vanishes if some $x_r$ with
   $r\geq k+1$ equals some $x_j$ with $j\leq k$.
2. $\omega\cup_*\theta$ is a simplicial differential $(k+l)$-form.
3. The cup product is bilinear; for $f:M\to R$ viewed as a $0$-form, $f\cup\omega=f\cdot\omega$; and if
   $W_1=W_2=W_3$ and $*$ is associative, the cup product is associative.

## Depends on

- [The cup product of combinatorial forms](wedge-of-combinatorial-forms.md)
- [Simplicial differential forms](../combinatorial-differential-forms/simplicial-differential-form.md)
- [The product of a combinatorial form with a function](../combinatorial-differential-forms/product-of-a-form-with-a-function.md)

## Proof depends on

- [Simplicial differential forms are alternating](../combinatorial-differential-forms/simplicial-forms-are-alternating.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §3.5, Theorem 3.5.1, Lemma 3.5.2 and the remarks following them. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).

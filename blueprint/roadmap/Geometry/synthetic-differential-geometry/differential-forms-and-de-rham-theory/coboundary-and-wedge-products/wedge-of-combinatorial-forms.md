# The cup product of combinatorial forms

Let $\mathcal E$ be a topos and $R$ a commutative ring object containing $\mathbb Q$ and satisfying the
KL axioms for $D_k(V)$ and $\tilde D(m,n)$, with an openness notion as in the definition of manifolds. Let $M$ be a manifold, $W_1$, $W_2$ and $W_3$ KL vector spaces and
$*:W_1\times W_2\to W_3$ a bilinear map. For a simplicial $W_1$-valued $k$-form $\omega$ and a
simplicial $W_2$-valued $l$-form $\theta$ on $M$, the **cup (wedge) product** is the
$(k+l)$-cochain

$$
(\omega\cup_*\theta)(x_0,x_1,\dots,x_{k+l})=\omega(x_0,\dots,x_k)*\theta(x_k,x_{k+1},\dots,x_{k+l}) .
$$

It is again a simplicial differential form, and in its second factor the vertex $x_k$ may be
replaced by any $x_j$ with $j\leq k$ without changing the value. The cup product is bilinear; for
$f:M\to R$ viewed as a $0$-form, $f\cup\omega=f\cdot\omega$; and if $W_1=W_2=W_3$ and $*$ is
associative, the cup product is associative.

## Depends on

- [Simplicial, whisker and cubical differential forms](../combinatorial-differential-forms/simplicial-differential-form.md)
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §3.5, (3.5.1), Theorem 3.5.1 and Lemma 3.5.2, and the remarks following them.
  [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).

# The combinatorial de Rham complex is a differential graded algebra

Let $\mathcal E$ be a topos and $R$ a commutative ring object containing $\mathbb Q$ and satisfying the
KL axioms for $D_k(V)$ and $\tilde D(m,n)$, with an openness notion as in the definition of manifolds.
Let $M$ be a manifold and $\Omega^\bullet(M)$ the graded $R$-module of $R$-valued simplicial differential
forms on $M$, with the simplicial coboundary $d$ and the cup product $\wedge$ for the multiplication of $R$.
Then $\Omega^\bullet(M)$ is a differential graded algebra: $\wedge$ is associative and unital, with unit the
constant function $1$, $d\circ d=0$, and $d(\omega\wedge\theta)=d\omega\wedge\theta+(-1)^k\,\omega\wedge d\theta$ for
$\omega$ of degree $k$. For a map $f:N\to M$ of manifolds, $f^*:\Omega^\bullet(M)\to\Omega^\bullet(N)$ is a map of
differential graded algebras.

## Depends on

- [The cup product of combinatorial forms](wedge-of-combinatorial-forms.md)
- [The cup product of simplicial forms is a form](cup-product-of-forms-is-a-form.md)
- [The simplicial coboundary of cochains](coboundary-of-a-form.md)
- [Combinatorial differential forms form cochain complexes](exterior-derivative-squares-to-zero.md)
- [Pullbacks of combinatorial forms](../combinatorial-differential-forms/pullbacks-of-combinatorial-forms.md)

## Proof depends on

- [Pullback of combinatorial forms commutes with the coboundary](pullback-of-forms.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §3.5, Theorem 3.5.5 (1), whose formulas are the standard ones for the
  coboundary and cup product of cochains on the simplicial complex $M_{\langle\bullet\rangle}$. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).

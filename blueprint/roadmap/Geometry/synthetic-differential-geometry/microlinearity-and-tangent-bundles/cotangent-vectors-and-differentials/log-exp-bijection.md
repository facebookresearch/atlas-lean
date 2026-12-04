# The log–exp bijection between first neighbours and tangent vectors

Let $\mathcal E$ be a topos and $R$ a commutative ring object containing $\mathbb Q$ and satisfying the
KL axioms for $D_k(V)$ and $\tilde D(m,n)$, with an openness notion as in the definition of manifolds. Let $M$ be a manifold and $x\in M$; the tangent space $T_x(M)$ is a
finite-dimensional vector space, with first-order part $D(T_x(M))$. For $y\in\mathfrak M(x)$, the
tangent vector $\log_x(y)$ at $x$ is

$$
\log_x(y)(d)=(1-d)\cdot x+d\cdot y\qquad(d\in D),
$$

an affine combination of the neighbours $x$ and $y$. Then:

1. if $M$ is an open subset of a finite-dimensional vector space $V$, the principal part of
   $\log_x(y)$ is $y-x$;
2. $\log_x:\mathfrak M(x)\to D(T_x(M))$ is a bijection; its inverse $\exp_x$ satisfies
   $\exp_x(d\cdot t)=t(d)$, and so $d\cdot t=\log_x(t(d))$, for $t\in T_x(M)$ and $d\in D$;
3. $\log$ is natural: $\log_{f(x)}(f(y))=T(f)(\log_x(y))$ for every map $f:M\to N$ of manifolds,
   and the maps $\log_x$ form an isomorphism $M_{(1)}\cong D(T(M))$ of bundles over $M$, natural in
   $M$;
4. for manifolds $M$, $N$ and points $x\in M$, $y\in N$, the $1$-jets from $x$ to $y$, that is the
   maps $\mathfrak M(x)\to\mathfrak M(y)$ sending $x$ to $y$, correspond bijectively to the linear
   maps $T_x(M)\to T_y(N)$, a $1$-jet $f$ corresponding to $T_x(f)$.

## Depends on

- [Manifolds and their neighbour relations](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md)
- [Affine combinations of mutual neighbours in a manifold](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/affine-combinations-in-a-manifold.md)
- [Tangent bundle M^D](../tangent-bundles/tangent-bundle.md)
- [Tangent spaces of an infinitesimally linear object are modules](../tangent-bundles/tangent-spaces-are-modules.md)
- [Infinitesimal spaces of a finite-dimensional vector space](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/infinitesimal-spaces-of-a-vector-space.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §4.3, (4.3.1)–(4.3.6), Proposition 4.3.1, Theorem 4.3.2 and Theorem 4.3.4 with its
  proof. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).

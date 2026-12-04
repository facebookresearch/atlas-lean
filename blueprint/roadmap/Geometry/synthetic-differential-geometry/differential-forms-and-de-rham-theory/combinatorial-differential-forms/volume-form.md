# The volume form on R^k

Let $\mathcal E$ be a topos and $R$ a commutative ring object containing $\mathbb Q$ and satisfying the
KL axioms for $D_k(V)$ and $\tilde D(m,n)$, with an openness notion as in the definition of manifolds.
Let $W$ be a KL vector space. On $R^k$, the **volume form** $\mathrm{Vol}$ is the simplicial $R$-valued $k$-form
$\mathrm{Vol}(x_0,x_1,\dots,x_k)=\det(x_1-x_0,\dots,x_k-x_0)$; as a cubical form it takes
$[x_0,\dots,x_k]$ to the same value. For $w\in W$, $w\cdot\mathrm{Vol}$ is the $W$-valued $k$-form
$(w\cdot\mathrm{Vol})(x_0,\dots,x_k)=\mathrm{Vol}(x_0,\dots,x_k)\cdot w$; such forms, with $w$ fixed,
are the **constant** $k$-forms on $R^k$.

## Depends on

- [Simplicial differential forms](simplicial-differential-form.md)
- [Cubical differential forms](cubical-differential-form.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §3.1, the definition of $\mathrm{Vol}$ before Proposition 3.1.11, and the constant forms of Theorem 3.1.13. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).

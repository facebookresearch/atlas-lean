# Unique bilinear extension of the Christoffel defect

Work in a ringed topos $(\mathcal E,R)$ with a commutative $\mathbb Q$-algebra object $R$ satisfying
the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. Manifolds use the specified openness and
finite-free chart structures. $M_k(x)$ is the $k$th monad, and $\sim$ means first-order
neighbouring.

For an affine connection in a formally open chart $M\subseteq V$, there is a
unique $\Gamma:M\times V\times V\to V$, bilinear in its last two variables,
whose restriction to $M\times D(V)^2$ is $\gamma_\lambda$. Equivalently,
$$\lambda(x,y,z)=y-x+z+\Gamma(x;y-x,z-x)$$
for $x\sim y$ and $x\sim z$. Neither symmetry nor flatness is assumed.
The two axis values of the defect are zero, so the vector KL axioms supply
exactly the bilinear term.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [The chartwise Christoffel defect](../definitions/christoffel-defect.md) — `af_1c57db4144953032a5d406ec`
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md) — `af_a7c1fe4389931c37eebc8adb`
- [Manifolds](../../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md) — `af_1d738b31d69c078d8a1c655c`

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §2.3, (2.3.12), the bilinear-extension paragraph. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.

# Flat principal connections

Work in an arbitrary ringed topos $(\mathcal E,R)$, with $R$ a commutative $\mathbb Q$-algebra
object satisfying the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. A manifold is given locally by
formally open charts in finite-free $R$-modules, using the specified openness and cover notion.
Write $x\sim_k y$ for the $k$th neighbour relation and $M_k(x)$ for its monad; $\sim$ and $M(x)$
mean first order. No particular smooth model is chosen.

Let $P\to M$ be a principal bundle with $P,M$ manifolds, a principal
connection $A$ and its $G$-valued form $\omega$. Put
$C_A(x,y,z)=A(x,y)A(y,z)A(z,x)$. For every infinitesimal 2-simplex
$(u,v,w)$ of $P$, the curvature and curvature form satisfy

$$
u\,d_\cdot\omega(u,v,w)=C_A(\pi u,\pi v,\pi w)\,u,
\qquad d_\cdot\omega(u,v,w)=\omega(u,v)\omega(v,w)\omega(w,u).
$$

Flatness of $A$ implies $d_\cdot\omega=1$. The converse holds when every
base 2-simplex with first vertex $\pi(u)$ lifts to a 2-simplex in $P$ whose
first vertex is the chosen $u$. This is the simplex-lifting submersion
hypothesis; it is not omitted for a general principal bundle.

Assume also that $P\to M$ locally has sections and that every closed
$G$-valued 1-form on each relevant open of $M$ is locally exact. Here closed
means $\theta(x,y)\theta(y,z)=\theta(x,z)$, together with normalization
and inverse symmetry, and exact means $\theta(x,y)=g(x)^{-1}g(y)$.
Every flat $A$ then locally has the form

$$
A(x,y)=k(x)k(y)^{-1}
$$

for a local section $k$ of $P\to M$. No global framing is asserted, and
local exactness is an additional hypothesis rather than a consequence of KL.

All identities and defining laws are uniform in generalized elements and parameters.

## Depends on

- [Principal connections and connection forms](principal-connection.md) — `af_d7ee030f6aa9bcc21f2ce6a0`

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §5.7, (5.7.7), the simplex-lifting submersion definition, Propositions
  5.7.2–5.7.3. [Author draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in
  the August 2009 author draft; numbering to verify against print.

# Reduction of structure group by a connection

Work in an arbitrary ringed topos $(\mathcal E,R)$, with $R$ a commutative $\mathbb Q$-algebra
object satisfying the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. A manifold is given locally by
formally open charts in finite-free $R$-modules, using the specified openness and cover notion.
Write $x\sim_k y$ for the $k$th neighbour relation and $M_k(x)$ for its monad; $\sim$ and $M(x)$
mean first order. No particular smooth model is chosen.

Let $P\to M$ be a principal $G$-bundle with $P,M$ manifolds and connection
form $\omega$, and let $H\hookrightarrow G$ be an internal subgroup.
Suppose every value of the curvature form $d_\cdot\omega$ is in $H$.
The relation **horizontal modulo $H$** is

$$
u\sim_H v\quad\Longleftrightarrow\quad u\sim v\ \land\ \omega(u,v)\in H.
$$

It is a reflexive symmetric pre-distribution and is involutive. Indeed, on
an infinitesimal 2-simplex, if $\omega(u,v)$ and $\omega(u,w)$ belong to
$H$, then
$\omega(u,v)\omega(v,w)\omega(w,u)=d_\cdot\omega(u,v,w)\in H$ puts
$\omega(v,w)$ in $H$ too. Regularity as a constant-rank distribution is a
separate condition when an integration theorem is applied.

Write $\Phi\rightrightarrows M+\{*\}$ for the enveloping groupoid of $P$.
An **$H$-reduction** is a transitive subgroupoid $\Psi\hookrightarrow\Phi$
on the same objects, with
$\Psi(*,*)=H\subseteq G$. Its arrows $x\to *$ form a principal $H$-subbundle
$Q\to M$ of $P\to M$.

The proved criterion concerns curvature-form values, not all values of
$\omega$. It yields involutivity modulo $H$, not an unproved global
existence theorem for an $H$-reduction. The additional totally-anholonomic
curvature-generates-holonomy result is stated separately.

All identities and defining laws are uniform in generalized elements and parameters.

## Depends on

- [Principal connections and connection forms](principal-connection.md) — `af_d7ee030f6aa9bcc21f2ce6a0`
- [Geometric distributions](../distributions-and-the-frobenius-theorem/geometric-distribution.md) — `af_7a5b97a436a9391099242c25`

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §5.6, reductions; §5.7, (5.7.8) and Proposition 5.7.5. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.

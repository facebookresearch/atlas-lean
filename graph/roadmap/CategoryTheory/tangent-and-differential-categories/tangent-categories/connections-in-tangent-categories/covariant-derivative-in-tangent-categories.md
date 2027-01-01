# The covariant derivative of a vertical connection

Let $(\mathcal X,\mathbb T)$ be a tangent category, let $\mathsf q=(q:E\to M,+_q,0_q,\lambda)$ be a
[differential bundle](differential-bundle.md), and write $\chi(\mathsf q)$ for the set of sections
of $q$, the morphisms $s:M\to E$ with $q\circ s=1_M$; the sections of the tangent bundle $p_M$
are the [vector fields](../tangent-structures/vector-fields-in-a-tangent-category.md)
on $M$. The **covariant derivative** of a [vertical connection](vertical-connection.md) $K$ on
$\mathsf q$ is the operation

$$
\nabla_K:\chi(p_M)\times\chi(\mathsf q)\longrightarrow\chi(\mathsf q),\qquad
\nabla_K(w,s)=K\circ T(s)\circ w ,
$$

taking a vector field $w$ on $M$ and a section $s$ of $q$ to the composite
$M\xrightarrow{w}TM\xrightarrow{T(s)}TE\xrightarrow{K}E$. It is again a section:
$q\circ K\circ T(s)\circ w=p_M\circ T(q\circ s)\circ w=p_M\circ w=1_M$.

## Depends on

- [Vertical connections](vertical-connection.md)
- [Vector fields and their bracket in a tangent category](../tangent-structures/vector-fields-in-a-tangent-category.md)

## Proof depends on

## Sources

- J. R. B. Cockett and G. S. H. Cruttwell, *Connections in tangent categories*, Theory and
  Applications of Categories 32 (2017), no. 26, 835–888: Definitions 3.14 (sections) and 3.15
  (the covariant derivative) and the computation following Definition 3.15.
  [TAC](http://www.tac.mta.ca/tac/volumes/32/26/32-26abs.html).

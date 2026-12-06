# Standard formulas for curvature and torsion

Let $(\mathcal X,\mathbb T)$ be a tangent category with negatives, let $K$ be a
[vertical connection](vertical-connection.md) on a differential bundle $\mathsf q$ over $M$, and
write $\nabla=\nabla_K$ for its [covariant derivative](covariant-derivative-in-tangent-categories.md)
and $[w_1,w_2]$ for the [Lie bracket](../tangent-structures/vector-fields-in-a-tangent-category.md)
of vector fields $w_1,w_2$ on $M$. Differences of sections are taken in the bundle. Then the
[curvature and torsion tensors](curvature-and-torsion-in-tangent-categories.md) are given by the
classical expressions:

1. For every section $s$ of $\mathsf q$,
   $R_K(w_1,w_2,s)=\nabla(w_1,\nabla(w_2,s))-\nabla(w_2,\nabla(w_1,s))-\nabla([w_1,w_2],s)$.
2. If $K$ is affine, $T_K(w_1,w_2)=\nabla(w_1,w_2)-\nabla(w_2,w_1)-[w_1,w_2]$.
3. If $K$ is affine and torsion-free, $[w_1,w_2]=\nabla(w_1,w_2)-\nabla(w_2,w_1)$.
4. If $K$ is affine and torsion-free, then for every vector field $s$ on $M$,
   $R_K(w_1,w_2,s)=\nabla^2(w_1,w_2,s)-\nabla^2(w_2,w_1,s)$, where
   $\nabla^2(w_1,w_2,s)=\nabla(w_1,\nabla(w_2,s))-\nabla(\nabla(w_1,w_2),s)$.

## Depends on

- [Curvature and torsion of connections in a tangent category](curvature-and-torsion-in-tangent-categories.md)
- [The covariant derivative of a vertical connection](covariant-derivative-in-tangent-categories.md)
- [Vector fields and their bracket in a tangent category](../tangent-structures/vector-fields-in-a-tangent-category.md)

## Proof depends on

## Sources

- J. R. B. Cockett and G. S. H. Cruttwell, *Connections in tangent categories*, Theory and
  Applications of Categories 32 (2017), no. 26, 835–888: Proposition 3.22 (item 1),
  Proposition 3.31 (item 2), Corollary 3.32 (item 3) and Proposition 3.33 (item 4).
  [TAC](http://www.tac.mta.ca/tac/volumes/32/26/32-26abs.html).

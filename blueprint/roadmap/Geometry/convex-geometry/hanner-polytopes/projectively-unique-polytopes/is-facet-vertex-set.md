# Facets of a polytope given by its vertices

Let $d \ge 0$ and let $V, F \subseteq \mathbb{R}^d$ be finite sets. $F$ is a facet vertex set of $V$ when

- $F \subseteq V$;
- $F$ is nonempty;
- there are a nonzero linear functional $\ell : \mathbb{R}^d \to \mathbb{R}$ and $c \in \mathbb{R}$ with $\ell(v) \le c$ for all $v \in V$ and $F = \{v \in V : \ell(v) = c\}$, so that $\ell$ attains its maximum $c$ over $V$ exactly on $F$;
- the direction of the affine span of $F$, the span of the differences of its points, has dimension $m$ with $m + 1 = d$.

For $d = 0$ there are none.

The nonemptiness, that is the attainment of the bound, is essential: without it the empty set would pass for a facet of the segment ($V = \{0, 1\} \subseteq \mathbb{R}$, $\ell(x) = x$, $c = 2$), since the direction of the empty affine span is zero.

When $V$ is the [vertex set of a full-dimensional polytope](is-polytope-vertex-set.md) in $\mathbb{R}^d$ ($d \ge 1$), these $F$ are exactly the vertex sets of its facets (G. M. Ziegler, *Lectures on Polytopes*, §2.1).

## Sources

- G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995, §2.1 (faces and facets of a polytope)

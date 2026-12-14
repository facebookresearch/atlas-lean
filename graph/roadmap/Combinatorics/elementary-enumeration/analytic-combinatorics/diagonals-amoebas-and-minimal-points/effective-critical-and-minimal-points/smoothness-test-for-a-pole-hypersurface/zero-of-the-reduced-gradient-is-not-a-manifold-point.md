# A zero of the reduced gradient is not a manifold point

Let $H\in\mathbb C[z_1,\ldots,z_d]$ be nonconstant, with square-free part $H^s$ and zero set $V\subseteq\mathbb C^d$, and let $w\in V$ be a point where all partial derivatives $\partial H^s/\partial z_1,\ldots,\partial H^s/\partial z_d$ vanish, that is, a point of $V$ that is not [smooth](smooth-points-of-a-pole-hypersurface.md). Then $V\cap U$ is not a complex submanifold of $\mathbb C^d$ for any open neighbourhood $U$ of $w$ in $\mathbb C^d$. Together with [the implicit-function description of smooth points](smooth-points-are-manifold-points.md), a point $w\in V$ is smooth exactly when $V\cap U$ is a complex submanifold of $\mathbb C^d$ for some open neighbourhood $U$ of $w$.

## Depends on

- [Smooth points of a pole hypersurface](smooth-points-of-a-pole-hypersurface.md)

## Expansion

- The Zariski cotangent space $\mathfrak m_w/\mathfrak m_w^2$ of the ring of polynomial functions on $V$ at $w$ has dimension $d$, rather than $d-1$, when $\nabla H^s(w)=0$; the source cites I. R. Shafarevich, *Basic Algebraic Geometry 1*, third edition (2013), Exercise 2.2 and Theorem 2.1.
- The comparison with the cotangent space $\mathfrak n_w/\mathfrak n_w^2$ of germs of analytic functions on $V$ at $w$, which then also has dimension $d$; this dimension is invariant under biholomorphic maps.
- Near a point at which a complex hypersurface is a complex submanifold of $\mathbb C^d$, holomorphic coordinates of $\mathbb C^d$ take the point to the origin and the hypersurface to the coordinate plane $z_1=0$, where $\mathfrak n_0/\mathfrak n_0^2$ has dimension $d-1$.

## Related topics

- [Smooth locus of a rational pole variety](../../../smooth-multiple-and-cone-point-asymptotics/smooth-point-asymptotics/smooth-locus-of-a-rational-pole-variety.md): the same equivalence on $V\cap(\mathbb C^*)^d$

## Remarks

The source's claims beyond the statement above. "A little more work shows $V$ is not locally a $C^\infty$ manifold either." (Lemma 7.6, proof sketch, p. 199).

## Sources

- R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge Studies in Advanced Mathematics 212, Cambridge University Press (2024), <https://doi.org/10.1017/9781108874144>; read in the authors' copy <https://acsvproject.com/PemantleWilsonMelczer23.pdf>, printed page numbers, §7.1, p. 187 ($\mathcal V=\mathcal V_Q=\{z\in\mathbb C^d:Q(z)=0\}$); §7.2, Lemma 7.6 (the inequality $\nabla\tilde Q(z)\ne0$ holds for a point $z\in\mathcal V_Q$ if and only if $\mathcal V$ is a smooth manifold in a neighbourhood of $z$) and its proof sketch, pp. 198–199 (at a smooth point of a complex hypersurface, a coordinate neighbourhood makes the hypersurface into the coordinate plane $z_1=0$, "hence $V$ is not a complex manifold in a neighborhood of $x$"), for the converse implication.

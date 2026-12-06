# Straightedge-and-compass point constructions

Let $S$ be a finite set of points of
the real Euclidean plane $\mathbb{R}^2$ with at least two points. A point $p$ is
constructible from $S$ (an element of $C(S)$) if and only if either $p \in S$, or $p$ can
be marked in one move from constructible points: $p$ lies in the finite intersection of
the line through two distinct constructible points with the line through two distinct
constructible points; or $p$ lies in the intersection of such a line with the circle
centered at a constructible point through a different constructible point; or $p$ lies in
the finite intersection of two such circles. Moreover $C(S)$ is the least set containing
$S$ and closed under these marking rules: every such set contains $C(S)$. Membership of
$p$ witnesses that the intersection is nonempty. Line–circle intersections are always
finite, so that case needs no finiteness hypothesis; tangencies are allowed and either
point of a two-point intersection may be chosen, while coincident curves never contribute
since their intersection is infinite. The circle rule uses only its center and a point on
it (the collapsing compass). Euclid, *Elements*, Book I, Proposition 2, constructs an equal
segment from a given point, so the collapsing compass and the distance-transfer convention yield
the same constructible points after finitely many moves, though not the same single move. Since
$S$ is a `Finset`, $2 \le S.card$ says that $S$ contains at least two distinct points.

## Sources

- Thomas W. Judson (remixed by Oscar Levin), *Abstract Algebra: Theory and Applications, Remixed!*, §8.1.3, for constructions from the unit seed; Vladimir Uspenskiy and Alexander Shen, *Algorithms and Geometric Constructions*, §2, for constructions from a finite configuration of points; Euclid, *Elements*, Book I, Proposition 2 (D. E. Joyce's guide); Godfried Toussaint, *The Mathematical Intelligencer* 15(3) (1993), 12–23.

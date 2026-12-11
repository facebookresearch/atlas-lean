# Hilbert's sixteenth problem: ovals of real algebraic curves and limit cycles

A polynomial vector field in the plane has only finitely many limit cycles, that is, isolated periodic orbits. Whether the number of limit cycles is bounded by a number $H(n)$ that depends only on the degree $n$ of the vector field is an open question, already for $n = 2$.

Hilbert's problem, "Problem of the topology of algebraic curves and surfaces", has two parts (Problem 16, pp. 464–465). The first asks for the relative position of the branches of a real plane algebraic curve of order $n$ when their number is the maximum that Harnack determined, and for the corresponding study of the sheets of algebraic surfaces in space. The second asks for "the maximum number and position of Poincaré's boundary cycles (cycles limites)" for a differential equation $dy/dx = Y/X$ in which $X$ and $Y$ are polynomials of degree $n$ in $x$ and $y$. The standard modern readings are these: for the first part, the classification up to isotopy of the arrangements of the real parts of nonsingular real plane curves of a given degree; for the second, the finiteness and the size of the numbers $H(n)$. The first is complete for degree $6$, the case Hilbert discussed, and his answer for that case needed a correction. The second is open already for $n = 2$.

## Idea

A real polynomial equation in two variables draws a curve in the plane, and after adding the points at infinity the curve is a union of closed loops. By [Harnack's curve theorem](../../../../AlgebraicGeometry/varieties-and-projective-geometry/real-algebraic-geometry/ovals-of-real-plane-curves/harnack-curve-theorem.md) a curve of degree $m$ has at most $\tfrac{1}{2}(m - 1)(m - 2) + 1$ loops, and this number is reached. For degree $4$ the bound is $4$, and the four loops must lie outside one another: if one loop lay inside another, a line through a point inside the inner loop and a point inside a third loop would cross each of the three loops at least twice, and a line meets a curve of degree $4$ in at most $4$ points. For degree $6$ the bound is $11$, and here loops can be nested. Hilbert believed that he had shown that one loop contains exactly one other, or exactly nine. Gudkov found a curve in which one loop contains five, and proved that there is nothing else; these are the [arrangements of the ovals of maximal curves of degree six](../../../../AlgebraicGeometry/varieties-and-projective-geometry/real-algebraic-geometry/ovals-of-real-plane-curves/maximal-curves-of-degree-six.md). Behind the numbers $1$, $5$ and $9$ is the [Gudkov–Rokhlin congruence](../../../../AlgebraicGeometry/varieties-and-projective-geometry/real-algebraic-geometry/ovals-of-real-plane-curves/gudkov-rokhlin-congruence.md) modulo $8$, which comes from the topology of four-dimensional manifolds.

The second part is about the curves traced by the solutions of $x' = P(x, y)$, $y' = Q(x, y)$. A closed solution curve with no other closed solution curve nearby is a limit cycle; nearby solutions spiral towards it or away from it. The equation of van der Pol's oscillator has one. Linear vector fields have none, because the multiples of a closed solution are closed solutions. Can a quadratic vector field have a hundred? Nobody knows a bound. What is known is that a single polynomial vector field cannot have infinitely many: limit cycles could only pile up on a closed chain of solution curves through equilibria, and the first-return map near such a chain, although not analytic, still cannot have infinitely many fixed points.

## Statements

- [Finiteness of limit cycles of polynomial vector fields](finiteness-of-limit-cycles.md)
- [Limit cycle of a planar vector field](limit-cycle.md): the notion that the second part of the problem is about
- [Hilbert numbers](hilbert-numbers.md): the supremum $H(n)$ of the number of limit cycles over the polynomial vector fields of degree at most $n$
- [Finiteness of the Hilbert numbers](finiteness-of-the-hilbert-numbers.md): the open question of a bound that depends only on the degree

## In Mathlib

- [Integral curves of a vector field](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/Basic.lean#L54 "IsIntegralCurve")
- [Omega-limit sets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/OmegaLimit.lean#L50 "omegaLimit")
- [A Phragmén–Lindelöf principle in the right half-plane, of the kind used in the proof of finiteness](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/PhragmenLindelof.lean#L759 "PhragmenLindelof.eq_zero_on_right_half_plane_of_superexponential_decay")

## Sources

- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 16, pp. 464–465. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
- Yu. Ilyashenko, *Centennial history of Hilbert's 16th problem*, Bull. Amer. Math. Soc. 39 (2002), 301–354.
- Yu. S. Il'yashenko, *Finiteness Theorems for Limit Cycles*, Translations of Mathematical Monographs 94, Amer. Math. Soc., 1991, and J. Écalle, *Introduction aux fonctions analysables et preuve constructive de la conjecture de Dulac*, Actualités Mathématiques, Hermann, Paris, 1992, for the finiteness of the limit cycles of one vector field.
- J.-C. Yoccoz, *Non-accumulation de cycles limites*, Séminaire Bourbaki 1987–1988, exposé 690, Astérisque 161–162 (1988), 87–103.
- S. Smale, *Mathematical problems for the next century*, Math. Intelligencer 20 (1998), no. 2, 7–15, Problem 13.
- D. A. Gudkov, *The topology of real projective algebraic varieties*, Russian Math. Surveys 29:4 (1974), 1–79, for the curves of degree $6$.
- G. Wilson, *Hilbert's sixteenth problem*, Topology 17 (1978), 53–73.
- O. Viro, *From the sixteenth Hilbert problem to tropical geometry*, Jpn. J. Math. 3 (2008), 185–214.
- A. Degtyarev and V. Kharlamov, *Topological properties of real algebraic varieties: du côté de chez Rokhlin*, Russian Math. Surveys 55 (2000), 735–814 (read in arXiv:math/0004134v1).

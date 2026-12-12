# Worked capstone: tropicalization of the plane line $x + y + 1 = 0$

For the plane line $f(x, y) = x + y + 1 = 0$ over a non-Archimedean valued field $(K, v)$, the tropical polynomial $\min(X, Y, 0)$ fails to be smooth precisely on three rays meeting at $(0, 0)$, each with unit tropical multiplicity.

Let $(K, v)$ be an algebraically closed field with a nontrivial non-Archimedean valuation $v : K \to \mathbb{R} \cup \{\infty\}$ (so $v(1) = 0$), and consider the plane line $L = V(f) \subset (K^\times)^2$ defined by $f(x, y) = x + y + 1 \in K[x^{\pm 1}, y^{\pm 1}]$.

1. (**Tropical polynomial.**) The tropicalization of $f$ is the concave piecewise-linear function

$$\operatorname{trop}(f)(X, Y) = \min(X, Y, 0) \qquad ((X, Y) \in \mathbb{R}^2).$$

2. (**Exact bend locus.**) The minimum $\min(X, Y, 0)$ is attained by at least two of the three terms $X$, $Y$, and $0$ precisely on the union of three closed rays meeting at the origin $(0, 0)$:

$$\operatorname{trop}(L) = R_1 \cup R_2 \cup R_3,$$

where

$$R_1 = \{(X, Y) \in \mathbb{R}^2 : X = Y \le 0\}, \quad R_2 = \{(X, Y) \in \mathbb{R}^2 : X = 0 \le Y\}, \quad R_3 = \{(X, Y) \in \mathbb{R}^2 : Y = 0 \le X\}.$$

3. (**Unit multiplicities.**) The Newton polytope $\operatorname{Newt}(f) = \operatorname{conv}\{(0,0), (1,0), (0,1)\}$ is the standard unimodular 2-simplex with trivial subdivision (since all coefficients have valuation $0$). Each boundary edge of $\operatorname{Newt}(f)$ has lattice length $1$, so each ray $R_1, R_2, R_3$ carries tropical multiplicity $m(R_i) = 1$, matching the initial ideals $\langle \bar{x} + \bar{y} \rangle$, $\langle \bar{x} + 1 \rangle$, and $\langle \bar{y} + 1 \rangle$ in $\mathbb{k}[x^{\pm 1}, y^{\pm 1}]$.

## Depends on

- [Tropical polynomial and regular Newton subdivision](tropical-polynomial-and-regular-newton-subdivision.md)
- [Duality between tropical hypersurfaces and regular Newton subdivisions](duality-of-tropical-hypersurfaces-and-newton-subdivisions.md)
- [Tropical multiplicity of a maximal cell](tropical-multiplicity-of-a-maximal-cell.md)
- [Kapranov's theorem](../../varieties-and-projective-geometry/tropical-varieties/tropical-hypersurface-eq-closure-valuati.md)

## Proof depends on

- [Duality between tropical hypersurfaces and regular Newton subdivisions](duality-of-tropical-hypersurfaces-and-newton-subdivisions.md)
- [Tropical multiplicity of a maximal cell](tropical-multiplicity-of-a-maximal-cell.md)
- [Kapranov's theorem](../../varieties-and-projective-geometry/tropical-varieties/tropical-hypersurface-eq-closure-valuati.md)

## Sources

- Diane Maclagan and Bernd Sturmfels, *Introduction to Tropical Geometry*, Graduate Studies in Mathematics 161, American Mathematical Society, 2015 ([doi:10.1090/gsm/161](https://doi.org/10.1090/gsm/161)), Example 1.3.1 (pp. 12–13) and Section 3.1 (Example 3.1.2, pp. 94–95).
- Walter Gubler, *A Guide to Tropicalizations*, in *Algebraic and Combinatorial Aspects of Tropical Geometry*, Contemporary Mathematics 589, American Mathematical Society, 2013, pp. 125–189 ([doi:10.1090/conm/589/11745](https://doi.org/10.1090/conm/589/11745)), Example 4.3, p. 137.

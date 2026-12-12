# Structure theorem and balancing condition for tropical varieties

The tropicalization of an irreducible $d$-dimensional subvariety $X \subseteq (K^\times)^n$, weighted by tropical multiplicities $m(\sigma)$, is a pure $d$-dimensional $\Gamma_v$-rational balanced polyhedral complex that is connected in codimension one.

Let $(K, v)$ be an algebraically closed field with nontrivial valuation $v : K \to \mathbb{R} \cup \{\infty\}$ and let $X = V(I) \subseteq (K^\times)^n$ be an irreducible $d$-dimensional closed subvariety ($d \ge 1$). Equip the Gröbner polyhedral complex structure $\Sigma$ on $\operatorname{trop}(X)$ with the tropical multiplicity weights $m(\sigma) \in \mathbb{Z}_{>0}$ on its $d$-dimensional faces. Then:

1. (**Pure dimensionality.**) $\Sigma$ is a finite $\Gamma_v$-rational polyhedral complex of pure dimension $d$.
2. (**Balancing condition.**) At every $(d-1)$-dimensional face $\tau \in \Sigma_{d-1}$, the weighted primitive outgoing lattice vectors satisfy

$$\sum_{\substack{\sigma \in \Sigma_d \\ \sigma \supset \tau}} m(\sigma)\, u_{\sigma / \tau} = 0 \qquad \text{in } N / N_\tau.$$

3. (**Connectedness in codimension one.**) Any two maximal $d$-cells $\sigma, \sigma' \in \Sigma_d$ can be joined by a finite chain of $d$-cells $\sigma = \sigma_0, \sigma_1, \dots, \sigma_k = \sigma'$ such that $\sigma_{i-1} \cap \sigma_i \in \Sigma_{d-1}$ for all $1 \le i \le k$.

## Depends on

- [Weighted balanced polyhedral complex](weighted-balanced-polyhedral-complex.md)
- [Tropical multiplicity of a maximal cell](tropical-multiplicity-of-a-maximal-cell.md)
- [Bieri–Groves theorem](bieri-groves-theorem.md)

## Proof depends on

- [Duality between tropical hypersurfaces and regular Newton subdivisions](duality-of-tropical-hypersurfaces-and-newton-subdivisions.md)
- [Tropical multiplicity of a maximal cell](tropical-multiplicity-of-a-maximal-cell.md)
- [Bieri–Groves theorem](bieri-groves-theorem.md)

## Sources

- Diane Maclagan and Bernd Sturmfels, *Introduction to Tropical Geometry*, Graduate Studies in Mathematics 161, American Mathematical Society, 2015 ([doi:10.1090/gsm/161](https://doi.org/10.1090/gsm/161)), Theorem 3.3.5 (p. 113) and Theorem 3.4.14 (pp. 129–133).
- Walter Gubler, *A Guide to Tropicalizations*, in *Algebraic and Combinatorial Aspects of Tropical Geometry*, Contemporary Mathematics 589, American Mathematical Society, 2013, pp. 125–189 ([doi:10.1090/conm/589/11745](https://doi.org/10.1090/conm/589/11745)), Section 13, Theorem 13.11, pp. 180–183.

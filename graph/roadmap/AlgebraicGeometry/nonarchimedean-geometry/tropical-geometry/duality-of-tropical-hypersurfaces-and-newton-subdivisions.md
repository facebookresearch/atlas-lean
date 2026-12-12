# Duality between tropical hypersurfaces and regular Newton subdivisions

The tropical hypersurface $\operatorname{trop}(V(f)) \subseteq \mathbb{R}^n$ is the $(n-1)$-skeleton of the polyhedral complex dual to the regular Newton subdivision $\Delta_v(f)$, reversing face inclusions and dimensions.

Let $(K, v)$ be a valued field and let $f = \sum_{u \in \operatorname{supp}(f)} c_u x^u \in K[x_1^{\pm 1}, \dots, x_n^{\pm 1}]$ be a nonzero Laurent polynomial with at least two terms. Let $\Sigma(f)$ be the polyhedral complex of domains of linearity of $\operatorname{trop}(f)$ in $\mathbb{R}^n$ and let $\Delta_v(f)$ be the regular subdivision of $\operatorname{Newt}(f)$ induced by $u \mapsto v(c_u)$. Then:

1. (**Order-reversing cell bijection.**) There is an inclusion-reversing bijection between faces $\sigma$ of $\Sigma(f)$ and faces $F_\sigma$ of $\Delta_v(f)$, sending each cell $\sigma$ to $F_\sigma = \operatorname{conv}\{u \in \operatorname{supp}(f) : v(c_u) + u \cdot w = \operatorname{trop}(f)(w) \text{ for } w \in \operatorname{relint}(\sigma)\}$, with $\dim(\sigma) + \dim(F_\sigma) = n$ and $\sigma \perp F_\sigma$.
2. (**Hypersurface skeleton.**) $\operatorname{trop}(V(f))$ is the support of the pure $(n-1)$-dimensional subcomplex of $\Sigma(f)$ consisting of cells $\sigma$ with $\dim(F_\sigma) \ge 1$, and a cell $\sigma$ is bounded if and only if $F_\sigma$ is not contained in $\partial\operatorname{Newt}(f)$.
3. (**Lattice multiplicity.**) The natural weight of a maximal $(n-1)$-cell $\sigma \subset \operatorname{trop}(V(f))$ is the lattice length $|F_\sigma \cap \mathbb{Z}^n| - 1 \in \mathbb{Z}_{\ge 1}$ of its dual edge $F_\sigma$.

## Depends on

- [Tropical polynomial and regular Newton subdivision](tropical-polynomial-and-regular-newton-subdivision.md)
- [Tropical hypersurface](../../varieties-and-projective-geometry/tropical-varieties/tropical-hypersurface.md)

## Proof depends on

- [Tropical polynomial and regular Newton subdivision](tropical-polynomial-and-regular-newton-subdivision.md)

## Sources

- Diane Maclagan and Bernd Sturmfels, *Introduction to Tropical Geometry*, Graduate Studies in Mathematics 161, American Mathematical Society, 2015 ([doi:10.1090/gsm/161](https://doi.org/10.1090/gsm/161)), Proposition 3.1.6 and Corollary 3.1.7, pp. 97–99.

# Tropical polynomial and regular Newton subdivision

Over the min-plus tropical semiring $(\mathbb{R} \cup \{\infty\}, \min, +)$, a nonzero Laurent polynomial $f = \sum_u c_u x^u$ defines the concave piecewise-linear tropical polynomial $\operatorname{trop}(f)(w) = \min_u (v(c_u) + u \cdot w)$ and a regular subdivision of its Newton polytope.

Let $(K, v)$ be a field equipped with a real-valued valuation $v : K \to \mathbb{R} \cup \{\infty\}$ and let $(\mathbb{T}, \oplus, \odot) = (\mathbb{R} \cup \{\infty\}, \min, +)$ be the min-plus tropical semiring (with additive identity $\infty$ and multiplicative identity $0$). For a nonzero Laurent polynomial $f = \sum_{u \in \operatorname{supp}(f)} c_u x^u \in K[x_1^{\pm 1}, \dots, x_n^{\pm 1}]$, its **tropicalization** is the concave piecewise-linear function $\operatorname{trop}(f) : \mathbb{R}^n \to \mathbb{R}$ given by

$$\operatorname{trop}(f)(w) = \bigoplus_{u \in \operatorname{supp}(f)} \bigl(v(c_u) \odot w^{\odot u}\bigr) = \min_{u \in \operatorname{supp}(f)} \bigl(v(c_u) + u \cdot w\bigr).$$

The **Newton polytope** $\operatorname{Newt}(f) = \operatorname{conv}(\operatorname{supp}(f)) \subset \mathbb{R}^n$ acquires its **regular polyhedral subdivision** $\Delta_v(f)$ by projecting to $\mathbb{R}^n$ the lower faces of the lifted polytope $\operatorname{conv}\{(u, v(c_u)) : u \in \operatorname{supp}(f)\} + \{0\} \times \mathbb{R}_{\ge 0} \subset \mathbb{R}^{n+1}$. The bend (non-differentiability) locus of $\operatorname{trop}(f)$ is the tropical hypersurface $\operatorname{trop}(V(f))$.

## Expansion

Statement prerequisites:

- [Value of one term of a tropical polynomial](../../varieties-and-projective-geometry/tropical-varieties/trop-term.md)
- [Tropical hypersurface](../../varieties-and-projective-geometry/tropical-varieties/tropical-hypersurface.md)
- [Newton polygon](../../../Algebra/polynomials/multivariate-polynomials/newton-polygon/newton-polygon.md)

## Sources

- Diane Maclagan and Bernd Sturmfels, *Introduction to Tropical Geometry*, Graduate Studies in Mathematics 161, American Mathematical Society, 2015 ([doi:10.1090/gsm/161](https://doi.org/10.1090/gsm/161)), Section 1.1, Section 2.3 (Definition 2.3.8), and Section 3.1 (Definition 3.1.1), pp. 1–6, 63–65, and 94–96.

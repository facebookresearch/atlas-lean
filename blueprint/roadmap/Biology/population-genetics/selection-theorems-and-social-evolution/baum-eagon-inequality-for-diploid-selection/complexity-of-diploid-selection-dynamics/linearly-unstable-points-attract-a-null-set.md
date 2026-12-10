# Linearly unstable points attract a null set

This page concerns selection at one locus with many alleles in a diploid population. It asks how large the set of starting allele frequencies is from which the selection dynamics converges to a fixed point whose Jacobian has an eigenvalue of modulus greater than one.

Consider one locus with $n$ alleles in a randomly mating diploid population. Let $A \in \mathbb{R}^{n\times n}$ be a symmetric fitness matrix with positive entries, with $A_{ij}$ the fitness of genotype $ij$. Let $\mathbf{x} \in \Delta_n$ be the vector of allele frequencies, where $\Delta_n = \{\mathbf{x} \in \mathbb{R}^n : x_i \ge 0,\ \sum_i x_i = 1\}$. Selection acts by the map $f : \Delta_n \to \Delta_n$,

$$
x_i' = f_i(\mathbf{x}) = x_i\,\frac{(A\mathbf{x})_i}{\mathbf{x}^{\top}A\mathbf{x}}, \qquad i = 1,\dots,n.
$$

- $\mathbf{x}$ is a fixed point of $f$ iff $(A\mathbf{x})_i = \mathbf{x}^{\top}A\mathbf{x}$ for every $i$ with $x_i > 0$.
- The Jacobian of $f$ at a fixed point $\mathbf{r}$ is the matrix of partial derivatives of $f$ at $\mathbf{r}$. It is taken after one coordinate $x_t$ with $r_t > 0$ is eliminated through $x_t = 1 - \sum_{i \ne t} x_i$. A fixed point is **linearly stable** if every eigenvalue of the Jacobian of $f$ at it has modulus at most $1$. It is **linearly unstable** otherwise, that is, if some eigenvalue has modulus greater than $1$.
- Lebesgue measure on $\Delta_n$ is the $(n-1)$-dimensional Lebesgue measure of its image under the projection $\mathbf{x} \mapsto (x_2,\dots,x_n)$.

**Theorem.** For every symmetric $A$, the set of initial frequencies in $\Delta_n$ from which $f$ converges to a linearly unstable fixed point has Lebesgue measure zero.

## Expansion

The measure-zero statement uses the center-stable manifold theorem. Near a linearly unstable fixed point, the points that never leave a neighbourhood lie on a lower-dimensional manifold. Since $f$ is a local diffeomorphism on the interior, countably many preimages of null sets remain null.

## Sources

- Ruta Mehta, Ioannis Panageas, Georgios Piliouras, Sadra Yazdanbod, "The Complexity of Genetic Diversity", in *24th Annual European Symposium on Algorithms (ESA 2016)*, LIPIcs 57 (2016), 65:1–65:17, <https://doi.org/10.4230/LIPIcs.ESA.2016.65>; preprint arXiv:1411.6322, <https://doi.org/10.48550/arXiv.1411.6322>. Numbering of arXiv v2: Section 4, Theorem 4.10.

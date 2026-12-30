# Multiplicity of the Hurwitz component in the branch locus

Work over $\mathbb{C}$ in the setting of [simple Hurwitz numbers as integrals over the Hurwitz component of the branch locus](hurwitz-numbers-as-branch-morphism-integrals.md): $g \ge 0$, $\mu = (\mu_1, \dots, \mu_n)$ a partition of $d \ge 1$, $k = \sum_{i=1}^n (\mu_i - 1)$ and $r = 2g - 2 + d + n$; $M = \mathrm{Br}^{-1}(L_\infty) \subset \overline{\mathcal{M}}_g(\mathbb{P}^1, d)$ is the preimage under the Fantechi–Pandharipande branch morphism of the linear space $L_\infty$ of divisors $k \cdot \infty + D$, $\deg D = r$, with its virtual class $[M]^{\mathrm{vir}}$ of dimension $r$; and $M^\mu$ is the union, with its reduced structure, of the irreducible components of $M$ whose general member is a map from an irreducible curve with ramification profile $\mu$ over $\infty$.

Each irreducible component of $M^\mu$ has dimension $r$, the dimension of $[M]^{\mathrm{vir}}$. Write $[M]^{\mathrm{vir}} = \sum_j i_* \Gamma_j$, a sum over the irreducible components $M_j$ of $M$ with $\Gamma_j$ a class on $M_j$ and $i$ the inclusion.

**Lemma.** For every irreducible component $M_j$ of $M^\mu$, $\Gamma_j = m_\mu [M_j]$, where

$$
m_\mu = k! \prod_{i=1}^n \frac{\mu_i^{\mu_i - 1}}{\mu_i!}.
$$

## Depends on

- [Simple and double Hurwitz numbers](../simple-and-double-hurwitz-numbers.md)
- [Simple Hurwitz numbers as integrals over the Hurwitz component of the branch locus](hurwitz-numbers-as-branch-morphism-integrals.md)

## Proof depends on

- [Simple and double Hurwitz numbers](../simple-and-double-hurwitz-numbers.md)
- The Kleiman–Bertini theorem.
- [Interleaving minimal factorizations on disjoint cycles](interleaving-minimal-factorizations-on-disjoint-cycles.md)
- [Splitting branch values with fixed boundary monodromy](splitting-branch-values-with-fixed-boundary-monodromy.md)
- Graber and Vakil, the local degeneration argument for the Hurwitz multiplicity: on a transverse slice at a general smooth cover, the virtual coefficient is the number of nearby simple splittings of the branch divisor at infinity with the exterior covering fixed. Compute on a chart with a labelled unramified fibre so that deck transformations do not identify splittings.

## Expansion

Check the local intersection comparison against the source. Move the $k$ prescribed branch values into a small disk about infinity, keeping the other simple branch values outside. Trivialize the labels over a boundary point using the fixed exterior cover. The boundary permutation has cycle lengths $\mu_i$. The disk count and the interleaving bijection now give the multiplicity. Do not divide by permutations of equal-length cycles: each has its own set of sheets. For $k=0$ there is one empty choice.

## Sources

- T. Graber and R. Vakil, [*Hodge integrals and Hurwitz numbers via virtual localization*](https://doi.org/10.1023/A:1021791611677), *Compositio Mathematica* 135 (2003). Locators refer to [arXiv:math/0003028v1](https://arxiv.org/abs/math/0003028v1), the version read: §3.8 and Lemma 3.9 with its proof (pp. 6–8), and §4.1 (pp. 8–9) for the decomposition of $[M]^{\mathrm{vir}}$ over the components of $M$.

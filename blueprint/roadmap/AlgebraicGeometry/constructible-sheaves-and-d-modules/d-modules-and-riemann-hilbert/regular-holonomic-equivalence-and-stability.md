# Logarithmic-extension characterization and stability of regular holonomic $\mathcal{D}_X$-modules

On a smooth complex algebraic variety $X$, regular holonomic $\mathcal{D}_X$-modules are preserved by all six $\mathcal{D}$-module operations; when $X$ is complete, regular holonomicity in the sense of Kashiwara's radical graded-annihilator condition coincides with generation by minimal extensions of Deligne regular-singular flat connections.

**Theorem (Characterization and functorial stability of regular holonomic modules).** Let $X$ be a smooth complex algebraic variety of dimension $n \ge 1$.

1. **Generation by logarithmic connections.** A flat algebraic connection $(\mathcal{E}, \nabla)$ on a smooth variety $U$ has *regular singularities* if there exists a smooth compactification $j \colon U \hookrightarrow \overline{U}$ with simple normal-crossing boundary divisor $D = \overline{U} \setminus U$ such that $(\mathcal{E}, \nabla)$ extends to a locally free $\mathcal{O}_{\overline{U}}$-module with a logarithmic connection

$$
\overline{\nabla} \colon \overline{\mathcal{E}} \longrightarrow \Omega^1_{\overline{U}}(\log D) \otimes \overline{\mathcal{E}}.
$$

If $X$ is complete, a holonomic $\mathcal{D}_X$-module $\mathcal{M}$ is regular holonomic in the sense of Kashiwara's local radical graded-annihilator condition (locally admitting a good filtration whose associated graded module is annihilated by the defining radical ideal of $\operatorname{Ch}(\mathcal{M})$) if and only if $\mathcal{M}$ belongs to the smallest full subcategory $\operatorname{Mod}_{\mathrm{rh}}(\mathcal{D}_X)$ of $\operatorname{Mod}_{\mathrm{hol}}(\mathcal{D}_X)$ closed under subobjects, quotients, and extensions containing all minimal extensions $j_{!*}(\mathcal{E})$ of regular-singular flat connections on locally closed smooth subvarieties $j \colon U \hookrightarrow X$.

2. **Six-functor stability.** For every morphism $f \colon X \to Y$ of smooth complex algebraic varieties, the triangulated category $D^b_{\mathrm{rh}}(\mathcal{D}_X)$ of bounded complexes with regular holonomic cohomology is preserved under duality $\mathbb{D}_X$, direct images $\int_f$ and $\int_{f!}$, inverse images $f^\dagger$ and $f^\star$, and exterior tensor products $\boxtimes$.

## Depends on

- [Bernstein's inequality and finite length of holonomic $\mathcal{D}_X$-modules](bernstein-inequality-and-holonomic-d-modules.md)
- [Is Regular Holonomic](../../not-yet-classified/regular-holonomic-models/is-regular-holonomic.md)

## Proof depends on

- [Bernstein's inequality and finite length of holonomic $\mathcal{D}_X$-modules](bernstein-inequality-and-holonomic-d-modules.md)
- [Is Regular Holonomic](../../not-yet-classified/regular-holonomic-models/is-regular-holonomic.md)

## Sources

- Ryoshi Hotta, Kiyoshi Takeuchi, and Toshiyuki Tanisaki, *D-Modules, Perverse Sheaves, and Representation Theory*, Progress in Mathematics 236, Birkhäuser, 2008, Chapter 6 (Section 6.1 and Theorem 6.1.5), [DOI: 10.1007/978-0-8176-4523-6](https://doi.org/10.1007/978-0-8176-4523-6).
- Masaki Kashiwara and Takahiro Kawai, "On Holonomic Systems of Microdifferential Equations, III. Systems with Regular Singularities", *Publications of the Research Institute for Mathematical Sciences* **17** (1981), 813–979, [DOI: 10.2977/prims/1195184396](https://doi.org/10.2977/prims/1195184396).
- Masaki Kashiwara, "The Riemann–Hilbert Problem for Holonomic Systems", *Publications of the Research Institute for Mathematical Sciences* **20** (1984), 319–365, Section 1, [DOI: 10.2977/prims/1195181610](https://doi.org/10.2977/prims/1195181610).

# HFp assembly for connective cyclotomic TC

If $p$ is prime and $X$ is $p$-complete with connective underlying spectrum, then the assembly map $\mathrm{TC}(X)\otimes\mathrm{HF}_p\to\mathrm{TC}(X\otimes\mathrm{HF}_p^{\mathrm{triv}})$ is an equivalence, naturally in $X$.

## Proof sketch

Use the augmented finite-connective simplicial presentation of $\mathrm{HF}_p$. Finite-spectrum assembly and Clausen–Mathew–Morrow Corollary 2.6, which says that $\mathrm{TC}/p$ preserves connective geometric realizations, first give that the assembly map is an equivalence modulo $p$. This uses no claim that integral $\mathrm{TC}$ preserves the realization. In both final terms multiplication by $p$ is null, using the $\mathrm{HF}_p$ coefficient and exactness of the trivial functor and $\mathrm{TC}$. Thus both are $p$-complete, and the modulo-$p$ equivalence detects the asserted equivalence.

## Depends on

- [P-complete objects in a stable category](../../../../stable-structure/stable-limits-and-exactness/p-complete-stable-category.md)
- [Connective cyclotomic spectra](../cyclotomic-module-structures/connective-cyclotomic-subcategory.md)
- [The trivial cyclotomic spectrum functor](../cyclotomic-module-structures/trivial-cyclotomic-spectrum-functor.md)
- [topological cyclic homology](../../cyclotomic-spectra-and-tc-maps/topological-cyclic-homology.md)

## Proof depends on

- [Finite-spectrum assembly for TC](finite-spectrum-tc-assembly.md)
- [TC modulo p preserves connective geometric realizations](tc-mod-p-geometric-realizations.md)
- [A finite-connective simplicial presentation of HFp](hfp-finite-connective-simplicial-presentation.md)

## Expansion

Identify the $\mathrm{HF}_p$ coefficient, prove that the assembly comparison is an equivalence modulo $p$ using its finite-connective realization, and reflect that equivalence on the $p$-complete terms.

## Sources

- Dustin Clausen, Akhil Mathew and Matthew Morrow, *K-theory and topological cyclic homology of henselian pairs*, J. Amer. Math. Soc. 34 (2021), 411–473 — [published article](https://doi.org/10.1090/jams/961), Corollary 2.6, p. 418, and proof of Theorem 2.7 and footnote 4, p. 422.

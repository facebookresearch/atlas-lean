# HFp assembly for connective cyclotomic TC

If p is prime and X is p-complete with connective underlying spectrum, then TC(X)⊗HF_p≃TC(X⊗HF_p^triv), naturally in X.

## Proof sketch

Use the augmented finite-connective simplicial presentation of HF_p. Finite assembly and C14 first give the assembly comparison modulo p; C14 is not applied as unmodded TC cocontinuity. Both final terms are p-nilpotent, hence p-complete, because of the HF_p coefficient and exactness of the trivial functor and TC. Reflect the modulo-p equivalence between these p-complete terms to obtain the stated equivalence. The finite-connective presentation and this completion-reflection input remain explicit; no extension to arbitrary unbounded X is asserted.

## Depends on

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

- Dustin Clausen, Akhil Mathew and Matthew Morrow, *K-theory and topological cyclic homology of henselian pairs*, J. Amer. Math. Soc. 34 (2021), 411–473 — [published article](https://doi.org/10.1090/jams/961), Proof of Theorem 2.7, p. 422.

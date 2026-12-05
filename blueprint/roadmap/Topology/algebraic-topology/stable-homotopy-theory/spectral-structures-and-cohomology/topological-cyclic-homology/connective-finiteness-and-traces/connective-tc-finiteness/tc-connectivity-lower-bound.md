# TC lowers underlying connectivity by at most one

If p is prime and X is a p-complete integral cyclotomic spectrum whose underlying spectrum is n-connective, then TC(X) is (n−1)-connective for every n∈ℤ.

## Proof sketch

Suspend by $-n$ and denote the resulting connective, $p$-complete cyclotomic spectrum by $Y$. In the modern finite $\mathrm{TR}$ pullback, the fiber of restriction from stage $r+1$ to stage $r$ is the fiber of the canonical map

$$
Y^{hC_{p^r}}\longrightarrow (Y^{tC_p})^{h(C_{p^r}/C_p)}.
$$

By the bounded-below prime-power Tate comparison, this is the map from homotopy fixed points to Tate for $C_{p^r}$ followed by an equivalence. Its fiber is the connective spectrum $Y_{hC_{p^r}}$. Starting at $\mathrm{TR}^1_p(Y)=Y$, induction makes every stage connective and every restriction surjective on $\pi_0$. The Milnor exact sequence then gives that $\mathrm{TR}=\lim_R\mathrm{TR}^r_p(Y)$ is connective. Taking the inverse limit of the finite restriction–Frobenius equalizers gives $\operatorname{fib}(1-F:\mathrm{TR}\to\mathrm{TR})$, which is $(-1)$-connective.

The canonical comparison from integral $\mathrm{TC}(Y)$ to this fiber is an equivalence modulo $p$. Both sides are $p$-complete: the finite $\mathrm{TR}$ stages use finite limits of homotopy fixed points of $Y$ and of the $p$-complete spectrum $Y^{tC_p}$; in the integral TC fiber formula the Tate factors at $q\ne p$ vanish because $q$ is invertible on $Y$. Limits preserve $p$-completeness, so the comparison itself is an equivalence. Undo suspension using exactness of TC.

## Depends on

- [Connective cyclotomic spectra](../cyclotomic-module-structures/connective-cyclotomic-subcategory.md)
- [topological cyclic homology](../../cyclotomic-spectra-and-tc-maps/topological-cyclic-homology.md)

## Proof depends on

- [Modern finite TR stages with restriction and Frobenius](../finite-tr-and-pro-constancy/modern-finite-tr-restriction-frobenius-stages.md)
- [Finite modern TC stages recover integral TC modulo p](../finite-tr-and-pro-constancy/modern-finite-tc-tower-integral-comparison-mod-p.md)
- [Bounded-below prime-power Tate comparison](../../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/cyclic-prime-power-comparisons/bounded-below-prime-power-tate-comparison.md)
- [Finite homotopy orbits preserve connectivity](../../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/cyclic-prime-power-comparisons/finite-homotopy-orbits-preserve-connectivity.md)
- [p-completeness of bounded-below cyclic Tate spectra](../../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/bounded-below-cyclic-tate-p-completeness.md)
- [The Milnor exact sequence of a tower](../../../../milnor-exact-sequence-of-a-tower.md)
- [P-complete objects in a stable category](../../../../stable-structure/stable-limits-and-exactness/p-complete-stable-category.md)
- [The integral TC fiber formula](../../cyclotomic-spectra-and-tc-maps/integral-tc-fiber-formula.md)

## Sources

- Dustin Clausen, Akhil Mathew and Matthew Morrow, *K-theory and topological cyclic homology of henselian pairs*, J. Amer. Math. Soc. 34 (2021), 411–473 — [published article](https://doi.org/10.1090/jams/961), Lemma 2.5 and its restriction-tower argument (p. 418).
- Benjamin Antieau and Thomas Nikolaus, *Cartier modules and cyclotomic spectra*, J. Amer. Math. Soc. 34 (2021), 1–78 — [published article](https://doi.org/10.1090/jams/951), Remark 2.5, Warning 2.6, Example 3.4 and Construction 3.18.
- Thomas Nikolaus and Peter Scholze, *On topological cyclic homology*, Acta Math. 221 (2018), 203–409 — [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Lemmas I.2.8–I.2.9 and II.4.1; Proposition II.1.9(i).

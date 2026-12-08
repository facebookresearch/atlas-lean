# From genuine to modern integral cyclotomic spectra

Taking underlying circle spectra and the Frobenius maps below defines a functor from genuine integral cyclotomic spectra to the circle-action lax equalizer defining modern integral cyclotomic spectra. For a genuine object $(X,\theta_n)$, write $Y=U_{\mathbb T}X$. Its image has underlying $Y$ and, for each prime $p$, the Frobenius

$$
(B\rho_p)^*Y\xrightarrow{U(\theta_p^{-1})} U_{\mathbb T/C_p}\Phi^{C_p}X
\longrightarrow U_{\mathbb T/C_p}\Phi^{C_p}\beta_{\mathbb T}Y
\xrightarrow{\sim}Y^{tC_p}.
$$

Here $\rho_p:\mathbb T/C_p\xrightarrow{\sim}\mathbb T$ sends $zC_p$ to $z^p$. The displayed composite lies in $\operatorname{Fun}(B(\mathbb T/C_p),\mathrm{Sp})$; transport along $B\rho_p$ expresses it in the circle-action lax equalizer.

## Construction

Apply geometric fixed points to the Borel unit, then use the quotient-equivariant norm-cofiber comparison. After transport by $p$th power, the resulting arrows are maps of circle spectra and define the required object and its functoriality in the lax equalizer. Restricting these maps along $C_{p^\infty}/C_p\to\mathbb T/C_p$ gives the Prüfer Frobenii of Propositions II.3.2 and II.3.4. The pullback of the Prüfer categories over the categories of their underlying actions in Proposition II.3.4 describes these restricted maps together with $Y$. The circle-action lax equalizer instead uses the displayed arrows before restriction.

## Depends on

- [Genuine integral cyclotomic spectra](genuine-integral-cyclotomic-spectrum.md)
- [Circle Borel geometric fixed points recover relative finite Tate](circle-borel-geometric-relative-tate-comparison.md)
- [Cyclotomic spectra as a lax equalizer](../cyclotomic-spectra-and-tc-maps/cyclotomic-spectrum.md)
- [The relative Tate spectrum of a normal finite subgroup](../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/relative-normal-subgroup-tate-spectrum.md)

## Proof depends on

- [Borel completion of finite-family circle spectra](finite-family-circle-borel-completion.md)
- [Geometric fixed points in the selected circle universe](selected-circle-universe-geometric-fixed-model.md)
- [From genuine to modern p-cyclotomic spectra](genuine-to-modern-p-cyclotomic-functor.md)
- [The p-power quotient of the Prüfer group](../../../../../topological-groups/discrete-prufer-groups/prufer-p-power-quotient.md)

## Expansion

Compare the geometric fixed points of the Borel unit and the norm cofiber in the continuous quotient category, and check that restriction to the Prüfer subgroup carries the unit and the Frobenius composite to their Prüfer counterparts.

## Sources

- Thomas Nikolaus and Peter Scholze, *On topological cyclic homology*, Acta Mathematica 221 (2018), 203–409 — [published edition](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Definition II.1.6(i), Propositions II.3.2 and II.3.4, and §II.6, pp. 281–283.
- Benjamin Antieau and Thomas Nikolaus, *Cartier modules and cyclotomic spectra*, J. Amer. Math. Soc. 34 (2021), 1–78 — [published article](https://doi.org/10.1090/jams/951); numbering from the [checked author version, arXiv:1809.01714v2](https://arxiv.org/pdf/1809.01714v2), Remark 2.23 (integral genuine category), Theorem 2.24 (comparison functors), Example 5.7 and proof of Theorem 5.11 (finite $p$-power stages).
- David Ayala, Aaron Mazel-Gee and Nick Rozenblyum, *Stratified Noncommutative Geometry*, Mem. Amer. Math. Soc. 297 (2024), no. 1485 — [published monograph](https://doi.org/10.1090/memo/1485), Observation 5.2.1.

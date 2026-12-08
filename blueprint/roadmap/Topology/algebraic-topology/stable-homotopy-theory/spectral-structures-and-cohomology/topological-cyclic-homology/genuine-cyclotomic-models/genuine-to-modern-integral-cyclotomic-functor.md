# From bounded-below genuine integral cyclotomic spectra to modern ones

There is a natural functor from genuine integral cyclotomic spectra with
bounded-below underlying spectrum to modern integral cyclotomic spectra with
bounded-below underlying spectrum. For a genuine object $(X,\theta_n)$ in
this subcategory, write $Y=U_{\mathbb T}X$. Its image has underlying circle
spectrum $Y$ and, for each prime $p$, the Frobenius

$$
(B\rho_p)^*Y\xrightarrow{U_Q(\theta_p^{-1})} U_Q\Phi^{C_p}X
\longrightarrow U_Q\Phi^{C_p}\beta_{\mathbb T}Y
\xrightarrow{\sim}Y^{tC_p}.
$$

Here $Q=\mathbb T/C_p$ and $\rho_p:Q\xrightarrow{\sim}\mathbb T$ sends
$zC_p$ to $z^p$. All three arrows lie in $\operatorname{Fun}(BQ,\mathrm{Sp})$,
with the residual $Q$-action on $Y^{tC_p}$. Transport along $B\rho_p$ gives
the Frobenius in the circle-action lax equalizer.

## Construction

The first arrow uses the inverse genuine cyclotomic structure equivalence;
the second is obtained by applying geometric fixed points and then $U_Q$
to the genuine Borel unit. The input $\beta_{\mathbb T}Y$ for the final
arrow is Borel complete and has bounded-below underlying spectrum $Y$.
The comparison used in the proof of Lemma II.6.6 identifies its geometric
fixed points on underlying quotient-action spectra with $Y^{tC_p}$.
Naturality gives the functor on the bounded-below subcategories via
Definition II.1.6(i).

## Depends on

- [Genuine integral cyclotomic spectra](genuine-integral-cyclotomic-spectrum.md)
- [Geometric fixed points of bounded-below Borel-complete circle spectra](circle-borel-geometric-relative-tate-comparison.md)
- [Cyclotomic spectra as a lax equalizer](../cyclotomic-spectra-and-tc-maps/cyclotomic-spectrum.md)
- [The relative Tate spectrum of a normal finite subgroup](../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/relative-normal-subgroup-tate-spectrum.md)

## Proof depends on

- [Borel completion of finite-family circle spectra](finite-family-circle-borel-completion.md)
- [Geometric fixed points in the selected circle universe](selected-circle-universe-geometric-fixed-model.md)
- [From genuine to modern p-cyclotomic spectra](genuine-to-modern-p-cyclotomic-functor.md)
- [The p-power quotient of the Prüfer group](../../../../../topological-groups/discrete-prufer-groups/prufer-p-power-quotient.md)

## Expansion

For arbitrary underlying spectra, justify the unrestricted circle-action comparison before extending this construction.

Compare the geometric fixed points of the Borel unit and the norm cofiber in the continuous quotient category, and check that restriction to the Prüfer subgroup carries the unit and the Frobenius composite to their Prüfer counterparts.

## Sources

- Thomas Nikolaus and Peter Scholze, *On topological cyclic homology*, Acta Mathematica 221 (2018), 203–409 — [published edition](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Definition II.1.6(i), p. 244 (circle-action lax equalizer); pp. 258–259 (power transport and genuine cyclotomic structure); Lemma II.6.6 and proof, pp. 281–282 (bounded-below Borel-complete comparison).
- Benjamin Antieau and Thomas Nikolaus, *Cartier modules and cyclotomic spectra*, J. Amer. Math. Soc. 34 (2021), 1–78 — [published article](https://doi.org/10.1090/jams/951); numbering from the [checked author version, arXiv:1809.01714v2](https://arxiv.org/pdf/1809.01714v2), Remark 2.23 (integral genuine category), Theorem 2.24 (comparison functors), Example 5.7 and proof of Theorem 5.11 (finite $p$-power stages).
- David Ayala, Aaron Mazel-Gee and Nick Rozenblyum, *Stratified Noncommutative Geometry*, Mem. Amer. Math. Soc. 297 (2024), no. 1485 — [published monograph](https://doi.org/10.1090/memo/1485), Observation 5.2.1.

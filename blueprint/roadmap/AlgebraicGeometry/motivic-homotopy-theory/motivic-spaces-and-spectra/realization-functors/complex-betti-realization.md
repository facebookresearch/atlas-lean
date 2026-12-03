# Complex Betti realization

For a field $k$ with a chosen embedding $\phi:k\hookrightarrow\mathbb C$, complex Betti
realization is the derived functor $\operatorname{Re}_{\mathbb
C,\phi}:\mathrm{SH}_\infty(k)\to\mathrm{Sp}$ obtained by base change to $\mathbb C$,
analytic complex points and left Kan extension, followed by compatible stabilization.
The simplicial circle realizes to $S^1$ and the pointed projective line realizes to
$S^2$.

## Construction

Analytic points send Nisnevich distinguished squares to homotopy pushouts and
affine-line projections to homotopy equivalences. Apply the stable prolongation
construction with the image of the suspension object, then compose with the chosen field
embedding. In the infinity setting use the compatible stable enhancement; its homotopy
functor is the source stable derived realization.

## Depends on

- [The stable motivic homotopy category](../motivic-spaces-and-localization/stable-motivic-homotopy-category.md)
- [The category of spectra](../../../../Topology/algebraic-topology/stable-homotopy-theory/spectra.md)
- [The stable infinity-category of motivic spectra](../motivic-spaces-and-localization/stable-motivic-infinity-category.md)

## Proof depends on

- [The Tate sphere and pointed projective line](../motivic-spaces-and-localization/motivic-tate-sphere-equivalence.md)

## Sources

- Morel–Voevodsky, “A¹-homotopy theory of schemes, ” Publications Mathématiques de l’IHÉS 90 (1999), 45–143 — [checked edition](https://www.numdam.org/item/PMIHES_1999__90__45_0.pdf), §3.3, complex realization, printed pp.120–121.
- Heller–Ormsby, “Galois equivariance and stable motivic homotopy theory, ” Transactions of the AMS 368 (2016), 8047–8077 — [checked edition](https://doi.org/10.1090/tran6647), §4.1, Lemma 4.1.
- Pstrągowski, “Synthetic spectra and the cellular motivic category, ” Inventiones mathematicae 232 (2023), 553–681 — [checked edition](https://doi.org/10.1007/s00222-022-01173-2), v3 §7.1, Betti adjunction.
- Bachmann–Hoyois, Norms in motivic homotopy theory, Astérisque 425 (2021) — [checked edition](https://doi.org/10.24033/ast.1147), §11.2 stable infinity realization; for complex realization use e(Spec C)=* after the embedding k→C.

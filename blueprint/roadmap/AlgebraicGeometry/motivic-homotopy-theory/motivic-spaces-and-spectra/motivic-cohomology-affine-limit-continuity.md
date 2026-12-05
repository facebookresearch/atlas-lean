# Mapping continuity for motivic coefficients

Let $(S_i)$ be a cofiltered inverse system of quasi-compact quasi-separated schemes with affine transition maps and limit $S$. Fix a stage $i_0$, a motivic spectrum $E_0$ over $S_{i_0}$, a finitely presented smooth $S_{i_0}$-scheme $X_0$, and integers $a,b$. With $X_i,E_i$ and $X,E$ the pullbacks to later stages and to the limit, the canonical map $\operatorname{colim}_{i\to i_0}\operatorname{Map}_{\mathrm{SH}(S_i)}(\Sigma^{a,b}\Sigma^\infty (X_i)_+,E_i)\to\operatorname{Map}_{\mathrm{SH}(S)}(\Sigma^{a,b}\Sigma^\infty (X)_+,E)$ is an equivalence.

## Proof sketch

Affine-limit continuity and the right-adjoint presentation give $f_{i0*}f_{i0}*E0$ as the filtered colimit of $f_{i,i0*}f_{i,i0}*E0$. Compactness of the shifted smooth generator moves its mapping space through that colimit; adjunction identifies each term with the displayed finite-stage mapping space. This applies to noncompact absolute coefficients such as KGL.

## Depends on

- [Continuity of motivic spectra along affine limits](motivic-affine-limit-continuity.md)
- [Compact generators of general motivic spectra](compact-motivic-generators.md)

## Sources

- Hoyois, “A quadratic refinement of the Grothendieck–Lefschetz–Verdier trace formula,” Algebraic & Geometric Topology 14 (2014), 3603–3659 — [source edition](https://doi.org/10.2140/agt.2014.14.3603), FormulaC-9 and PropositionC.12(2)–(4); the same stable push-pull/compactness argument is explicit here.

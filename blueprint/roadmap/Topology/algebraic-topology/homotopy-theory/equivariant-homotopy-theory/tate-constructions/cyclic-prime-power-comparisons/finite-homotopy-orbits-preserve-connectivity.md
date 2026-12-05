# Finite homotopy orbits preserve connectivity

For a finite group $G$, an integer $b$, and $X\in\mathrm{Fun}(BG,\mathrm{Sp})$, if $\pi_iX=0$ for $i<b$, then $\pi_i(X_{hG})=0$ for $i<b$.

## Proof sketch

Compute homotopy orbits by the infinity-categorical bar realization. Its levels are coproducts of the underlying connective shift of X; the connective part of the spectral t-structure is closed under coproducts and realization. This uses derived colimits in spectra.

## Depends on

- [Homotopy orbits of a spectrum with group action](../../../../stable-homotopy-theory/stable-structure/homotopy-groups-and-t-structures/homotopy-orbits-of-spectrum.md)
- [Homotopy groups of a spectrum](../../../../stable-homotopy-theory/stable-homotopy-groups.md)

## Expansion

Construct the infinity-categorical action-bar realization comparison and prove closure of connective spectra under its coproducts and realization. Preserve the actual derived-colimit/model comparison; no edge through PostnikovNorm is used, since that proof itself needs orbit connectivity.

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409 — [checked source](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), Lemma I.2.6(i), p222, and its connectivity argument, p223.

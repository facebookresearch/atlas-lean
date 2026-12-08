# Finite-spectrum assembly for TC

Fix a prime $p$ and a $p$-complete connective cyclotomic spectrum $X$. For each finite spectrum $V$, the natural assembly map $\mathrm{TC}(X)\otimes V\to\mathrm{TC}(X\otimes V^{\mathrm{triv}})$ is an equivalence, compatible with maps of finite spectra.

## Proof sketch

The functor $V\mapsto\mathrm{TC}(X\otimes V^{\mathrm{triv}})$ is exact and takes the sphere to $\mathrm{TC}(X)$. Left Kan extend its restriction to finite spectra along the inclusion into spectra. By the universal property of spectra this colimit-preserving extension is $V\mapsto\mathrm{TC}(X)\otimes V$, using the displayed identification at the sphere. The Kan-extension comparison to the original functor is the assembly map. It is an equivalence on finite spectra since their inclusion is fully faithful. On these spectra it agrees with the map adjoint to $(\mathrm{TC}(X)\otimes V)^{\mathrm{triv}}\simeq\mathrm{TC}(X)^{\mathrm{triv}}\otimes V^{\mathrm{triv}}\to X\otimes V^{\mathrm{triv}}$: both are natural maps of exact functors with the same identity component at the sphere.

## Depends on

- [topological cyclic homology](../../cyclotomic-spectra-and-tc-maps/topological-cyclic-homology.md)
- [The trivial cyclotomic spectrum functor](../cyclotomic-module-structures/trivial-cyclotomic-spectrum-functor.md)
- [Finite spectra](../../../../finite-spectra.md)

## Proof depends on

- [Trivial cyclotomic spectra are left adjoint to TC](../cyclotomic-module-structures/trivial-cyclotomic-tc-adjunction.md)
- [stable spectral cofiber fiber comparison](../../genuine-tc-comparisons/stable-spectral-cofiber-fiber-comparison.md)

## Sources

- Dustin Clausen, Akhil Mathew and Matthew Morrow, *K-theory and topological cyclic homology of henselian pairs*, J. Amer. Math. Soc. 34 (2021), 411–473 — [published article](https://doi.org/10.1090/jams/961), proof of Theorem 2.7 and footnote 4, p. 422; Definition 2.9 for the adjunction and its tensor unit.

# Spectrum homotopy groups as maps from spheres

For a spectrum E and k∈Z the stable group computed from any sequential Ω-spectrum representative is naturally π_kE≅[Σ^kS,E]. The sequential colimit formula is not applied directly to an arbitrary nonsemistable symmetric spectrum.

## Proof sketch

For a stably fibrant symmetric representative $R E$, the enriched
free/evaluation adjunction computes maps from the cofibrant free sphere
$F_n S^{n+k}$ as $\pi_{n+k}((R E)_n)$ when $n+k\ge 2$. Use the iterated
simplicial circle as the sphere model. The free smash formula and the
maps $F_{n+1}S^1\to F_n S^0$ induced by $F_1 S^1\to F_0 S^0$ identify
$F_n S^{n+k}$ with $\Sigma^k\mathbb S$ in the stable localization.
Precomposition by the free structure maps agrees, under evaluation,
with the transition defined by the adjoint bonding maps. The transitions
are isomorphisms on this tail because $R E$ is an Ω-spectrum.

The stable Quillen comparisons with sequential spectra preserve the
sphere (free in level zero) and its derived shifts. Thus they carry the
represented group to the classical one, which Adams identifies by
evaluating the sphere-represented cohomology theory on the sphere and
shifting. Nikolaus–Scholze use the same formula
$\pi_k E=\operatorname{Hom}(\mathbb S[k],E)$ in the spectrum infinity-category,
where Hom is in the homotopy category. All comparisons are natural in $E$.

## Depends on

- [Homotopy groups of a spectrum](../../stable-homotopy-groups.md)
- [Sequential spectra of based spaces](../../sequential-spectra.md)
- [Sequential and symmetric models of spectra](../../sequential-spectrum-comparison.md)

## Proof depends on

- [The stable model structure on symmetric sphere spectra](symmetric-sphere-stable-model-structure.md)
- [Free evaluation adjunction](../../../../not-yet-classified/free/free-evaluation-adjunction-2.md)
- [The smash product of spectra](../../smash-product-of-spectra.md)
- [Suspension spectra](../../suspension-spectra.md)

## Sources

- J. F. Adams, *Stable Homotopy and Generalised Homology*, University of Chicago Press (1974) — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Adams-SHGH-ocr.pdf), Part III, §6, pp. 196–197, the defining sphere formulas and Proposition 6.1(iv).
- Mark Hovey, Brooke Shipley and Jeff Smith, *Symmetric spectra*, JAMS **13** (2000), 149–208 — [published article](https://doi.org/10.1090/S0894-0347-99-00320-3), Proposition 2.2.6(1),(3), Example 3.1.10, Corollary 3.4.13, Theorem 4.2.5 and proof of Lemma 4.2.14 for the sphere model, and §5.6 for the semistability restriction.
- Michael Mandell, J. Peter May, Stefan Schwede and Brooke Shipley, *Model categories of diagram spectra*, Proc. LMS **82** (2001), 441–512 — [source edition](https://www.math.uchicago.edu/~may/PAPERS/mmssLMSDec30.pdf), Corollary 10.5 and Theorem 19.3 for the model comparisons; Definition 7.2 and Corollary 9.7 for the sequential conventions.
- Thomas Nikolaus and Peter Scholze, *On topological cyclic homology*, Acta Mathematica **221** (2018), 203–409 — [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), proof of Theorem I.4.1(i), author p. 28, the formula comparing homotopy groups, shifted sphere maps and point induction.

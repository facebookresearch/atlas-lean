# Ordinary filtered symmetric-spectrum colimits are derived

For a U-small filtered direct ordinary index J and a strict diagram D:J→M_U of simplicial symmetric spectra, colim_JD represents the infinity-colimit in Sp_U=L(M_U). Ordinary colim_J preserves objectwise stable equivalences between arbitrary such diagrams.

## Proof sketch

Take a cofibrant replacement Q_JD→D in the direct diagram model. It is objectwise stable trivial fibration, so its ordinary filtered colimit is stable trivial fibration. Thus colim_JD is equivalent to the derived colimit colim_JQ_JD. For an objectwise stable equivalence D→E, the induced map Q_JD→Q_JE is an equivalence between cofibrant diagrams; the left Quillen colimit sends it to a stable equivalence. Two-out-of-three with the two comparison maps proves the homotopical assertion.

## Depends on

- [The category of spectra](../../spectra.md)
- [The stable model structure on symmetric sphere spectra](../../stable-structure/homotopy-groups-and-t-structures/symmetric-sphere-stable-model-structure.md)
- [The model of direct diagrams and its colimit adjunction](../../../../homotopical-algebra/model-category-development/direct-diagrams-and-localization/direct-diagram-model-and-colimit-adjunction.md)

## Proof depends on

- [Derived direct colimits compute infinity-colimits](../../../../homotopical-algebra/model-category-development/direct-diagrams-and-localization/direct-derived-colimit-is-infinity-colimit.md)
- [Filtered colimits preserve symmetric stable trivial fibrations](filtered-symmetric-stable-trivial-fibration-colimits.md)

## Expansion

Construct the natural comparison from the direct replacement.

## Sources

- Hovey, Shipley and Smith, Symmetric spectra, Journal of the American Mathematical Society 13 (2000),149–208 — [published source](https://doi.org/10.1090/S0894-0347-99-00320-3), Theorem 3.4.4, Lemma 3.4.5.
- Mark Hovey, Model Categories, Mathematical Surveys and Monographs 63, AMS (1999) — [published source](https://doi.org/10.1090/surv/063), Corollary 5.1.6 for the direct-diagram colimit adjunction and Lemma 1.1.12 (Ken Brown’s lemma) for preservation of weak equivalences between cofibrant objects.
- Denis-Charles Cisinski, Higher Categories and Homotopical Algebra, Cambridge University Press (2019), corrected author edition 30 July 2026 — [published source](https://cisinski.app.uni-regensburg.de/CatLR.pdf), Theorem 7.9.8 and full derived mapping/adjunction comparison, §7.10.

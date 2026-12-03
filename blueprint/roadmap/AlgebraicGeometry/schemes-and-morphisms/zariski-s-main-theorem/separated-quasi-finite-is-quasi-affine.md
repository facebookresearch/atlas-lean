# Separated quasi-finite morphisms are quasi-affine

A quasi-finite separated morphism X→Y of noetherian schemes is quasi-affine; no Nagata hypothesis or finiteness of normalization is assumed.

## Proof sketch

Let A=f_*O_X and Z=Spec_Y A. Quasi-compact separatedness makes A quasi-coherent. On a finite affine covering, the equalizer computing sections shows that flat base change commutes with A, because flat tensor preserves the kernel and finite products. At a base point, the étale finite-branch construction applied to all points of the finite fiber decomposes X_Y′ into a finite part containing that fiber and a complement missing it. The algebra A_Y′ splits accordingly, and X→Z is an isomorphism on the finite part. Thus that canonical map is étale and radicial at every fiber point. These properties descend through the elementary étale neighborhood; the étale-radicial criterion makes it an open immersion. Its composite with the affine Z→Y is quasi-affine.

## Depends on

## Proof depends on

- [Étale localization of a quasi-finite branch](etale-local-finite-quasi-finite-branch.md)

## Sources

- Grothendieck–Dieudonné, Éléments de géométrie algébrique IV, Quatrième partie, Publications Mathématiques de l’IHÉS32 (1967),5–361 — [source edition](https://www.numdam.org/item/PMIHES_1967__32__5_0.pdf), Proposition18.12.12, original printed p.183; its direct affinization/étale-fiber proof, using Corollary18.12.3 and the étale-radicial open-immersion criterion17.9.1.
- The Stacks Project, checked classical Zariski-main proof aids — [source edition](https://stacks.math.columbia.edu/tag/02LQ), 02LQ Lemmas37.43.1–2, checked modern alternative using relative normalization.

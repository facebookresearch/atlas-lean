# Landweber regularity annihilates height-quotient Tor

Let A=BP_* and I_h=(p,v_1,…,v_(h−1)), I_0=0. If each v_h, with v_0=p, is injective on
M/I_hM, then Tor_j^A(A/I_h,M)=0 for all h≥0 and j>0. Zero quotients are allowed.

## Proof sketch

The sequence p,v_1,…,v_(h−1) is regular on A and weakly regular on M. Its finite free
Koszul complex resolves A/I_h, and after tensoring with M has no positive homology.
Equivalently, induct using the multiplication-by-v_h short exact sequences and their Tor
exact sequences.

## Depends on

- [The Brown–Peterson spectrum](../../brown-peterson-spectrum.md)

## Proof depends on

- [Family Complex homology is Zero of is Weakly Regular](../../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/positive-degree-exactness-of-weakly-regular-kosz/family-complex-homology-is-zero-of-is-we.md)

## Sources

- D. C. Ravenel, Complex Cobordism and Stable Homotopy Groups of Spheres, AMS Chelsea, second edition, 2004 — [checked edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), §4.2, pp. 115–116; Ravenel Nilpotence, Appendix B.6, pp. 180–181; Stacks Tag 062F was read directly for the weak-regular formulation.
- The Stacks Project Authors, Koszul regular sequences, commit a 04446e57ec1fbc252a871afcec7752fb2807b14 — [checked edition](https://stacks.math.columbia.edu/tag/062F), Lemma 15.31.2, label lemma-regular-koszul-regular in more-algebra.tex at a 04446e57ec1fbc252a871afcec7752fb2807b14; pinned TeX lines 7264–7296 checked.

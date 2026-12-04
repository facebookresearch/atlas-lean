# Splitting the finite James filtration

For a based CW X with vertex basepoint and m≥1, $ΣJ_m(X)≃wedge_{1≤j≤m}ΣX^{smash j}$ naturally, compatibly with the inclusions of preceding James stages. Connectedness is not required for the finite splitting.

## Proof sketch

Induct over the James pushout defining $J_{m+1}$. The product-suspension splitting identifies its suspended gluing term with $Σ(X∧J_{m−1})∨ΣX∨ΣJ_m$. The preceding retraction gives id_X smash $r_{m−1}$ on the first summand and identities on the others, producing a retraction $ΣJ_{m+1}→ΣJ_m$. The cofiber is $ΣX^{smash(m+1)}$, and the cogroup splitting completes the induction.

## Depends on

- [The James reduced product](james-reduced-product.md)
- [The quotients in the James filtration](james-filtration-quotient.md)

## Proof depends on

- [The suspension splitting of a product](suspension-product-splitting.md)
- [Splitting a group-object fiber sequence with a section](../../../../../CategoryTheory/higher-categories/infinity-category-theory/group-objects/fiber-sequence-splitting.md)

## Sources

- Sanath Devalapurkar and Peter Haine, On the James and Hilton–Milnor splittings, and the metastable EHP sequence, Documenta Mathematica 26 (2021), DOI 10.4171/dm/845 — [source edition](https://arxiv.org/pdf/1912.04130v5), Proposition 5.8 and proof using Lemma 5.15, pp. 23–26.

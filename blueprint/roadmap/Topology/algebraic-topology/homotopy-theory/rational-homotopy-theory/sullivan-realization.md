# Realization of a Sullivan algebra

For a commutative differential graded Q-algebra A, its simplicial realization has m-simplices Hom_cdga(A,A_PL(Δ^m)), with faces and degeneracies induced by pullback of polynomial forms. Its geometric realization is denoted |〈A〉|. The evaluation cdga map A→A_PL(〈A〉) and the simplicial evaluation K→〈A_PL(K)〉 are the specified adjunction maps; a chosen model map A→A_PL(K) gives K→〈A〉.

## Proof sketch

Evaluation on the distinguished simplex identifies A_PL(Δ[n]) with the simplex algebra Ωn. Postcomposition with the affine pullback maps defines faces and degeneracies on the algebra-map sets. For the algebra evaluation map, assign f(a) to a∈A at each simplex f:A→Ωn; for the simplicial evaluation, assign ωσ to ω∈A_PL(K) at σ. Each is a degree-preserving unital cochain-algebra map and the compatibility equations make the latter simplicial. A specified model map is sent to its pointwise evaluation on simplices. Pointwise currying and evaluation specify the natural adjunction maps and their identities.

## Depends on

- [Sullivan’s polynomial forms](sullivan-polynomial-forms.md)
- [Geometric realization](../../../simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/classical-space-models/geometric-realization.md)

## Proof depends on

- [Evaluation over a standard simplex](sullivan-model-constructions/polynomial-forms-and-realization/cochain-systems/simplex-section-evaluation.md)
- [Affine pullbacks](sullivan-model-constructions/polynomial-forms-and-realization/simplex-forms/rational-form-affine-pullback.md)
- [Global section algebras](sullivan-model-constructions/polynomial-forms-and-realization/cochain-systems/global-sections-cochain-algebra.md)

## Sources

- Dennis Sullivan, *Infinitesimal computations in topology*, IHÉS 47 (1977), 269–331 — [published source](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), §§7–8, pp296–303.
- Stephen Halperin, *Lectures on minimal models*, Mémoires de la SMF (N.S.) 9–10 (1983) — [published source](https://smf.emath.fr/system/files/filepdf/MSMF_1983_2_9-10__1_0_0.pdf), §§12.19–12.42, 13.1–13.12 and Theorem14.18, pp153–186.

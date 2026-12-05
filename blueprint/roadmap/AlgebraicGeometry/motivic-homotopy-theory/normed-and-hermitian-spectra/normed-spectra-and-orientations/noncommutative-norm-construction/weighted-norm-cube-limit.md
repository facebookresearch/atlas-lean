# A weighted split norm is a cube limit

Let p be a split finite étale degree-d cover, A=A_1×⋯×A_d and B_i=B_i1×⋯×B_id reflective localizations. Form the kd-dimensional cube χ with vertex (I_1,…,I_d) equal to ⊗_(j=1)^d(∩_(i∈I_j)B_ij), where an empty intersection is A_j. For locally constant weights n_i, let C′ be the subposet with |{j:i∈I_j}|≥n_i for every i. Then p_⊗(A|n_1B_1,…,n_kB_k)≃lim_(C′)χ, with the empty-cover and empty-indexed-limit conventions of Cat_R^St.

## Proof sketch

Restriction from the full cube limit to the selected subposet has a right adjoint obtained by taking the corresponding limit of sections in p_tensor(A). The counit is an equivalence, so this is a localization. Its kernel is the counted-factor kernel from the definition.

## Depends on

- [Weighted localizations of a categorical norm](weighted-norm-localization.md)

## Sources

- Tom Bachmann and Marc Hoyois, Norms in motivic homotopy theory, Astérisque 425 (2021), DOI 10.24033/ast.1147; locators in the [author copy dated 28 May 2020](https://hoyois.app.uni-regensburg.de/papers/norms.pdf), Lemma 15.15 and its explicit right-adjoint/kernel proof, p. 88.

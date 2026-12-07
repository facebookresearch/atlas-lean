# Iterated stabilization and independent shifts

Iterating sequential and symmetric stabilization at a cofibrant object K gives a bigraded spectrum with two structure maps. The coefficient action determines the interchange law and the two families used to localize the bigraded projective model. The resulting comparison uses the free spectrum in degree zero on each side.

## Depends on

- [Stable models for general T-spectra](stable-spectrum-models.md)
- [Derived mapping objects and stable invariants](derived-mappings.md)
- [Closed symmetric monoidal stable structure](stable-monoidal-structure.md)
- [Quillen presentation comparisons and coherence](presentation-comparisons.md)
- [Localization and stabilization comparison](localization-stabilization.md)
- [Coherent change of indexing and base](indexed-base-change.md)

## Expansion

- **17.1** Describe both orders of sequential and symmetric stabilization at a shared K by the bigraded carrier.
- **17.2** Give the commuting structure maps, the two all-bidegree localizing families, and the degree shifts and free/evaluation maps in their respective indices.
- **17.3** Apply the free-zero Quillen equivalence to a single stabilization when the remaining coordinate action is already a Quillen equivalence.

## Source-specific criteria

### Commuting coordinate actions and the two localization orders

Let C be a left proper cellular symmetric monoidal model category with generating cofibrations whose domains are cofibrant. Let D be a left proper cellular C-model category and K a cofibrant object of C. In the outer stabilization use the C-action, whose structure maps use the twist on K tensor K. Write E for the sequential K-spectra in stable symmetric K-spectra, and E′ for the symmetric K-spectra in stable sequential K-spectra.

An object of E has entries X_(m,n) with a Σ_n-action, equivariant maps X_(m,n) tensor K to X_(m+1,n) and to X_(m,n+1), and the Σ_n × Σ_p-equivariant iterated maps X_(m,n) tensor K^p to X_(m,n+p). The two single-step composites into X_(m+1,n+1) agree after inserting the twist on K tensor K in one composite. Morphisms preserve the actions and commute with both structure maps. Swapping m and n, including the acted-on index, identifies this description with E′.

On the common bigraded projective model, let F_(m,n) be left adjoint to evaluation at (m,n). The two stable models localize at both families F_(m+1,n)(QA tensor K) → F_(m,n)(QA) and F_(m,n+1)(QA tensor K) → F_(m,n)(QA), for all nonnegative m and n and original generating-cofibration domains and codomains A of D. The swap preserves the projective classes and interchanges these families, giving an isomorphism of the localized models. If the twisted action X ↦ X tensor K is a Quillen equivalence on stable sequential K-spectra, the two outer F_0 functors give Quillen equivalences from stable symmetric K-spectra and stable sequential K-spectra to E. Their composites with the coefficient free spectra identify naturally with F_(0,0), since they are left adjoint to evaluation at (0,0). This identifies the homotopy-category maps between free degree-zero spectra in both presentations. [Hovey, Theorem 10.1 and proof, pp. 115–116](https://doi.org/10.1016/S0022-4049(00)00172-9)

### Degree shifts and a single stabilization

For each of the two stabilizations, use the degree-raising left shift and its right adjoint in that stabilization's index. Their derived comparisons identify the right shift with the derived coordinate functor and the derived right coordinate functor with the left shift. The swap in the bigraded description carries each evaluation to the evaluation at the swapped pair, and hence carries the associated free functor to the corresponding free functor. [Hovey, Theorems 3.9, 8.10 and the proof of 10.1](https://doi.org/10.1016/S0022-4049(00)00172-9)

If the coordinate functor on the coefficient model is already a Quillen equivalence, the free spectrum at zero is a Quillen equivalence to stable sequential spectra. For symmetric spectra, use the corresponding theorem when tensoring with K is already a Quillen equivalence on the coefficient C-model category. Under the hypotheses of Theorem 10.3, a unit-interval homotopy from the cyclic permutation of K tensor K tensor K to the identity supplies the twisted-action hypothesis of the two-leg comparison. The theorem also allows K to be weakly equivalent to a symmetric object if the generating cofibrations of D have cofibrant domains. [Hovey, Theorems 5.1, 9.1, 10.3 and Corollary 10.4](https://doi.org/10.1016/S0022-4049(00)00172-9)

### Related source criteria

- See [Quillen presentation comparisons and coherence](presentation-comparisons.md#source-specific-criteria).
- See [Stable models for general T-spectra](stable-spectrum-models.md#source-specific-criteria).

## References

- Mark Hovey, [*Spectra and symmetric spectra in general model categories*](https://doi.org/10.1016/S0022-4049(00)00172-9), *Journal of Pure and Applied Algebra* 165 (2001), 63–127. [Readable published text](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/hovey-symm.pdf)

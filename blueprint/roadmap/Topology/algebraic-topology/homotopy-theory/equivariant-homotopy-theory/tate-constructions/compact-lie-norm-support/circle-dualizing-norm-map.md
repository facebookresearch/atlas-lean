# The circle dualizing norm map

Let T=R/Z be the topological circle, BT its classifying infinity-groupoid, p:BT→*, and X:BT→Sp a coherent circle-action spectrum. The Spivak–Klein local system D_BT is given at s by lim_{t∈BT} Σ∞_+ Map(s,t); equivalently its fiber is (Σ∞_+T)^{hT} with the coherent remaining T-action. The compact-Lie identification is an equivalence D_BT≃Σ1_BT in Fun(BT,Sp). Using it, define the natural circle norm N_T(X):Σp_!X≃p_!(D_BT⊗X)→p_*X by the generalized dualizing assembly map. Thus N_T(X):ΣX_hT→X^{hT} is defined for every X, with no boundedness, p-completeness, or finite/discrete-group restriction.

## Construction

Nikolaus–Scholze Theorem I.4.1 constructs the generalized norm by extending the cohomology functor on compact spectral local systems to a colimit-preserving functor, identifies that extension with p_!(D_BT⊗−), and identifies D_BT via the diagonal path-space kernel. Definition I.4.2 gives its remaining-action formula. Corollary I.4.3 specializes this construction to the circle, using Klein Theorem10.1 and Corollary10.2 for the compact-Lie dualizing identification and induced-spectrum vanishing. The explicit first assertion of Corollary I.4.3 supplies the unrestricted suspended norm. BT is not treated as a closed manifold of negative circle dimension.

## Depends on

- [spectra](../../../../stable-homotopy-theory/spectra.md)
- [infinity colimit](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-colimit.md)
- [infinity limit](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-limit.md)
- [The Spivak–Klein spectral local system](../../../../stable-homotopy-theory/duality-and-compactness/compact-lie-dualizing-norms/dualizing-local-system.md)
- [The dualizing assembly norm](../../../../stable-homotopy-theory/duality-and-compactness/compact-lie-dualizing-norms/assembly-norm.md)
- [The positive one-dimensional circle dualizing shift](../../../../stable-homotopy-theory/duality-and-compactness/compact-lie-dualizing-norms/circle-dualizing-trivialization.md)

## Expansion

- Represent the coherent topological-circle spectral diagram and its actual derived p_! and p_* Kan extensions in the chosen project model.
- Represent the diagonal path-kernel construction of D_BT with its coherent remaining circle action and the compact-Lie equivalence to the shifted trivial local system.
- Expand the compact-object assembly construction and its comparison with the selected project norm; a generic space action, a finite-group norm, or an assumed map witness proves none of these comparisons.
- Supply the actual norm-identification homotopy omitted from Klein's printed proof before treating that selected-model assembly comparison as fully decomposed. The complete published Klein10.1/10.2 text has been read, and NS CorollaryI.4.3 settles the precise unrestricted mathematical norm statement.

## Sources

- T. Nikolaus and P. Scholze, On topological cyclic homology, Acta Mathematica221(2018),203–409 — [published source](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), TheoremI.4.1(iv),(v) and proof, DefinitionI.4.2, CorollaryI.4.3 first assertion and proof, author text pp27–29.
- J. R. Klein, The dualizing spectrum of a topological group, Mathematische Annalen319(2001),421–456 — [published source](https://doi.org/10.1007/s002080100147), Definition p422; Theorem10.1 statement p448 and proof p449; Corollary10.2 and proof pp449–450.

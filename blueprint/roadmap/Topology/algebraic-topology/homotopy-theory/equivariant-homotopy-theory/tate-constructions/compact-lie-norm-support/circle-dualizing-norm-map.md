# The circle dualizing norm map

Let T=R/Z be the topological circle, BT its classifying infinity-groupoid, p:BT→*, and X:BT→Sp a coherent circle-action spectrum. The Spivak–Klein local system D_BT is given at s by lim_{t∈BT} Σ∞_+ Map(s,t); equivalently its fiber is (Σ∞_+T)^{hT} with the coherent remaining T-action. The compact-Lie identification is an equivalence D_BT≃Σ1_BT in Fun(BT,Sp). Using it, define the natural circle norm N_T(X):Σp_!X≃p_!(D_BT⊗X)→p_*X by the generalized dualizing assembly map. Thus N_T(X):ΣX_hT→X^{hT} is defined for every X, with no boundedness, p-completeness, or finite/discrete-group restriction.

## Construction

Nikolaus–Scholze Theorem I.4.1(iv)–(v) constructs the colimit-preserving assembly source by extending cohomology from compact local systems and identifies it with $p_!(D_{BT}\otimes -)$ using the path-space kernel. Definition I.4.2 names the dualizing spectrum. The discussion following it identifies $D_{BG}$ with $(\Sigma^\infty_+G)^{hG}$ carrying the remaining action from the other side. Klein’s equivariant adjoint-sphere comparison gives $D_{BT}\simeq\Sigma\mathbf 1_{BT}$ since the adjoint action of $T$ on its one-dimensional Lie algebra is trivial. The first assertion of Corollary I.4.3 identifies the resulting suspended norm as the universal colimit-preserving functor mapping to homotopy fixed points.

## Depends on

- [spectra](../../../../stable-homotopy-theory/spectra.md)
- [infinity colimit](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-colimit.md)
- [infinity limit](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-limit.md)
- [The Spivak–Klein spectral local system](../../../../stable-homotopy-theory/duality-and-compactness/compact-lie-dualizing-norms/dualizing-local-system.md)
- [The dualizing assembly norm](../../../../stable-homotopy-theory/duality-and-compactness/compact-lie-dualizing-norms/assembly-norm.md)
- [The positive one-dimensional circle dualizing shift](../../../../stable-homotopy-theory/duality-and-compactness/compact-lie-dualizing-norms/circle-dualizing-trivialization.md)

## Expansion

- The homology and cohomology Kan extensions along $BT\to *$ for coherent circle-action spectra.
- The diagonal path-space kernel, its two commuting regular actions in the topological group case, and the adjoint-sphere identification of the remaining circle action.
- Extension of $p_*$ from compact generators $s_!\mathbb S[j]$, and its evaluation natural transformation to $p_*$.
- The comparison of the strict evaluation norm with the coherent assembly transformation. On induced spectra, identify the adjoint-sphere duality equivalence with the norm as a map, not only as an equivalence between its source and target.

## Sources

- T. Nikolaus and P. Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409 — [published edition](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Theorem I.4.1(iv)–(v) and Definition I.4.2, p. 235; the classifying-space formula, p. 236; proof of Theorem I.4.1, pp. 237–238; Corollary I.4.3, p. 238.
- J. R. Klein, The dualizing spectrum of a topological group, Mathematische Annalen 319 (2001), 421–456 — [published edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kleindu.pdf), definition, p. 422; §3, pp. 435–436; Theorem 10.1, pp. 448–449; Corollary 10.2 and proof, pp. 449–450.

# Coherent change of indexing and base

Construct restriction, weighted enriched Kan adjunctions, and their derived comparisons from the specified index functors and model sources. Prove Beck–Chevalley invertibility under an explicit homotopy-exactness criterion, retaining the original unit, counit, and direction of the square.

## Depends on

- [Quillen presentation comparisons and coherence](presentation-comparisons.md)
- [Structured algebra under monoidal Quillen comparison](structured-quillen-transport.md)
- [Diagram model structures and realization](diagram-models-realization.md)
- [Enriched and monoidal left Bousfield localization](left-bousfield-localization.md)
- [Localization and stabilization comparison](localization-stabilization.md)


## Expansion

Retain the following mathematical requirements and their distinct source hypotheses.

- **16.1** For suitable functors between indexing categories or compatible indexed model categories, provide restriction/Kan-extension or analogous base-change adjunctions, including their localized and stabilized versions.

- **16.2** give criteria for these to be Quillen adjunctions, prove that the needed functors preserve local equivalences, and expose derived composition, identity, unit/counit, and Beck–Chevalley comparisons under stated hypotheses.

- **16.3** Specify when pullback is symmetric monoidal and when it transports operadic algebra and modules.

- **16.4** For change of coefficient model, include the specified comparison between the derived image of the source stabilizing object and the target stabilizing object.


## Source-specific criteria

1. **Weighted Kan adjunctions.** For a small enriched functor \(u:\mathcal A\to\mathcal B\) over a complete and cocomplete closed symmetric monoidal category \(\mathcal V\), construct
   \[
   u_!\dashv u^*\dashv u_*,\qquad
   (u_!F)(b)=\int^{a\in\mathcal A}\mathcal B(ua,b)\otimes F(a),\qquad
   (u_*F)(b)=\int_{a\in\mathcal A}[\mathcal B(b,ua),F(a)].
   \]
   Give the full enriched Hom adjunctions, natural in both diagrams and in every enrichment parameter, with the actual coend/end unit and counit and both triangle identities. [K; R: §7.6]

2. **Exact model-source and Quillen behavior.** For the projective model, use the original free-generator families \(\mathcal A(a,-)\otimes I_{\mathcal V}\) and \(\mathcal A(a,-)\otimes J_{\mathcal V}\), together with their actual source smallness. Require tensoring by each index Hom object to preserve cofibrations and trivial cofibrations; cofibrant index Hom objects are a sufficient condition under the pushout-product axiom. These conditions establish the required objectwise acyclicity and construct the projective model. With objectwise fibrations and weak equivalences, \(u^*\) is right Quillen and \(u_!\dashv u^*\) is Quillen. When an injective model with objectwise cofibrations and weak equivalences exists under its own source hypotheses, \(u^*\dashv u_*\) is Quillen. To make restriction left Quillen between projective models, separately prove that it preserves the actual free generating cofibrations and trivial cofibrations, and the required colimits. [R, S]

3. **Derived Kan constructions and coherence.** Construct \(\mathbf L u_!\dashv\mathbf R u^*\) in the projective case and \(\mathbf L u^*\dashv\mathbf R u_*\) in the injective case. Establish the corresponding derived enriched Hom adjunctions under the enriched model or deformation hypotheses. Retain the specified cofibrant and fibrant replacements and their comparison maps. Prove identity, composition, and change-of-index naturality, including compatibility with the original units and counits. Restriction already preserves objectwise weak equivalences, so its plain localization agrees with its derived functor; this does not make it left Quillen for every projective model. For the enriched bar/cobar route, use Riehl’s Assumptions 9.2.5, Theorem 10.3.6, and Corollary 10.3.7. [R]

4. **The specified Beck–Chevalley mate.** For
   \[
   \begin{array}{ccc}
   \mathcal A&\xrightarrow{j}&\mathcal B\\
   p\downarrow&&\downarrow q\\
   \mathcal C&\xrightarrow{k}&\mathcal D
   \end{array}
   \qquad \alpha:kp\Rightarrow qj,
   \]
   construct the ordinary comparison \(j_!p^*\to q^*k_!\). Its component at \(F\) is
   \[
   \epsilon^j_{q^*k_!F}\circ
   j_!\bigl(\alpha^*_{k_!F}\circ p^*\eta^k_F\bigr).
   \]
   Construct the derived comparison
   \[
   \mathbf L j_!\,\mathbf R p^*\longrightarrow
   \mathbf R q^*\,\mathbf L k_!
   \]
   with the original derived composition and replacement comparisons. Prove full diagram naturality, both mate equations, identity squares, and horizontal and vertical pasting. The direction of \(\alpha\) is part of the data. [G, D]

5. **An explicit homotopy-exactness criterion.** For ordinary small index categories, define
   \[
   \Phi_b:(j\downarrow b)\longrightarrow(k\downarrow qb),
   \quad(a,s:ja\to b)\longmapsto(pa,q(s)\alpha_a).
   \]
   Require \(\Phi_b\) to be homotopy final for every \(b\). Equivalently, for every \(c\), \(b\), and \(v:kc\to qb\), require the nerve of the category of factorizations
   \[
   (a,r:c\to pa,s:ja\to b),\qquad q(s)\alpha_a k(r)=v
   \]
   to be weakly contractible. A morphism is \(t:a\to a'\) with \(p(t)r=r'\) and \(s'j(t)=s\). Use this source criterion and the pointwise homotopy-Kan formula to prove that the actual derived mate is invertible. Ordinary finality gives the ordinary Guitart comparison; weak contractibility is the homotopy condition. [R: Definition 8.5.1, Theorem 8.5.6; G; D]

   In the enriched case, use the corresponding derived-weight criterion. The index square induces a canonical map of right \(\mathcal C\)-modules
   \[
   \mathcal B(j-,b)\otimes_{\mathcal A}^{\mathbf L}\mathcal C(-,p-)
   \longrightarrow\mathcal D(k-,qb).
   \]
   Require it to be a weak equivalence for every \(b\). One sufficient enriched bar setting is Riehl’s Assumptions 9.2.5: a closed monoidal model base with a strong monoidal Quillen adjunction from simplicial sets; a compatible enriched model category; deformations of the relevant enriched diagrams and weights into pointwise cofibrant or fibrant functors; and cofibrant index Hom objects with cofibration unit maps. Use those hypotheses for every relevant index category. Theorems 9.2.6 and 10.3.6 and Corollaries 9.2.7 and 10.3.7 identify the corrected weights and derived Kan adjunctions. Establish derived Fubini from the ordinary enriched coend identity and compatible deformations that preserve the chosen good objects; total derived functors of arbitrary composites need not compose. Tensoring the derived weight equivalence with a corrected diagram then proves that the actual BC mate is invertible. [R: Lemma 8.1.4, Theorem 2.2.9 and Remark 2.2.10, §§9.2 and 10.3; S: Proposition 22.10, supplementary]

6. **Coefficient and stabilizing-object transport.** Include Hovey's **Quillen map of pairs**: left proper cellular model categories, left Quillen coordinates \(G,H\), a left Quillen coefficient functor \(\Phi\), and \(\tau:\Phi G\to H\Phi\) weak on cofibrant objects. Construct the coordinate-aware spectral adjunction, prove its projective-level and stable Quillen behavior, and retain its original unit, counit, and free/evaluation comparisons. For the published equivalence theorem, retain the alternative: the generating cofibrations may have cofibrant domains **or** \(\tau_X\) is weak for every \(X\), together with \(\Phi\) being a Quillen equivalence. Include the separate symmetric module-functor and weak stabilizing-object-change cases with the actual generating-domain hypotheses of Hovey's published Theorems 9.3 and 9.4. Theorem 9.3 requires a module-compatible Quillen functor over a common monoidal base and cofibrant generating domains in the base and both module categories. Theorem 9.4 requires a weak map between cofibrant stabilizing objects and cofibrant generating domains in the base and module category. Keep the canonical stabilizing-object image map \(\mathbf L\Phi(K)\to K'\): for cofibrant \(K\), an ordinary weak map \(\Phi K\to K'\) makes this a homotopy-category isomorphism; spectral lifting still requires its stated coefficient compatibility. [H, published JPAA 2001 numbering: Definition 5.4, Proposition 5.5, Theorem 5.7, Theorems 9.3–9.4]

7. **Localized, stabilized, and monoidal uses.** Descend these adjunctions using actual preservation of the specified local-fibrant predicates; for equivalences, prove preservation and reflection on the original fibrant targets. Retain the induced localizing maps, including all-degree derived free images when comparing localization and stabilization. Compare evaluation, derived mappings, and the original coordinate unit and counit. For algebra or module transport, prove the monoidal comparison and use the actual transferred model classes and their existence hypotheses. A pointwise monoidal restriction functor alone supplies no monoidal-model or unit-cofibrancy conclusion for its projective diagram category. [H: Proposition 2.3 and §§5, 9; R]

## References

| Key | Reference and locator | Supports |
|---|---|---|
| H | Mark Hovey, *Spectra and symmetric spectra in general model categories*, Journal of Pure and Applied Algebra **165** (2001), 63–127. [DOI](https://doi.org/10.1016/S0022-4049(00)00172-9); [published journal PDF](https://www.uio.no/studier/emner/matnat/math/MAT9580/gamle-undervisningsressurser/varen-2018/documents/hovey-spectra-and-symmetric-spectra-in-general-model-categories-jpaa-2001.pdf). **Published numbering:** Definition 5.4 (p. 95), Proposition 5.5 (pp. 95–96), Theorem 5.7 (pp. 97–98); Theorems 9.3 (pp. 112–113) and 9.4 (pp. 113–114). Proposition 2.3 is localization descent. Theorem 10.1 (pp. 115–116) is the general ordinary/symmetric zigzag. The author/arXiv v3 numbers differ; see the verified crosswalk below. | Coordinate-aware coefficient transport and its exact source hypotheses; symmetric module functors; weak changes of the cofibrant stabilizing object. |
| K | G. M. Kelly, *Basic Concepts of Enriched Category Theory*, London Mathematical Society Lecture Note Series **64**, Cambridge University Press, 1982; [TAC reprint 10 (2005)](https://www.tac.mta.ca/tac/reprints/articles/10/tr10abs.html), Chapter 4. | Weighted enriched Kan extensions and their enriched adjunctions. |
| R | Emily Riehl, *Categorical Homotopy Theory*, New Mathematical Monographs **24**, Cambridge University Press, 2014; [author PDF](https://emilyriehl.github.io/files/cathtpy.pdf). §§7.3–7.6 (ends, weighted (co)limits and Kan extensions); Lemma 8.1.4 (enriched Fubini/co-Yoneda, p. 98); Definition 8.5.1 and Theorem 8.5.6 (homotopy finality, pp. 103–106); Assumptions 9.2.5, Theorem 9.2.6, Corollary 9.2.7, Remark 9.2.8 (corrected derived weights, pp. 113–114), Example 9.2.11 (derived enriched Kan formula, p. 115); Theorem 10.3.5 (derived weighted preservation, pp. 125–126), Theorem 10.3.6 and Corollary 10.3.7 (derived enriched Kan adjunctions, p. 126). Theorem 2.2.9 and Remark 2.2.10 (pp. 19–20) state the good-object preservation needed to derive composition. Theorem 11.5.1 and Corollary 11.5.3 (pp. 144–145) give precise Quillen bifunctor/model replacements. | Correct weights and bar constructions; homotopy-final comma criterion; precise Quillen bifunctor structures and replacement choices. |
| S | Michael Shulman, *Homotopy limits and colimits and enriched homotopy theory*, [arXiv:math/0610194v3](https://arxiv.org/abs/math/0610194v3), 2009 revision. This is a supplementary author preprint; the primary published source for derived weights and enriched Kan adjunctions is Riehl above. Theorem 13.7; §§19–22, especially Propositions 22.2, 22.3 and 22.10. | Supplementary detailed bar/deformation arguments and explicit derived tensor-product associativity (Proposition 22.10). |
| G | René Guitart, “Relations et carrés exacts,” *Annales des Sciences Mathématiques du Québec* **4**(2) (1980), 103–125; [MR0599050](https://mathscinet.ams.org/mathscinet-getitem?mr=599050). | Ordinary exact squares and Kan base change. This is not the homotopy-contractibility condition. |
| D | Moritz Groth, “Derivators, pointed derivators, and stable derivators,” *Algebraic & Geometric Topology* **13** (2013), 313–374; [DOI](https://doi.org/10.2140/agt.2013.13.313); [arXiv](https://arxiv.org/abs/1112.3840). §1.2; Lemmas 1.18–1.20 (mates/pasting), Definition 1.21 (homotopy exactness), Warning 1.22 (2-cell orientation), Proposition 1.30 (appropriate Grothendieck (op)fibration pullbacks). | Homotopy-exact square terminology and coherence. The E21 clause states an independent comma/derived-weight criterion rather than assuming its desired mate is invertible. |

The Hovey journal PDF and arXiv v3 PDF were both read, as well as the publisher DOI metadata. Riehl, Shulman and Groth locators were checked in their public author/arXiv PDFs. The Guitart journal/volume/pages were checked in the public bibliography entry keyed Guitart1980 in [references.bib](https://github.com/leanprover-community/mathlib4/blob/master/docs/references.bib). MR0599050 is a lookup locator; its page and a full-text primary URL were not read. Its journal is Annales des Sciences Mathématiques du Québec, not Cahiers de topologie.

Hovey’s published Theorem 9.3 concerns a Quillen functor of module model categories with the stated cofibrant generating-domain assumptions. Published Theorem 9.4 concerns a weak equivalence between cofibrant stabilizing objects under its generating-domain assumptions. Neither is a theorem for every lax coefficient pair or every square.

The following crosswalk was checked in both PDFs. The author version is [arXiv:math/0004051v3, 9 June 2000](https://arxiv.org/pdf/math/0004051v3); its pagination is 1–45. The journal PDF starts at printed p. 63, so its PDF page number is the printed page minus 62.

| Subject | Author/arXiv v3 (2000) | Published JPAA (2001) |
|---|---|---|
| Quillen pair map \(\tau:\Phi G\to H\Phi\) | Definition 5.2, p. 22 | Definition 5.4, p. 95 |
| Spectral coefficient transport | Proposition 5.3, pp. 23–24 | Proposition 5.5, pp. 95–96 |
| Coefficient Quillen equivalence, cofibrant-domain **or** all-object comparison | Theorem 5.5, pp. 24–25 | Theorem 5.7, pp. 97–98 |
| Symmetric module-functor transport | Theorem 8.3, pp. 34–35 | Theorem 9.3, pp. 112–113 |
| Weak change of cofibrant stabilizing object | Theorem 8.4, pp. 35–36 | Theorem 9.4, pp. 113–114 |
| Ordinary/symmetric zigzag | Theorem 9.1, pp. 36–37 | Theorem 10.1, pp. 115–116 |

The definitions also differ in terminology: author-v3 “map of pairs” already requires a left Quillen coefficient functor and a comparison weak on cofibrant objects. Published Definition 5.4 first defines a bare map with a right adjoint, then adds those conditions to define a **Quillen map of pairs**. Both versions have the same forward orientation; the right conjugate is \(\Gamma V\to U\Gamma\) when \(G\dashv U\), \(H\dashv V\), and \(\Phi\dashv\Gamma\).

For derived enriched Fubini, cite Riehl’s published Lemma 8.1.4 together with the corrected bar/deformation results 9.2.5–9.2.8 and the composition condition in Theorem 2.2.9. Her Theorem 10.3.5 and Theorem 10.3.6/Corollary 10.3.7 explicitly cover derived weighted preservation and the derived enriched Kan adjunctions. No single unrestricted derived-Fubini theorem is being inferred: the chosen common deformations must make the intermediate functors preserve good objects. Shulman’s Proposition 22.10 supplies supplementary explicit derived tensor-product associativity.

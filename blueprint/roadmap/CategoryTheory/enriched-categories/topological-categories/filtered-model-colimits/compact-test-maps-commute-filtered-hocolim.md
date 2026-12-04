# Compact test maps commute for a supplied cofibration-valued filtered model

Let $\mathcal M$ be a cofibrantly generated simplicial model category that permits the small object argument, with a specified set $J$ of generating trivial cofibrations whose right lifting class is the class of fibrations. Let $\mathcal I$ be a small filtered ordinary category and let $X$ have a supplied cofibration-valued fibrant model $Y$ computing its homotopy colimit. For every object $B$ which is a domain or codomain of a map of $J$, assume the canonical function $\operatorname{colim}_{i\in\mathcal I}\mathcal M(B,Y_i)\to\mathcal M(B,\operatorname{colim}_{i\in\mathcal I}Y_i)$ is a bijection. Let $A$ be cofibrant and assume this same Hom-preservation condition for $B=A$ and $B=A\odot\Delta^1$, its simplicial cylinder. Then

$$
\operatorname{colim}_i\mathrm{Ho}(\mathcal M)(A,X_i)\cong
\mathrm{Ho}(\mathcal M)(A,\operatorname{hocolim}_iX_i).
$$


## Proof sketch

A generating-trivial-cofibration lifting square into $\operatorname{colim}Y$ factors through a stage because both its domain and codomain are finitely presented along the cofibration-valued diagram. Filteredness makes its two boundary maps and equality compatible at a common stage. Fibrancy of that stage supplies a lift, so $\operatorname{colim}Y$ is fibrant. A map from $A$ factors through a stage, and equality of two homotopy classes is witnessed by a cylinder homotopy that also factors through a stage. Quotienting by homotopy therefore commutes with the filtered colimit. Replace $Y_i$ by the specified weakly equivalent $X_i$ and use the specified colimit/hocolim equivalence.

## Depends on

- [Ordinary model-category datum](../../../../Topology/homotopical-algebra/model-and-enriched-tensor-foundations/ordinary-model-category.md)
- [Cofibration filtered fibrant replacement hypothesis](cofibration-filtered-fibrant-replacement-hypothesis.md)

## Expansion

Supply the actual cofibration-valued fibrant model or construct a cofinal comparison to an index with injective postcomposition. The original arbitrary-index statement is not used. The Rezk homotopy-filtered topological category needs its own coherent comparison; no poset replacement is assumed. Preserve all model, finite-presentation and cylinder proof prerequisites.

## Sources

- E. Riehl, Categorical Homotopy Theory, New Mathematical Monographs 24, Cambridge University Press, 2014. — [checked published source](https://emilyriehl.github.io/files/cathtpy.pdf), Corollary 11.5.3 and the published projective-generator construction, pp. 145–156.
- M. Hovey, Model Categories, Mathematical Surveys and Monographs 63, AMS, 1999. — [checked published source](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/hovey-model-cats.pdf), Definition 2.1.17, pp. 34–35, the generating right-lifting class; Theorem 1.2.10(ii), p. 13, cofibrant-fibrant homotopy classes; Definition 2.1.3–2.1.4, p. 29, relative ordinal smallness is a comparison rather than an automatic filtered-diagram hypothesis.

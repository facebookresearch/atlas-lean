# Cofibrant diagram structure maps for monomorphism indices

Let $\mathcal M$ be a cofibrantly generated model category that permits the small object argument, with its projective diagram model structure constructed by the standard free evaluation generators. If a small ordinary category $\mathcal I$ has injective postcomposition, then every projectively cofibrant diagram $X:\mathcal I\to\mathcal M$ has cofibration structure maps $X_j\to X_k$ for all arrows $j\to k$. This assertion requires the injectivity condition; it is not true for arbitrary indexing categories.

## Proof sketch

Present the map from the initial diagram to $X$ as a retract of free generating-cell attachments. Fix an arrow $j\to k$. The free-diagram relative comparison lemma makes each attachment a cofibration in the arrow-category model: its source component is a coproduct of generating cofibrations, and its relative target component is the displayed cofibration. Transfinite composition and pushout closure preserve this arrow cofibration. The initial arrow is cofibrant, so the resulting structure arrow is a cofibration in $\mathcal M$. Retract closure gives the statement for $X$. Alternatively the same induction may be written directly with the source/target pushout squares.

## Depends on

- [Postcomposition injective index](postcomposition-injective-index.md)
- [Projective model diagram and hocolim](projective-model-diagram-and-hocolim.md)

## Proof depends on

- [Free diagram arrow relative cofibration](free-diagram-arrow-relative-cofibration.md)

## Expansion

Represent the exact free-generator projective model, relative-cell/retract and arrow/direct-category cofibration constructions used by this proof. The additional postcomposition injectivity is essential. A Rezk topological index is not assumed to satisfy it or be a poset.

## Sources

- E. Riehl, Categorical Homotopy Theory, New Mathematical Monographs 24, Cambridge University Press, 2014. — [checked published source](https://emilyriehl.github.io/files/cathtpy.pdf), Lemma 11.5.4/Remark 11.5.5, Corollary 12.2.4 and Theorem 12.3.2; conditional proof from the actual free-cell characterization.
- M. Hovey, Model Categories, Mathematical Surveys and Monographs 63, AMS, 1999. — [checked published source](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/hovey-model-cats.pdf), Corollary 2.1.15 and Theorem 5.1.3/Proposition 5.1.4, pp. 33 and 120–122, relative-cell retracts and the direct arrow-category model.

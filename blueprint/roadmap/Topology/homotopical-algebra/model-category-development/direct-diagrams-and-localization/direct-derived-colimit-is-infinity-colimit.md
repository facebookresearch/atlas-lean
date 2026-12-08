# Derived direct colimits compute infinity-colimits

Let $\mathcal M$ be a model category with $\mathcal U$-small limits and colimits and functorial factorizations, and let $J$ be a $\mathcal U$-small direct category. For a strict diagram $D:J\to\mathcal M$, take a cofibrant replacement $Q_JD\to D$ in the direct diagram model. Then the image of $\operatorname*{colim}_{J}Q_JD$ in $L(\mathcal M)$, with the cocone induced by the replacement, is the colimit of the localized diagram $N(J)\to L(\mathcal M)$. This comparison is natural on $\operatorname{Fun}(N(J),L(\mathcal M))$.

## Proof sketch

The ordinary colimit–constant diagram adjunction is Quillen for the direct diagram model. Its derived adjunction on the localizations has left functor represented on $D$ by $\operatorname*{colim}_{J}Q_JD$. The right functor is the localized constant-diagram functor, since constant diagrams preserve objectwise weak equivalences. Under the full diagram localization equivalence it becomes the infinity-categorical constant-diagram functor. By the dual of Cisinski’s Remark 7.9.10, the resulting left adjoint is the infinity-categorical colimit functor; the derived unit is the cocone of the cofibrant replacement transported along $Q_JD\to D$.

## Depends on

- [The model of direct diagrams and its colimit adjunction](direct-diagram-model-and-colimit-adjunction.md)
- [Infinity-categorical localization at a class of maps](../../../../CategoryTheory/localization-of-categories/infinity-localizations/infinity-categorical-localization.md)

## Proof depends on

- [Full diagram localization of a complete model category](model-category-full-diagram-localization.md)

## Expansion

Identify the replacement cocone with the universal coherent cocone.

## Sources

- M. Hovey, *Model Categories*, Mathematical Surveys and Monographs 63, AMS (1999), [published edition](https://doi.org/10.1090/surv/063), Theorem 5.1.3 and Corollary 5.1.6, pp. 120–123, for the direct diagram model and its colimit Quillen adjunction.
- D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Cambridge University Press (2019), [corrected author edition, 30 July 2026](https://cisinski.app.uni-regensburg.de/CatLR.pdf), Example 7.9.6, Theorem 7.9.8 and the dual of Remark 7.9.10 (p. 412), identifying the derived adjunction with the adjunction to coherent constant diagrams.
- A. Mazel-Gee, *Quillen adjunctions induce adjunctions of quasicategories*, New York J. Math. 22 (2016), 57–93, [published edition](https://nyjm.albany.edu/j/2016/22-4v.pdf), Theorem 2.1, for the derived adjunction on the localizations.

# The finite-free slice of a flat module is filtered and cofinal

Let $R$ be a commutative ring spectrum and $N$ an $R$-module with flat coefficient homotopy. The full infinity-category $\operatorname{Free}_{\mathrm{fin}}(R)_{/N}$ is filtered. Its inclusion in $\operatorname{Perf}(R)_{/N}$ is cofinal, and the colimit of its canonical diagram of finite free $R$-module spectra is $N$.

## Proof sketch

Compact generation makes the perfect slice filtered with colimit $N$. Perfect-map factorization supplies a map from each perfect-slice vertex to a finite-free vertex. The domination lemma makes every comma fiber of the inclusion filtered, hence weakly contractible. Higher Quillen Theorem A proves cofinality, and cofinal colimit invariance identifies the colimit with $N$. Applying the domination lemma at the initial zero object of the perfect slice proves filteredness of the finite-free slice itself.

## Depends on

- [finite free ring module spectrum](finite-free-ring-module-spectrum.md)
- [perfect ring module spectrum](perfect-ring-module-spectrum.md)
- [kappa filtered infinity category](../../../../../../CategoryTheory/accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/kappa-filtered-infinity-category.md)
- [graded module over commutative base](../../../../../../Algebra/modules/graded-module-constructions/graded-module-over-commutative-base.md)
- [graded module balanced tensor](../../../../../../Algebra/modules/graded-module-constructions/graded-module-balanced-tensor.md)

## Proof depends on

- [ring module compact generation](ring-module-compact-generation.md)
- [perfect map finite free factorization](perfect-map-finite-free-factorization.md)
- [filtered dominated full subcategory](../../../../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/filtered-cofinality/filtered-dominated-full-subcategory.md)
- [filtered infinity category contractibility](../../../../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/filtered-cofinality/filtered-infinity-category-contractibility.md)
- [higher quillen theorem a](../../../../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/higher-quillen-theorem-a.md)
- [cofinality colimit invariance](../../../../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/cofinality-colimit-invariance.md)

## Sources

- Tobias Barthel and Martin Frankland, Completed power operations for Morava E-theory, AGT15(2015)2065–2131, DOI10.2140/agt.2015.15.2065. — [checked edition](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Theorem2.9 proof (2)⇒(3), pp.2073–2074, exact canonical slices and zero-object filteredness argument.

# The finite-free slice of a flat module is filtered and cofinal

Let $R$ be an associative unital ring spectrum and $N$ a right $R$-module with flat graded right coefficient module. The canonical slice $\operatorname{Free}_{\mathrm{fin}}(R)_{/N}$ is filtered, and its inclusion in the perfect right-module slice is cofinal. The colimit of its canonical diagram of finite free right $R$-module spectra is $N$. Small representatives may be chosen without changing these infinity-categories up to equivalence.

## Proof sketch

The perfect right-module slice is filtered with colimit $N$. Perfect-map factorization gives an arrow from each perfect-slice vertex to a finite-free vertex. The domination lemma makes the comma fibers of the inclusion filtered, hence weakly contractible. Higher Quillen Theorem A proves cofinality, and cofinal colimit invariance gives the colimit $N$. Applying the domination lemma at the initial zero right-module object proves filteredness of the finite-free slice.

## Depends on

- [finite free ring module spectrum](finite-free-ring-module-spectrum.md)
- [perfect ring module spectrum](perfect-ring-module-spectrum.md)
- [kappa filtered infinity category](../../../../../../CategoryTheory/accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/kappa-filtered-infinity-category.md)
- [graded right module over associative algebra](../../../../../../Algebra/modules/graded-module-constructions/graded-right-module-over-associative-algebra.md)
- [graded right left balanced tensor](../../../../../../Algebra/modules/graded-module-constructions/graded-right-left-balanced-tensor.md)

## Proof depends on

- [ring module compact generation](ring-module-compact-generation.md)
- [perfect map finite free factorization](perfect-map-finite-free-factorization.md)
- [filtered dominated full subcategory](../../../../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/filtered-cofinality/filtered-dominated-full-subcategory.md)
- [filtered infinity category contractibility](../../../../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/filtered-cofinality/filtered-infinity-category-contractibility.md)
- [higher quillen theorem a](../../../../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/higher-quillen-theorem-a.md)
- [cofinality colimit invariance](../../../../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/cofinality-colimit-invariance.md)

## Sources

- Tobias Barthel and Martin Frankland, Completed power operations for Morava E-theory, AGT15(2015)2065–2131, DOI10.2140/agt.2015.15.2065. — [checked source](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Theorem2.9 proof (2) implies (3), pp.2073–2074: canonical finite-free/perfect slices, cofinality and the zero-object argument, for right modules.

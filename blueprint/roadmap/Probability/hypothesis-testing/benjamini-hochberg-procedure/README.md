# Benjamini–Hochberg procedure

- [Benjamini–Hochberg step-up index](bh-index.md)
- [Benjamini–Hochberg rejection set](bh-rejections.md)
- [Benjamini–Hochberg index is at most the number of hypotheses](bh-index-le.md)
- [Benjamini–Hochberg index satisfies the step-up condition](bh-index-le-num-below.md)
- [Maximality of the Benjamini–Hochberg index](le-bh-index.md)
- [Number of Benjamini–Hochberg rejections](card-bh-rejections.md)
- [Benjamini–Hochberg rejects only p-values at most the level](le-of-mem-bh-rejections.md)
- [Benjamini–Hochberg FDR control](integral-false-discovery-proportion-bh-r.md)
- [Harmonic numbers are at least one](one-le-harmonic.md)
- [Benjamini–Yekutieli FDR control under arbitrary dependence](integral-false-discovery-proportion-bh-r-3.md)
- [Positive regression dependence on a subset](is-prdson.md)
- [Positive regression dependence via a monotone conditional probability](is-prdson-iff-set-lintegral.md)
- [Monotone conditional tail under positive regression dependence](measure-inter-mul-le.md)
- [Positive regression dependence compares adjacent slabs](measure-inter-mul-measure-slab-le.md)
- [Refuting positive regression dependence](not-is-prdson-of-measure-inter-mul-lt.md)
- [A separation criterion refuting positive regression dependence](not-is-prdson-of-separated.md)
- [Every family is positively regression dependent on the empty set](is-prdson-empty.md)
- [Deterministic positive dependence is positive regression dependence](is-prdson-of-monotone-comp.md)
- [Independent p-values are positively regression dependent](is-prdson-of-i-indep-fun.md)
- [False discovery rate control of Benjamini–Hochberg under positive regression dependence](integral-false-discovery-proportion-bh-r-4.md)
- [Benjamini–Hochberg rejection as leave-one-out index invariance](mem-bh-rejections-iff-bh-index-eq-update.md)
- [Measurability of the Benjamini–Hochberg index](measurable-bh-index.md)
- [Measurability of the false discovery proportion of Benjamini–Hochberg](measurable-false-discovery-proportion-bh.md)
- [The Benjamini–Hochberg step-up index as a finite supremum](bh-index-eq-sup.md)
- [Benjamini–Hochberg FDR control for super-uniform nulls](integral-false-discovery-proportion-bh-r-2.md)
- [Leave-one-out criterion for Benjamini–Hochberg rejection](mem-bh-rejections-iff-le-bh-index-update.md)
- [Adaptive false discovery rate control](adaptive-false-discovery-rate-control/README.md)
- [False discovery rate control for discrete tests](false-discovery-rate-control-for-discrete-tests/README.md)

## One test: a dominating reference tail gives a valid p-value

- [Validity from a dominating reference tail](is-valid-pvalue-of-tail-le.md)

## The class of tail-calibrated test families

- [P-values of a family of gene-level tests](tail-pvalue.md)
- [Tail-calibrated family of association tests](is-tail-calibrated-family.md)
- [The p-values of a tail-calibrated family are measurable](measurable-tail-pvalue.md)
- [Null p-values of a tail-calibrated family are valid](is-valid-pvalue.md)
- [Independent statistics give PRDS p-values](is-prdson-tail-pvalue-of-i-indep-fun.md)

## FDR guarantees for tail-calibrated families

- [FDR control for tail-calibrated rare-variant tests](integral-fdp-bh-rejections-tail-pvalue-l.md)
- [FDR control for independent tail-calibrated tests](integral-fdp-bh-rejections-tail-pvalue-l-2.md)
- [For q ≥ 0, q times the fraction of true nulls is at most q](mul-card-div-le.md)
- [Markov bound on the false discovery proportion](measure-le-fdp-bh-rejections-tail-pvalue.md)
- [High-probability bound on the false discovery proportion](measure-fdp-bh-rejections-tail-pvalue-lt.md)

## Benjamini–Hochberg reporting on a product-indexed family

- [Product BHRejections](product-bhrejections.md)
- [Strict Product BHRejections](strict-product-bhrejections.md)
- [Mem product BHRejections](mem-product-bhrejections.md)
- [Mem product BHRejections iff row](mem-product-bhrejections-iff-row.md)

## Related topics

- [Knockoff filter](../knockoff-filter/README.md): FDR control for variable selection without p-values, from statistics whose null signs are fair coins; knockoff+ plays the role of the BH step-up rule.

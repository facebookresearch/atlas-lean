# Identifiability is not stable estimation

A demographic model can be identifiable (distinct histories give distinct expected site-frequency spectra) while being poorly conditioned, and without a finite sign-change complexity assumption it need not be identifiable at all: Myers, Fefferman and Patterson constructed two time-rescaled histories, a constant one and $N(1 - 9F(\tau))$ with $F$ oscillating increasingly fast as $\tau \downarrow 0$, with the same expected spectrum. That this pair lies outside the sign-change identifiability theorems is noted in [generalized Descartes rule and sign-change complexity of population size families](generalized-descartes-rule-and-sign-change-complexity.md), and the minimax lower bound of order $1/\log s$ for estimating a size history from $s$ independent segregating sites within an identifiable bottleneck family is [the inverse-logarithmic minimax lower bound for SFS-based size-history estimation](../minimax-limits-of-sfs-based-demographic-inference/inverse-logarithmic-minimax-lower-bound-for-sfs-based-size-history-estimation.md); neither is restated here. The target is to keep apart four properties: injectivity of the map from histories to expected spectra, its conditioning (a modulus of continuity of the inverse), consistency and rates of estimators from finite data, and regularized estimation; and to turn the counterexample and the minimax bound into statements of each kind.

## Proof depends on


- [Inverse-logarithmic minimax lower bound for SFS-based size-history estimation](../minimax-limits-of-sfs-based-demographic-inference/inverse-logarithmic-minimax-lower-bound-for-sfs-based-size-history-estimation.md)
- [Bhaskar–Song identifiability theorems with the source's sign-change count](bhaskar-song-identifiability-with-the-source-sign-change-count.md)
- [One-site spectrum divergence across a bottleneck](../kl-div-site-law-bottleneck-le.md)

## Expansion

1. Connect the piecewise-constant forward evaluation to the normalized injectivity statement: for histories with at most $K$ constant pieces, make explicit the sufficient threshold $n\ge 2K$ and the need to fix present size or work modulo simultaneous rescaling of time and size.
2. Specify a compact class of histories and metrics on histories and spectra, then give a modulus of continuity for the inverse. The two envelope histories supply explicit close spectra in one-site KL, not an inverse modulus on a compact class.
3. Relate the one-site divergence to the law of $s$ independent sites or of their empirical spectrum, and give the testing-to-estimation argument for a lower bound valid for every estimator. In a packing argument, verify the needed divergence bound for the actual comparisons: the bottleneck KL bound only applies when the two past size ranges are ordered. The linked minimax page records the rate conclusion.
4. State separately what regularization or prior information adds, under explicit assumptions and with a specified estimation guarantee.

## Depends on

- [Generalized Descartes rule and sign-change complexity of population size families](generalized-descartes-rule-and-sign-change-complexity.md)
- [Certified evaluation of the expected site frequency spectrum for piecewise-constant population size](../certified-evaluation-of-the-expected-sfs-for-pie.md)
- [Bottleneck family: the common grid and sizes](../bottleneck-family.md)
- [History of a member of the bottleneck family](../history-2.md)

## Sources

- A. Bhaskar and Y. S. Song, Descartes' rule of signs and the identifiability of population demographic models from genomic variation data, Ann. Statist. 42 (2014), 2469–2493. <https://arxiv.org/abs/1309.5056>
- J. Terhorst and Y. S. Song, Fundamental limits on the accuracy of demographic inference based on the sample frequency spectrum, Proc. Natl. Acad. Sci. USA 112 (2015), 7677–7682. <https://doi.org/10.1073/pnas.1503717112>

# Tail control, lower bounds and negative ridge penalties

This node covers the algebra and concentration behind the ridge upper bounds, the lower bounds for variance and sign-averaged bias, and the comparison of negative with nonnegative penalties.

## Depends on

- [Sub-Gaussian design and noise for overparameterized ridge regression](ridge-design-and-noise.md)
- [Bias and normalized variance of the dual ridge estimate](ridge-bias-and-normalized-variance.md)
- [Tail effective rank and conditioning for ridge regression](ridge-tail-effective-rank.md)

## Proof depends on

- [Ridge bias and variance bounds from the inverse tail spectrum](ridge-bounds-from-inverse-tail-spectrum.md)

## Expansion

1. Separate the head identity (16) from the deterministic variance and bias estimates of Lemmas 27 and 28, treating the empty head and singular head Gram matrices explicitly.
2. State the concentration inputs to Theorem 5, including Lemma 21 and the sample covariance bounds (25)–(26).
3. Give the tail conditioning criteria of Lemma 3 with their small-ball and effective-rank hypotheses, and the spectral and split-transfer estimates used in Corollary 6 and Theorem 1 (Lemmas 25 and 11).
4. State the variance lower bound under coordinate independence (Lemma 7), checking where the required inverses exist.
5. State the bias bound averaged over independent random signs (Lemma 8) with its separate probability requirement for each deleted column, and the exchangeability criterion of Lemma 9.
6. Compare the upper and lower expressions under the two split conditions in Theorem 10, addressing zero denominators before taking ratios.
7. Separate the spectral estimate, the nonnegative-penalty comparison and the negative-penalty choice in §8 (Lemmas 16–18 and Theorem 19).

## Sources

- A. Tsigler and P. L. Bartlett, [*Benign overfitting in ridge regression*](https://jmlr.org/papers/volume24/22-1398/22-1398.pdf), Journal of Machine Learning Research 24(123) (2023), 1–76, §4, pp. 12–13; §5.3, Lemma 3, p. 15; §§6.1–6.3, Theorem 5, Corollary 6, Lemmas 7–9, Theorem 10 and Lemma 11, pp. 17–21; §8, pp. 26–28; Appendices C–H, pp. 35–57, I.2, pp. 62–64, and J, pp. 68–73.

# Mean Risk eq average kl

At each candidate, `meanRisk` equals the average over the sampled leaf sets of
`klDiv.toReal` between the true and candidate gene-tree laws. It is the average of the
actual KL divergences when they are finite, as holds for bounded log ratios. Otherwise
this is an identity for the totalized quantities in `integral_logRatio_eq_klDiv`.

## Sources

- Ho and Dinh, [arXiv:2105.01723v1, §3 and proof of Lemma 3.1](https://arxiv.org/abs/2105.01723v1).

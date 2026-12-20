# Risk tail

A bounded one-gene log ratio yields the usual fixed-candidate Hoeffding bound for
independent observations, without requiring their leaf sets or laws to be identical.

The denominator uses the squared interval width and the exponent is proportional to `k`
at a fixed deviation threshold. In particular at threshold `x / √k`, the exponent has no
extra `k` in its denominator, unlike the display in the preprint.

## Sources

- Ho and Dinh, [arXiv:2105.01723v1, §3.2, proof of Lemma 3.4](https://arxiv.org/abs/2105.01723v1).

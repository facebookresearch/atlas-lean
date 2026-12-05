# Perplexity of a uniform next-token predictor

For a predictor that is uniform at every prefix, per-token perplexity equals the number of possible next tokens, regardless of the observed text.

Let $V$ be a finite vocabulary of cardinality $k\ge 1$. At every prefix $c\in V^*$ let $q(w\mid c)=1/k$ for every $w\in V$. For any nonempty finite sample $D$ of scored prefix–token pairs from this vocabulary, its [per-token perplexity](held-out-token-perplexity.md) satisfies

$$
\operatorname{PPL}(q,D)=k.
$$

Count a predicted stop symbol among the $k$ outputs; do not count a marker that can only occur in the input. In particular, on a singleton prediction vocabulary the perplexity is $1$ even on a long sample.

## Calculation

For $N$ scored positions the product of observed probabilities is $k^{-N}>0$. The [log-loss product formula](cross-entropy-loss-eq-neg-logb-prod.md) gives $\log_2 k$ bits per token; exponentiating gives $k$. For example, a uniform choice among three tokens assigns a two-token string probability $1/9$ but has perplexity $3$, not $9$.

## Depends on

- [Per-token perplexity on held-out text](held-out-token-perplexity.md).

## Proof depends on

- [Per-token perplexity on held-out text](held-out-token-perplexity.md).
- [Cross-entropy loss via the likelihood](cross-entropy-loss-eq-neg-logb-prod.md).

## Sources

- Michael Collins, [*Language Modeling*, §1.3.3, the uniform-model example](https://www.cs.columbia.edu/~mcollins/lm-spring2013.pdf): if every vocabulary item including a predicted stop has equal probability, perplexity equals the vocabulary size.

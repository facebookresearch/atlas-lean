# Perplexity of a uniform next-token predictor

For a predictor that is uniform at every prefix, per-token perplexity equals the number of possible outputs, regardless of the observed text.

Take a nonempty held-out corpus of complete sentences. Score all tokens of each sentence in order, starting from an empty history for each sentence, and score one final stop symbol after its last ordinary token. Let $V$ be the finite output vocabulary, **including** that stop symbol, with cardinality $k\ge1$. If the model assigns $q(w\mid c)=1/k$ to every $w\in V$ at every prefix $c$ of ordinary tokens, then the corpus's [per-token perplexity](held-out-token-perplexity.md) is

$$
\operatorname{PPL}=k.
$$

Here $N$, the positive number of scored positions, counts one stop per sentence. A marker supplied only as initial context is not an output. If the only output is stop, a corpus of empty sentences thus has perplexity $1$.

## Calculation

The observed corpus likelihood is $k^{-N}$. The [log-loss product formula](cross-entropy-loss-eq-neg-logb-prod.md) gives $\log_2 k$ bits per scored token. For example, with outputs *go*, *stay* and stop, the complete sentence *go* has two scored positions, *go* and stop. Its likelihood is $1/9$ and its perplexity is $3$, not $9$.

## Depends on

- [Per-token perplexity on held-out text](held-out-token-perplexity.md).

## Proof depends on

- [Per-token perplexity on held-out text](held-out-token-perplexity.md).
- [Cross-entropy loss via the likelihood](cross-entropy-loss-eq-neg-logb-prod.md).

## Sources

- Michael Collins, [*Language Modeling*, §1.3.3, the uniform-model example on p. 10](https://www.cs.columbia.edu/~mcollins/lm-spring2013.pdf): if every vocabulary item including STOP has equal probability, corpus perplexity equals the size of that output vocabulary.

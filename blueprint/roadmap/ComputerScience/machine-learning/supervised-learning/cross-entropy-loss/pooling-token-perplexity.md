# Pooling per-token perplexity across test blocks

A corpus perplexity is a token-count-weighted geometric mean of the block perplexities. Taking the ordinary mean instead can assign a one-word sentence the same influence as a hundred-word sentence.

Let $q$ be a fixed next-token predictor on a nonempty finite vocabulary, and let $D_1,\ldots,D_m$ be a nonempty list of nonempty scored blocks. Block $j$ contains $n_j$ prefix–target pairs. Let $D$ concatenate these **pairs unchanged**, $N=\sum_j n_j$, and suppose every observed token has positive probability under $q$ at its recorded prefix. For [per-token perplexity](held-out-token-perplexity.md),

$$
\operatorname{PPL}(q,D)=\prod_{j=1}^m \operatorname{PPL}(q,D_j)^{n_j/N}.
$$

The exponents are real ratios, not integer quotients. Blocks may be whole sentences or parts of sentences. The claim does not apply if splitting a block causes its tokens to be predicted under different contexts.

## Why the weights are lengths

Let $L_j$ be the product of the observed-token probabilities in block $j$. Grouping the same finite product by block gives $L=\prod_j L_j$; no independence of sentences is needed. The [log-loss product formula](cross-entropy-loss-eq-neg-logb-prod.md) gives $L_j=\operatorname{PPL}(q,D_j)^{-n_j}$. Substitute in $L^{-1/N}$. Positivity makes each real power finite.

## A check with unequal blocks

Suppose a one-token block assigns the observed token probability $1/2$, and a two-token block assigns each observed token probability $1/4$. Their perplexities are $2$ and $4$. Pooling gives a likelihood of $1/32$ and a perplexity of $32^{1/3}$, not $(2+4)/2=3$. Cutting the two-token block in half without changing its prefixes leaves the pooled score unchanged. If an observed token is impossible, use the infinite-score clause of the definition rather than this finite-power identity.

## Depends on

- [Per-token perplexity on held-out text](held-out-token-perplexity.md).

## Proof depends on

- [Per-token perplexity on held-out text](held-out-token-perplexity.md).
- [Cross-entropy loss via the likelihood](cross-entropy-loss-eq-neg-logb-prod.md).

## Sources

- Michael Collins, [*Language Modeling*, §1.3.3, “Evaluating Language Models: Perplexity”](https://www.cs.columbia.edu/~mcollins/lm-spring2013.pdf): the corpus log-likelihood is the sum of sentence log-likelihoods divided by the total number of scored words before exponentiation. The displayed identity writes the same aggregation in terms of the component perplexities.

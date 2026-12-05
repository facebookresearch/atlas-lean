# Per-token perplexity on held-out text

Perplexity is the inverse geometric mean probability that a language model assigns to the tokens it actually has to predict. Fix the tokenizer, vocabulary, sentence boundaries and scoring positions before comparing models.

Let $N>0$ be the number of scored positions. At position $i$, the model gives a distribution $q_i$ on the finite vocabulary using only the available prefix under a fixed boundary convention. For example, score each sentence from a fresh start context, or retain the preceding text as context across sentence boundaries. Write $w_i$ for the observed token and $L=\prod_{i=1}^N q_i(w_i)$. For $L>0$, the per-token perplexity is

$$
\operatorname{PPL}=L^{-1/N}=2^{-\frac1N\sum_{i=1}^N\log_2 q_i(w_i)}.
$$

If any observed token has probability zero, the perplexity is infinite. An empty scoring set has no per-token score. An end symbol contributes one factor and one position **if** it is predicted; a start symbol supplied only as context contributes neither.

## Reading a score

On a two-token vocabulary, a model that always predicts each token with probability $1/2$ has perplexity $2$ on any nonempty test string. This does not mean it makes two tagging errors, or even that it predicts tags. Only the probabilities of the observed tokens enter the score. A position for a word and three positions for its subwords are different denominators; their per-token scores are not directly comparable.

## Depends on

- [Cross-entropy loss](cross-entropy-loss.md), applied to pairs consisting of a prefix and its next token.

## Proof depends on

None (definition).

## Sources

- Michael Collins, [*Language Modeling*, §§1.2.1–1.2.2 and 1.3.3](https://www.cs.columbia.edu/~mcollins/lm-spring2013.pdf): fixed length versus a predicted stop symbol; the held-out corpus score in bits and its uniform-model interpretation.
- Daniel Jurafsky and James H. Martin, [*Speech and Language Processing*, January 2026 draft, §3.3, equations (3.14)–(3.15)](https://web.stanford.edu/~jurafsky/slp3/old_jan26/3.pdf): the length-normalized inverse probability and the need to compare the same prediction units.

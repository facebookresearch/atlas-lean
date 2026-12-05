# Per-token perplexity on held-out text

Per-token perplexity measures how much probability a fixed predictor assigns to the tokens it had to predict. Its unit is one scored token, not one sentence.

Fix a nonempty finite prediction vocabulary $V$ and a predictor $q$ assigning a probability distribution on $V$ to each prefix in $V^*$. Fix a nonempty ordered sample $D=((c_i,w_i))_{i=1}^N$: $c_i$ is the prefix supplied **before** predicting $w_i\in V$. With the [cross-entropy loss in bits](cross-entropy-loss.md) $H(q,D)\in[0,\infty]$, define

$$
\operatorname{PPL}(q,D)=2^{H(q,D)}\quad\text{in }[1,\infty],\qquad 2^{+\infty}=+\infty.
$$

There is no per-token score for $N=0$: such samples are outside the domain. A scored stop token belongs to $V$ and contributes one observation. A start marker used only as context is not a scored token; it can be represented by the empty prefix. Fix the tokenizer, the scored positions and whether context resets at each sentence boundary before constructing $D$.

## From a token probability to a score

Write $L=\prod_{i=1}^N q(w_i\mid c_i)$. If every observed probability is positive, [cross-entropy via likelihood](cross-entropy-loss-eq-neg-logb-prod.md) gives $\operatorname{PPL}(q,D)=L^{-1/N}$. If any observed probability is zero, the [loss is infinite](cross-entropy-loss-eq-top-iff.md) and so is perplexity. This convention never requires taking a real logarithm at zero.

A predictor assigning equal probability to each of two tokens has perplexity $2$, regardless of the nonempty test string. This is not a tagging error count. A word and its three subwords also give different denominators: a per-word score and a per-subword score are not directly comparable.

## Depends on

- [Cross-entropy loss](cross-entropy-loss.md), with prefixes as inputs and observed tokens as labels.

## Proof depends on

None (definition).

## Sources

- Michael Collins, [*Language Modeling*, §§1.2.1–1.2.2 and 1.3.3](https://www.cs.columbia.edu/~mcollins/lm-spring2013.pdf): sequence and stop conventions, the test corpus and the base-two definition.
- Daniel Jurafsky and James H. Martin, [*Speech and Language Processing*, January 2026 draft, §3.3, equations (3.14)–(3.15)](https://web.stanford.edu/~jurafsky/slp3/old_jan26/3.pdf): normalized inverse probability and comparison on common prediction units.

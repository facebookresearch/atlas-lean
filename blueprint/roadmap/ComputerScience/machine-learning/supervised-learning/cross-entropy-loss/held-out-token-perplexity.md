# Per-token perplexity on held-out text

Perplexity scores every predicted token in a held-out text. Fix the tokenizer and next-token model before looking at the test corpus. The token histories and the denominator are determined by the corpus, not supplied separately.

Fix one of the following two experiments, with a finite nonempty output vocabulary $V$ and a model distribution $q(\cdot\mid c)$ at each prefix $c$:

- **One token stream:** the test text is a nonempty sequence $w_1,\ldots,w_N$ in $V$. Score every token $w_i$ after its actual prefix $w_1,\ldots,w_{i-1}$, starting from the empty prefix. Do not append a stop prediction.
- **Complete sentences:** the test corpus is a nonempty list of sentences. In this convention $V$ consists of ordinary tokens and a distinct predicted stop symbol. Append exactly one stop to each sentence of ordinary tokens, reset to the empty prefix at the start of each sentence, and score every token, including that stop, after its prefix in the sentence. Let $N$ be the sum of these stop-inclusive lengths. A start marker supplied only as context contributes no position.

Let $D$ be the resulting list of all $N$ prefix–target pairs in order. With the [cross-entropy loss in bits](cross-entropy-loss.md) $H(q,D)$, **per-token perplexity** is

$$
\operatorname{PPL}=2^{H(q,D)},\qquad 2^{+\infty}=+\infty.
$$

Equivalently, for positive corpus likelihood $L$ (the product of the observed next-token probabilities), the score is $L^{-1/N}$. If any scored token receives probability zero, the score is infinite. There is no per-token score for zero scored positions. For the two-token stream *birds watch*, both the initial probability of *birds* and the conditional probability of *watch* contribute; the latter alone is not the perplexity of that text.

## Expansion

Because the loss is nonnegative, perplexity is at least one. To recover a corpus score from pieces, group the **already computed** token probabilities into nonempty blocks. Write $n_j$ for a block's token count, $L_j>0$ for the product of its probabilities, and $P_j=L_j^{-1/n_j}$. Then $N=\sum_j n_j$ and $L=\prod_j L_j$. Substituting $L_j=P_j^{-n_j}$ into $L^{-1/N}$ gives $\prod_j P_j^{n_j/N}$. These are summaries of the original evaluation; cutting a stream and predicting a block from an empty history generally changes it. The corpus log-likelihood is the **sum** of log probabilities; dividing by $N$ gives the **average log-likelihood per token**.

For example, suppose *birds watch boats* gets successive probabilities $1/2,1/4,1/4$. Its likelihood is $1/32$ and its perplexity is $32^{1/3}$. Grouping the first factor separately gives block summaries $2$ and $4$, with weights $1/3$ and $2/3$; their arithmetic mean, $3$, is not the corpus score. The second block still uses the prefix *birds* for *watch*. Only observed-token probabilities enter this calculation, not gold or predicted tags.

Statement prerequisites:

- [Cross-entropy loss](cross-entropy-loss.md), with the actual prefixes as inputs and their next tokens as labels.

Proof prerequisites:

None (definition).

## Sources

- Michael Collins, [*Language Modeling*, §§1.2.1–1.2.2 and 1.3.3](https://www.cs.columbia.edu/~mcollins/lm-spring2013.pdf): fixed versus variable length; the held-out corpus of complete sentences including STOP, total word count, base-two score and impossible test events.
- Daniel Jurafsky and James H. Martin, [*Speech and Language Processing*, January 2026 draft, §3.3, equations (3.14)–(3.15)](https://web.stanford.edu/~jurafsky/slp3/old_jan26/3.pdf): the entire held-out word sequence, its chain-rule factors and normalized inverse probability.

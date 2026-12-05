# First-subtoken word accuracy

A tagger that reads subword tokens still has to be scored against one gold tag per word. The first-subtoken rule reads exactly one predicted tag for each word, at its first subtoken, and divides by the number of gold words.

Fix a [word alignment](word-alignment-of-subtokens.md) $B_1,\dots,B_n$ of $n\ge 1$ scored words into token positions $1,\dots,m$, with first subtokens $f_k=\min B_k$. Fix a finite tag set $T$, a gold tag $g_k\in T$ for each scored word, and a predicted tag $p_i\in T$ at every position $i$. A tagger that outputs scores rather than tags has $p_i$ its highest-scoring tag, with ties broken by a rule fixed before scoring. The **first-subtoken readout** is $\hat y_k=p_{f_k}$ for $k=1,\dots,n$, and the **first-subtoken word accuracy** is

$$
\operatorname{Acc}=\frac{\#\{k\in\{1,\dots,n\}:\hat y_k=g_k\}}{n}.
$$

So $1-\operatorname{Acc}$ is the [empirical risk](../../generalization-bounds-and-concentration/empirical-risk.md) for [the 0-1 loss](../../pac-learning/risk-of-the-0-1-loss/zero-one-loss.md) of the predictor $k\mapsto\hat y_k$ on the $n$ examples $(k,g_k)$, that is, the [miscount over the sample size](../../pac-learning/risk-of-the-0-1-loss/empirical-risk-zero-one-loss-eq-miscount.md). Viewing $\hat y$ and $g$ as functions on $\{1,\dots,n\}$, $n(1-\operatorname{Acc})$ is their Hamming distance, Mathlib's `hammingDist`.

## What the readout ignores

Only the $n$ predictions $p_{f_1},\dots,p_{f_n}$ enter $\operatorname{Acc}$. With the alignment and these predictions held fixed, changing the prediction at a continuation subtoken, at a special or padding position, or at any other unscored position leaves $\operatorname{Acc}$ unchanged. Two alignments of the same words that read the same tags $p_{f_1},\dots,p_{f_n}$ give the same $\operatorname{Acc}$, whatever the sizes of their blocks. When every block is a single position, $\operatorname{Acc}$ is ordinary per-word tagging accuracy; the held-out sentence of the [two-word tagging trellis](../two-word-tagging-trellis.md#turn-the-words-around-a-held-out-prediction) scores $1/2$.

## Not the subtoken count

Copying each gold tag to every subtoken of its word and scoring every such subtoken gives a different number,

$$
S=\frac{\sum_{k=1}^n\#\{i\in B_k:p_i=g_k\}}{M},\qquad M=\sum_{k=1}^n|B_k|.
$$

Since every block is nonempty, $M\ge n$, with equality exactly when every block is a single position; then $S=\operatorname{Acc}$. Otherwise $S$ gives word $k$ a weight $|B_k|$ and reads predictions that the first-subtoken readout ignores.

## Boundary checks

- One word with three subtokens, gold tag $A$. Predictions $(B,A,A)$ give $\operatorname{Acc}=0$ and $S=2/3$; predictions $(A,B,B)$ give $\operatorname{Acc}=1$ and $S=1/3$.
- Two words, the first with three subtokens and the second with one, gold tags $(A,B)$ and predictions $(B,A,A\mid B)$. The readout is $(B,B)$, so $\operatorname{Acc}=1/2$, while $S=3/4$.
- In the [alignment example](word-alignment-of-subtokens.md#example), correct tags at all seven first subtokens give $\operatorname{Acc}=7/7$ whatever is predicted at `##ing` or at the special positions; $S$ is $8/8$ or $7/8$ according to the prediction at `##ing`.
- With no scored word there is no score: $n=0$ is excluded, and a word without a gold tag is not among the $n$.

## Changing the tokenizer

Everything above holds the alignment and the predictions fixed. Retokenizing the same words gives other blocks, and a model run or retrained on the new tokens gives other predictions. $\operatorname{Acc}$ still divides by the same $n$ gold words, so two tokenizations are scored on one denominator; which of them yields the better tagger is an empirical question that this definition does not answer.

## Depends on

- [Word alignment of a subtoken sequence](word-alignment-of-subtokens.md)
- [The 0-1 loss as an abstract loss](../../pac-learning/risk-of-the-0-1-loss/zero-one-loss.md)
- [Empirical risk](../../generalization-bounds-and-concentration/empirical-risk.md)

## Proof depends on

None (definition).

## Sources

- J. Devlin, M.-W. Chang, K. Lee and K. Toutanova, [*BERT: Pre-training of Deep Bidirectional Transformers for Language Understanding*, NAACL-HLT 2019](https://aclanthology.org/N19-1423.pdf), §5.3 (p. 4179): CoNLL-2003 named entity recognition formulated as a tagging task, using the representation of the first sub-token as the input to the token-level classifier. The paper reports entity F1 there, not accuracy; only the readout is taken from it.
- S. Bird, E. Klein and E. Loper, [*Natural Language Processing with Python*, chapter 5, online edition updated for NLTK 3.0](https://www.nltk.org/book/ch05.html), §4.4 “Evaluation”: a tagger is correct on a word when its tag equals the gold standard tag; §5.2 “Separating the Training and Testing Data”: accuracy on held-out test sentences; §5.7 “Performance Limitations”: gold and predicted tags compared word by word in a confusion matrix.
- D. Jurafsky and J. H. Martin, [*Speech and Language Processing*, January 2026 draft, chapter 17, §17.2 (p. 5)](https://web.stanford.edu/~jurafsky/slp3/old_jan26/17.pdf): accuracy as the percentage of test-set tags that match the gold labels; [chapter 10, §10.5.3, paragraph “Tokenization and NER” (p. 18)](https://web.stanford.edu/~jurafsky/slp3/old_jan26/10.pdf): training copies each word's gold tag to all of its subword tokens, and decoding takes the argmax tag of the first subword token, ignoring the tags of the others.

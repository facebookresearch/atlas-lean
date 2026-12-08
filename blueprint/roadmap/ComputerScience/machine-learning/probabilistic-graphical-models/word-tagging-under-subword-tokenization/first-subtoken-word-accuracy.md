# First-subtoken word accuracy

A subword tagger can make several predictions for one gold word. First-subtoken word accuracy compares one prediction per scored word with its gold tag, regardless of how many subtokens it contains.

Fix a [word alignment](word-alignment-of-subtokens.md) of $n\ge1$ scored words. Let $f_k$ be the first subtoken position of word $k$. Fix a finite nonempty tag set $T$, one gold tag $g_k\in T$ for each scored word, and predicted tags $p_i\in T$ at the token positions. If the input consists of score vectors, first choose a highest-scoring tag using a fixed tie rule. The first-subtoken readout is $\hat y_k=p_{f_k}$. Its **word accuracy** is

$$
\operatorname{Acc}=\frac{\#\{k\in\{1,\dots,n\}:\hat y_k=g_k\}}{n}.
$$

A word with no gold tag is not included among the $n$ scored words. When there are none, the per-word score is undefined.

## Expansion

**Matches and errors.** Each scored word contributes either a match or an error, never both. If $c$ words match, $n-c$ do not. Thus the [empirical risk](../../generalization-and-concentration-bounds/rademacher-and-margin-bounds/empirical-risk.md) for [0–1 loss](../../pac-and-query-learning/risk-of-the-0-1-loss/zero-one-loss.md) is $(n-c)/n=1-\operatorname{Acc}$, by the [miscount formula](../../pac-and-query-learning/risk-of-the-0-1-loss/empirical-risk-zero-one-loss-eq-miscount.md). On the two aligned tag sequences, the Hamming distance counts those $n-c$ mismatches. It is not itself the accuracy.

**Comparing scoring rules.** For comparison only, suppose we copy each gold tag to every subtoken in its block and score all those positions. This is an alternative evaluation, not the first-subtoken rule or a claim about the training procedure. Writing $M=\sum_k |B_k|$, it gives

$$
S=\frac{\sum_{k=1}^n\#\{i\in B_k:p_i=g_k\}}{M}.
$$

Every block is nonempty, so $M\ge n$. If every block is a singleton then $M=n$ and the scores coincide. With longer blocks they **can** differ, but need not: a single two-piece word tagged $A$ with predictions $(A,A)$ scores $1$ under both rules. The alternative weights each word's within-block accuracy by $|B_k|/M$; the word score always gives each word weight $1/n$.

**Boundary checks.** One three-piece word with gold tag $A$ and predictions $(B,A,A)$ has $\operatorname{Acc}=0$ and $S=2/3$. Replacing its predictions by $(A,B,B)$ gives $1$ and $1/3$. In the [paired-input example](word-alignment-of-subtokens.md#example), the prediction at `##ing` can change without changing word accuracy. The held-out imperative in the [two-word tagging trellis](../hidden-markov-models/two-word-tagging-trellis.md#turn-the-words-around-a-held-out-prediction) has singleton blocks and scores $1/2$.

For fixed first-subtoken predictions and fixed gold tags, changing only predictions at ignored positions cannot affect the word score. Retokenizing or retraining **can** change the readout, but a constant tagger is a counterexample to the claim that it must. Whether a change improves accuracy is an empirical question.

## Depends on

- [Word alignment of a subtoken sequence](word-alignment-of-subtokens.md).

## Proof depends on

None (definition).

## Sources

- T. Brants, [*TnT: A Statistical Part-of-Speech Tagger*, §3, “Evaluation”](https://aclanthology.org/A00-1031.pdf): accuracy counts correctly assigned tags divided by the number of corpus tokens, with exactly one tag assigned per token. Here those evaluation units are gold words, not subword pieces.

- J. Devlin, M.-W. Chang, K. Lee and K. Toutanova, [*BERT: Pre-training of Deep Bidirectional Transformers for Language Understanding*](https://aclanthology.org/N19-1423.pdf), §5.3 (p. 4179): the first subtoken's representation supplies the word's tag prediction. The reported entity metric is F1; that paper is not the source for the word-accuracy formula.
- D. Jurafsky and J. H. Martin, [*Speech and Language Processing*, January 2026 draft, §17.2](https://web.stanford.edu/~jurafsky/slp3/old_jan26/17.pdf): percentage of test-word tags matching the human gold labels. [§10.5.3, paragraph “Tokenization and NER”](https://web.stanford.edu/~jurafsky/slp3/old_jan26/10.pdf) distinguishes copying labels for training from taking the first subword's tag for decoding.
- S. Bird, E. Klein and E. Loper, [*Natural Language Processing with Python*, chapter 5](https://www.nltk.org/book/ch05.html), §§5.2 and 5.7: separating training and testing data and comparing gold and predicted tags.

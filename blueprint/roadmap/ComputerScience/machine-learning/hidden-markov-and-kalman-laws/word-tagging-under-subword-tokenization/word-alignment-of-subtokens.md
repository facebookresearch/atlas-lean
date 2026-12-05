# Word alignment of a subtoken sequence

A subword tokenizer can split one word into several tokens and can add tokens that belong to no word. A word alignment records, for each scored word, which token positions came from it.

Fix $n\ge 1$ scored words $w_1,\dots,w_n$ in reading order and a tokenization of the same text into positions $1,\dots,m$. Some positions hold special tokens that the tokenizer adds, such as a classification token, a separator or padding. A **word alignment** is a sequence of sets $B_1,\dots,B_n\subseteq\{1,\dots,m\}$ such that

1. every $B_k$ is nonempty;
2. $\max B_k<\min B_{k+1}$ for $1\le k<n$;
3. no $B_k$ contains a special or padding position.

$B_k$ is the **block** of $w_k$, the set of positions of the subword tokens derived from it. Its **first subtoken** is $f_k=\min B_k$; the other positions of $B_k$ are its continuation subtokens. A position in no block is unscored: it holds a special token or a token of a word left out of scoring.

Condition 2 orders the blocks: it makes them pairwise disjoint and gives $f_1<f_2<\dots<f_n$. To construct these sets from tokenizer output, first ensure that the tokenizer’s words are the gold words: supply pre-tokenized gold words (the `is_split_into_words` option), or verify an explicit alignment to them. For a single sequence, the zero-based index $k-1$ identifies the $k$th input word when all words are scored. For a **pair** of sequences, a word index is local to its sequence. Use the pair `(sequence_id, word_id)` to identify a word, omit special or padding positions, and enumerate the scored words first by sequence, then by their local word index. Thus positions reporting word index zero in two different sequences do not belong to the same block.

## Example

The input *my dog is cute* / *he likes playing*, tokenized as `[CLS] my dog is cute [SEP] he likes play ##ing [SEP]`, has $m=11$ positions and $n=7$ words. Positions $1$, $6$ and $11$ are special. The blocks are $\{2\},\{3\},\{4\},\{5\},\{7\},\{8\}$ and $\{9,10\}$; the first subtoken of *playing* is position $9$. Only the block of *playing* has a continuation subtoken.

## Depends on

None.

## Proof depends on

None (definition).

## Sources

- J. Devlin, M.-W. Chang, K. Lee and K. Toutanova, [*BERT: Pre-training of Deep Bidirectional Transformers for Language Understanding*, NAACL-HLT 2019](https://aclanthology.org/N19-1423.pdf), §3, “Input/Output Representations” (p. 4174): WordPiece tokens and the special `[CLS]` and `[SEP]` tokens; Figure 2 (p. 4175): the input tokenized above, with *playing* split into `play` and `##ing`; §5.3 (p. 4179): sub-tokens of the words of a tagging task.
- Hugging Face Transformers v4.46.0, [Tokenizer reference](https://huggingface.co/docs/transformers/v4.46.0/en/main_classes/tokenizer): `word_ids` gives a word index or `None`; `sequence_ids` distinguishes the input sequences in a pair, and `word_to_tokens` takes both a word index and a `sequence_index`. See also `is_split_into_words` for pre-tokenized input and `pad_token` for padding.
- D. Jurafsky and J. H. Martin, [*Speech and Language Processing*, January 2026 draft, chapter 10, §10.5.3, paragraph “Tokenization and NER” (p. 18)](https://web.stanford.edu/~jurafsky/slp3/old_jan26/10.pdf): word-level tags do not align with WordPiece tokens, and each word owns the subword tokens derived from it.

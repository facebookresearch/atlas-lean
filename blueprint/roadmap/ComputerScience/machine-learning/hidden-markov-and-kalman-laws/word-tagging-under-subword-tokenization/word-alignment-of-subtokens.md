# Word alignment of a subtoken sequence

A tokenizer can split one input word into several subtokens. To read one prediction per gold word, keep the tokenizer's correspondence with word **occurrences**, not just the text of the word.

Fix an untruncated tokenization with positions $1,\dots,m$ and a one-to-one correspondence between the scored input word occurrences and their gold word occurrences (supply pre-tokenized gold words or verify this correspondence). Let $u(i)$ be the tokenizer's word identity for position $i$, or $\bot$ for a special or padding position. For an input pair use the key `(sequence_id, word_id)`: local word indices start at zero in each sequence. Let $a_1,\ldots,a_n$, with $n\ge1$, be the distinct identities of the scored gold words in reading order. None is $\bot$.

The **word alignment** consists of the complete blocks

$$
B_k=\{i\in\{1,\ldots,m\}:u(i)=a_k\},\qquad k=1,\ldots,n.
$$

Require every block to be nonempty and the tokenization to preserve their order: $\max B_k<\min B_{k+1}$ for $1\le k<n$. Its first subtoken for word $k$ is $f_k=\min B_k$. No position whose identity is $a_k$ may be dropped, even if it is a continuation rather than the first piece. A position with no scored identity is not evaluated.

## Expansion

The blocks are disjoint because one position has only one word identity and the scored identities are distinct. The ordering requirement then gives $f_1<\dots<f_n$. On a single sequence with all words scored, $a_k$ uses local word index $k-1$. On paired input, the first word of either sequence has local index zero; the sequence component distinguishes them.

## Example

The input *my dog is cute* / *he likes playing*, tokenized as `[CLS] my dog is cute [SEP] he likes play ##ing [SEP]`, has eleven positions and seven words. Positions 1, 6 and 11 are special. The blocks are $\{2\},\{3\},\{4\},\{5\},\{7\},\{8\},\{9,10\}$. Both `play` and `##ing` carry the identity of *playing*. Taking only $\{10\}$ would therefore not be an alignment of this tokenizer output: its first subtoken is `play` at 9, not `##ing` at 10.

## Depends on

None.

## Proof depends on

None (definition).

## Sources

- Hugging Face Transformers v4.46.0, [Tokenizer reference](https://huggingface.co/docs/transformers/v4.46.0/en/main_classes/tokenizer): `BatchEncoding.word_ids`, `sequence_ids`, and `word_to_tokens` identify all tokens of a word and distinguish word indices in paired inputs. See `is_split_into_words` for pre-tokenized input and `pad_token` for padding.
- J. Devlin, M.-W. Chang, K. Lee and K. Toutanova, [*BERT: Pre-training of Deep Bidirectional Transformers for Language Understanding*](https://aclanthology.org/N19-1423.pdf), §3, “Input/Output Representations”, and Figure 2: special tokens and the split of *playing* in the paired-input example.

# Surface tokens and syntactic words

In a text annotation, a surface token is an occurrence in the written sequence under the chosen boundary rules. A syntactic word is a unit of the grammatical analysis. One surface token can correspond to several syntactic words; its surface entry is not an additional word in that analysis.

Read the Spanish example *vámonos al mar* in the CoNLL-U specification. Its surface sequence has three tokens: *vámonos | al | mar*. Its word sequence has five: *vamos | nos | a | el | mar*. This is not just inserting spaces: the spelling *al* does not contain the string *el*. The integer-indexed word rows give the second sequence; a range row records the surface form covering several of those words. Do not count both rows for the same purpose. This example has no empty nodes and no punctuation.

For the English example *don’t go*, the two surface occurrences correspond to *do | n’t | go* on the clitic-splitting analysis. A form **type** is a distinct label at the chosen layer: in *go go*, there are two token positions but just one form type. Counting form types, word occurrences and [realizations of a morpheme](../word-and-phrase-structure/plural-allomorphs.md) are different tasks. In particular, splitting a negative clitic is not a rule to split every plural ending into its own syntactic word.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Bird, E. Klein and E. Loper, [*Natural Language Processing with Python*, Chapter 1, “Counting Vocabulary”](https://www.nltk.org/book_1ed/ch01.html), distinguishes a token occurrence from a word type when counting text.
- Universal Dependencies, [CoNLL-U, release 2.17, “Words, Tokens and Empty Nodes”](https://github.com/UniversalDependencies/docs/blob/f04761d9f637002a8313c8300bf86a0c72690767/format.md#L48-L82), Spanish example and extraction of the surface and word sequences; [English guidelines, release 2.17, “Tokenization and Word Segmentation”](https://github.com/UniversalDependencies/docs/blob/f04761d9f637002a8313c8300bf86a0c72690767/_en/index.md#L11-L23), the *don’t* example.

# Maximal-munch lexing with rule priority

A full tokenization for an ordered list of regular-expression rules and their labels splits the entire input into nonempty lexemes. At each step, the lexeme is a longest prefix of the remaining input matched by any rule, and it takes the label of the earliest rule that matches it. The empty output is a full tokenization exactly for the empty input.

## Idea

Prefix length determines how much of the input to consume. Rule order breaks ties between rules matching that same prefix.

## Statements

- [Full maximal-munch tokenization](is-maximal-munch-tokenization.md)
- [Maximal-munch first token](is-maximal-munch-token.md)
- [Uniqueness of full maximal-munch tokenization](maximal-munch-tokenization-unique.md)

## Remarks

A lexer specification is an ordered list of rules $(r_1, \ell_1), \dots, (r_k, \ell_k)$ of regular expressions and token labels. A tokenization of an input $w$ is a decomposition $w = u_1 \cdots u_m$ into nonempty lexemes labelled by rules such that each $u_i$ is the longest prefix of the remaining input $u_i \cdots u_m$ that matches some rule, labelled by the first rule that matches it. When a maximal-munch tokenization of $w$ exists, it is unique.

## Sources

- D. Egolf, S. Lasser and K. Fisher, "Verbatim: a verified lexer generator", *IEEE Security and Privacy Workshops (LangSec)*, 2021

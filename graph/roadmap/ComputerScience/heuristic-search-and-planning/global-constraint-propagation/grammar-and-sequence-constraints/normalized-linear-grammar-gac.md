# Quadratic GRAMMAR propagation in linear normal form

Let $G$ be a grammar whose productions all have the form $A\to aB$, $A\to Ba$, or $A\to a$, with $A,B$ nonterminals and $a$ a terminal. Write $|G|$ for the sum of the lengths of the two sides of its productions. For $n\ge 1$ distinct variables $X_1,\ldots,X_n$ with finite terminal domains, there is a propagator that enforces generalized arc consistency on $\mathrm{GRAMMAR}(G,[X_1,\ldots,X_n])$ in $O(n^2|G|)$ table operations. Terminal-domain membership and access to a table entry count as constant-time operations. The propagator detects that no assignment exists, or retains exactly the values occurring at their position in some accepted assignment.

## Proof sketch

Katsirelos, Maneth, Narodytska and Walsh replace the terminal beside a nonterminal by a fresh symbol producing that terminal alone. The bottom-up pass computes compatible spans; the top-down pass starts at the full span and marks the alternatives that support a complete parse. If $N'$ is the nonterminal set of the recoded grammar, the table has $O(n^2|N'|)$ possible nonterminal entries. For a fixed left side $A$, each interval costs $O(F(A))$ candidate expansions, where $F(A)$ counts its productions after recoding. Summing over left sides and intervals gives $O(n^2|G|)$ rather than the $O(n^3|G|)$ bound obtained by scanning all splits.

## Depends on

- [GRAMMAR and REGULAR constraints](grammar-constraint.md): a satisfying assignment spells a word of the grammar.
- [Generalized arc consistency](../generalized-arc-consistency.md): the consistency enforced.
- [Symbol size](symbol-size.md): the size of the input grammar, counting both sides of each production.

## Proof depends on

- [Top-down CYK marking identifies exactly the supported values](cyk-marking-grammar-support.md): correctness of the two-pass propagator.
- [Endpoint splits in the CYK table for a linear grammar](linear-grammar-endpoint-splits.md): a binary rule needs only its designated split in each pass.

## Sources

- G. Katsirelos, S. Maneth, N. Narodytska and T. Walsh, [“Restricted global grammar constraints”](https://doi.org/10.1007/978-3-642-04244-7_40), CP 2009, pp. 501–508, §2 (grammar size) and §4, proof of Theorem 3 after the grammar is put in the three displayed production forms ([arXiv:0906.5233v1](https://arxiv.org/abs/0906.5233v1)).

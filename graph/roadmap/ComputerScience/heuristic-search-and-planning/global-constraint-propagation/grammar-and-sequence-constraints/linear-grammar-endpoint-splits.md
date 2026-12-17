# Endpoint splits in the CYK table for a linear grammar

Let $H$ be a grammar whose rules have the forms $A\to aB$, $A\to Ba$ and $A\to a$, where capital letters denote nonterminals and $a$ denotes a terminal. In a two-symbol right-hand side replace $a$ by a fresh nonterminal $Y_a$ shared by occurrences of that terminal, with sole rule $Y_a\to a$. Keep the terminal rules $A\to a$. Denote the resulting grammar in Chomsky normal form by $H'$, and the number of its rules with left side $A$ by $F(A)$.

Consider a CYK cell on an interval of length $j>1$. For a rule $A\to Y_aB$ only the split after the first position can succeed; for $A\to BY_a$ only the split before the last position can succeed. In either case there is at most one candidate split per rule. Thus the number of candidate one-step expansions of an entry for $A$ is $O(F(A))$, independently of the interval length.

## Proof sketch

The only production for $Y_a$ yields the single letter $a$, so $Y_a$ can occur only in a length-one cell. The other child occupies the rest of the interval. In an unrestricted binary grammar neither child's length is fixed: on a sequence of length $n$ a rule may require checking up to $n-1$ splits.

## Depends on

- [The CYK table over variable domains](domain-cyk-table.md): a split assigns lengths $k$ and $j-k$ to the two children.

## Proof depends on

- [Which nonterminals occur in a domain CYK cell?](domain-cyk-cell-correctness.md): a child spanning more than one position must derive a word of that length.

## Sources

- G. Katsirelos, S. Maneth, N. Narodytska and T. Walsh, [“Restricted global grammar constraints”](https://doi.org/10.1007/978-3-642-04244-7_40), CP 2009, §4, proof of Theorem 3: terminal replacement and the count of one-step derivations ([arXiv:0906.5233v1](https://arxiv.org/abs/0906.5233v1)).

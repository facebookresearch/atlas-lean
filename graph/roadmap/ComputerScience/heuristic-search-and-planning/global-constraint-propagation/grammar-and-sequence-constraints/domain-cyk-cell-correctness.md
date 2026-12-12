# Which nonterminals occur in a domain CYK cell?

Let $G$ be a context-free grammar whose rules are $A\to a$ or $A\to BC$, with $a$ a terminal and $A,B,C$ nonterminals. Let $V$ be the bottom-up CYK table over $n\ge 1$ finite terminal domains $D_1,\ldots,D_n$. For every $1\le j\le n$, $1\le i\le n-j+1$, and nonterminal $A$, the following are equivalent:

- $A\in V[i,j]$.
- $A$ derives a terminal word $a_i\cdots a_{i+j-1}$ with $a_h\in D_h$ at every position $i\le h<i+j$.

This tests derivability on the indicated interval, not whether that derivation occurs in a parse from the start symbol of the whole sequence.

## Depends on

- [The CYK table over variable domains](domain-cyk-table.md): the cells and the split recurrence.
- [Yield of a sentential form](../../../../TheoryOfComputation/context-free-languages/grammars-and-pushdown-automata/context-free-grammars/yields.md): the terminal words derivable from the one-symbol form $A$.

## Proof depends on

None.

## Sources

- C.-G. Quimper and T. Walsh, [“Global grammar constraints”](https://cquimper.github.io/publications/grammars.pdf), CP 2006, §3, p. 752 (meaning of the first-phase table), and Algorithm 1, lines 1–7, p. 753.

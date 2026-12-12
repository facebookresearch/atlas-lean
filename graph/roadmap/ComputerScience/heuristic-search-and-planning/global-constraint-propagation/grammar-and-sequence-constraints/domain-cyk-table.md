# The CYK table over variable domains

Let $G$ be a context-free grammar with no empty productions in Chomsky normal form: its rules are $A\to a$ and $A\to BC$, with $a$ a terminal and $A,B,C$ nonterminals. Let $X_1,\ldots,X_n$ be distinct variables, $n\ge 1$, with finite terminal domains $D_1,\ldots,D_n$.

The cell $V[i,j]$ of the Cocke–Younger–Kasami (CYK) table represents the $j$ positions starting at $i$, where $1\le j\le n$ and $1\le i\le n-j+1$. Fill the cells in order of increasing length:

- $V[i,1]$ consists of the nonterminals $A$ with a rule $A\to a$ for some $a\in D_i$.
- For $j>1$, put $A$ in $V[i,j]$ exactly when there is a rule $A\to BC$ and a split $1\le k<j$ such that $B\in V[i,k]$ and $C\in V[i+k,j-k]$.

## Depends on

- [Chomsky normal form](../../../../TheoryOfComputation/context-free-languages/grammars-and-pushdown-automata/chomsky-normal-form/is-chomsky-normal-form.md): here the empty start production is excluded.
- [GRAMMAR and REGULAR constraints](grammar-constraint.md): the sequence of terminal domains.

## Proof depends on

None.

## Sources

- C.-G. Quimper and T. Walsh, [“Global grammar constraints”](https://cquimper.github.io/publications/grammars.pdf), CP 2006, pp. 751–755, §3, Algorithm 1, lines 1–7.

# Heap rules for binary Greibach productions

Let $G=(N,\{0,1\},S,\Delta)$ be a context-free grammar with a finite set $N$ of nonterminals disjoint from $\{0,1\}$, start symbol $S\in N$, and a finite set $\Delta$ of productions $A_0\to aA_1\cdots A_n$, where $n\geq 0$, $a\in\{0,1\}$, and $A_i\in N$ for $0\leq i\leq n$. Assign a distinct fresh predicate symbol $P_A$ of arity four to each $A\in N$. Use pairwise distinct formal variables $x,y,b_0,b_1$, with $b_a$ denoting the formal variable for the bit $a$. The set of inductive definitions $\mathcal R_G$ uses two-field records and contains exactly one rule per production. For $n\geq 1$, take pairwise distinct variables $z_1,\ldots,z_n$ fresh for the head, and write $z_{n+1}=y$ as a notational convention. The rule is

$$
P_{A_0}(x,y,b_0,b_1)\Leftarrow x\mapsto(b_a,z_1)*P_{A_1}(z_1,z_2,b_0,b_1)*\cdots*P_{A_n}(z_n,z_{n+1},b_0,b_1),
$$

with one predicate factor for each $1\leq i\leq n$. The variables $z_1,\ldots,z_n$ are implicitly existential in the rule body. For $n=0$, the rule is $P_{A_0}(x,y,b_0,b_1)\Leftarrow x\mapsto(b_a,y)$.

## Depends on

- [Progressing, connected and established entailment problems](progressing-connected-established-entailment.md)

## Proof depends on

None.

## Sources

- Mnacho Echenim, Radu Iosif and Nicolas Peltier, "Unifying Decidable Entailments in Separation Logic with Inductive Definitions", Automated Deduction – CADE 28 (2021), doi:10.1007/978-3-030-79876-5_11; arXiv:2012.14361v2, Section 3, proof of Theorem 6, p. 6.

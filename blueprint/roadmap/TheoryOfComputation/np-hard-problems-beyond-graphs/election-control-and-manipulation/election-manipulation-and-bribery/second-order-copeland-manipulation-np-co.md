# SECOND-ORDER COPELAND MANIPULATION (unique winner) is NP-complete

An instance is a set $C$ of candidates, a distinguished $p \in C$, and a list $V$ of sincere votes, each a strict total order on $C$. The question is whether some strict total order on $C$ for one additional voter makes $p$ the unique second-order Copeland winner of the election with votes $V$ and that order: every other candidate has a smaller Copeland score than $p$, or the same Copeland score and a smaller second-order score. Here the Copeland score of $a$ is the number of pairwise majority contests $a$ wins minus the number it loses, and the second-order score of $a$ is the sum of the Copeland scores of the candidates $a$ defeats.

With instances encoded as bitstrings and malformed encodings rejected, this decision problem is in NP, and every problem in NP reduces to it by a polynomial-time many-one reduction (Bartholdi, Tovey and Trick, "The computational difficulty of manipulating an election", Social Choice and Welfare 6 (1989), Theorems 2 and 3).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SECOND-ORDER COPELAND MANIPULATION (unique winner) belongs to NP](second-order-copeland-manipulation-mem-n.md), and [SAT reduces to SECOND-ORDER COPELAND MANIPULATION (unique winner)](sat-dec-poly-many-one-red-second-order-c.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The SECOND-ORDER COPELAND MANIPULATION (unique winner) decision problem](second-order-copeland-manipulation-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SECOND-ORDER COPELAND MANIPULATION (unique winner) belongs to NP](second-order-copeland-manipulation-mem-n.md)
- [SAT reduces to SECOND-ORDER COPELAND MANIPULATION (unique winner)](sat-dec-poly-many-one-red-second-order-c.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

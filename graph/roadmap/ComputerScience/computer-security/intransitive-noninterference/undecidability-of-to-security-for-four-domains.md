# Undecidability of TO-security for a fixed four-domain policy

No algorithm decides the TO-security decision problem on finite deterministic state-observed machines with the policy supplied as input. Even with the policy fixed, the problem is undecidable for the following particular choice. Number the domains $A,B,C,D$ in that order, starting at zero. In addition to the four reflexive pairs, allow exactly

$$
A\rightarrowtail C,\qquad A\rightarrowtail D,\qquad
B\rightarrowtail C,\qquad C\rightarrowtail D.
$$

In the bitstring convention of the decision problem, neither the general nor this fixed-policy predicate is decidable by a multi-stack machine. The fixed case varies the finite machine, not the policy. It does not quantify over all policies on four domains.

## Depends on

- [The TO-security decision problem](to-security-decision-problem.md)
- [TO-security for intransitive information flow policies](to-security-for-intransitive-policies.md)
- [Decision problems](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/decision-problem.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The four-domain machine for a Post correspondence instance](pcp-machine-for-to-security.md)
- [TO-security by purges and transmitted views](to-security-by-purges-and-transmitted-views.md)
- [The Post correspondence problem over two letters with nonempty words is undecidable](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp-with-nonempty-words-over-two-letters-is-undecidable.md)
- [Decidability by multi-stack machines is closed under complement](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- S. Eggert, R. van der Meyden, H. Schnoor and T. Wilke, [*The Complexity of Intransitive Noninterference*](https://cgi.cse.unsw.edu.au/~meyden/research/complexity-ini.pdf), IEEE Symposium on Security and Privacy, 2011, authors' copy, §IV.D, Theorem 5 and proof, PDF pp. 11–13 (both statements, the policy and the reduction from Post correspondence to failure of TO-security). The machine model for decidability and the encoding are conventions of these pages.
- The same authors, [*Complexity and Unwinding for Intransitive Noninterference*](https://arxiv.org/pdf/1308.1204v1), arXiv:1308.1204v1, 2013, §5.5, Theorem 4, pp. 31–35 (extended argument using the purges and transmitted views on p. 34). The linked correspondence problem uses nonempty words on both sides; the paper does not spell out this restriction.
- S. Eggert, R. van der Meyden, H. Schnoor and T. Wilke, [*The Complexity of Intransitive Noninterference*](https://doi.org/10.1109/SP.2011.30), IEEE Symposium on Security and Privacy, 2011, proceedings edition, pp. 196–211 (not read; unverified).

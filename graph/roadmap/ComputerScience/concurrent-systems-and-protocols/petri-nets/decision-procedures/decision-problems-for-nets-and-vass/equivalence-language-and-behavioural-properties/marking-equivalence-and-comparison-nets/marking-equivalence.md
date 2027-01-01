# Marking equivalence of Petri nets

Let $A$ and $B$ be marked Petri nets on the same $r$ places, indexed from $1$ to $r$. The transitions and initial markings may differ. Write $R(X)$ for the set of markings reachable in $X$ from its own initial marking, including that marking. The nets are *marking equivalent* if $R(A)=R(B)$ as subsets of $\mathbb N^r$, with corresponding places compared coordinate by coordinate.

Use nonnegative integer input and output weights, zero denoting an absent arc. In an *ordinary* net all these weights are zero or one. This page follows Hack's definition, which, unlike the place/transition convention, also admits the net with neither places nor transitions. Any $r\ge 0$ is allowed, and with no places the only marking is the empty tuple.

For the decision problem, represent the pair by a list of natural numbers: first $r$, then for $A$ and then for $B$ give the transition count $s$, the $r$ initial token counts and the two $r\times s$ matrices of input and output weights, in that order. Read each matrix by rows, in increasing place and transition order. Encode the empty list by $0$ and a head $a$ followed by a list of code $b$ by $1+\pi(a,b)$, where $\pi(a,b)=b^2+a$ if $a<b$ and $a^2+a+b$ otherwise. Use binary natural numbers, least significant bit first, with zero represented by the empty word. Reject codes with missing or excess entries, and in the ordinary case also reject weights above one.

## Depends on

- [Place/transition Petri nets](../../../../place-transition-petri-nets.md)
- [Reachability set and reachability graph](../../../../reachability-set-and-reachability-graph.md)

## Proof depends on

None.

## Sources

- Michel Henri Theodore Hack, [*Decidability Questions for Petri Nets*](https://dspace.mit.edu/server/api/core/bitstreams/a55d3a10-0dfc-476c-a56e-282be9357f75/content), MIT PhD thesis, 1976 (title page dated December 1975), §§2.1–2.2, Definitions 2.1–2.4 and p. 35, for the indexed nets, firing and ordinary restriction; §7.1, p. 113, for the equality problem.
- Javier Esparza and Mogens Nielsen, *Decidability Issues for Petri Nets: a Survey*, [arXiv:2411.01592v1](https://arxiv.org/abs/2411.01592v1), §2 and §4, PDF pp. 2 and 9, for the ordinary case and the term marking equivalence. Journal edition: *Journal of Information Processing and Cybernetics (EIK)* 30(3), 1994, pp. 143–160 (not read; unverified).
- The serialization of the indexed data is a coding convention here, using Mathlib's [natural pairing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Pairing.lean#L37-L38), [list encoding](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Equiv/List.lean#L44-L46) and [binary representation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Encoding.lean#L80-L93).

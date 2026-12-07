# PEG SOLITAIRE is NP-complete

The decision problem PEG SOLITAIRE belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PEG SOLITAIRE (GENERALIZED HI-Q) belongs to NP](peg-solitaire-mem-np.md), and [SAT reduces to PEG SOLITAIRE (GENERALIZED HI-Q)](sat-dec-poly-many-one-red-peg-solitaire-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Peg Solitaire Dec](peg-solitaire-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PEG SOLITAIRE (GENERALIZED HI-Q) belongs to NP](peg-solitaire-mem-np.md)
- [SAT reduces to PEG SOLITAIRE (GENERALIZED HI-Q)](sat-dec-poly-many-one-red-peg-solitaire-2.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- R. Uehara and S. Iwata, "Generalized Hi-Q is NP-complete", Transactions of the IEICE E73(2) (1990), 270-273 (the result is recorded by the next reference).
- E. D. Demaine and R. A. Hearn, "Playing games with algorithms: algorithmic combinatorial game theory", in Games of No Chance 3, MSRI Publications 56, Cambridge University Press (2009), 3-56, Section 5.10, arXiv:cs/0106019.

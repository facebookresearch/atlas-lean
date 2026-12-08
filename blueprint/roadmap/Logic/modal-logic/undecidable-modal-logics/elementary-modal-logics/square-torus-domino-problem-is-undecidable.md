# The square-torus domino problem is undecidable

Given a finite [domino system](square-torus-domino-tiling.md) $\mathcal D=(D,D_H,D_V)$, it is undecidable whether there is a positive integer $m$ for which $\mathcal D$ tiles $\mathbb Z_m\times\mathbb Z_m$. The input does not include a period bound, and adjacencies wrap around both coordinates.

## Depends on

- [Domino systems on square tori](square-torus-domino-tiling.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

Theorem 4(ii) gives the result for the adjacency-relation definition of tilings of square tori. An expansion records the proof prerequisites. One route is to link Jeandel’s reduction from empty-input halting to periodic Wang tilings and the connection between his common period in both coordinate directions and the square-torus input formulation. The quadrant problem in Theorem 4(i) is a different decision problem.

## Sources

- J. Michaliszyn, J. Otop and P. Witkowski, “Satisfiability vs. Finite Satisfiability in Elementary Modal Logics”, *GandALF 2012*, EPTCS 96 (2012), 141–154, <https://doi.org/10.4204/EPTCS.96.11>: Definition 3 and Theorem 4(ii) (§2.1, p. 144), citing Gurevich and Koryakov, “Remarks on Berger’s paper on the domino problem”, *Siberian Mathematical Journal* 13 (1972), 319–321, <https://doi.org/10.1007/BF00971620>.
- E. Jeandel, “The periodic domino problem revisited”, *Theoretical Computer Science* 411 (2010), 4010–4016, <https://doi.org/10.1016/j.tcs.2010.08.017>; [author’s accepted version](https://members.loria.fr/EJeandel/publis/undec.pdf), §1, Problem 2 (p. 2) and Theorem 4 (p. 3), and §2, proof of Theorem 4 (pp. 3–8), for periodic Wang tilings.

# Polynomial equivalence of CDCL with restarts and general resolution

Viewed as nondeterministic propositional proof systems, CDCL with restarts and any asserting learning scheme (such as 1-UIP) and general resolution are polynomially equivalent: each p-simulates the other.

Let $\mathrm{CDCL}_{\mathrm{LS}}$ denote the proof system of CDCL with restarts, non-chronological backjumping, unit propagation, and an asserting resolution-based learning scheme $\mathrm{LS}$ (in particular 1-UIP).

**Theorem (Beame–Kautz–Sabharwal; Pipatsrisawat–Darwiche; Atserias–Fichte–Thurley).** For every asserting learning scheme $\mathrm{LS}$ (in particular 1-UIP), $\mathrm{CDCL}_{\mathrm{LS}}$ and general resolution are polynomially equivalent:

1. General resolution p-simulates $\mathrm{CDCL}_{\mathrm{LS}}$ even when arbitrary clause deletions are allowed (with overhead at most $n(m + 1)$ binary resolution steps for $m$ learned clauses and a final level-$0$ conflict).
2. Conversely, $\mathrm{CDCL}_{\mathrm{LS}}$ (without clause deletion) p-simulates general resolution: every resolution refutation $\pi$ of an $n$-variable CNF formula $F$ converts in polynomial time into a $\mathrm{CDCL}_{\mathrm{LS}}$ refutation of size polynomial in $n$ and $|\pi|$.

Consequently, superpolynomial resolution lower bounds (such as Haken's lower bound for $\mathrm{PHP}^{n+1}_n$) apply directly to every CDCL solver with restarts, while CDCL with restarts is exponentially stronger than tree-like resolution / DPLL without learning.

**Proof sketch.** Direction (1) is Beame–Kautz–Sabharwal's extraction of a DAG-like resolution refutation from the trivial resolution derivations of each learned conflict clause. Direction (2) is the Pipatsrisawat–Darwiche and Atserias–Fichte–Thurley simulation absorbing each clause of $\pi$ into the unit-propagation closure of the learned clause database via polynomial sequences of decisions and restarts.

## Depends on

- [General resolution p-simulates CDCL](resolution-p-simulates-cdcl.md)
- [Clause learning p-simulates general resolution](../../../propositional-logic/sat-solving/clause-learning-p-simulates-general-resolution.md)
- [CDCL with restarts polynomially simulates resolution](../../resolution-tradeoffs-lifting-and-qbf/cdcl-and-resolution-length/cdcl-simulates-resolution.md)

## Proof depends on

- [General resolution p-simulates CDCL](resolution-p-simulates-cdcl.md)
- [Clause learning p-simulates general resolution](../../../propositional-logic/sat-solving/clause-learning-p-simulates-general-resolution.md)
- [CDCL with restarts polynomially simulates resolution](../../resolution-tradeoffs-lifting-and-qbf/cdcl-and-resolution-length/cdcl-simulates-resolution.md)

## Sources

- K. Pipatsrisawat and A. Darwiche, "On the power of clause-learning SAT solvers as resolution engines", *Artificial Intelligence* 175(2):512–525, 2011, [doi:10.1016/j.artint.2010.10.002](https://doi.org/10.1016/j.artint.2010.10.002) (Theorems 1 and 2: p-equivalence of clause learning with restarts and general resolution).
- A. Atserias, J. K. Fichte, and M. Thurley, "Clause-learning algorithms with many restarts and bounded-width resolution", *Journal of Artificial Intelligence Research* 40:353–373, 2011, [doi:10.1613/jair.3152](https://doi.org/10.1613/jair.3152) (Theorem 2: polynomial equivalence with general resolution).
- P. Beame, H. Kautz, and A. Sabharwal, "Towards understanding and harnessing the potential of clause learning", *Journal of Artificial Intelligence Research* 22:319–351, 2004, [doi:10.1613/jair.1410](https://doi.org/10.1613/jair.1410) (Theorem 1).

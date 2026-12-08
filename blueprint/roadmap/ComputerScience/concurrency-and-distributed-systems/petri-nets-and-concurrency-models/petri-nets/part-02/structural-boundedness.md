# Structural boundedness of Petri nets

A pure [Petri net](../part-01/place-transition-petri-nets.md) $N$ with $m$ places is *structurally bounded* if $(N, M_0)$ is [bounded](../part-01/boundedness-and-safeness.md) for every finite initial marking $M_0$. With $A$ its incidence matrix (see [the state equation](state-equation.md)), $N$ is structurally bounded if and only if there is an $m$-vector $y$ of positive integers with $A y \le 0$. The condition is a system of linear inequalities, so structural boundedness can be decided in polynomial time by linear programming.

## Depends on

- [The state equation of a Petri net](state-equation.md)
- [Boundedness and safeness of Petri nets](../part-01/boundedness-and-safeness.md)
- [Place/transition Petri nets](../part-01/place-transition-petri-nets.md)

## Proof depends on

- [Farkas certificates for linear rational arithmetic](../../../../formal-verification/smt-and-program-synthesis/satisfiability-modulo-theories/part-02/farkas-certificates-for-linear-rational.md)
- [Linear programming is in P (Khachiyan)](../../../../../TheoryOfComputation/structural-complexity/tractable-problems-and-p-completeness/linear-programming-feasibility/lp-in-p.md)

## Sources

- T. Murata, "Petri nets: Properties, analysis and applications", *Proceedings of the IEEE* 77(4):541–580, 1989, Section VIII: the definition of structural boundedness and Theorem 29.
- J. Esparza and M. Nielsen, "Decidability issues for Petri nets – a survey", BRICS Report Series RS-94-8, Aarhus University, 1994, <https://arxiv.org/abs/2411.01592>, Section 3, paragraph "Boundedness" (structural boundedness by a system of linear inequalities and linear programming).

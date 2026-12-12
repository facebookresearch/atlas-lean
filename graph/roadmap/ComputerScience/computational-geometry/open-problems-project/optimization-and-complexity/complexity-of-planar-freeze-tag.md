# Complexity of planar freeze-tag

Is it NP-hard to compute a wake-up tree of least makespan for the [freeze-tag problem](the-freeze-tag-problem.md) when the robots lie in the plane $\mathbb{R}^2$ with the Euclidean distance? The same question is asked separately for the plane with the $L_1$ (Manhattan) distance.

The question concerns the exact optimum in a fixed planar metric. Approximation of the makespan in an arbitrary finite metric is [a separate question](approximating-freeze-tag-in-finite-metrics.md).

## Depends on

- [The freeze-tag problem](the-freeze-tag-problem.md)
- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. The problem as posed asks: "Is it NP-hard to determine an optimal awakening schedule for robots in the Euclidean (or $L_1$) plane?" (TOPP, Statement), and its originators "conjecture that the freeze-tag problem is NP-hard in the Euclidean (or $L_1$) plane. (They show it to be NP-complete in star metrics.)" (TOPP, Status/Conjectures). Arkin, Bender, Fekete, Mitchell and Skutella state "Conjecture 28 The freeze-tag problem is NP-hard for Euclidean or Manhattan distances in the plane." (Section 4.3), and give a PTAS for $L_p$ distances in fixed dimension (Table 1). In a refereed account, Bonichon, Casteigts, Gavoille and Hanusse write: "For 2D spaces, this remains NP-Hard in L2 = (R², ℓ2), leaving open the question for other norms [1]. It is believed, see [3, Conjecture 28], that FTP remains NP-Hard in L1 = (R², ℓ1)." (DISC 2024, Section 1). Their reference [1] for the Euclidean plane is a workshop abstract (Z. Abel, H. A. Akitaya and J. Yu, "Freeze tag awakening in 2D is NP-hard", 27th Fall Workshop on Computational Geometry, 2017), not a refereed paper. Pedrosa and Silva write: "We prove that FTP is strongly NP-hard in the plane under every fixed rational Lp distance, 1 ≤ p < ∞, and under L∞." (Abstract). The source is an unrefereed preprint.

## Sources

- [The Open Problems Project, problem 35](https://topp.openproblem.net/p35), source file `Problems/P.000035` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement and Status/Conjectures.
- E. M. Arkin, M. A. Bender, S. P. Fekete, J. S. B. Mitchell and M. Skutella, "The freeze-tag problem: how to wake up a swarm of robots", *Algorithmica* 46 (2006), 193–221, doi:[10.1007/s00453-006-1206-1](https://doi.org/10.1007/s00453-006-1206-1); author copy arXiv:cs/0402045v2: Table 1 and Conjecture 28.
- N. Bonichon, A. Casteigts, C. Gavoille and N. Hanusse, "Freeze-Tag in $L_1$ Has Wake-Up Time Five with Linear Complexity", *38th International Symposium on Distributed Computing* (DISC 2024), LIPIcs, Article 9, doi:[10.4230/LIPIcs.DISC.2024.9](https://doi.org/10.4230/LIPIcs.DISC.2024.9), Section 1, and its reference [1].
- L. L. C. Pedrosa and L. de Oliveira Silva, "Freeze-Tag is Strongly NP-hard in 2D with $L_p$ Distances", arXiv:2509.14357v4, <https://arxiv.org/abs/2509.14357v4>: Abstract.

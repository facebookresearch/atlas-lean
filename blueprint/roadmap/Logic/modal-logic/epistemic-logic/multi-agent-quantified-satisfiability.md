# Multi-agent quantified announcement satisfiability is undecidable

**Theorem (Ågotnes, van Ditmarsch and French).** Fix a finite set of agents with at least two elements and a countably infinite, effectively indexed stock of atoms. For each of the [logics APAL, GAL and CAL](quantified-public-announcement-logics.md), no algorithm decides, given a formula of that language, whether it holds at some world of some epistemic model in which every agent's accessibility relation is an equivalence. Models are not restricted to finite world sets.

## Depends on

- [Arbitrary, group and coalition announcement logics](quantified-public-announcement-logics.md)
- [Epistemic models](model.md)
- [Is S5](is-s5.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Quadrant tiling reduces to quantified announcement satisfiability](quadrant-tiling-reduces-to-announcement-satisfiability.md)
- [The tiling problem is undecidable](../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [Compactness criterion for Wang tilings](../../../TheoryOfComputation/undecidable-problems/wang-tiles/exists-valid-iff-squares.md)

## Proof sketch

The reduction uses the quadrant $\mathbb N^2$, whereas the undecidable plane problem is stated on $\mathbb Z^2$. A plane tiling restricts to a quadrant tiling. Conversely, translating larger and larger squares inside a tiled quadrant gives tilings of every finite square, and compactness gives a plane tiling. Thus the reduction from quadrant tiling suffices for undecidability.

## Remarks

In fact the quadrant tiling problem is co-recursively enumerable complete, so the reduction gives co-recursively enumerable hardness of satisfiability, not a matching upper bound. None of the three satisfiability sets is recursively enumerable, or equivalently, none of the three validity sets is co-recursively enumerable. This lower bound does not rule out finitary axiomatizations. Galimullin and Kuijer's Table 1 lists infinitary axiomatizations for APAL and GAL and leaves finitary axiomatizability of all three as an open question.

Undecidability of APAL was first shown by French and van Ditmarsch (2008), and of GAL by Ågotnes, van Ditmarsch and French (2014), in constructions with five agents. The source treats all three logics with two agents and gives the first proof for CAL (§1, pp. 7–8). The version read corrects the published definition of $c_{ga}(X)$ after Asami identified an error (abstract, p. 1); the theorem statement is unchanged.

See also [the single-agent decidability theorem](single-agent-quantified-satisfiability.md).

## Sources

- T. Ågotnes, H. van Ditmarsch, and T. French, *The Undecidability of Quantified Announcements*, Studia Logica 104(4), 597–640 (2016), <https://doi.org/10.1007/s11225-016-9657-0>; [corrected manuscript](https://arxiv.org/abs/2405.15671v2), abstract, p. 1 (Asami's correction); §1, pp. 7–8 and references [4] and [17] (prior APAL and GAL proofs and the two-agent result); §3, p. 12 (co-r.e. completeness of quadrant tiling); and Theorem 6.4, pp. 40–41.
- R. Galimullin and L. B. Kuijer, *Satisfiability of arbitrary public announcement logic with common knowledge is $\Sigma^1_1$-hard*, TARK 2023, EPTCS 379, 260–271, <https://doi.org/10.4204/EPTCS.379.21>, §1, p. 261 (lower bound) and §4, Table 1, p. 270 (axiomatizations).

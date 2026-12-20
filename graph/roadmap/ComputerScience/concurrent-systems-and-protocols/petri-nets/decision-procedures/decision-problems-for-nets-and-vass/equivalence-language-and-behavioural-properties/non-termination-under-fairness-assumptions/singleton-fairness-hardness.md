# Fair non-termination for selected singleton sets is Σ¹₁-hard

The input consists of a marked Petri net with transition set $T$ and a family
$\mathcal F\subseteq\{\{t\}:t\in T\}$. Deciding whether the net has an infinite
firing sequence fair with respect to $\mathcal F$ is $\Sigma^1_1$-hard.
Only the selected transitions are subject to the fairness requirement.

## Depends on

- [Place/transition Petri nets](../../../../place-transition-petri-nets.md)
- [Fair firing sequences of Petri nets](fair-firing-sequences.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

- [Non-termination of infinite-branching counter machines is Σ¹₁-complete](infinite-branching-counter-machine-nontermination.md)

## Sources

- Rodney R. Howell, Louis E. Rosier and Hsu-Chun Yen, ["A taxonomy of fairness and temporal logic problems for Petri nets"](https://scholars.lib.ntu.edu.tw/bitstreams/52f7e6b0-eafe-4b8e-8c09-f236bd7f4457/download), *Theoretical Computer Science* 82(2):341–372, 1991, National Taiwan University copy, §4, p. 358 and Theorem 4.13, pp. 361–363.

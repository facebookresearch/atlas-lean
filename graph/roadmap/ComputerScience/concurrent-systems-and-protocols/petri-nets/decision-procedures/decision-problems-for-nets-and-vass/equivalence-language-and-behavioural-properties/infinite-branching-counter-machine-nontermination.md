# Non-termination of infinite-branching counter machines is Σ¹₁-complete

An *infinite-branching counter machine* is a nondeterministic counter machine
with finitely many control states, one of them initial, and finitely many
counters holding natural numbers. Each of its finitely many instructions
belongs to a control state $q_1$, names a control state $q_2$, and moves to
$q_2$ after doing one of the following: add $1$ to a counter; subtract $1$
from a counter, allowed only when that counter is positive; test a counter
for zero, allowed only when it is zero; or add to a counter a natural number
chosen nondeterministically, in one step. A configuration records the control
state and all counter values; the initial configuration has the initial state
and every counter at zero.

The following problem is $\Sigma^1_1$-complete: given such a machine, does it
have an infinite computation, that is, infinitely many successive moves from
its initial configuration (the computation on the empty input $\varepsilon$
in the source)?

## Depends on

- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

None.

## Sources

- Rodney R. Howell, Louis E. Rosier and Hsu-Chun Yen, ["A taxonomy of fairness and temporal logic problems for Petri nets"](https://scholars.lib.ntu.edu.tw/bitstreams/52f7e6b0-eafe-4b8e-8c09-f236bd7f4457/download), *Theoretical Computer Science* 82(2):341–372, 1991, National Taiwan University copy, §4, p. 361, definition and Lemma 4.12, and pp. 361–362 for the machine operations.

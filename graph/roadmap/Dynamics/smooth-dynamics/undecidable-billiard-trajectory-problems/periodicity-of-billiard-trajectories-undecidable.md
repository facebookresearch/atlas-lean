# Periodicity of trajectories of a fixed planar billiard is undecidable

There is an explicitly constructible bounded planar billiard table with piecewise smooth boundary for which no algorithm decides whether the trajectory from a given computable point and direction is periodic.

Let billiard tables, billiard flows, periodic trajectories, computable points and computable directions be as in [billiard table](is-billiard-table.md), [billiard flow](billiard-flow.md), [periodicity](is-periodic.md), [computable point](is-computable-point.md) and [computable direction](is-computable-direction.md).

**Theorem.** There exists an explicitly constructible planar, bounded and finitely piecewise smooth billiard table for which deciding whether a trajectory starting at a computable point and direction is periodic is algorithmically undecidable (Corollary 2 of the source).

## Depends on

- [Is Billiard Table](is-billiard-table.md)
- [Billiard Flow](billiard-flow.md)
- [Is Periodic](is-periodic.md)
- [Is Computable Point](is-computable-point.md)
- [Is Computable Direction](is-computable-direction.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [The halting problem for single-tape machines is undecidable](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [Cantor encoding of a binary tape and its head position](cantor-tape-and-head-encoding.md)
- [Affine formula for moving an encoded tape head right](encoded-right-head-shift.md)
- [Orthogonal launch and impact give a periodic billiard orbit](orthogonal-billiard-retracing.md)
- [A reversible computation without a transition into its start state cannot repeat](reversible-run-no-repetition.md)

## Expansion

The [rational tape-and-head encoding](cantor-tape-and-head-encoding.md) and the [affine right-shift formula](encoded-right-head-shift.md) give the numerical coordinates for Theorem 2. Its geometric construction must place copies of the encoding on state sections and assemble a bounded planar table with finitely piecewise smooth boundary. The corridors, adapted from computational bordisms, use parabolic reflectors for head moves, control walls for reading and writing, and reversed splitting walls to merge incoming beams. The construction must realize each transition as a passage between successive checkpoints, with no extra checkpoint crossings during a nonhalting run. It must also give an effective rational starting point on the initial boundary section with a computable inward normal launch direction, and arrange that a run halts precisely when its trajectory reaches the halting boundary section, where the arrival is orthogonal. For boundary launch data $(q,v)$, effectively choose a rational $\delta>0$ before the first impact and use $(q+\delta v,v)$ as the interior decision input.

Transfer returns between the launch path and the chosen interior phase point by time translation. For a halting run, the [orthogonal retracing lemma](orthogonal-billiard-retracing.md) gives periodicity once the regular path between launch and halting impact has been established. For a nonhalting run, [injectivity and the absence of a transition into the start state](reversible-run-no-repetition.md) exclude repeated configurations. To exclude a closed billiard orbit, the checkpoint property must also show that returning to the initial billiard state would repeat the initial configuration.

The fixed-table reduction uses Bennett's reversible simulation (Theorem 1, cited rather than proved by Miranda and Ramos) and the normalizations in Remark 1: a single halting state and no computation transition entering the start state. Apply Theorem 2 to one universal reversible machine and effectively translate each machine-and-input pair into that table's launch data and then its interior decision input. The equivalence between halting and periodicity then transfers halting undecidability to this fixed table. The simulation of a universal machine also gives the Turing-completeness conclusion of Corollary 1, in the variable-time sense of Definitions 3 and 4.

## Sources

- E. Miranda and I. Ramos, "Two-dimensional billiards are Turing complete", Proceedings of the National Academy of Sciences of the United States of America 123 (2026), no. 37, e2614500123, https://doi.org/10.1073/pnas.2614500123; read in arXiv:2512.19156v5 (Theorem 1 in Section 2, "Preliminaries", and Theorem 2 and Corollaries 1 and 2 in Section 3, "Turing completeness of two-dimensional billiards", of arXiv:2512.19156v5).

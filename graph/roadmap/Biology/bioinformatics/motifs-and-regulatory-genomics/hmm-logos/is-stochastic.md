# Transition probabilities of a profile HMM

The transition weights of `h` are those of a
profile HMM with insert states at nodes `1, …, L - 1`: no transition enters an insert state at
node `0` or `L`; at each node `k < L`, the weights out of its states (at node `0` only the begin
state, of type `M`) are nonnegative and sum to `1` over the next match, delete and insert state;
the match and delete states at node `L` (the begin state if `L = 0`) go to the end state with
weight `stop = 1`; and the self-loop of each insert state has weight less than `1`. Plan 7
(`IsPlan7`) forbids `D → I` and `I → D` transitions besides; the SAM-type architecture allows them.

## Sources

- Schuster-Böckler, Schultz and Rahmann (2004), Background: transition probabilities with `A s t ≥ 0` and `∑ t, A s t = 1`, and the Plan 7 and SAM topologies; Results, HMM Logo concepts: insert states at positions `1, …, L - 1`. The bound on self-loops is an assumption: the source's Proposition 2 divides by `1 - A(I i, I i)`.

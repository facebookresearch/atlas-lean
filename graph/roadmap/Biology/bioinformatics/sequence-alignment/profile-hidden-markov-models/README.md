# Profile hidden Markov models

## The model

- [State types of a profile HMM node](profile-state.md)
- [Profile hidden Markov model](profile-hmm.md)
- [Consensus columns of a profile HMM](columns.md)
- [HMMER Plan 7 restrictions](is-plan7.md)

## Path weights and the forward value

- [Profile HMM as an alignment automaton](to-automaton.md)
- [Weight of a path through a profile HMM](path-prob.md)
- [Forward value of a sequence under a profile HMM](forward.md)
- [Forward computes the total path weight](forward-eq-sum.md)

## The Viterbi value

- [Viterbi value of a sequence under a profile HMM](viterbi.md)
- [Nonnegative weights of a profile HMM](nonneg.md)
- [Nonnegative profile HMM gives a nonnegative alignment automaton](to-automaton-nonneg.md)
- [Every path weighs at most the Viterbi value](path-prob-le-viterbi.md)
- [The Viterbi value is attained](exists-path-prob-eq-viterbi.md)

## Emission estimates with pseudocounts

- [Pseudocount emission estimate of a match state](pseudocount-emission.md)
- [Pseudocount emission estimates sum to one](sum-pseudocount-emission.md)
- [Pseudocount emission estimates are positive](pseudocount-emission-pos.md)
- [Linear-memory Baum–Welch training](linear-memory-baum-welch-training/README.md)
- [Linear-memory hidden Markov model training](linear-memory-hidden-markov-model-training/README.md)

## Single-sweep expected counts for Baum-Welch

- [Transition-count path sums of a hidden Markov model](trans-path-sum-2.md)
- [Emission-count path sums of a hidden Markov model](emit-path-sum-2.md)
- [Scaled backward variables of a hidden Markov model](scaled-backward.md)
- [Scaled backward transition counts of a hidden Markov model](scaled-trans-back.md)
- [Scaled backward emission counts of a hidden Markov model](scaled-emit-back.md)
- [Single-sweep transition-count program for a hidden Markov model](trans-sweep-m.md)
- [Single-sweep emission-count program for a hidden Markov model](emit-sweep-m.md)

## Forward-only expected counts for hidden Markov models with start and end states

- [Hidden Markov model with start and end states](start-end-hmm.md)
- [Number of transitions between two states along a state path](trans-count.md)
- [Number of readings of a letter in a state along a state path](emit-count.md)
- [Weight of a state path for the first letters](path-prob-2.md)
- [Weight of a complete state path](complete-prob.md)
- [Forward values of a hidden Markov model with start and end states](forward-prob.md)
- [Transition-count path sums ending in a state](trans-path-sum.md)
- [Emission-count path sums ending in a state](emit-path-sum.md)
- [Total weight of a sequence under a hidden Markov model with start and end states](seq-prob.md)
- [Transition-count path sum of a sequence](seq-trans-path-sum.md)
- [Emission-count path sum of a sequence](seq-emit-path-sum.md)
- [Initial forward values with a start state](forward-prob-zero.md)
- [Forward recursion with a start state](forward-prob-succ.md)
- [Initial transition-count path sums](trans-path-sum-zero.md)
- [Forward recursion for transition-count path sums](trans-path-sum-succ.md)
- [Termination of the forward algorithm with an end state](seq-prob-eq-sum-forward-prob.md)
- [Termination for the transition-count path sum of a sequence](seq-trans-path-sum-eq.md)
- [Forward-only expected-count recursion for hidden Markov models](forward-only-transition-count-recursion.md)
- [Initial emission-count path sums](emit-path-sum-zero.md)
- [Forward recursion for emission-count path sums](emit-path-sum-succ.md)
- [Termination for the emission-count path sum of a sequence](seq-emit-path-sum-eq.md)
- [One step of the transition-count sweep](trans-step.md)
- [Forward-only transition-count sweep](trans-sweep.md)
- [Termination of the transition-count sweep](trans-finish.md)
- [The transition-count sweep keeps the forward values and path sums](trans-sweep-eq.md)
- [The forward sweep computes the transition-count path sum of a sequence](trans-finish-trans-sweep.md)
- [One step of the emission-count sweep](emit-step.md)
- [Forward-only emission-count sweep](emit-sweep.md)
- [Termination of the emission-count sweep](emit-finish.md)
- [The emission-count sweep keeps the forward values and path sums](emit-sweep-eq.md)
- [The forward sweep computes the emission-count path sum of a sequence](emit-finish-emit-sweep.md)
- [Baum-Welch update of a transition weight](baum-welch-trans.md)
- [Baum-Welch update of an emission weight](baum-welch-emit.md)
- [Baum-Welch transition updates from forward sweeps alone](baum-welch-trans-eq-sweep.md)
- [Baum-Welch emission updates from forward sweeps alone](baum-welch-emit-eq-sweep.md)

## Single-sweep Baum–Welch counts on a sparse hidden Markov model

- [Sweep](sweep.md)
- [Sweep correct](sweep-correct.md)
- [Slice card](slice-card.md)
- [Transition resources](transition-resources.md)
- [Emission resources](emission-resources.md)
- [End Row](end-row.md)
- [End Row eq paths](end-row-eq-paths.md)
- [Posterior Row](posterior-row.md)
- [Transition update](transition-update.md)
- [Emission update](emission-update.md)
- [Scaled totals](scaled-totals.md)
- [Scaled updates](scaled-updates.md)
- [Em Step eq end Row](em-step-eq-end-row.md)

## Forward-only expected counts

- [Backward Weight](backward-weight.md)
- [Transition Sweep spec](transition-sweep-spec.md)
- [Emission Sweep spec](emission-sweep-spec.md)
- [Silent End count](silent-end-count.md)
- [Silent Start count](silent-start-count.md)
- [Baum Welch Trans eq forward Backward](baum-welch-trans-eq-forward-backward.md)
- [Baum Welch Emit eq forward Backward](baum-welch-emit-eq-forward-backward.md)

## A materialized sparse sweep

- [Count Parameter](count-parameter.md)
- [Sparse Step](sparse-step.md)
- [Scan](scan.md)
- [Rolling Counts](rolling-counts.md)
- [Rolling Counts eq](rolling-counts-eq.md)

## Resource counts for the rolling-slice schedule

- [Site Visit](site-visit.md)
- [Rolling Schedule bounds](rolling-schedule-bounds.md)

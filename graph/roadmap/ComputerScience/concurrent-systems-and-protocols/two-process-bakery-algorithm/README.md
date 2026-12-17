# Two-process bakery algorithm

Lamport's bakery algorithm for two processes, as a model of its own: each process takes a ticket
larger than the one it read from the other, and enters its critical section when its
(ticket, process) pair comes first. Mutual exclusion is stated as an LTL property of every infinite
run. The algorithm for $N$ processes is the topic [Bakery algorithm](../bakery-algorithm/README.md).

- [Proc](proc.md)
- [Other](other.md)
- [Program counters of the bakery algorithm](pc.md)
- [State of the two-process bakery algorithm](state.md)
- [Ticket order of the two-process bakery algorithm](before.md)
- [Can Enter](can-enter.md)
- [Step](step.md)
- [Bakery](bakery.md)
- [Initial](initial.md)
- [Counters at which choosing is raised](choosing.md)
- [Counters at which a ticket is held](holding.md)
- [Checked](checked.md)
- [Inv](inv.md)
- [Inv step](inv-step.md)
- [Mutual exclusion from the invariant](mutex-of-inv.md)

## Mutual exclusion in LTL

- [Atom](atom.md)
- [Valuation](valuation.md)
- [Mutual exclusion for the two-process bakery algorithm](bakery-mutex.md)

## Runs and fairness

- [Is Run](is-run.md)
- [Fair](fair.md)
- [Weak Fair](weak-fair.md)
- [Weak Fair](weak-fair-2.md)
- [Is Run iff omega Execution](is-run-iff-omega-execution.md)
- [Omega Run](omega-run.md)
- [Exists move of stable](exists-move-of-stable.md)
- [Exists move of stable weak Fair](exists-move-of-stable-weak-fair.md)

## The other process gets stuck

- [Wait Measure](wait-measure.md)
- [Waiting](waiting.md)
- [Wait Measure eq zero iff](wait-measure-eq-zero-iff.md)
- [Wait Measure congr](wait-measure-congr.md)
- [Wait Measure step self](wait-measure-step-self.md)
- [Wait Measure step other](wait-measure-step-other.md)

## Starvation freedom

- [Choosing eq false of waiting](choosing-eq-false-of-waiting.md)
- [Waiting reaches critical](waiting-reaches-critical.md)
- [Reach wait Choosing weak Fair](reach-wait-choosing-weak-fair.md)
- [Waiting reaches critical weak Fair](waiting-reaches-critical-weak-fair.md)
- [Bakery starvation free of weak Fair](bakery-starvation-free-of-weak-fair.md)
- [Bakery starvation free](bakery-starvation-free.md)
- [Bakery critical infinitely often](bakery-critical-infinitely-often.md)

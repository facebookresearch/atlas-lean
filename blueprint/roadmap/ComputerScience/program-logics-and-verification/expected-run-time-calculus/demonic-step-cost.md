# Demonic one-step cost

The cost of one costed `step` of command `c` in state `σ` with
continuation stack `pending`, plus the continuation cost `f`, resolved demonically: the
immediate cost plus the supremum, over the alternatives the step offers the scheduler, of the
expected value of `f` under each alternative. Here `f` sends abort (`none`) and each normal
successor (`some (σ', todo)`) to its run-time. Taking the supremum is the source's worst-case
convention for `□`: of the two branches, the scheduler executes the one with the greatest
run-time.

## Sources

- B. L. Kaminski, J.-P. Katoen, C. Matheja and F. Olmedo, "Weakest precondition reasoning for expected run-times of probabilistic programs", *Programming Languages and Systems (ESOP 2016)*, LNCS 9632, Springer, 2016, pp. 364–389, doi 10.1007/978-3-662-49498-1_15, extended version arXiv:1601.01001v2, Section 2.

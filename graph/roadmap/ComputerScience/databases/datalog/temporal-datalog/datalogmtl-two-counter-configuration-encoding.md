# Encoding two-counter configurations in four-unit time blocks

In the construction of Brandt et al., a [counter-machine state](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/counter-state.md) has a current instruction $i$ and two natural counter values $k_1,k_2$. There are $n-1$ instructions that increment a counter and jump, decrement it and jump, or test it for zero and branch. Instruction $n$ is halt. The construction represents the $m$-th configuration, starting at $m=0$, in the time block $[4m,4m+4)$:

- The [propositional variable](datalogmtl-diamond-head-programs.md) $P_i$ holds at $4m$ for the current instruction $i$.
- The same variable $C$ represents both counter values: it holds at exactly $k_1$ points in $(4m+1,4m+2)$ and at exactly $k_2$ points in $(4m+3,4m+4)$.

The initial configuration has instruction $1$ and both counters zero. Its [data instance](datalogmtl-consistency.md) consists of $P_1@[0,0]$, $Z@(1,2)$ and $Z@(3,4)$. Here $Z$ marks the empty counter intervals; the program contains the constraint $\bot\leftarrow Z\wedge C$.

## Depends on

- [Counter-machine states](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/counter-state.md)
- [Propositional programs and rule heads](datalogmtl-diamond-head-programs.md)
- [Data instances and their models](datalogmtl-consistency.md)

## Proof depends on

None (definition of the representation).

## Sources

- S. Brandt, E. Güzel Kalaycı, V. Ryzhikov, G. Xiao and M. Zakharyaschev, [“Querying Log Data with Metric Temporal Logic”](https://doi.org/10.1613/jair.1.11229), *Journal of Artificial Intelligence Research* 62 (2018), §3, proof of Theorem 10, p. 846, instruction list, configuration blocks and (6)–(7).

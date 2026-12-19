# Binary feedback systems and feedback transfers

Use the binary linear gates and readouts of [binary linear circuits and gate complexity](binary-linear-circuits-and-gate-complexity.md). Let $K$ be a field, $I$ and $O$ finite sets of inputs and outputs, and write $\mathrm{Id}$ for an identity matrix.

**Definition.** A *binary feedback system* with $s$ states has, for each state, one binary linear gate over the inputs and all $s$ states (its own state included), and one readout over the inputs and the states for each output. Its coefficient matrices are $A\in K^{s\times s}$ and $B\in K^{s\times I}$, whose row $i$ holds the coefficients of the states and of the inputs in the gate of state $i$ (the two coefficients are added when both wires of a gate are the same), and $C\in K^{O\times s}$ and $D\in K^{O\times I}$, the readout coefficients of the states and of the inputs. The system is *regular* if $\det(\mathrm{Id}-A)\ne0$, and its *transfer* is $D+C(\mathrm{Id}-A)^{-1}B$. A matrix over $K$ is a *feedback transfer with at most $S$ states* if it is the transfer of a regular binary feedback system over $K$ with some number $s\le S$ of states.

## Depends on

- [Binary linear circuits and gate complexity](binary-linear-circuits-and-gate-complexity.md)

## Proof depends on

None.

## Sources

- OpenAI, [binary feedback systems, regularity, transfers and feedback transfers with at most $S$ states](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.lean#L130-L190), among the definitions of the [pinned statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.lean#L294-L311) of `batchedFourierComplexity`.

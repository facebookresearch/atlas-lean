# Completed RAM access trace

Fix an [algorithm](cache-algorithm.md), an [ideal cache](the-ideal-cache-model.md), an input of $n$ natural numbers and a step budget $b \in \mathbb N$. Run the program selected for this cache. Initially word $0$ holds $n$, words $1$ through $n$ hold the input in order, and all other words, the accumulator and the program counter are zero. This placement takes no steps.

Record one [list of addresses](ram-step-accesses.md) for each [RAM step](../../../TheoryOfComputation/equivalence-of-models/random-access-machines/ram-step.md), in execution order. A direct read or store records its address. An indirect one records the address of the pointer first and then the address it contains. Immediate operands, jumps and the halt instruction give empty lists. Instruction fetches and accumulator accesses are not data-word accesses.

As soon as the program counter is out of range, return the list of step records. If it is still in range after $b$ steps, there is no completed trace within the budget. The empty program thus returns the empty trace even for $b=0$.

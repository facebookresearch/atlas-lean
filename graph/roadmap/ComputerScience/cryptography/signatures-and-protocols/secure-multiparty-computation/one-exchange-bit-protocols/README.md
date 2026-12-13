# Emulation for one-exchange bit protocols

In a fixed exchange between an environment, an intermediary and one main party, a bit protocol $\pi$ emulates $\phi$ if each closed intermediary program $A$ has one closed simulator program $S$ such that every open environment program $E$ has close final-bit laws with $(\pi,A)$ and $(\phi,S)$. The programs are uniform finite-register programs with polynomial gate clocks. For each fixed $E$, closeness means a negligible absolute difference in probabilities of true as the parameter grows, uniformly over all finite auxiliary bit strings.

## Idea

The environment chooses its input, its command to the intermediary and a table for reading the replies. Changing the party may change the messages; the simulator need only match what the environment can tell from its final bit. Choosing a new simulator for each observation would miss the point: the same simulator must work for every choice of the observation table.

## Statements

- [Qualitative one-exchange emulation](emulates.md) compares the two protocols.
- [One-exchange execution law](exec.md) gives the distribution being compared.
- [Environment inputs and output table](plan.md) describes the environment's first activation.
- [Uniform finite-register programs](program.md) specifies the class of participants.
- [Bounded scan of the auxiliary tape](scan-prefix.md) specifies their restricted input access.
- [Output law of a finite-register program](eval.md) interprets the program and its fresh coins.
- [Closeness of final-bit ensembles](close.md) measures the environment's distinguishing advantage.
- [Uniform threshold criterion for bit ensembles](close-iff.md) gives an equivalent test for closeness.
- [Two-way forwarding intermediary](dummy.md) passes both bits unchanged.
- [Dummy sufficiency for one exchange](emulates-iff-dummy.md) gives an equivalent qualitative test with one real intermediary.
- [One-exchange ideal protocol](ideal-protocol.md) wraps a trusted bit transition.
- [Identity relays preserve the execution law](exec-ideal-protocol.md) identifies the law of the wrapped box with that of the bare box.
- [One-exchange realization](realizes.md) specializes emulation to an ideal comparison protocol.
- [Polynomial gate clock](clock.md) counts the resources used in the quantitative comparison.
- [Quantitative one-exchange emulation](emulates-within.md) is the budgeted variant, with a simulator overhead and a strict bound on final-bit distance.
- [One-exchange quantitative transitivity](trans.md) composes two such bounds; it does not replace a subroutine inside a protocol.

## Sources

- R. Canetti, [*Universally Composable Security: A Tutorial*](https://www.bu.edu/riscs/files/2025/08/Canetti.pdf), UC/EasyUC Summer School, Boston University (2025), slides 22–23. Canetti bounds the machines' running time and chooses a simulator before the environment. The fixed exchange, finite-register programs and uniform bound on the final-bit laws are the model used here.

# The long-halting-run property

Let $M$ be a nondeterministic Turing machine with one tape semi-infinite to the right and a designated halting state $\mathrm{HALT}$. A configuration records the state, the head position and the tape contents. A finite run of length $k$ from the empty tape is a sequence $C_0,\ldots,C_k$ starting in the initial configuration on the blank tape. For every $i<k$, some transition of $M$ enabled by the state and scanned symbol in $C_i$ takes it to $C_{i+1}$. The transition need not be unique: in Appendix C.1 a transition into $\mathrm{HALT}$ and a stationary transition can both be enabled. A run is halting when the state of $C_k$ is $\mathrm{HALT}$.

The **long-halting-run property** is

$$
\forall n\in\mathbb N\;\;\exists \rho,\qquad
\rho\text{ is a run of }M\text{ from the empty tape to }\mathrm{HALT}
\quad\land\quad |\rho|\ge n,
$$

where $|\rho|$ is the number of transitions in the finite run $\rho$. The machine is fixed as $n$ varies. An infinite run is not one of the witnesses.

## Depends on

- [Finite runs of a labelled transition system](../../../process-calculi/labelled-transition-systems/finite-run.md)

## Proof depends on

None (definition).

## Expansion

Specify the transition relation and its finite runs with a designated initial configuration on the empty tape. The model must allow both the transition into the halting state and the option to delay it used in Appendix C.1.

## Sources

- Filip Mazowiecki, Joanna Ochremiak and Adam Witkowski, [*Eliminating Recursion from Monadic Datalog Programs on Trees*](https://doi.org/10.1007/978-3-662-48057-1_31), MFCS 2015, pp. 394–406. [Extended version, arXiv:1505.02444v1](https://arxiv.org/abs/1505.02444v1), Appendix C.1, opening paragraphs (machine, empty tape and alternative transitions) and the description of successive configurations.
- For the finite-run convention on a transition relation, [`Cslib.LTS.FiniteRun`](https://github.com/facebookresearch/atlas-lean/blob/cbf6e033f2508778238586d04e90e1ed4aa72752/CSLibExt/Foundations/Semantics/LTS/OmegaRun.lean#L67 "Cslib.LTS.FiniteRun") requires one enabled step at each index before the length bound.

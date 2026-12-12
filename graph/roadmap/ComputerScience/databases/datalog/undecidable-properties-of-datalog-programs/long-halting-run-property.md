# The long-halting-run property

Let $M$ be a Turing machine with a single tape semi-infinite to the right and a designated halting state $\mathrm{HALT}$. Runs begin on the empty tape and follow transitions of $M$; more than one transition may be available. The **long-halting-run property** is

$$
\forall n\in\mathbb N\;\;\exists \rho,\qquad
\rho\text{ is a run of }M\text{ from the empty tape to }\mathrm{HALT}
\quad\land\quad |\rho|\ge n,
$$

where $|\rho|$ is the number of transitions in the finite run $\rho$. The machine is fixed as $n$ varies. An infinite run is not one of the witnesses.

## Depends on

- [Halting of a single-tape machine](../../../../TheoryOfComputation/computability/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)

## Proof depends on

None (definition).

## Expansion

Specify the transition relation and its finite runs with a designated initial configuration on the empty tape. The model must allow both the transition into the halting state and the option to delay it used in Appendix C.1.

## Sources

- Filip Mazowiecki, Joanna Ochremiak and Adam Witkowski, [*Eliminating Recursion from Monadic Datalog Programs on Trees*](https://doi.org/10.1007/978-3-662-48057-1_31), MFCS 2015, pp. 394–406. [Extended version, arXiv:1505.02444v1](https://arxiv.org/abs/1505.02444v1), Appendix C.1, first two paragraphs.

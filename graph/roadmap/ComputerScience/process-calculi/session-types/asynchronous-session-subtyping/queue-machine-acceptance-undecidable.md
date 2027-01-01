# Queue-machine acceptance is undecidable

There is no decider for [queue-machine acceptance](queue-machine-acceptance.md): on input a finite description of a deterministic queue machine $M$ and a finite word $x$ over its input alphabet, no deterministic Turing machine halts on every valid instance and correctly answers whether the run from the initial configuration on $x$ reaches the empty queue.

## Depends on

- [Queue-machine acceptance](queue-machine-acceptance.md)

## Proof depends on

- [Queue machines simulate Turing-machine acceptance](queue-machine-simulation-of-turing-machines.md)

## Proof

Suppose a queue-machine acceptance decider exists. Given a binary description of a Turing machine $P$ with input alphabet $\{0,1\}$ and a binary word $w$, construct the simulating queue machine $M_P$ and run the decider on the description of $(M_P,w)$. The simulation preserves acceptance, so this procedure decides whether $P$ accepts $w$. Parsing and constructing finite tables and forming the pair encoding are operations on finite strings that can be performed on the same Turing-machine tape before running the decider.

To see the contradiction in this same model, take a binary-input Turing machine $D$ that rejects malformed descriptions and that, on a valid binary description $u$ of a binary-input machine, runs the proposed procedure with both the machine description and input word equal to $u$. It accepts when the procedure answers no and rejects when the procedure answers yes. The procedure halts on these pairs. Applying $D$ to its own valid description $d$ would make it accept $d$ exactly when it does not accept $d$.

## Sources

- Mario Bravetti, Marco Carbone and Gianluigi Zavattaro, “Undecidability of asynchronous session subtyping,” *Information and Computation* 256 (2017), 300–320, <https://doi.org/10.1016/j.ic.2017.07.010>. [Open version, arXiv:1611.05026v3](https://arxiv.org/pdf/1611.05026v3), §3.2 (p. 12), the transfer of undecidability from Turing-machine acceptance; Corollary 3.1 (p. 17) uses queue-machine acceptance undecidability.

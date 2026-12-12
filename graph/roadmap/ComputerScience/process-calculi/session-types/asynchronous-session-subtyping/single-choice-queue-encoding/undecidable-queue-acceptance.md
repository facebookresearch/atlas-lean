# Undecidability of queue-machine acceptance

There is no algorithm that, given a finite description of a deterministic queue machine $M=(Q,\Sigma,\Gamma,\#,s,\delta)$ and a word $x\in\Sigma^*$, always halts and decides whether $M$ accepts $x$. Acceptance here means reaching the empty queue, in any state, from the initial configuration $(s,x\#)$.

## Depends on

- [Queue-machine acceptance by empty queue](queue-acceptance.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Simulation of Turing-machine acceptance by a queue machine](queue-simulation.md)
- [Undecidability of halting on input words for a single-tape Turing machine with finite supporting control](../../../../../TheoryOfComputation/computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [Restricting a single-tape machine to its supporting control preserves evaluation](../../../../../TheoryOfComputation/turing-machines/single-tape/restricting-a-single-tape-machine-to-a-supportin/eval-restrict.md)

## Sources

- Bravetti, Carbone and Zavattaro, [“Undecidability of asynchronous session subtyping”](https://doi.org/10.1016/j.ic.2017.07.010), *Information and Computation* 256 (2017), 300–320, §3.2, final paragraph after Definition 3.6 ([arXiv:1611.05026v3, p. 12](https://arxiv.org/pdf/1611.05026v3#page=12)).

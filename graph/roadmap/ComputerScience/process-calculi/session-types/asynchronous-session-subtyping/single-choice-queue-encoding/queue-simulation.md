# Simulation of Turing-machine acceptance by a queue machine

Given a deterministic single-tape Turing machine $P$ over an input alphabet $\Sigma$, one can effectively construct a queue machine $M_P$ such that, for every word $x\in\Sigma^*$, $P$ accepts $x$ if and only if $M_P$ accepts $x$. On the queue-machine side this means starting with $x$ followed by the marker and eventually emptying the queue. The constructed machine depends on $P$, not on $x$. For a tape machine whose halts are all accepting, acceptance on the tape side means reaching a halting configuration, regardless of the final tape contents.

## Depends on

- [Halting of a single-tape Turing machine](../../../../../TheoryOfComputation/computability/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)
- [Queue-machine acceptance by empty queue](queue-acceptance.md)

## Proof depends on

None.

## Sources

- Bravetti, Carbone and Zavattaro, [“Undecidability of asynchronous session subtyping”](https://doi.org/10.1016/j.ic.2017.07.010), *Information and Computation* 256 (2017), 300–320, §3.2, final paragraph after Definition 3.6 ([arXiv:1611.05026v3, p. 12](https://arxiv.org/pdf/1611.05026v3#page=12)), citing Dexter Kozen, *Automata and Computability*, Springer (1997), solution to Exercise 99, p. 354.

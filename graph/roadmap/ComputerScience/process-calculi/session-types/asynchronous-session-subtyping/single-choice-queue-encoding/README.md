# Queue machines and asynchronous single-choice subtyping

The two types in the queue-machine encoding play different roles. The left type reads a symbol, consults the finite control and sends the symbols to append. The right type represents the current queue by a sequence of inputs. An output can be matched beneath these inputs, leaving a new input for the appended symbol at the tail.

## The single-choice restriction

- [Single-output binary session types](single-outputs.md)
- [Single-input binary session types](single-inputs.md)
- [Input-guarded recursion](input-guarded-recursion.md)
- [The asynchronous single-choice relation](single-choice-relation.md)

The restriction is asymmetric. In the example following Definition 3.4, the type $\&\{a:\mathbf{end},b:\mathbf{end}\}$ for distinct labels $a,b$ is not related to itself: as the right-hand type it has two input branches.

## The acceptance problem

- [Deterministic queue machine](queue-machine.md)
- [Queue-machine acceptance by empty queue](queue-acceptance.md)
- [Simulation of Turing-machine acceptance by a queue machine](queue-simulation.md)
- [Undecidability of queue-machine acceptance](undecidable-queue-acceptance.md)

## The encoding and the reduction

- [Session type encoding a queue word](queue-encoding.md)
- [Session type encoding finite queue-machine control](control-encoding.md)
- [No control state is a single-choice subtype of the empty queue](empty-queue-obstruction.md)

Bravetti, Carbone and Zavattaro state in Lemma 3.1 that a machine step preserves single-choice subtyping from the encoded source configuration to the encoded successor. In Theorem 3.1 they state that a machine with start state $s$ accepts $x$ exactly when $E(s,\varnothing)\not\ll D(x\#)$, where $E$ encodes the control, $D$ the queue and $\#$ is the initial marker. Their Corollary 3.1 concludes that no algorithm decides $T\ll S$ for a pair of binary session types. The reduction uses finite closed types with the machine’s queue symbols as labels.

## Sources

- Mario Bravetti, Marco Carbone and Gianluigi Zavattaro, [“Undecidability of asynchronous session subtyping”](https://doi.org/10.1016/j.ic.2017.07.010), *Information and Computation* 256 (2017), 300–320, §§3.1–3.4, Definitions 3.1–3.8, Lemma 3.1, Theorem 3.1 and Corollary 3.1 ([arXiv:1611.05026v3](https://arxiv.org/abs/1611.05026v3)).

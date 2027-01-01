# Normal form for reachability with one perfect channel

Some multi-stack Turing machine computes a total function
$f:\mathbb N\to\mathbb N$ in binary with the following properties. For every
code $x$, the output $f(x)$ is a valid one-channel Reach-CFSM instance and is
a yes-instance exactly when $x$ is a yes-instance of one-channel Reach-CFSM.
The output satisfies all three conditions:

- No word in the channel at a reachable configuration has two equal
  consecutive letters.
- Every receive step from a reachable configuration leaves at least one
  letter in the channel.
- Every control state has an outgoing send or empty operation.

For an invalid input, including a channel count other than one, take the
fixed no-instance with two states, initial state $0$, target $1$, one channel,
one message and just an empty self-loop at each state. The conditions on
reachable configurations are guarantees on the output, not tests on the input.

## Depends on

- [Control-state reachability with perfect FIFO channels](perfect-channel-reachability.md)
- [Binary encoding of natural numbers](../../../../TheoryOfComputation/algebraic-complexity/integer-multiplication-in-time-o-n-log-n/encode-nat-binary.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Turing computable equals recursive](../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/computable-iff-nonempty-tm2-computable.md)

## Sources

- Parosh Aziz Abdulla, Christel Baier, S. Purushothaman Iyer and Bengt Jonsson, *Simulating perfect channels with probabilistic lossy channels*, Information and Computation 197 (2005), 22–40. [Authors’ manuscript, 7 June 2004](https://www.it.uu.se/research/docs/fm/apv/publications/files/plcs_detailed.ps), §2, remark after Theorem 2, pp. 4–5, for the one-channel restrictions and the transformations preserving reachability. The invalid-input convention extends the transformation to all codes.

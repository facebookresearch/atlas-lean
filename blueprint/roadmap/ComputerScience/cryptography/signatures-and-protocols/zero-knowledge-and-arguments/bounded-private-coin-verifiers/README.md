# Bounded private-coin verifiers

A verifier consists of two uniform polynomial-time multi-stack Turing computations on tagged local views, one sending a bitstring and one deciding acceptance. The protocol designates the first sender after the initial claim and fixes three natural-coefficient polynomials of input length: the number of message slots, the number of private fair bits, and the bit capacity of a slot.

## Idea

A prover can react to a challenge only after it appears in the public history. Fixing the verifier's tape lets us build that history one message at a time and then determine the final decision. Sampling the tape just once preserves the dependence between a verifier's earlier messages and its decision.

## Statements

- [Verifier](verifier.md)
- [Symbols for a local view](symbol.md)
- [The local view](view.md)
- [Deterministic strategies](strategy.md)
- [Message history](history.md)
- [History bounds](history-bounds.md)
- [Communication bound](communication-bound.md)
- [Clock bound](clock-bound.md)
- [Fixed-tape decision](out.md)
- [Acceptance probability](acceptance.md)
- [Soundness conditions](soundness.md)
- [From a proof to an argument](to-argument.md)
- [From an argument to the eventual condition](to-eventual.md)

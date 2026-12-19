# AND and OR composition of Sigma protocols and witness independence

Two Sigma protocols with a common challenge set combine into a Sigma protocol for the conjunction of their relations, by answering one challenge in both. When the challenges are bit strings and both protocols are special honest-verifier zero knowledge with simulators that always output accepting conversations, they also combine into one for the disjunction: the prover simulates the conversation of the other branch, whether or not it knows a witness for that branch's statement, and splits the verifier's challenge into two parts whose exclusive or is the challenge. Every special honest-verifier zero-knowledge Sigma protocol, the OR protocol included, is witness independent: whatever a verifier does, even an unbounded one, the distribution of its output is the same whichever witness of the statement the prover uses.

- [AND composition of Sigma protocols](and-composition.md)
- [OR composition of Sigma protocols](or-composition.md)
- [Witness independence of a Sigma protocol](witness-independence.md)
- [Special honest-verifier zero knowledge implies witness independence](special-hvzk-implies-witness-independence.md)

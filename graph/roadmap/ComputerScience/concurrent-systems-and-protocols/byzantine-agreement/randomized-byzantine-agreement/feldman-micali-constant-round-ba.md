# Feldman–Micali expected constant-round Byzantine agreement for n > 3t

In synchronous networks with private lines between all pairs, Byzantine agreement among n processors, fewer than a third of them arbitrarily malicious and computationally unbounded, is reached in probabilistic polynomial time and an expected constant number of rounds without any trusted party, via graded broadcast, graded VSS and an oblivious common coin.

**Theorem (Feldman and Micali, 1997).** Consider $n$ processors in a synchronous network in which every pair of processors is connected by a private communication line. Up to a third of the processors may be faulty: they may deviate from their instructions arbitrarily, cooperate with each other, and perform arbitrarily long computations; since Byzantine agreement is impossible when a third or more of the processors are faulty, this means that $t < n/3$ faulty processors are tolerated. Then there is a protocol, in which every nonfaulty processor runs in probabilistic polynomial time and which relies on no external trusted party, that reaches Byzantine agreement (all nonfaulty processors decide the same value, which is the common initial value whenever all nonfaulty processors start with the same value) in an expected constant number of rounds: the number of rounds until all nonfaulty processors decide is a random variable whose expectation is bounded by a constant independent of $n$, and there is no deterministic constant deadline; the local computation of each nonfaulty processor is expected polynomial in $n$. The protocol is built from graded broadcast, whose consistency guarantee is graded: if a nonfaulty processor outputs a value with grade $2$, every nonfaulty processor outputs the same value with grade at least $1$, and two nonfaulty processors never output different values with positive grades.

## Expansion

The protocol introduces three primitives. *Graded broadcast* lets a sender distribute a value with a confidence grade in $\{0, 1, 2\}$ such that nonfaulty processors' grades differ by at most one and those with grade $2$ agree on the value. *Graded verifiable secret sharing* builds on it to let a dealer commit to a secret with graded certainty about whether the commitment succeeded. The *oblivious common coin* has every processor deal random secrets by graded VSS and combines the recovered secrets into a bit that, with probability bounded below by a constant, is the same at all nonfaulty processors and unpredictable to the faulty ones in advance. Agreement is then reached by rounds in which processors keep a value backed by a large majority and otherwise adopt the coin; each round ends the protocol with constant probability, so the expected number of rounds is constant.

A formal proof must model private lines (so that dealt shares are hidden from faulty processors), the information-theoretic secrecy of polynomial secret sharing against unbounded adversaries, and the probabilistic analysis of the coin and of the round structure.

Key unstated prerequisites needed before this node is ready for formalization:

- The synchronous model with private lines and Byzantine faults, with computationally unbounded faulty processors.
- Graded broadcast and its consistency properties.
- Verifiable secret sharing by bivariate polynomials, and its graded variant.
- The oblivious common coin: a lower bound on the probability that all nonfaulty processors output the same unpredictable bit.
- The expected-constant-rounds argument from a constant per-round success probability.

## Depends on

- [Fail-stop, omission and Byzantine faults](../../distributed-execution-models/fail-stop-omission-and-byzantine-faults.md)
- [Agreement condition of Byzantine agreement](../agreement.md)
- [Validity condition of Byzantine agreement](../validity.md)

## Proof depends on

- [Fail-stop, omission and Byzantine faults](../../distributed-execution-models/fail-stop-omission-and-byzantine-faults.md)
- [Agreement condition of Byzantine agreement](../agreement.md)
- [Validity condition of Byzantine agreement](../validity.md)
- [Rabin's randomized Byzantine agreement with dealer-shared coins](rabin-randomized-byzantine-generals.md)

## Sources

- Pesech Feldman and Silvio Micali, "An Optimal Probabilistic Protocol for Synchronous Byzantine Agreement", *SIAM Journal on Computing* 26(4), 1997, 873–933, [https://doi.org/10.1137/s0097539790187084](https://doi.org/10.1137/s0097539790187084) (main theorem and the three primitives, stated in the abstract).

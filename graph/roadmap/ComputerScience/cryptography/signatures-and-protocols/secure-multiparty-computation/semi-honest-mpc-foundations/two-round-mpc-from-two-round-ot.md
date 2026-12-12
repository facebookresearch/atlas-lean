# Two-round multiparty computation from two-round oblivious transfer

Garg and Srinivasan proved that two-round multiparty computation for every functionality follows from any two-round oblivious transfer protocol, settling the minimal assumption for two-round MPC.

**Theorem (Garg–Srinivasan, 2018).** Assume there exists a two-round $1$-out-of-$2$ oblivious transfer protocol secure against semi-honest adversaries. Then for every polynomial-time $n$-party functionality there is a two-round multiparty computation protocol (in the broadcast model) secure against semi-honest adversaries corrupting any number of parties. If the two-round oblivious transfer protocol is secure against malicious adversaries in the common reference string model and non-interactive zero-knowledge proofs exist, then the resulting two-round protocol is secure against malicious adversaries in the common reference string model. Since two-round multiparty computation implies two-round oblivious transfer, the assumption is necessary.

## Expansion

Start from any multiparty protocol written in a conforming form, in which each round updates a single public bit of a global state using a function of the state and one party's secret. The two-round compiler lets each party garble, in the second round, the circuits implementing its future actions, with wire labels transmitted through oblivious transfer messages fixed in the first round, so that evaluating the garbled circuits in sequence simulates the whole multi-round protocol without further interaction.

Key unstated prerequisites needed before this node is ready for formalization:

- Garbled circuits and their simulation-based security.
- Two-round oblivious transfer.
- Semi-honest and malicious security of multiparty protocols.

## Depends on

- [Ideal 1-out-of-2, batched and 1-out-of-4 oblivious transfer](../oblivious-transfer-protocols/oblivious-transfer-functionalities.md)

## Proof depends on

- [GMW: oblivious transfer is complete for semi-honest multiparty computation](gmw-ot-completeness.md)
- [Ideal 1-out-of-2, batched and 1-out-of-4 oblivious transfer](../oblivious-transfer-protocols/oblivious-transfer-functionalities.md)

## Sources

- S. Garg and A. Srinivasan, "Two-Round Multiparty Secure Computation from Minimal Assumptions", Advances in Cryptology – EUROCRYPT 2018, LNCS 10821, 468–499, [https://doi.org/10.1007/978-3-319-78375-8_16](https://doi.org/10.1007/978-3-319-78375-8_16) (main theorem on two-round MPC from two-round OT).

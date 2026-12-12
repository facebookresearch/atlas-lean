# Founding cryptography on oblivious transfer efficiently

Ishai, Prabhakaran and Sahai showed that secure two-party and multiparty computation against malicious adversaries can be built in the OT-hybrid model with only a constant number of OT calls per gate, without extra assumptions.

**Theorem (Ishai–Prabhakaran–Sahai, 2008).** In the oblivious-transfer-hybrid model, for every functionality $f$ computed by a Boolean circuit $C$ there is a two-party (and more generally multiparty) protocol that universally composably securely computes $f$ against static malicious adversaries corrupting any number of parties, with statistical security and no further computational assumption, whose number of oblivious transfer invocations and communication are $O(\lvert C \rvert)$ plus terms polynomial in the security parameter and in $\log \lvert C \rvert$. The protocol compiles an outer protocol secure against an honest majority of virtual servers with an inner protocol secure against semi-honest adversaries, enforcing honest behaviour of the inner protocol through a watchlist mechanism.

## Expansion

Each real party emulates many virtual servers of an efficient honest-majority outer protocol; the computation of each server is carried out by a semi-honest inner protocol based on oblivious transfer. Using oblivious transfer, each party secretly watches the executions of a small random subset of the servers and checks that the other party behaves honestly there; any deviation affecting more than a small fraction of servers is caught with overwhelming probability, and the outer protocol tolerates deviations on the remaining few servers.

Key unstated prerequisites needed before this node is ready for formalization:

- Universally composable security against malicious adversaries in the OT-hybrid model.
- Honest-majority multiparty computation as an outer protocol.
- Semi-honest oblivious-transfer-based computation as an inner protocol.

## Depends on

- [GMW: oblivious transfer is complete for semi-honest multiparty computation](../semi-honest-mpc-foundations/gmw-ot-completeness.md)
- [Universal composition theorem](../universal-composition-theorem.md)

## Proof depends on

- [GMW: oblivious transfer is complete for semi-honest multiparty computation](../semi-honest-mpc-foundations/gmw-ot-completeness.md)
- [Universal composition theorem](../universal-composition-theorem.md)

## Sources

- Y. Ishai, M. Prabhakaran and A. Sahai, "Founding Cryptography on Oblivious Transfer – Efficiently", Advances in Cryptology – CRYPTO 2008, LNCS 5157, 572–591, [https://doi.org/10.1007/978-3-540-85174-5_32](https://doi.org/10.1007/978-3-540-85174-5_32) (main compiler theorem).

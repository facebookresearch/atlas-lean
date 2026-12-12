# Universally composable two-party and multiparty computation

Canetti, Lindell, Ostrovsky and Sahai showed that in the common reference string model every functionality can be universally composably realized for any number of corrupted parties.

**Theorem (Canetti–Lindell–Ostrovsky–Sahai, 2002).** Assume enhanced trapdoor permutations exist (and, for adaptive corruptions, augmented non-committing encryption). In the common reference string model, every well-formed two-party or multiparty functionality can be universally composably realized against static malicious adversaries corrupting any number of parties (respectively against adaptive adversaries), where honest parties may not be able to guarantee fairness or output delivery. In particular, there are universally composable commitment and zero-knowledge protocols in this model.

## Expansion

First realize universally composable commitments and zero-knowledge in the common reference string model, using a reference string that contains keys allowing a simulator to extract committed values and equivocate. Then compile a semi-honest secure protocol (such as GMW) into one secure against malicious adversaries by having each party commit to its input and randomness and prove in zero knowledge that every message is computed correctly; the universal composition theorem justifies analysing the compiled protocol in the hybrid model with ideal commitment and zero-knowledge functionalities.

Key unstated prerequisites needed before this node is ready for formalization:

- Universal composability and the common reference string model.
- Universally composable commitments and zero-knowledge.
- The GMW compiler from semi-honest to malicious security.

## Depends on

- [Universal composition theorem](../universal-composition-theorem.md)

## Proof depends on

- [Universal composition theorem](../universal-composition-theorem.md)
- [Canetti–Fischlin: UC commitments are impossible in the plain model](uc-commitment-impossibility.md)

## Sources

- R. Canetti, Y. Lindell, R. Ostrovsky and A. Sahai, "Universally composable two-party and multi-party secure computation", Proc. 34th ACM STOC (2002), 494–503, [https://doi.org/10.1145/509907.509980](https://doi.org/10.1145/509907.509980) (main feasibility theorem).

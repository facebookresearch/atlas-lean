# A polynomial-time statement map transfers efficient special-HVZK simulation and efficient verification

Let the protocols be indexed, with bitstring encodings for the index, both statement types, commitments, challenges and responses. At every index the honest prover uses uniform coins from a finite nonempty type, and the commitment and response types are finite. The challenge type need not be finite. A single deterministic polynomial-time word map, on the encoded index and new statement, agrees on all such inputs with the statement map from the new protocol to the old one.

For simulation, assume that the witness and statement maps take every valid new pair to a valid old pair. Suppose one polynomial-time budget function and one polynomial-time evaluator realize the encoded simulator law on every old statement and challenge, using as many independent fair bits as the length of the budget word. Suppose there is an exact reference law that equals the honest commitment–response law for every valid old pair and fixed challenge, and the simulator law is within statistical distance δᵢ of this reference there. Precomposing the budget and evaluator with the word map on the statement leaves both polynomial-time. They realize the pulled-back simulator law on every new statement and challenge; the pulled-back reference law is exact on valid new pairs, and the same bound δᵢ holds there for every fixed challenge.

Independently, if one deterministic polynomial-time test agrees with the old verifier on every encoded statement and transcript, mapping the statement first gives a polynomial-time test agreeing with the derived verifier on every encoded statement and transcript. The witness map need not be efficient; no efficiency assertion is made for the honest prover.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023), §19.4, Definitions 19.3 and 19.5, and §20.2, p. 829, for the protocol and language-reduction construction. The indexed word-program formulation and its statistical-error bound are the formulation here.

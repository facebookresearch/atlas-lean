# Language reductions transfer the security properties of Sigma protocols

The derived protocol `P.derive Rel g (fun x w => f w x)` runs `P` on `g x` with witness `f w x`.
Condition (i), preservation of related statement–witness pairs, transfers completeness and
perfect special honest-verifier zero knowledge, using the simulator on the mapped statement.
Condition (ii), reflection of membership in the language, transfers any statistical soundness
error bound `ε`. A special-sound target protocol has soundness error at most `1 / |Ch|`, and
under (ii) the derived protocol inherits that bound.

Coins and challenges are uniform over finite nonempty types, as in `challengeTranscript` and
`cheatGame`; the soundness clauses quantify over every finite nonempty prover coin type and
arbitrary commitment and response functions, without a computational bound. These sampling
assumptions make the challenge cardinality positive. Relations here take statements first;
the witness map takes the witness followed by the statement.

## Sources

- Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6 (2023), the treatment of Sigma protocols and language reductions.

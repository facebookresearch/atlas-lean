# Packages with an initial state law and separate imports, and their composition

Packages are stateful probabilistic oracle programs with typed exports and imports and an
initial state law.
Sequential composition answers the first package's imports using the second package's
exports, retaining both states. Parallel composition tags the interfaces and updates only
the called component's state. Replication tags both interfaces by session, updates only
that session, and starts with the product joint law of the initial states.
Games have no imports; adversaries call their exports and output a bit. Their advantage
is the absolute difference of the two probabilities of outputting `true`.

Programs use terminating computation trees and discrete probability mass functions;
no running-time restriction is imposed. Session independence concerns local initial
states and fresh internal samples; connections to shared external packages are explicit
in the imported interface. These operations are requested as data, not a security theorem.

## Sources

- Chris Brzuska et al., *State Separation for Code-Based Game-Playing Proofs*, Advances in Cryptology – ASIACRYPT 2018, 2018.

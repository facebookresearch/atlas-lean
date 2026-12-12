# Validity of an acyclic key chain

Each link lies in the support of bitwise encryption of
the current encoded secret key under the next public key. The `Fin` indices require one fewer
link than key pairs, so validity is vacuous at depth zero. This predicate does not check whether
the supplied key pairs can be generated.

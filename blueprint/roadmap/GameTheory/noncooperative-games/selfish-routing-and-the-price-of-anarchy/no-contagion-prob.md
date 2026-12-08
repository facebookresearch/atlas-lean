# No-contagion probability in an interdependent security game

For transmission
probabilities `q`, a player `i` and a profile `s`, `noContagionProb q i s` is the product over
the other players `j` of `1 - q j i` if `j` does not invest and `1` if `j` invests: the
probability, with independent transmissions, that no other player transmits a disaster to `i`.

## Sources

- Howard Kunreuther and Geoffrey Heal, *Interdependent Security*, Journal of Risk and Uncertainty 26 (2003), 231–249: in the computer-security case of its working paper (NBER Working Paper 8871, 2002, §4), where every unprotected agent transmits with the same probability `q`, an agent escapes contagion from `n - 1` unprotected agents with probability `(1 - q) ^ (n - 1)`; here the transmission probabilities may differ, as in `interdependentSecurityGame`.

# AND and OR composition of Sigma protocols

Two Sigma protocols sharing a common finite challenge space combine into a Sigma protocol for the conjunction (AND) of their relations by sharing one verifier challenge, and when the challenge space is a finite abelian group (such as $\{0, 1\}^n$ with bitwise XOR) and both protocols are special honest-verifier zero knowledge, into a Sigma protocol for the disjunction (OR) by splitting the verifier's challenge into two additive shares and simulating one branch. Every special honest-verifier zero-knowledge Sigma protocol, and in particular the OR composition, is perfectly witness independent against arbitrary verifiers.

- [AND composition of Sigma protocols](and-composition-of-sigma-protocols.md)
- [OR composition of Sigma protocols](or-composition-of-sigma-protocols.md)
- [Special honest-verifier zero-knowledge Sigma protocols are witness independent](special-hvzk-implies-witness-independence.md)

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.4, September 2017, <https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_4.pdf>, §§19.7.1, 19.7.2 and 19.8.2, Theorems 19.17, 19.18 and 19.20 (not read; unverified).
- R. Cramer, I. Damgård, and B. Schoenmakers, "Proofs of partial knowledge and simplified design of witness hiding protocols", *CRYPTO 1994*, LNCS 839, Springer, 1994, pp. 174–187 (not read; unverified).

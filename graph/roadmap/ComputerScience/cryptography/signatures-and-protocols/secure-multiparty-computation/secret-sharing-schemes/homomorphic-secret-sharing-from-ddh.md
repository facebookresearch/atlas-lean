# Homomorphic secret sharing for branching programs from DDH

Boyle, Gilboa and Ishai built two-party homomorphic secret sharing for branching programs from DDH, giving secure computation of log-depth circuits with communication sublinear in the circuit size.

**Theorem (Boyle–Gilboa–Ishai, 2016).** Assume the decisional Diffie–Hellman assumption holds. For every polynomial $\delta^{-1}$ there is a two-party homomorphic secret-sharing scheme for the class of polynomial-size (restricted multiplication straight-line, or deterministic branching) programs: a client shares an input $x$ into shares $(s_0, s_1)$, each individually computationally hiding $x$, and given any program $P$ in the class each server $b \in \{0,1\}$ locally computes $y_b = \mathrm{Eval}(b, s_b, P)$ such that $y_0 - y_1 = P(x)$ (additively, over the integers modulo a public value) except with probability at most $\delta$ per output. Consequently, under DDH, two-party secure computation of any layered Boolean circuit of size $S$ and depth $O(\log S)$ is possible with communication $O(S/\log S)$ plus lower-order terms polynomial in the input length and security parameter.

## Expansion

Shares encode the input bits in the exponent of a group element using ElGamal-style ciphertexts and additive shares of the secret key times the input. Multiplication of a shared input by a shared memory value is performed locally via a distributed discrete-logarithm procedure: each server finds the distance to the next distinguished point in the group from its share, which yields additive shares of the product except when the two servers' points straddle a distinguished element, an event of probability $\delta$.

Key unstated prerequisites needed before this node is ready for formalization:

- The decisional Diffie–Hellman assumption and ElGamal encryption.
- Function secret sharing and homomorphic secret sharing.
- Distributed discrete-logarithm conversion of multiplicative to additive shares.

## Depends on

- [Function secret sharing and distributed point functions](../../../privacy-preserving-machine-learning/secret-shared-inference/function-secret-sharing.md)

## Proof depends on

- [Function secret sharing and distributed point functions](../../../privacy-preserving-machine-learning/secret-shared-inference/function-secret-sharing.md)

## Sources

- E. Boyle, N. Gilboa and Y. Ishai, "Breaking the Circuit Size Barrier for Secure Computation Under DDH", Advances in Cryptology – CRYPTO 2016, LNCS 9814, 509–539, [https://doi.org/10.1007/978-3-662-53018-4_19](https://doi.org/10.1007/978-3-662-53018-4_19) (main theorems on homomorphic secret sharing and sublinear secure computation).

# Computational universal hash function

Let $H = (H_n)_{n \in \mathbb N}$ be a keyed hash family on bitstrings: at each security parameter $n$, a finite nonempty key set $K_n$, a map $H_n : K_n \times \{0,1\}^* \to Y_n$, and a set $D_n \subseteq \{0,1\}^*$ of valid messages. In the *pair collision experiment* at $n$, a key $k \in K_n$ and the adversary's coins $r$ are drawn uniformly and independently, and the adversary $A$ wins when its output $(m, m') = A(r)$ consists of two distinct valid messages $m \ne m'$ in $D_n$ with $H_n(k, m) = H_n(k, m')$. The adversary is given neither the key nor any hash value.

**Definition.** $H$ is a **computational universal hash function** if for every polynomial $p$ with natural-number coefficients and every uniform polynomial-time algorithm $A$ that, given $n$ in unary and $p(n)$ independent fair bits, outputs a pair of bitstrings, the probability that $A$ wins the pair collision experiment at $n$ is negligible in $n$.

## Remarks

The source's claims beyond the statement above.

The source defines the au-advantage of an adversary that "(takes no inputs and) returns a pair of messages in Dom" as the probability that $F(K, M_1) = F(K, M_2) \wedge M_1 \ne M_2$, and adds: "This represents a very weak form of collision-resistance since A must produce M1, M2 without being given any information about K." (Full version, Section 2, "cAU and collision-probability".)

## Sources

- M. Bellare, "New Proofs for NMAC and HMAC: Security without Collision-Resistance", Journal of Cryptology 28(4), 2015 (definition of computationally almost universal (cAU) function families and the au-advantage).
- M. Bellare, "New Proofs for NMAC and HMAC: Security without Collision-Resistance", full version, Cryptology ePrint Archive, Report 2006/043 (version of April 2014), Section 2, “cAU and collision-probability” (the text quoted above), <https://eprint.iacr.org/2006/043>.

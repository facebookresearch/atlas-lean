# Private circuits secure against probing attacks

Ishai, Sahai and Wagner compiled every Boolean circuit into a randomized one of size $O(s t^2)$ whose values on any $t$ wires reveal nothing about the circuit's secret inputs, founding provable masking against probing attacks.

**Theorem (Ishai–Sahai–Wagner, 2003).** Let $C$ be a Boolean circuit of size $s$ with secret inputs (or internal state). There is an efficient compiler that, for any integer $t \ge 1$, outputs a randomized circuit $C'$ of size $O(s \cdot t^2)$, taking an encoding of the secret by $2t+1$ additive shares over $\mathbb{F}_2$ and producing an encoding of the output, such that $C'$ computes the same function as $C$ and is perfectly $t$-private: for every set of at most $t$ wires of $C'$, the joint distribution of the values on those wires (over the internal randomness) is independent of the secret, given the public inputs and outputs. Analogous stateful compilers protect circuits with memory across multiple invocations against an adversary probing $t$ wires per invocation.

## Expansion

Encode each secret bit as the XOR of $m = 2t + 1$ random shares. XOR and NOT gates are computed share-wise. AND gates use the ISW multiplication gadget: compute all products $a_i b_j$, add fresh random bits $r_{ij}$ in a structured way, and recombine into $m$ output shares, using $O(m^2)$ gates. A simulation argument shows that the values of any $t$ wires depend on at most $t$ shares of each input, which are jointly uniform, so they can be simulated without the secret.

Key unstated prerequisites needed before this node is ready for formalization:

- Additive secret sharing over $\mathbb{F}_2$.
- Perfect privacy and simulation-based security definitions for circuits.
- Multiplication gadgets with fresh randomness for shared inputs.

## Depends on

- [Shamir threshold secret sharing](../../signatures-and-protocols/secure-multiparty-computation/secret-sharing-schemes/shamir-secret-sharing.md)

## Proof depends on

- [Shamir threshold secret sharing](../../signatures-and-protocols/secure-multiparty-computation/secret-sharing-schemes/shamir-secret-sharing.md)

## Sources

- Y. Ishai, A. Sahai and D. Wagner, "Private Circuits: Securing Hardware against Probing Attacks", Advances in Cryptology – CRYPTO 2003, LNCS 2729, 463–481, [https://doi.org/10.1007/978-3-540-45146-4_27](https://doi.org/10.1007/978-3-540-45146-4_27) (main theorem on t-private circuits).

# Affine k-mer hash bijection and its inverse

This page concerns the randomized hash used to place canonical $k$-mer codes in a hash table. The hash is an affine map built from a half-word rotation, a bitwise exclusive or and an odd multiplier, and the question is whether the map can be undone.

Encode nucleotides as $A \mapsto 0$, $C \mapsto 1$, $G \mapsto 2$, $T \mapsto 3$, read a $k$-mer as a base-4 integer, and define its **canonical code** as the maximum of the codes of the $k$-mer and of its reverse complement. For odd $k$ no $k$-mer equals its reverse complement, so there are exactly $c(k) = 4^k/2$ canonical codes, all lying in $K = \{0, \dots, 4^k - 1\}$. Each $x \in K$ is a $2k$-bit word, and $u \bmod 4^k$ is the remainder of the integer $u$ on division by $4^k$.

**Lemma (affine bijection).** For a $2k$-bit offset $b$ and an odd $2k$-bit multiplier $a$, the map

$$g_{a,b}(x) = \big[a \cdot (\mathrm{rot}_k(x) \oplus b)\big] \bmod 4^k,$$

where $\mathrm{rot}_k$ cyclically rotates the $2k$-bit word by $k$ bits and $\oplus$ is bitwise exclusive or, is a bijection of $K$, with inverse $x = \mathrm{rot}_k\big([(a' y) \bmod 4^k] \oplus b\big)$, where $a a' \equiv 1 \pmod{4^k}$ and $y = g_{a,b}(x)$.

## Depends on

None.

## Proof depends on

- [Bézout coefficients are modular inverses](../../../../../../NumberTheory/congruences/congruences-modular-arithmetic/modular-inverses-from-the-euclidean-algorithm/bezout-coeffs-are-inverses.md)

## Expansion

Since $4^k$ is a power of two and $a$ is odd, $a$ is invertible modulo $4^k$ (extended Euclid), and rotation and xor are involutions; this proves the lemma. The rotation moves the low-entropy high bits created by the max in the canonical code into the interior before multiplication.

## Sources

- J. Zentgraf and S. Rahmann, "Fast lightweight accurate xenograft sorting", Algorithms for Molecular Biology 16 (2021), 2, Methods, "Bijective hash functions and quotienting", Lemma 1, <https://doi.org/10.1186/s13015-021-00181-w>, PMCID: PMC8017614.

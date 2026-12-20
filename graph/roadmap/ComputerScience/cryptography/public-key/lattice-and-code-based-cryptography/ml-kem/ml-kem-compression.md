# Coefficient compression in ML-KEM

For a modulus $q$ and a width $d$, ML-KEM compresses a residue modulo $q$ to a residue modulo $2^d$ by rounding $\tfrac{2^d}{q} x$, and decompresses by rounding $\tfrac{q}{2^d} y$.

Let $q \ge 1$ and $d \ge 0$ be natural numbers. For $x \in \mathbb{Z}_q$ and $y \in \mathbb{Z}_{2^d}$, read $x$ and $y$ through their least nonnegative representatives. Let $\lfloor \cdot \rceil$ round a rational number to the nearest integer, with ties rounded up, so that $\lfloor r \rceil = \lfloor r + \tfrac12 \rfloor$. *Compression* and *decompression* are the maps $\mathrm{Compress}_d : \mathbb{Z}_q \to \mathbb{Z}_{2^d}$ and $\mathrm{Decompress}_d : \mathbb{Z}_{2^d} \to \mathbb{Z}_q$ given by

$$
\mathrm{Compress}_d(x) = \Bigl\lfloor \tfrac{2^d}{q}\, x \Bigr\rceil \bmod 2^d, \qquad \mathrm{Decompress}_d(y) = \Bigl\lfloor \tfrac{q}{2^d}\, y \Bigr\rceil \bmod q .
$$

## Remarks

On polynomials in $R_q = \mathbb{Z}_q[X]/(X^n + 1)$ the maps act coefficientwise: see [compression of a polynomial class](../compress-polynomial.md) and [decompression of a coefficient vector](../decompress-polynomial.md). The values of $\mathrm{Decompress}_1$ are on the page [one-bit decompression](../decompress-one-bit.md).

## Sources

- National Institute of Standards and Technology, "Module-Lattice-Based Key-Encapsulation Mechanism Standard", National Institute of Standards and Technology, 2024.
- Roberto Avanzi et al., "CRYSTALS-Kyber: Algorithm Specifications and Supporting Documentation (version 3.02)", Third-round submission to the NIST post-quantum cryptography standardization process, dated 4 August 2021.

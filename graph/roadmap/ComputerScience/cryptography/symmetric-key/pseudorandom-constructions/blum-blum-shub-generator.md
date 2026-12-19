# Blum–Blum–Shub quadratic residue generator

Blum, Blum and Shub showed that repeatedly squaring modulo a Blum integer and outputting the parity of each iterate gives an unpredictable, hence pseudorandom, bit sequence under the quadratic residuosity assumption.

**Theorem (Blum–Blum–Shub, 1986).** Let $N = pq$ be a Blum integer ($p \equiv q \equiv 3 \pmod 4$ distinct primes) and let $x_0$ be a uniformly random quadratic residue modulo $N$. Define $x_{i+1} = x_i^2 \bmod N$ and output the bits $b_i = \mathrm{lsb}(x_i)$ for $i = 0, \dots, m-1$. If deciding quadratic residuosity modulo Blum integers is hard for probabilistic polynomial-time algorithms (on elements of Jacobi symbol $+1$), then for every polynomial $m$ the sequence $b_0, \dots, b_{m-1}$, revealed in reverse order of generation, is unpredictable by every probabilistic polynomial-time next-bit predictor, and hence computationally indistinguishable from uniformly random bits.

## Expansion

Squaring is a permutation of the quadratic residues modulo a Blum integer, so the iterates are uniform residues. A predictor of the parity of $x_i$ from $x_{i+1}$ yields a distinguisher between residues and non-residues of Jacobi symbol $+1$, because for such an $y$ exactly one of the square roots of $y^2$ that is a residue has the same parity as $y$ precisely when $y$ is a residue. A hybrid argument converts sequence prediction into this parity prediction.

Key unstated prerequisites needed before this node is ready for formalization:

- Blum integers, Jacobi symbols and the quadratic residuosity assumption.
- Squaring as a permutation of quadratic residues modulo a Blum integer.
- Next-bit unpredictability and the hybrid argument.

## Depends on

None.

## Proof depends on

- [An oracle for the RSA half predicate inverts RSA](../../public-key/rsa-cryptosystem/rsa-attacks-and-reductions/rsa-half-predicate-inversion.md)

## Sources

- L. Blum, M. Blum and M. Shub, "A Simple Unpredictable Pseudo-Random Number Generator", SIAM J. Comput. 15(2) (1986), 364–383, [https://doi.org/10.1137/0215025](https://doi.org/10.1137/0215025) (main theorem on unpredictability of the x^2 mod N generator).

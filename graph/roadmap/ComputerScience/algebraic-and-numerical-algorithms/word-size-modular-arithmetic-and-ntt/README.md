# Word-size modular arithmetic and number-theoretic transforms

Reduction and multiplication modulo single-word moduli, and the fast number-theoretic transforms built on them for polynomial multiplication modulo $X^n+1$.

- [Barrett reduction estimates the quotient within two](barrett-reduction.md)
- [Montgomery reduction](montgomery-reduction.md)
- [Modular multiplication by a fixed factor with a precomputed quotient](shoup-precomputed-modular-multiplication.md)
- [Lazy butterfly $(X,Y)\mapsto(X+Y,\,W(X-Y))$ on redundant residues](lazy-gentleman-sande-butterfly.md)
- [Lazy butterfly $(X,Y)\mapsto(X+WY,\,X-WY)$ on redundant residues](lazy-cooley-tukey-butterfly.md)
- [Registers](registers.md)
- [Butterfly](butterfly.md)
- [Registers](registers-2.md)
- [Butterfly](butterfly-2.md)

## Negacyclic transforms

For a power of two $n$, a prime $p$ with $2n\mid p-1$, and an element $\omega$ of order $2n$ in $\mathbb F_p$, the roots of $X^n+1$ are the odd powers of $\omega$. As in [CRT packing of plaintext slots](../../cryptography/public-key/homomorphic-encryption/leveled-packed-fhe-bgv-and-bfv/crt-plaintext-slots.md), evaluation at those roots identifies the negacyclic ring with $n$ copies of the field. A coefficient twist makes these evaluations an ordinary length-$n$ transform. A normalized inverse length-$n$ transform followed by coefficient untwisting recovers the product coefficients.

- [The number-theoretic transform over a prime field](prime-field-ntt.md)
- [Orthogonality of powers of a finite-field root of unity](finite-field-root-orthogonality.md)
- [Inversion of the prime-field number-theoretic transform](prime-field-ntt-inversion.md)
- [The radix-two FFT computes the prime-field transform](radix-two-prime-field-ntt.md)
- [Odd-root evaluation by twisting the coefficients](odd-root-evaluation-by-twisting.md)
- [Recovering coefficients from odd-root evaluations](inverse-odd-root-transform.md)
- [Negacyclic multiplication by two forward transforms and one inverse](negacyclic-product-by-ntt.md)

The [complex FFT correctness theorem](../fast-fourier-transform/fft-correct.md) concerns the same recursion over $\mathbb C$, not over $\mathbb F_p$. The [cost bound](../fast-fourier-transform/fft-time-le.md), in contrast, applies over every commutative ring: at length $2^d$ each call costs at most $8\cdot 2^d\cdot d$ charged operations.

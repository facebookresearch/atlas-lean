# Packed BGV and BFV bootstrapping via linear transforms and digit extraction

The goal is to refresh a ciphertext without changing any of its packed
plaintext slots. For a prime $p$ and integers $e>r\ge1$, the message
modulus is $p^r$. The inner product of a two-component ciphertext
$(c_0,c_1)$ with the key $(1,s)$ is $c_0+c_1s$, using lifts to the
integer polynomial ring modulo the cyclotomic polynomial. The two
schemes use different intermediate moduli and different ways to recover
a coefficient.

- In BGV, Halevi and Shoup switch to $p^e+1$. Their unoptimized decryption
  calculation uses the inner product modulo $p^{e+r}$. Their implementation
  first makes the ciphertext coefficients divisible by $p^{e'}$ for an
  integer $r\le e'<e$ and uses the divided inner product modulo
  $p^{e-e'+r}$. The inverse evaluation map and slot unpacking expose the
  powerful basis coefficients. Repacking and evaluation after digit
  extraction use modulus $p^r$.
- In BFV, called FV by Chen and Han, the switched modulus is $p^e$.
  The digit step removes $e-r$ low digits from each coefficient in the
  slots before division and reconstruction of the polynomial.

## Expansion

- Give a valid bound for the binary BGV congruence with the correction bit at position $e-1$, including the treatment of equality.
- Establish when the BFV digit step recovers the message from the switched ciphertext, specifying the allowed errors and the binary rounding convention.
- Give the ciphertext correctness conditions for both packed refresh procedures, including the change of plaintext modulus between the two linear transforms.
- Bound the depth and remaining noise budget of each complete procedure, distinguishing proven bounds from heuristic parameter estimates.
- State the security reduction and the circular security assumption needed when the same key is reused.

## Depends on

- [Plaintext Ring](../../../privacy-preserving-machine-learning/encrypted-inference/plaintext-ring.md)
- [Plaintext Slots](../../../privacy-preserving-machine-learning/encrypted-inference/plaintext-slots.md)
- [The powerful basis isomorphism for a cyclotomic plaintext ring](powerful-basis-isomorphism.md)
- [Evaluation and its inverse on packed powerful basis coefficients](packed-powerful-basis-evaluation.md)
- [Unpacking and repacking extension slots for digit extraction](extension-slot-unpacking.md)
- [The packed BFV digit removal step](bfv-packed-digit-removal.md)

## Proof depends on

- [Balanced digit blocks in an odd base](balanced-digit-blocks.md)
- [The odd-base decryption congruence for BGV](bgv-odd-base-decryption.md)
- [Slot representatives from a coprime factorization](slot-representatives-from-coprime-factors.md)
- [Frobenius expansion of a linear map on a plaintext slot](slot-frobenius-expansion.md)
- [Chen–Han lifting polynomials for homomorphic digit extraction](chen-han-digit-extraction-polynomials.md)
- [The diagonal method for a plaintext matrix times an encrypted vector](../../../privacy-preserving-machine-learning/encrypted-inference/diagonal-matrix-vector-product.md)
- [Baby-step giant-step evaluation of a one-dimensional linear map](../../../privacy-preserving-machine-learning/encrypted-inference/baby-step-giant-step-diagonal-product.md)
- [Homomorphic addition and multiplication noise invariants in BGV and BFV](bgv-bfv-homomorphic-noise-invariants.md)

## Related topics

- [Bootstrapping gives leveled fully homomorphic encryption](../bootstrapping-constructions/leveled-fhe-from-bootstrapping.md)
- [Fully homomorphic encryption from a circular-secure bootstrappable scheme](../bootstrapping-constructions/fhe-from-circular-security.md)

## Sources

- Shai Halevi and Victor Shoup, "Bootstrapping for HElib", *Journal of Cryptology* 34, article 7 (2021), [DOI 10.1007/s00145-020-09368-7](https://doi.org/10.1007/s00145-020-09368-7), [authors' version of 18 October 2020](https://shoup.net/papers/boot.pdf), §2.1, pp. 3–4; §3.2, pp. 7–8; §§4.1–4.3, pp. 8–13; §§5.1–5.2, pp. 13–15; §5.4, pp. 17–18; §6.1, p. 18.
- Hao Chen and Kyoohyung Han, "Homomorphic Lower Digits Removal and Improved FHE Bootstrapping", *EUROCRYPT 2018*, LNCS 10820, [DOI 10.1007/978-3-319-78381-9_12](https://doi.org/10.1007/978-3-319-78381-9_12), §§4.1–4.3, pp. 326–329.

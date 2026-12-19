# Fixed-point numbers encoded in a modular ring

A fixed-point number with $f$ fractional bits and length $k$ is a rational $\tilde x=\bar x\,2^{-f}$ with $\bar x$ in the [signed range](../signed-range.md) $\mathbb{Z}_{\langle k\rangle}=\{-2^{k-1}+1,\dots,2^{k-1}-1\}$; these rationals form the [fixed-point type](../fixed-point.md) $\mathbb{Q}_{\langle k,f\rangle}$. Catrina and Saxena encode $\bar x$ in a prime field $\mathbb{Z}_q$ with $q>2^k$ by the *field encoding*

$$
\mathrm{fld}(\bar x)=\bar x\bmod q .
$$

For every natural number $q$, $\mathrm{fld}$ is the ring homomorphism $\mathbb{Z}\to\mathbb{Z}_q$ sending an integer to its residue modulo $q$; for $q=0$, $\mathbb{Z}_0=\mathbb{Z}$ and $\mathrm{fld}$ is the identity. SecureML instead stores values in $\mathbb{Z}_{2^\ell}$ in two's complement.

## Related topics

- [Fixed-point ring encoding: the encoding is injective](../fld-inj-on.md)
- [Fixed-point ring encoding: results in range are recovered](../recover-of-mem.md)
- [Fixed-point ring encoding: recovery needs the range condition](../recover-mul-counterexample.md)
- [Fixed-point ring encoding: the fixed-point type samples an interval](../fixed-point-samples-icc.md)
- [Fixed-point ring encoding: the truncation error](../trunc-error.md)
- [Fixed-point ring encoding: truncating a product](../mul-trunc-error.md)
- [Fixed-point ring encoding: a truncated product can overflow](../trunc-mul-overflow-example.md)
- [Fixed-point ring encoding: SecureML's truncation rounds toward zero](../secure-ml-trunc-neg.md)

## Expansion

A definition. Truncation of secret-shared values is treated by [local share truncation](local-share-truncation.md), [probabilistic truncation](probabilistic-truncation-protocol.md) and [exact truncation with a correction term](exact-share-truncation-correction.md).

## Sources

- Octavian Catrina, Amitabh Saxena, "Secure Computation with Fixed-Point Numbers", Financial Cryptography and Data Security 2010, LNCS 6052, DOI 10.1007/978-3-642-14577-3_6, [conference copy](https://ifca.ai/pub/fc10/31_47.pdf), §2.2.
- Payman Mohassel, Yupeng Zhang, "SecureML: A System for Scalable Privacy-Preserving Machine Learning", IEEE Symposium on Security and Privacy 2017, DOI 10.1109/SP.2017.12, [conference copy](https://www.ieee-security.org/TC/SP2017/papers/466.pdf), §IV-A ("Arithmetic Operations on Shared Decimal Numbers", PDF p. 7).

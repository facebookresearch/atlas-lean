# Fixed-point ring encoding: SecureML's truncation rounds toward zero

Let $z < 0$ with
$-2^\ell \le 2z$, stored in $\mathbb{Z}_{2^\ell}$ as $2^\ell - |z|$: its two's-complement reading
`toSigned` is $z$. Its truncation by $\ell_D$ bits,
$(2^\ell - \lfloor |z| / 2^{\ell_D} \rfloor) \bmod 2^\ell$, reads as `Int.tdiv z (2 ^ ℓD)`, the
quotient $z / 2^{\ell_D}$ rounded toward zero. The arithmetic right shift `BitVec.sshiftRight` of
the stored $\ell$-bit word by $\ell_D$ bits reads as `z >>> ℓD`, the quotient rounded down, and
the truncation exceeds it by $1$ unless $2^{\ell_D}$ divides $z$.

## Sources

- Mohassel and Zhang, *SecureML: A System for Scalable Privacy-Preserving Machine Learning*, §IV-A, for the storage $2^\ell - |z|$ of a negative $z$ and its truncation $2^\ell - \lfloor |z| / 2^{\ell_D} \rfloor$; the comparisons with rounding toward zero and with the arithmetic right shift are not in the source.

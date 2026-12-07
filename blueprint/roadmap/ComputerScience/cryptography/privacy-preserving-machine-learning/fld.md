# Fixed-point ring encoding: the encoding map

For `q : ℕ`, the ring homomorphism
`ℤ →+* ZMod q` sending an integer $\bar x$ to its residue $\bar x \bmod q$. For $q = 0$,
`ZMod 0` is `ℤ` and the residue is $\bar x$ itself.

## Sources

- Catrina and Saxena, *Secure Computation with Fixed-Point Numbers*, §2.2, which defines it on $\mathbb{Z}_{\langle k\rangle}$ for a prime $q > 2^k$.

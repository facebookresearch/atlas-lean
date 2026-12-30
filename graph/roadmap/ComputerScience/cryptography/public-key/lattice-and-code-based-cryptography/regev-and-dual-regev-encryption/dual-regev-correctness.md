# Correctness of dual-Regev encryption

Let $q=2^w$ with $w\ge 1$ and $n,m\in\mathbb N$ (with empty sums interpreted as $0$ when $n = 0$ or $m = 0$), and take $A\in\mathbb Z_q^{m\times n}$, $e,x\in\mathbb Z^m$, $s\in\mathbb Z_q^n$, $x_0\in\mathbb Z$ and $\mu\in\{0,1\}$. For the key with $u=A^{\mathsf T}e$ and ciphertext with $b=As+x$ and $c_0=\langle u,s\rangle+x_0+\mu 2^{w-1}$ (integer entries reduced modulo $q$), the decryption residual is

$$
c_0 - \langle e, b \rangle \equiv \mu\, 2^{w-1} + x_0 - \langle e, x \rangle \pmod q .
$$

If $\|e\|_\infty \le \beta$ and all error coordinates satisfy $|x_i|, |x_0| \le \eta$, the noise has absolute value at most $m \beta \eta + \eta$, so one-bit coefficient compression of the residual recovers $\mu$ when $4(m\beta\eta + \eta) < q$; for binary secrets this is $4(m\eta + \eta) < q$.

## Expansion

Statement prerequisites:

- [Dual-Regev public-key encryption](dual-regev-encryption.md)

Proof prerequisites:

- [Half-modulus encoding of a bit tolerates errors below $q/4$](../lattice-trapdoors/half-modulus-bit-decoding.md)

## Sources

- Craig Gentry, Chris Peikert and Vinod Vaikuntanathan, "Trapdoors for Hard Lattices and New Cryptographic Constructions", Proceedings of the 40th Annual ACM Symposium on Theory of Computing, 2008.
- Chris Peikert, "A Decade of Lattice Cryptography", Foundations and Trends in Theoretical Computer Science, 2016.

The sources assume positive dimensions $n, m \ge 1$; the zero-dimension cases are derived here.

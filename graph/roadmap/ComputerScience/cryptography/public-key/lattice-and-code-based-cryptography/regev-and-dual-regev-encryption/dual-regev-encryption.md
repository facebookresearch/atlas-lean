# Dual-Regev public-key encryption

Let $q = 2^w$ and $n, m \ge 1$. In the *dual-Regev* scheme, key generation draws a uniform $A \in \mathbb{Z}_q^{m \times n}$ and a short secret $e \in \{0,1\}^m$, and publishes $(A, u)$ with syndrome $u^{\mathsf T} = e^{\mathsf T} A$; the secret key is $e$. To encrypt a bit $\mu$, draw a uniform $s \in \mathbb{Z}_q^n$ and small integer errors $x \in \mathbb{Z}^m$, $x_0 \in \mathbb{Z}$, and output

$$
(b, c_0) = \bigl(A s + x,\; \langle u, s \rangle + x_0 + \mu\, 2^{w-1}\bigr).
$$

Decryption rounds $c_0 - \langle e, b \rangle$ to the nearest multiple of $2^{w-1}$.

## Remarks

The source's claims beyond the statement above.

> More specifically, in the dual system, the secret key is a vector $e$ distributed according to $D_{\mathbb{Z}^m,r}$, and the corresponding public key is its syndrome $u = f_A(e) \in \mathbb{Z}_q^n$. […] Identities are hashed to syndromes in $\mathbb{Z}_q^n$, with the assurance that every such syndrome is a well-defined public key for the dual scheme. Furthermore, a trapdoor for $A$ allows a trusted authority to efficiently sample a secret key $e$ corresponding to any syndrome $u$, under the same distribution as in the dual cryptosystem.

— Gentry, Peikert and Vaikuntanathan, full version "How to Use a Short Basis: Trapdoors for Hard Lattices and New Cryptographic Constructions" (25 August 2008; Cryptology ePrint Archive, Paper 2007/432), Section 7, introduction.

> IBEExtract$(A, T, \mathrm{id})$: if the pair $(\mathrm{id}, e)$ is in local storage (from a prior query on $\mathrm{id}$), then return $e$. Otherwise, let $u = H(\mathrm{id})$ and choose a decryption key $e \leftarrow f_A^{-1}(u)$ using the preimage sampler with trapdoor $T$. Store $(\mathrm{id}, e)$ locally and return $e$.

— Gentry, Peikert and Vaikuntanathan, same full version, Section 7.2.

## Expansion

Statement prerequisites:

- [Learning with errors](../../hardness-assumptions/learning-with-errors.md)
- [Half-modulus encoding of a bit tolerates errors below $q/4$](../lattice-trapdoors/half-modulus-bit-decoding.md)

## Sources

- Craig Gentry, Chris Peikert and Vinod Vaikuntanathan, "Trapdoors for Hard Lattices and New Cryptographic Constructions", Proceedings of the 40th Annual ACM Symposium on Theory of Computing, 2008.
- Chris Peikert, "A Decade of Lattice Cryptography", Foundations and Trends in Theoretical Computer Science, 2016.

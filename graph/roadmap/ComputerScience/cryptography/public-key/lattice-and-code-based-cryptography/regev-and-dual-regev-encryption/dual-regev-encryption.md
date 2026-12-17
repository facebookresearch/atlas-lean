# Dual-Regev public-key encryption

Let $q = 2^w$ and $n, m \ge 1$. In the *dual-Regev* scheme, key generation draws a uniform $A \in \mathbb{Z}_q^{m \times n}$ and a short secret $e \in \{0,1\}^m$, and publishes $(A, u)$ with syndrome $u^{\mathsf T} = e^{\mathsf T} A$; the secret key is $e$. To encrypt a bit $\mu$, draw a uniform $s \in \mathbb{Z}_q^n$ and small integer errors $x \in \mathbb{Z}^m$, $x_0 \in \mathbb{Z}$, and output

$$
(b, c_0) = \bigl(A s + x,\; \langle u, s \rangle + x_0 + \mu\, 2^{w-1}\bigr).
$$

Decryption rounds $c_0 - \langle e, b \rangle$ to the nearest multiple of $2^{w-1}$.

## Remarks

The source's claims beyond the statement above. Gentry, Peikert and Vaikuntanathan, full version "How to Use a Short Basis: Trapdoors for Hard Lattices and New Cryptographic Constructions" (25 August 2008; Cryptology ePrint Archive, Paper 2007/432), Section 7, introduction: in the dual system a vector $e$ drawn from $D_{\mathbb{Z}^m,r}$ serves as the secret key, and its syndrome $u = f_A(e) \in \mathbb{Z}_q^n$ as the public key. For identity-based encryption, each identity is hashed to a syndrome in $\mathbb{Z}_q^n$, and every such syndrome is a valid public key of the dual scheme; a trapdoor for $A$ lets a trusted authority efficiently sample, for any syndrome $u$, a matching secret key $e$ distributed exactly as secret keys are in the dual cryptosystem.

In Section 7.2 of the same version, IBEExtract$(A, T, \mathrm{id})$ returns the stored $e$ when $(\mathrm{id}, e)$ was kept from an earlier query on $\mathrm{id}$. Otherwise it sets $u = H(\mathrm{id})$, draws a decryption key $e \leftarrow f_A^{-1}(u)$ with the preimage sampler and the trapdoor $T$, stores $(\mathrm{id}, e)$, and returns $e$.

## Expansion

Statement prerequisites:

- [Learning with errors](../../hardness-assumptions/learning-with-errors.md)
- [Half-modulus encoding of a bit tolerates errors below $q/4$](../lattice-trapdoors/half-modulus-bit-decoding.md)

## Sources

- Craig Gentry, Chris Peikert and Vinod Vaikuntanathan, "Trapdoors for Hard Lattices and New Cryptographic Constructions", Proceedings of the 40th Annual ACM Symposium on Theory of Computing, 2008.
- Chris Peikert, "A Decade of Lattice Cryptography", Foundations and Trends in Theoretical Computer Science, 2016.

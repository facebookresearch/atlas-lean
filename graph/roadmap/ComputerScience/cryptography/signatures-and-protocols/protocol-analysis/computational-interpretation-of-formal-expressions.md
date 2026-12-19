# Computational interpretation of formal expressions

Let $\Pi = (\mathcal K, \mathcal E, \mathcal D)$ be an [encryption scheme](encryption-schemes-with-a-security-parameter.md) and $\eta$ a security parameter. To each [formal expression](formal-expressions-and-encryption-cycles.md) $M$ corresponds the distribution $[\![M]\!]_{\Pi[\eta]}$ on strings of the output of the following randomized procedure. First, for each key symbol $K \in \mathrm{Keys}(M)$, draw a key $\tau(K) \leftarrow \mathcal K(\eta)$, independently for distinct symbols. Then output $\mathrm{Convert}(M)$, computed by recursion on $M$:

- a key $K$ gives $\langle \tau(K), \text{"key"} \rangle$;
- a bit $b$ gives $\langle b, \text{"bool"} \rangle$, with $b$ written as a string;
- a pair $(M_1, M_2)$ gives $\langle \mathrm{Convert}(M_1), \mathrm{Convert}(M_2), \text{"pair"} \rangle$;
- an encryption $\{M_1\}_K$ gives $\langle y, \text{"ciphertext"} \rangle$, where $x \leftarrow \mathrm{Convert}(M_1)$ and $y \leftarrow \mathcal E_{\tau(K)}(x)$.

Here $\langle x_1, \dots, x_k \rangle$ is a fixed ordinary encoding of a tuple of strings and type tags as one string, and every sampling step, every encryption included, uses fresh independent coins. The family $[\![M]\!]_\Pi = \{[\![M]\!]_{\Pi[\eta]}\}_\eta$ is the *ensemble* of $M$.

## Depends on

- [Formal expressions and encryption cycles](formal-expressions-and-encryption-cycles.md)
- [Symmetric encryption schemes with a security parameter](encryption-schemes-with-a-security-parameter.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. The type tags rule out ambiguities between the images of keys, bits, pairs and ciphertexts (Section 5.1, p. 19). When $\mathrm{Convert}$ encrypts strings outside $\mathrm{Plaintext}$, expressions that are not equivalent can receive identical ensembles, so the converse of [formal equivalence implies computational indistinguishability](formal-equivalence-implies-computational-indistinguishability.md) fails in general (Section 5.2, p. 27).

## Sources

- M. Abadi and P. Rogaway, "Reconciling two views of cryptography (the computational soundness of formal encryption)", draft of the full paper dated 25 July 2000, <https://web.cs.ucdavis.edu/~rogaway/papers/equiv.pdf>: Section 5.1, pp. 18–19, and Figure 1, p. 19.
- M. Abadi and P. Rogaway, "Reconciling two views of cryptography (the computational soundness of formal encryption)", *Journal of Cryptology* 15(2):103–127, 2002 (not read; unverified).

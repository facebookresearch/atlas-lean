# Computational interpretation of patterns

Let $\Pi = (\mathcal K, \mathcal E, \mathcal D)$ be an [encryption scheme](encryption-schemes-with-a-security-parameter.md) and $\eta$ a security parameter. The [computational interpretation of formal expressions](computational-interpretation-of-formal-expressions.md) extends to [patterns](patterns-and-equivalence-of-formal-expressions.md) $P$ as follows. Besides the keys $\tau(K) \leftarrow \mathcal K(\eta)$ for $K \in \mathrm{Keys}(P)$, the procedure draws one more key $\tau(K_0) \leftarrow \mathcal K(\eta)$, independently, for a new symbol $K_0$ that serves no other purpose. $\mathrm{Convert}$ treats keys, bits, pairs and encryptions as for expressions, and each occurrence of $\Box$ gives $\langle y, \text{"ciphertext"} \rangle$ with $y \leftarrow \mathcal E_{\tau(K_0)}(0)$, a fresh encryption of the fixed plaintext $0$ under $\tau(K_0)$. The output's distribution is $[\![P]\!]_{\Pi[\eta]}$, and $[\![P]\!]_\Pi = \{[\![P]\!]_{\Pi[\eta]}\}_\eta$.

## Depends on

- [Patterns and equivalence of formal expressions](patterns-and-equivalence-of-formal-expressions.md)
- [Computational interpretation of formal expressions](computational-interpretation-of-formal-expressions.md)
- [Symmetric encryption schemes with a security parameter](encryption-schemes-with-a-security-parameter.md)

## Proof depends on

None.

## Sources

- M. Abadi and P. Rogaway, "Reconciling two views of cryptography (the computational soundness of formal encryption)", draft of the full paper dated 25 July 2000, <https://web.cs.ucdavis.edu/~rogaway/papers/equiv.pdf>: Section 5.2, proof of Theorem 1, the paragraph defining the ensembles of the hybrid patterns, p. 23.
- M. Abadi and P. Rogaway, "Reconciling two views of cryptography (the computational soundness of formal encryption)", *Journal of Cryptology* 15(2):103–127, 2002 (not read; unverified).

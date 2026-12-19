# Formal equivalence implies computational indistinguishability

**Theorem (Abadi and Rogaway).** Let $M$ and $N$ be acyclic [formal expressions](formal-expressions-and-encryption-cycles.md) and let $\Pi$ be a [type-0 secure](type-0-security-of-encryption-schemes.md) encryption scheme. If $M \cong N$, that is, $M$ and $N$ are [equivalent up to renaming of keys](patterns-and-equivalence-of-formal-expressions.md), then their [ensembles](computational-interpretation-of-formal-expressions.md) are computationally indistinguishable, $[\![M]\!]_\Pi \approx [\![N]\!]_\Pi$: for every probabilistic polynomial-time adversary $A$, which receives $\eta$ and a string and outputs a bit, the function

$$\varepsilon(\eta) = \Pr\left[x \leftarrow [\![M]\!]_{\Pi[\eta]} : A(\eta, x) = 1\right] - \Pr\left[x \leftarrow [\![N]\!]_{\Pi[\eta]} : A(\eta, x) = 1\right]$$

is negligible: for every real $c > 0$ there is $\eta_c$ such that $\varepsilon(\eta) \le \eta^{-c}$ for all $\eta \ge \eta_c$. The difference is signed, with no absolute value, and both $M$ and $N$ must be acyclic.

## Depends on

- [Formal expressions and encryption cycles](formal-expressions-and-encryption-cycles.md)
- [Patterns and equivalence of formal expressions](patterns-and-equivalence-of-formal-expressions.md)
- [Type-0 security of encryption schemes](type-0-security-of-encryption-schemes.md)
- [Computational interpretation of formal expressions](computational-interpretation-of-formal-expressions.md)
- [Computational indistinguishability of distribution ensembles](../../security-games/computational-indistinguishability-of-ensembles/computational-indistinguishability-of-ensembles.md) (stated there with the absolute value of the difference)
- [Negligible functions](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/negligible.md) (stated there for rational values and natural exponents)

## Proof depends on

- [Entailment between formal expressions](entailment-between-formal-expressions.md) (the keys that can and cannot be obtained from $M$ and $N$)
- [Computational interpretation of patterns](computational-interpretation-of-patterns.md) (the ensembles of the hybrid patterns)
- [Hybrid argument, adjacent-index form](../../security-games/games-and-advantages/exists-advantage-div-le-advantage.md) (choosing two adjacent hybrids among the $m + n$ steps)

## Remarks

The source's claims beyond the statement above. The proof (Section 5.2, pp. 20–27) is a hybrid argument. Acyclicity lets the keys that cannot be obtained from $M$ be renamed $K_1, \dots, K_m$ so that $K_I$ encrypts $K_i$ in $M$ only if $I \ge i$, and likewise $K_1, \dots, K_n$ for $N$, with the keys that can be obtained renamed $J_1, \dots, J_\mu$ in both. For the renamed expressions, the patterns $M_i = p(M, \{J_1, \dots, J_\mu, K_1, \dots, K_i\})$ for $0 \le i \le m$ and $N_j$ for $0 \le j \le n$, defined in the same way, form a chain from $M$ through the common pattern $M_0 = N_0$ to $N$. An adversary separating $[\![M]\!]_\Pi$ from $[\![N]\!]_\Pi$ separates two adjacent links of this chain with at least a $1/(m + n)$ share of its advantage, and Figure 2 (p. 25) turns it into an adversary that breaks type-0 security. From the proof the source extracts a concrete form (p. 27): for acyclic $M \cong N$ with $m$ and $n$ keys respectively, where $m, n \ge 1$, an adversary with advantage $\epsilon$ against $[\![M]\!]_{\Pi[\eta]}$ and $[\![N]\!]_{\Pi[\eta]}$ yields an adversary with type-0 advantage at least $\epsilon/(m + n)$, making at most $\max\{m, n\}$ oracle queries, with stated bounds on query lengths and running time. Section 5.2 (p. 20) notes that $\{0\}_K \cong \{K\}_K$ while the theorem says nothing about these two, $\{K\}_K$ being cyclic.

## Sources

- M. Abadi and P. Rogaway, "Reconciling two views of cryptography (the computational soundness of formal encryption)", draft of the full paper dated 25 July 2000, <https://web.cs.ucdavis.edu/~rogaway/papers/equiv.pdf>: Section 5.2, Theorem 1, p. 20, and its proof, pp. 20–27 (Figure 2, p. 25); the concrete-security form and the remark on the converse, p. 27; Section 4.1, p. 12 (negligible functions and indistinguishable ensembles).
- M. Abadi and P. Rogaway, "Reconciling two views of cryptography (the computational soundness of formal encryption)", *Journal of Cryptology* 15(2):103–127, 2002 (not read; unverified).

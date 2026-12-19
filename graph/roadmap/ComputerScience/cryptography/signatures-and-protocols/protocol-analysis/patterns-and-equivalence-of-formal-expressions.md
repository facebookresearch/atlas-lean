# Patterns and equivalence of formal expressions

*Patterns* extend [formal expressions](formal-expressions-and-encryption-cycles.md) by a symbol $\Box$ for a ciphertext that cannot be decrypted:

$$P, Q ::= K \mid i \mid (P, Q) \mid \{P\}_K \mid \Box \qquad (K \in \mathrm{Keys},\ i \in \mathrm{Bool}).$$

For a set $T$ of keys and an expression $M$, the pattern $p(M, T)$ is defined by recursion on $M$:

$$p(K, T) = K, \qquad p(i, T) = i, \qquad p((M, N), T) = (p(M, T), p(N, T)),$$

and $p(\{M\}_K, T) = \{p(M, T)\}_K$ if $K \in T$, while $p(\{M\}_K, T) = \Box$ if $K \notin T$. The *pattern* of $M$ is

$$\mathrm{pattern}(M) = p(M, \{K \in \mathrm{Keys} \mid M \vdash K\}),$$

where $\vdash$ is [entailment](entailment-between-formal-expressions.md): every encryption under a key that cannot be obtained from $M$ is replaced by $\Box$, together with everything inside it. Two expressions are *equivalent*, $M \equiv N$, if $\mathrm{pattern}(M) = \mathrm{pattern}(N)$. They are *equivalent up to renaming*, $M \cong N$, if there is a bijection $\sigma$ of $\mathrm{Keys}$ onto itself such that $M \equiv N\sigma$, where $N\sigma$ is obtained from $N$ by replacing each key symbol $K$, also where it is the key of an encryption, by $\sigma(K)$.

## Depends on

- [Formal expressions and encryption cycles](formal-expressions-and-encryption-cycles.md)
- [Entailment between formal expressions](entailment-between-formal-expressions.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Section 3.2 (p. 9) computes $\mathrm{pattern}((\{\{K_1\}_{K_2}\}_{K_3}, K_3)) = (\{\Box\}_{K_3}, K_3)$, so that this expression is equivalent to $(\{\{0\}_{K_1}\}_{K_3}, K_3)$, and notes that $(\{0\}_K, K)$ and $(\{0\}_{K'}, K')$ are equivalent up to renaming but not equivalent. Section 3.3 (pp. 10–11) lists further examples: $\{0\}_K \cong \{1\}_K$; $(K, \{0\}_K) \not\cong (K, \{1\}_K)$; $K \cong K'$ but $K \not\equiv K'$ for distinct keys; $\{0\}_K \cong \{K\}_K$ although $\{K\}_K$ is cyclic; and equivalences that ignore the size of a plaintext, repetitions of a plaintext under one key, and whether two ciphertexts use the same key, such as $(\{0\}_K, \{0\}_K) \cong (\{0\}_K, \{1\}_K)$ and $(\{0\}_K, \{1\}_K) \cong (\{0\}_K, \{1\}_{K'})$.

## Sources

- M. Abadi and P. Rogaway, "Reconciling two views of cryptography (the computational soundness of formal encryption)", draft of the full paper dated 25 July 2000, <https://web.cs.ucdavis.edu/~rogaway/papers/equiv.pdf>: Section 3.2, pp. 8–9 (patterns, the function $p$, $\mathrm{pattern}$, $\equiv$, $\cong$ and the examples); Section 3.3, pp. 10–11 (examples).
- M. Abadi and P. Rogaway, "Reconciling two views of cryptography (the computational soundness of formal encryption)", *Journal of Cryptology* 15(2):103–127, 2002 (not read; unverified).

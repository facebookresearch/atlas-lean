# Entailment between formal expressions

The *entailment* relation $M \vdash N$ between [formal expressions](formal-expressions-and-encryption-cycles.md) $M$ and $N$ is the least relation such that, for all expressions $M, N, N_1, N_2$ and every key $K$:

- $M \vdash 0$, $M \vdash 1$ and $M \vdash M$;
- if $M \vdash N_1$ and $M \vdash N_2$, then $M \vdash (N_1, N_2)$;
- if $M \vdash (N_1, N_2)$, then $M \vdash N_1$ and $M \vdash N_2$;
- if $M \vdash N$ and $M \vdash K$, then $M \vdash \{N\}_K$;
- if $M \vdash \{N\}_K$ and $M \vdash K$, then $M \vdash N$.

The relation models what an attacker who knows no key in advance can compute from $M$.

## Depends on

- [Formal expressions and encryption cycles](formal-expressions-and-encryption-cycles.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. For $M = (\{\{K_1\}_{K_2}\}_{K_3}, K_3)$ one has $M \vdash K_3$ and $M \vdash \{K_1\}_{K_2}$ but not $M \vdash K_1$; and obtaining $N$ from $M$ with prior knowledge of a key $K$ amounts to $(M, K) \vdash N$ (Section 3.2, p. 8).

Other pages state related notions: [Dolev–Yao terms and intruder deduction](../../../computer-security/symbolic-protocol-analysis/dolev-yao-terms-and-deduction.md) defines deducibility from a set of terms for a signature that also has asymmetric encryption and public keys.

## Sources

- M. Abadi and P. Rogaway, "Reconciling two views of cryptography (the computational soundness of formal encryption)", draft of the full paper dated 25 July 2000, <https://web.cs.ucdavis.edu/~rogaway/papers/equiv.pdf>: Section 3.2, p. 8 (the definition of $M \vdash N$ and its examples).
- M. Abadi and P. Rogaway, "Reconciling two views of cryptography (the computational soundness of formal encryption)", *Journal of Cryptology* 15(2):103–127, 2002 (not read; unverified).

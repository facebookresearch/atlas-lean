# KOS linear-combination consistency check for active OT extension

Adding a universal $\mathbb{F}_{2^\kappa}$-linear consistency check to IKNP OT extension ensures that any malicious receiver inconsistent on a subset $S$ of columns passes only by guessing the $|S|$ bits of $\Delta_S$, succeeding with probability at most $2^{-|S|} + 2^{-\kappa}$.

In KOS active OT extension producing $m' = m + \kappa + s$ correlated OTs from $\kappa$ base OTs (computational security parameter $\kappa \ge 1$, statistical parameter $s \ge 1$), the sender holds global key $\Delta \in \{0, 1\}^\kappa$, and a potentially malicious receiver sends matrix $U \in \{0, 1\}^{m' \times \kappa}$ whose $i$-th column in honest execution equals $t^i \oplus r$ for one shared choice vector $r \in \{0, 1\}^{m'}$. A malicious receiver may send column-dependent choices $r^{(i)} = u^i \oplus t^i$, attempting a selective-failure attack to learn bits of $\Delta$. In the *Keller–Orsini–Scholl (KOS) consistency check*, after $U$ is sent, the parties sample uniform random coefficients $\chi_1, \dots, \chi_{m'} \leftarrow \mathbb{F}_{2^\kappa}$; the receiver computes $x = \sum_{j=1}^{m'} r_j \cdot \chi_j \in \mathbb{F}_{2^\kappa}$ and $t = \sum_{j=1}^{m'} t_j \cdot \chi_j \in \mathbb{F}_{2^\kappa}$, sends $(x, t)$, and the sender checks

$$
\sum_{j=1}^{m'} q_j \cdot \chi_j = t + x \cdot \Delta \quad \text{in } \mathbb{F}_{2^\kappa},
$$

where $q_j$ is the $j$-th row of the sender's matrix $Q$.

**Lemma (Keller–Orsini–Scholl).** Let $S \subseteq \{1, \dots, \kappa\}$ be the set of columns $i$ on which the receiver's submitted vector $r^{(i)} = u^i \oplus t^i$ differs from the receiver's committed reference choice vector $r$. For uniform $\chi \leftarrow \mathbb{F}_{2^\kappa}^{m'}$, the adversary passes the check with probability at most $2^{-|S|} + 2^{-\kappa}$ (where passing reveals at most the $|S|$ bits of $\Delta$ indexed by $S$, which is subsequently absorbed by the leakage-tolerant correlation-robust hash function in the final OT derivation rather than by the padding rows).

## Proof sketch

Write each column discrepancy as $e^{(i)} = r^{(i)} \oplus r \in \mathbb{F}_2^{m'}$, so $e^{(i)} \ne 0$ precisely for $i \in S$. Computing $q = \sum_{j=1}^{m'} q_j \chi_j$ in $\mathbb{F}_{2^\kappa}$ expands componentwise to

$$
q = t + x \cdot \Delta + \sum_{i \in S} \Delta_i \left(\sum_{j=1}^{m'} e_j^{(i)} \chi_j\right) \mathbf{e}_i
$$

(up to the basis embedding of $\mathbb{F}_2^\kappa$ into $\mathbb{F}_{2^\kappa}$). Except with field collision probability at most $2^{-\kappa}$, the linear combinations $\sum_{j=1}^{m'} e_j^{(i)} \chi_j$ for $i \in S$ span a subspace that isolates the $|S|$ unknown bits $\{\Delta_i\}_{i \in S}$: cancelling the discrepancy term in $(x, t)$ forces the receiver to guess those $|S|$ independent uniform bits of $\Delta$, succeeding with probability at most $2^{-|S|}$.

## Depends on

- [IKNP oblivious-transfer extension](iknp-ot-extension.md)
- [Ideal 1-out-of-2, batched and 1-out-of-4 oblivious transfer](oblivious-transfer-functionalities.md)
- [Security with abort against malicious adversaries](../security-with-abort-against-malicious.md)

## Proof depends on

- [IKNP oblivious-transfer extension](iknp-ot-extension.md)
- [Ideal 1-out-of-2, batched and 1-out-of-4 oblivious transfer](oblivious-transfer-functionalities.md)

## Sources

- M. Keller, E. Orsini, and P. Scholl, "Actively Secure OT Extension with Optimal Overhead", *CRYPTO 2015*, LNCS 9215, Section 3 ([DOI 10.1007/978-3-662-47989-6_35](https://doi.org/10.1007/978-3-662-47989-6_35)).

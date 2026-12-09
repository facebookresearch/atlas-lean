# Soundness of chunked lookup-table range checks

Decomposing a field element $x = \sum_{j=0}^{c-1} B^j \ell_j$ in base $B \ge 2$ and certifying every chunk $\ell_j \in \{0, \dots, B - 1\}$ via a sound lookup argument (Plookup, LogUp, or Lasso) enforces $x \in [0, B^c)$ soundly whenever $B^c \le p$.

Let $p$ be a prime, $B \ge 2$ a chunk base (e.g., $B = 2^8$ or $B = 2^{16}$), and $c \ge 1$ an integer satisfying $B^c \le p$. Let $T_B = (0, 1, \dots, B - 1) \in \mathbb{F}_p^B$ be the fixed table of canonical base-$B$ digits. Consider the chunked lookup range-check gadget on input $x \in \mathbb{F}_p$ and witness chunks $(\ell_0, \dots, \ell_{c-1}) \in \mathbb{F}_p^c$:

$$
x = \sum_{j=0}^{c-1} B^j \ell_j \quad (\text{in } \mathbb{F}_p), \qquad \ell_j \in T_B \quad (0 \le j < c),
$$

where the membership predicates $\ell_j \in T_B$ are enforced by a sound lookup argument (Plookup, LogUp with $p > n_{\mathrm{lookups}}$, or Lasso).

**Theorem.** Assuming $B^c \le p$ and soundness of the underlying lookup check, the chunked lookup range check is complete, sound, and strongly witness-deterministic for the range predicate $x \in \{0, 1, \dots, B^c - 1\} \bmod p$. This replaces $k = c \log_2 B$ binary witness wires and booleanity constraints with $c$ base-$B$ limb wires plus the amortized lookup-argument overhead. When $B^c > p$, wraparound collisions occur identically to binary decomposition ($0$ and $p$ both admit valid chunk vectors).

## Proof sketch

Lookup soundness guarantees that each $\ell_j$ equals the $\mathbb{F}_p$-image of a unique integer $\hat{\ell}_j \in \{0, \dots, B - 1\}$. Over $\mathbb{Z}$, the base-$B$ expansion $(\hat{\ell}_0, \dots, \hat{\ell}_{c-1}) \mapsto \sum_{j=0}^{c-1} B^j \hat{\ell}_j$ is a bijection onto $\{0, \dots, B^c - 1\}$. Since $B^c \le p$, reduction modulo $p$ is injective on $\{0, \dots, B^c - 1\}$, establishing completeness, soundness, and uniqueness of the witness tuple.

## Depends on

- [Soundness of the Plookup sorted-difference lookup argument](plookup-lookup-argument-soundness.md)
- [LogUp logarithmic-derivative lookup argument and characteristic overflow](logup-logarithmic-derivative-lookup-soundness.md)
- [Lasso: lookup arguments into huge decomposable tables](../../offline-memory-checking-and-lasso/lasso-lookup.md)
- [Sum-check range proof via a vanishing product](../../lattice-based-folding-schemes/sumcheck-range-check.md)
- [Soundness and completeness of the k-bit decomposition range-check gadget](soundness-of-bit-decomposition-range-check.md)

## Proof depends on

- [Soundness of the Plookup sorted-difference lookup argument](plookup-lookup-argument-soundness.md)
- [LogUp logarithmic-derivative lookup argument and characteristic overflow](logup-logarithmic-derivative-lookup-soundness.md)
- [Lasso: lookup arguments into huge decomposable tables](../../offline-memory-checking-and-lasso/lasso-lookup.md)
- [Soundness and completeness of the k-bit decomposition range-check gadget](soundness-of-bit-decomposition-range-check.md)

## Sources

- S. Setty, J. Thaler, and R. Wahby, "Unlocking the Lookup Singularity with Lasso", *EUROCRYPT 2024*, LNCS 14656, Springer, 2024, Sections 1 and 5 ([DOI 10.1007/978-3-031-58751-1_7](https://doi.org/10.1007/978-3-031-58751-1_7)).
- A. Zapico et al., "Caulk: Lookup Arguments in Sublinear Time", *ACM CCS 2022*, ACM, 2022, Section 1 ([DOI 10.1145/3548606.3560646](https://doi.org/10.1145/3548606.3560646)).

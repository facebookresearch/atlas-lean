# Consistent-$k$-Paths with unit rewards

For a function $\kappa$ on the natural numbers,
the decision problem that accepts a bitstring exactly when it decodes, under the canonical
bitstring encoding, to a unit-reward instance $(n, L, \theta)$ whose instance (every reward set to
$1$) is well formed and is a yes-instance of Consistent-$\kappa$-Paths: every triple
$(u, v, \delta)$ of $L$ has $u < v < n$, no pair $(u, v)$ repeats, and some sublist of $L$ with at
least $\theta$ entries has a $\kappa(n)$-consistent graph. Bitstrings that decode to no
unit-reward instance are rejected.

## Sources

- G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford, "Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for Molecular Biology 8 (2013), 8, section "NP-Hardness of Consistent-k-Paths", Corollary 1.

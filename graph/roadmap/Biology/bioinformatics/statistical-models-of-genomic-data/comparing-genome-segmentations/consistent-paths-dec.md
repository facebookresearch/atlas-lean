# The Consistent-$k$-Paths decision problem

For a function $\kappa$ on the natural numbers,
the decision problem that accepts a bitstring exactly when it decodes, under the canonical
bitstring encoding, to an instance $(n, L, \theta)$ that is well formed (every quadruple
$(u, v, \delta, \rho)$ of $L$ has $u < v < n$ and $\rho > 0$, with no repeated pair $(u, v)$) and
is a yes-instance (some sublist of $L$ of total reward at least $\theta$ has a
$\kappa(n)$-consistent graph); bitstrings that decode to no instance are rejected.

## Sources

- G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford, "Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for Molecular Biology 8 (2013), 8, section "Problem definition", Problem 1, Definitions 1 and 2, and section "NP-Hardness of Consistent-k-Paths", Theorem 1.

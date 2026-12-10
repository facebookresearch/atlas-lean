# Bounded CNP-transformation problem

For a cost function $f$ and a polynomial $p$ with
natural-number coefficients, the decision problem that accepts a bitstring $x$ exactly when $x$
decodes, under the canonical bitstring encoding (natural numbers in binary), to a triple
$(u, v, k)$ that is a $p$-bounded instance without null positions (`IsBoundedInstance`) and such
that $d_f(u, v) \le k$, where $u$ and $v$ are read as copy-number profiles of dimension
$n = |u|$ (entry $i$ of a list at position $i$, and $0$ past its end, which a bounded instance
never uses). Bitstrings that do not decode to such a triple are rejected. It is the
CNP-transformation problem (given $u$, $v$ and $k$, is $d_f(u, v) \le k$?) restricted to
instances without null positions whose copy numbers are at most $p(n)$.

## Sources

- G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, section "Minimum cost transformations" (the CNP-transformation problem) and Theorem 1, https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889).

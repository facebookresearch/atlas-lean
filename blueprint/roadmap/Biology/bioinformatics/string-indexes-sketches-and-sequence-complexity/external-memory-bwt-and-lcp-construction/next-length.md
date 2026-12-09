# The length $n_1$ after $n_0$

For a natural number $n_0$ and a real
$\varepsilon$, with $k_0 = \lfloor \varepsilon n_0 \rfloor$, this is
$n_1 = \lceil (k_0 + 1)/\varepsilon \rceil$ (Lean's `Nat.ceil`). With Lean's conventions it is
$0$ when $\varepsilon \le 0$.

## Sources

- B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Definition and existence of ε-cores", definition of $n_1$, https://doi.org/10.1186/1471-2105-12-S9-S15

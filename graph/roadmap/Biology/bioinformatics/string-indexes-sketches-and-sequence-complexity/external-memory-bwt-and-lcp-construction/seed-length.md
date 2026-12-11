# Seed length $l(n, \varepsilon)$

For a natural number $n$ and a real $\varepsilon$, with
$k = \lfloor \varepsilon n \rfloor$ (Lean's `Nat.floor`, $0$ for $\varepsilon n < 0$), this is
$l(n, \varepsilon) = \lceil (n - k)/(k + 1) \rceil$, computed in $\mathbb{R}$ and rounded up by
`Nat.ceil`, which gives $0$ when $n < k$.

## Sources

- B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Definition and existence of ε-cores", proof of Lemma 1, https://doi.org/10.1186/1471-2105-12-S9-S15

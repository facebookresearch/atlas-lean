# Deterministic one-way complexity `D^→(f, D)`

The least one-way cost of a one-way
deterministic protocol computing `f` on the promise domain `D`. If no such protocol
exists, the value is `0` by the convention `sInf ∅ = 0`, as for `commComplexity`;
`exists_oneWay_optimal` states that under its hypotheses the infimum is attained. The
total-function case is `D = Set.univ`.

E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press,
1997, Section 4.2, doi:10.1017/CBO9780511574948.

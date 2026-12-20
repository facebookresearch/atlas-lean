# Rolling Counts eq

For a commutative-semiring start/end model on `Fin M` with transition weights $T$, an alphabet
with decidable equality, predecessor sets with $n \in \mathrm{pred}(m)$ whenever $T_{n,m} \ne 0$,
letters $x_1, x_2, \dots$, a transition or emission parameter $q$ and a length $L$, the two
columns of `rollingCounts` equal the dense transition or emission sweep for $q$ at $L$. Source:
Miklós and Meyer (2005), Theorems 1–2.

# Scan

For a commutative-semiring start/end model on `Fin M`, letters with decidable equality,
predecessor sets `pred`, a count parameter $q$, letters $x_1, x_2, \dots$, a remaining length $r$,
an offset $k$ and an initial vector $p$, apply `sparseStep` with the letters
$x_{k+1}, \dots, x_{k+r}$ in order, starting from $p$; for $r = 0$ the result is $p$. Source:
Miklós and Meyer (2005), Theorems 1–2.

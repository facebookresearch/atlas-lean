# Rolling Counts

For a commutative-semiring start/end model on `Fin M`, letters with decidable equality,
predecessor sets `pred`, a transition or emission parameter $q$, letters $x_1, x_2, \dots$ and a
length $L$, the forward and count columns that `scan` gives after $x_1, \dots, x_L$, starting from
the vector with forward value $[m = \mathrm{Start}]$ and count $0$ at each state $m$. Each new
vector is computed from the preceding vector and the current letter. Source: Miklós and Meyer
(2005), Theorems 1–2.

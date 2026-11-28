# Output Law apply

Let $M$ be a uniform probabilistic polynomial-time machine: one finite transition table
halts within a single polynomial bound on every input and every random tape. Let $T$ be any
worst-case time bound for $M$, not necessarily polynomial. On input $x$, the point mass of the
word $y$ in the output law is the fair random-tape probability that the output after $T(|x|)$
transitions is $y$. A halted configuration stays fixed, so every valid bound gives the same mass.

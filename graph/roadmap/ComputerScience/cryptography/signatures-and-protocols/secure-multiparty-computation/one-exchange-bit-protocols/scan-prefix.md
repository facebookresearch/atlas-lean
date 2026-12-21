# Bounded scan of the auxiliary tape

Given a state update, an initial state $a$, a finite bit string $z$ and a natural number $n$,
the scan returns the state after $n$ updates, starting at $a$. Each update takes the next bit
of $z$ in order, or an end marker if no bit remains. When $n=0$ the result is $a$.

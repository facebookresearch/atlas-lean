# Finite Fibonacci strings in older-word-first order

With zero-based indexing,
the value at $n$ is $F_{n+1}$, so the values at $0$ and $1$ are the one-letter words $0$ and $1$.
In general, the value at $n+1$ is the reversal of the standard finite Fibonacci word $f_n$
with $0$ and $1$ interchanged. Here `false` represents $0$ and `true` represents $1$.

## Sources

- Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 1, “Strings”, Exercise 26, p. 15 (PDF p. 20), <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The reversed, complemented description implements the source's concatenation recurrence.

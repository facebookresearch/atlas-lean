# Fixed-size random-code erasure bound

Take a finite nonempty alphabet of size $q$,
length $n$, $s\le n$ visible coordinates, and $L\lt M\le q^n$. For a uniform $M$-element code the
probability that *any* choice of $s$ coordinates and visible symbols has more than $L$ candidates
is at most $\binom ns\binom M{L+1}/q^{sL}$. Unlike a table sampled with replacement, every
outcome has exactly $M$ distinct words.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.6, Exercise 7.14(2), p. 155, asks for an achievable rate. The finite failure-probability bound for uniform fixed-size codes is derived here, not stated by the exercise.

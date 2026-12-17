# Exact first moment

Let $F$ be a finite field with $q=|F|$. The expected number of
degree-below-$k$ polynomials whose values agree with exactly $t$ ordinates in a uniform list of
$n$ point pairs in $F^2$ is $q^k\binom{n}{t}q^{-t}(1-1/q)^{\max\{n-t,0\}}$. Repetitions are
allowed; the binomial coefficient is zero if $t>n$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §21.3.1, Lemma 21.3.2, p. 411. The proof gives the exact-t binomial probability for one polynomial and counts q^k candidate polynomials to obtain its lower bound. Here the resulting product is stated as an exact finite mean, including repeated pairs and zero count for t>n.

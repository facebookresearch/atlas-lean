# Second moment of oversized-list witnesses

Let $M$ labels receive independent uniform words of length $n$ on a finite nonempty alphabet
with decidable equality. Count pairs of a center and an $s$-element label set whose outputs
all lie in its closed radius-$e$ ball. The expected square of this count is the sum over
ordered centers $y,z$ and $0\le j\le s$ of $\binom Ms\binom sj\binom{h}{a}\mu^{2a}b_{yz}^j$,
where $a=\max\{s-j,0\}$ and $h=\max\{M-s,0\}$. The one-ball fraction is $\mu$; $b_{yz}$ is the
fraction of words in both balls. The index $j$ counts common labels.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.6, Exercise 7.20(3), p. 158 asks for a variance upper bound. Here the full second moment, including disjoint witness pairs, is evaluated exactly as a finite overlap sum.

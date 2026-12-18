# Finite Hamming-list bound from limited independence

Fix $M$ ordinary labels over a
finite field of size $q$, vectors $h_j\in F^r$, and one extra label encoded as zero. Suppose
every selection of $L$ distinct ordinary labels has independent columns. For uniform $A$ of
size $n\times r$, the probability that any closed radius-$e$ ball contains more than $L$
labels is at most $q^n\binom ML(V/q^n)^L$, where $V$ is the radius-$e$ ball size. More than
$L$ labels in a ball force at least $L$ ordinary labels there even if the zero label is present.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.6, Exercise 7.11(1),(3), p. 154 asks for independence and near-capacity list decoding in the parity-check construction. Here an explicit finite union bound counts $L$ ordinary labels, even when the fixed zero label also lies in the ball.

# Exponentially large lists with exponentially high transmission probability

Let $q\ge2$ be the size of a finite alphabet with decidable equality, fix a reference radius
$0\lt \delta\le1-1/q$, and let $\varepsilon>c>0$ be real numbers in natural logarithm units.
For every sufficiently large length $n$, consider a nonempty code $C$ whose log size is at
least $n(\log q-H(\delta)+\varepsilon)$, where $H$ is $q$-ary entropy in nats. There is a
fixed $0\lt \rho\lt \delta$, independent of $n$ and $C$, at which uniform codeword transmission and
uniform closed-ball noise of radius $\lfloor\rho n\rfloor$ yield at most $\exp((\varepsilon-c)n/3)$
candidates with probability at most $\exp(-cn)$. The reference value $\delta$ need not be the
code's relative distance.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §23.7, Exercise 23.15(7), p. 449, asks for exponentially many candidates except with exponentially small probability beyond the GV bound at the code’s relative distance. Using Proposition 3.3.3(ii), here the reference radius need not equal that distance; the rate slack and exponents are in nats, and the smaller radius is fixed independently of the code.

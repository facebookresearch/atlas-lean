# Variance and second-moment failure bound

For $M$ iid uniform length-$n$ words over a
nonempty finite alphabet of size $q$, let $s=L+1$, and let $m=q^n\binom Ms\mu^s$ and $b$ be
the exact mean and overlap-stratified second moment of the radius-$e$ witness count $W$.
Then the variance is $b-m^2$, and the probability of at least one oversized message list is
at least $m^2/b$. If no witness is possible, $m=b=0$ and the quotient is zero by convention.
No asymptotic estimate for ball intersections is assumed.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.6, Exercise 7.20(1)–(3), pp. 157–158 asks for the zero-witness criterion and moment bounds. Here exact finite moments give variance $b-m^2$ and failure probability at least $m^2/b$; no asymptotic failure exponent is asserted.

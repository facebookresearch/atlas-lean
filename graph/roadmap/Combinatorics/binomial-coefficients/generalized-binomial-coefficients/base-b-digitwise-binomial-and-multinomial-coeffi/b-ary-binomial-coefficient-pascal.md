# Pascal's recurrence for $b$-ary binomial coefficients

Let $b \ge 2$ and write $\binom{n}{k}_b$ for the product of the ordinary binomial
coefficients of corresponding base-$b$ digits of $n$ and $k$, padding the expansions
with leading zeros. For natural numbers $n$ and $k$ with $0 < k$ and
$\binom{n}{k}_b \ne 0$,

$$
\binom{n}{k}_b = \binom{n-1}{k-1}_b + \binom{n-1}{k}_b.
$$

The nonzero coefficient forces $k \le n$, so both subtractions are in range.
The case $k=0$ is not included.

## Sources

- Lin Jiu and Christophe Vignat, *On Binomial Identities in Arbitrary Bases*, J. Integer Seq. 19 (2016), Article 16.5.5, [Theorem 10, equation (15)](https://cs.uwaterloo.ca/journals/JIS/VOL19/Jiu/jiu4.pdf), restricted to $k > 0$.

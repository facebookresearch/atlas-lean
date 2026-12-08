# Pollard's rho with Floyd cycle detection

For composite `N` and a prime divisor `p`,
the orbit modulo `p` has preperiod `μ` and cycle length `λ`. Its first positive Floyd meeting
is the least positive multiple of `λ` at least `μ`, at most `μ + λ`. Every Floyd step uses
three polynomial evaluations and one gcd. At a meeting the gcd is divisible by `p`; it is a
proper factor exactly when the difference is not divisible by all of `N`. Noncollision modulo
`N / p` is sufficient even for repeated prime factors, and is equivalent when `p` and `N / p`
are coprime. An attempt stops at the first gcd greater than one, possibly before this meeting.

The random-map model is equality of orbit laws with one uniformly sampled function on `Fin p`,
reused from a fixed seed. It is an explicit hypothesis on uniformly sampled polynomial/seed
pairs, not an assertion about every fixed polynomial. There is an absolute constant bounding
the expected `μ + λ`, meeting index, and attempt length by `C * sqrt p`. For `p ≤ sqrt N`,
the attempt uses expected `O(N^(1/4))` Floyd steps. Factor extraction requires the stated
noncollision condition; if it holds for every coin, the existing RSA factoring experiment
for any key with this modulus succeeds with probability one. Counts exclude bit complexity
and any cost of choosing the polynomial or restarting a failed attempt.

## Sources

- J. M. Pollard, "A Monte Carlo Method for Factorization", BIT Numerical Mathematics 15(3), 1975, pp. 331–334; D. E. Knuth, *The Art of Computer Programming*, Volume 2: *Seminumerical Algorithms*, 3rd edition, Addison-Wesley, 1997, Section 4.5.4.

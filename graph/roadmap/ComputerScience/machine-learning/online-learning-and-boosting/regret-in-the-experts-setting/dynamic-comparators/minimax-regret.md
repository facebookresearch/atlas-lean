# Minimax regret against freely switching experts

Let $N>0$ be the number of experts and
$T$ a nonnegative integer horizon. At each round a causal policy chooses a distribution using
only the preceding loss vectors. A comparator may choose a different expert each round at no
switching cost. The policy’s regret is its cumulative expected loss minus the comparator’s
cumulative loss. The least real number a policy can guarantee as an upper bound on this regret,
for every loss stream in $[0,1]^N$ and every comparator path over the first $T$ rounds, is
$T(1-1/N)$. Some policy attains this guarantee, and no policy guarantees a smaller number.
The value is zero when $N=1$ or $T=0$.

## Remarks

The lower bound alone is [No online algorithm competes with the best action sequence](../dynamic-regret-lower-bound.md).

## Sources

- A. Blum and Y. Mansour, [*Learning, Regret Minimization, and Equilibria*](http://www.cs.cmu.edu/~avrim/ML10/regret-chapter.pdf), *Algorithmic Game Theory* (2007), Chapter 4, Theorem 4.1, pp. 8–9 of the author-hosted chapter, gives the lower bound against all action sequences. The matching uniform-policy upper bound for every unit-interval loss stream and the exact minimum over guarantees are proved here.

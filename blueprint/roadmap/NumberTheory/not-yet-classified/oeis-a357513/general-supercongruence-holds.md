# General supercongruence holds

For natural numbers $m$ and $n$, let $u_m(n)$ be the
absolute value of the numerator, in lowest terms, of
$\sum_{k=1}^{n} \binom{n}{k}^2 \binom{n+k}{k}^2 / k^{2m+1}$. Then for every natural number $m$
and every prime $p$, $p^4$ divides $u_m(p - 1)$ if and only if it is not the case that both
$p - 1$ divides $2m + 4$ and $p$ does not divide $2m + 7$.

## Remarks

The conjecture in OEIS A357513, that for every nonnegative integer $m$ the numerator $u(p-1)$ of $\sum_{k=1}^{p-1}\frac{1}{k^{2m+1}}\binom{p-1}{k}^2\binom{p-1+k}{k}^2$ is divisible by $p^4$ for all primes $p$ with finitely many exceptions depending on $m$, is posed in OEIS A357513, https://oeis.org/A357513, which reports “This conjecture is now proved; see Links”, the exceptional primes being exactly those $p$ with $p-1$ dividing $2m+4$ and $p$ not dividing $2m+7$ (Ondrej Kutal, Jul 18 2026; the linked proof is unrefereed).

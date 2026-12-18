# Beta posterior lower-tail moment at low success counts

Let $j$ be a nonnegative integer, let $0<y<p<1$, and let $m>0$ be real. For each integer $s$ with $0\le s\le j$, let $G_s(y)$ be the mass of $[0,y]$ under the beta law with shape parameters $s+1$ and $j-s+1$, whose density on $(0,1)$ is proportional to $x^s(1-x)^{j-s}$. For $\lambda>1$, set

$$
R_\lambda=\frac{p(1-y)^\lambda}{(1-p)y^\lambda},\qquad
d_\lambda=y\ln\!\left(\frac{y^\lambda}{p}\right)+(1-y)\ln\!\left(\frac{(1-y)^\lambda}{1-p}\right).
$$

If $R_\lambda>1$ and $d_\lambda>0$, then the contribution to the $m$th moment of $G_s(y)$ from success counts at most $\lfloor jy\rfloor$, under $j$ independent Bernoulli trials with success probability $p$, satisfies

$$
\sum_{s=0}^{\lfloor jy\rfloor}\binom{j}{s}p^s(1-p)^{j-s}G_s(y)^m
\le
\left(\frac{\lambda}{e(1-y)m}\right)^\lambda
\frac{R_\lambda}{R_\lambda-1}\exp(-jd_\lambda).
$$

## Expansion

Write $F_{n,y}(s)$ for the probability of at most $s$ successes in $n$ independent Bernoulli trials with success probability $y$. The proof uses two distribution-function steps:

- The integer-parameter beta–binomial identity, recalled in Section 2 (p. 3) and specialized on p. 11 to $G_s(y)=1-F_{j+1,y}(s)$.
- The inequality $F_{j+1,y}(s)\ge(1-y)F_{j,y}(s)$, obtained by conditioning on the last Bernoulli trial and used in Section 3.4 (p. 12).

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Kaufmann, N. Korda, and R. Munos, "Thompson Sampling: An Asymptotically Optimal Finite-Time Analysis", Algorithmic Learning Theory (ALT 2012), Lecture Notes in Computer Science 7568, Springer, 2012, pp. 199–213; arXiv:1205.4217v2, Section 2, p. 3 (beta–binomial identity), and Section 3.4, pp. 11–13 (moment expansion, binomial recursion, and geometric-sum estimate of the low-count term (E)).

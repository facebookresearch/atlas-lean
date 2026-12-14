# Infinitely many deactivations occur before any positive time

Consider the [coloured seed-bank coalescent coupling](coloured-seed-bank-coalescent-coupling.md)
with $c,K\in(0,\infty)$, started from infinitely many active and no dormant blocks. Let $A_t^\infty$
be the cumulative number of white-block deactivations before time $t$. Then

$$
\mathbb P\!\left(\forall t>0,\ A_t^\infty=\infty\right)=1.
$$

For the corresponding finite sample started from $(n,0)$, write $A_t^n$ for its cumulative white-block
deactivations. At white active count $j$, the next decrease is a deactivation with probability

$$
p_j=\frac{cj}{\binom j2+cj}=\frac{2c}{j+2c-1}.
$$

For every $t>0$ and $\kappa\in\mathbb N$,

$$
\lim_{n\to\infty}\mathbb P(A_t^n<\kappa)=0.
$$

## Depends on

- [Coloured seed-bank coalescent coupling](coloured-seed-bank-coalescent-coupling.md)

## Proof depends on

- Kingman's coalescent coming down from infinity.
- Competing exponential clocks and independence of jump types and holding times.
- Expectation and variance of sums of independent [Bernoulli random variables](../../../../Probability/distributions/discrete/poisson-binomial-distribution/poisson-binomial-law/is-bernoulli-rv.md).
- [Chebyshev's inequality](../../../../Probability/moments/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)
- Finite-sample coupling and monotonicity in time.

## Expansion

1. Prove that the white active count is bounded above by Kingman's block count under a coupling:
   its decreases at level $j$ have rate
   $$
   \lambda_j=\binom j2+cj\geq\binom j2.
   $$
   Deduce $\mathbb P(\underline N_t^{(\infty,0)}<\infty)=1$ for each $t>0$.

2. Define $\tau_j^n=\inf\{s\geq0:\underline N_s^{(n,0)}=j\}$, with $\tau_n^n=0$.
   Establish that $\tau_{j-1}^n-\tau_j^n$ has exponential rate $\lambda_j$ for $2\leq j\leq n$.
   Prove that the indicators $X_j^n$ of deactivation at the decrease $j\to j-1$ are independent
   Bernoulli variables with parameters $p_j$, independent of the holding times.

3. Set $\ell_n=\max\{2,\lceil\log n\rceil\}$ and $S_n=\sum_{j=\ell_n}^n X_j^n$ for sufficiently
   large $n$. Establish by Kingman comparison that, for each fixed $t>0$,
   $$
   \mathbb P(\tau_{\ell_n-1}^n<t)\longrightarrow1.
   $$
   Prove that $A_t^n\geq S_n$ on this event.

4. Establish
   $$
   \mathbb E[S_n]=2c(\log n-\log\log n)+O(1),
   \qquad
   \operatorname{Var}(S_n)=\sum_{j=\ell_n}^n p_j(1-p_j)
   \leq\mathbb E[S_n]=O(\log n).
   $$
   Apply Chebyshev's inequality, for each fixed $\kappa$ and sufficiently large $n$, to obtain
   $$
   \mathbb P(S_n<\kappa)
   \leq
   \frac{\operatorname{Var}(S_n)}{(\mathbb E[S_n]-\kappa)^2}
   \longrightarrow0.
   $$
   Deduce the finite-sample limit from
   $$
   \mathbb P(A_t^n<\kappa)
   \leq \mathbb P(\tau_{\ell_n-1}^n\geq t)+\mathbb P(S_n<\kappa).
   $$

5. Use the finite/infinite coupling to prove
   $$
   \mathbb P(A_t^\infty<\kappa)\leq\mathbb P(A_t^n<\kappa).
   $$
   Let $n\to\infty$ and then intersect over integer $\kappa$ to obtain
   $\mathbb P(A_t^\infty=\infty)=1$ for each fixed $t>0$.

6. Intersect these events over positive rational times. For every real $t>0$, choose a rational
   $q$ with $0<q<t$ and use $A_t^\infty\geq A_q^\infty$ to obtain the simultaneous assertion.

## Sources

- J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, "A new coalescent for seed-bank models", Annals of Applied Probability 26 (2016), 857–891, <https://doi.org/10.1214/15-AAP1106>, preprint <https://arxiv.org/abs/1411.4747>, Section 4.1, proof of Theorem 4.1, equations (4.2)–(4.12).

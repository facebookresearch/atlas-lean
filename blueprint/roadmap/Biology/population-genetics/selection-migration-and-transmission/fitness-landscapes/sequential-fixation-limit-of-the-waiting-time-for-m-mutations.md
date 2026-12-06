# Sequential fixation limit of the waiting time for $m$ mutations

In the [Moran model with successive neutral mutations](moran-model-with-successive-neutral-mutations.md), fix
$m \ge 2$ and let all mutation rates be equal, $u_1 = \dots = u_m = \mu > 0$, with $\mu$ depending on $N$. If
$\mu N^2 \to 0$ as $N \to \infty$, then $\mu\tau_m$ converges in distribution to the gamma law with parameters
$(m - 1, 1)$, the law of $Z_1 + \dots + Z_{m-1}$ for independent exponential random variables $Z_1, Z_2, \dots$
with rate $1$.

## Remarks

This is part 1 of Theorem 2 of Schweinsberg (2008), $\mu \ll N^{-2}$, where $f(N) \ll g(N)$ means that
$f(N)/g(N) \to 0$ as $N \to \infty$. Schweinsberg explains that when $\mu \ll N^{-2}$ some mutation fixes before any individual gets two mutations
without a fixation, so that the waiting time is that of $m - 1$ fixations, which occur at rate $\mu$ since
mutations occur at rate $N\mu$ and each fixes with probability $1/N$, after which the $m$-th mutation occurs at
the faster rate $N\mu$. Part 2 of the theorem gives the gamma law with parameters $(m - j, 1)$ as the limit of $\mu\tau_m$ when
$N^{-2^{j-1}/(2^{j-1}-1)} \ll \mu \ll N^{-2^j/(2^j-1)}$ for some $j = 2, \dots, m - 1$, where $m - j$ fixations are
followed by $j$ mutations without fixation, and part 3 the regime $N^{-2^{m-1}/(2^{m-1}-1)} \ll \mu \ll N^{-1}$ of
stochastic tunneling; Theorem 3 treats the borderline cases (Section 2).

## Proof sketch

Schweinsberg's proof (Section 3). Mutations occur at the times of a Poisson process of rate $N\mu$, and each
fixes with probability $1/N$. Call a mutation bad if, when it occurs, another mutation is present that has not yet
died out or fixed, and replace the fixation indicators of the bad mutations by independent ones with the same law;
the fixing mutations of the modified sequence form a Poisson process of rate $\mu$, and with $\sigma'_{m-1}$ the time of
its $(m - 1)$-th point, $\mu\sigma'_{m-1}$ has the gamma law with parameters $(m - 1, 1)$. By Lemma 6, a
mutation stays in the population for an expected time at most $C\log N$ before it dies out or fixes, so the
expected number of bad mutations before time $t/\mu$ is at most $C(N^2\log N)\mu t$. At a bad mutation, the
original or the replaced fixation indicator equals one with probability at most $2/N$, so all the indicators of the
mutations before time $t/\mu$ agree with probability at least $1 - 2C(N\log N)\mu t$, which tends to one because
$\mu \ll 1/(N\log N)$; with $t$ chosen so that $\sigma'_{m-1} \le t/\mu$ with probability close to one, the time
$\sigma_{m-1}$ of the $(m - 1)$-th fixation equals $\sigma'_{m-1}$ with probability tending to one. By Lemma 7,
applied with $2$ in place of $m$, a mutation that does not fix has a descendant with one further mutation with
probability $o(1/N)$, so with probability tending to one no type $m$ individual appears before $\sigma_{m-1}$; and
since the mutation fixed at $\sigma_{m-1}$ fixes within a time that is $o(1/\mu)$ in probability and the next
mutation then comes at rate $N\mu$, $\mu(\tau_m - \sigma_{m-1}) \to 0$ in probability.

## Expansion

The following are derived here, not stated in the sources.

- For $m = 2$ the limit is exponential with rate $1$: $\tau_2$ is of order $1/\mu$, the mean waiting time for one
  mutation to fix, while in the [stochastic tunneling limit for two mutations](stochastic-tunneling-limit-of-the-waiting-time-for-two-mutations.md)
  with equal rates and $\mu N^2 \to \infty$, $N\mu \to 0$, it is of order $1/(N\mu^{3/2})$, which is smaller than
  $1/\mu$ by the factor $1/(N\sqrt\mu) \to 0$.

## Depends on

- [Moran model with successive neutral mutations](moran-model-with-successive-neutral-mutations.md)

## Proof depends on

- [Thinning with a position-dependent retention probability](../../../../Probability/point-processes/poisson-point-processes/thinning-with-position-dependent-retention.md)

## Sources

- J. Schweinsberg, "The waiting time for $m$ mutations", *Electron. J. Probab.* 13 (2008), paper no. 52,
  1442–1478, <https://doi.org/10.1214/EJP.v13-540>: Section 1, pp. 1443–1444 (the model); Section 2, p. 1445 (the
  notation $\ll$); Section 2.1, Theorem 2 and the explanation after it, pp. 1446–1447; Section 3, Lemmas 6 and 7
  and the proof of parts 1 and 2 of Theorem 2, pp. 1453–1455.

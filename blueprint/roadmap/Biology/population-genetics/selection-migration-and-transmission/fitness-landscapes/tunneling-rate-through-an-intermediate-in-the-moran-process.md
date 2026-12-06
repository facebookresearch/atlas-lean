# Tunneling rate through a neutral or deleterious intermediate in the Moran process

Let $N \ge 2$ (a hypothesis added here), let $0 < r \le 1$ and $a > 1$ be the fitnesses of cell types $1$ and $2$
relative to type $0$, and let $u_1, u_2 > 0$ be the mutation rates from type $0$ to type $1$ and from type $1$ to
type $2$. The lineage of one type $1$ cell arising in a population of $N$ cells of type $0$ that evolves by the
Moran process is the continuous-time Markov chain $Y$ on $\{0, 1, \dots, N\}$ that jumps from $i$ to $i + 1$ at
rate $(N - i)\,ir/(ir + N - i)$ and from $i$ to $i - 1$ at rate $i(N - i)/(ir + N - i)$, so that $0$ and $N$
absorb. Let

$$\rho(a) = \frac{1 - 1/a}{1 - 1/a^N}, \qquad P = \exp\Bigl[-ru_2\rho(a)\int_0^\infty Y(t)\,dt\Bigr],$$

with $P = 0$ when the integral diverges, let $V_i = E[P \mid Y(0) = i]$ for $i = 0, 1, \dots, N$, and let the rate
of tunneling be

$$R = Nu_1\Pr[Y(\infty) = 0]\,E[1 - P \mid Y(0) = 1, Y(\infty) = 0],$$

where $\Pr[Y(\infty) = 0]$ is the probability that $Y$, started from $Y(0) = 1$, is absorbed at $0$. Then

$$R = Nu_1\{\Pr[Y(\infty) = 0] - V_1\} > 0,$$

and $V_0 = 1$, $V_N = 0$ and, for $i = 1, 2, \dots, N - 1$,

$$0 = -ru_2\rho(a)V_i + \{r(V_{i+1} - V_i) + (V_{i-1} - V_i)\}\frac{N - i}{ir + (N - i)}.$$

## Remarks

These are (3)–(5) and (7) of Iwasa, Michor and Nowak (pp. 1573–1574). Their Moran process has $N$ cells; at each
step one cell, chosen with probability proportional to fitness, gives rise to an offspring, subject to possible
mutation, and one cell chosen at random dies (p. 1572). For a population smaller than the inverse of the mutation
rate from type $0$ to type $1$, they approximate the evolutionary dynamics by a Markov process of transitions
between homogeneous populations (p. 1572), with the forward equation (1), and $R$ is the rate, within that
approximation, of the transition from all type $0$ to all type $2$ that never visits all type $1$, the stochastic
tunnel (p. 1573). For
a given trajectory $Y$, $1 - P$ is their probability of appearance and fixation of a type $2$ mutant: $ru_2$ is the
mutation rate from type $1$ to type $2$, and $\rho(a)$ the probability of fixation of one type $2$ cell in a
population of type $0$ cells, which they note is an approximation, since the type $2$ cell arises in a mixture of
type $0$ and type $1$ cells (p. 1573). With $\Pr[Y(\infty) = 0] = 1 - \rho(r)$, $\rho(r) = (1 - 1/r)/(1 - 1/r^N)$, and
$\rho(1) = 1/N$, the fixation probability they quote for the Moran model (p. 1573), the rate is their (6),
$R = Nu_1\{1 - V_1 - \rho(r)\}$, and they compute $V_1$ from the recursion by the iteration (8). Their explicit
formulas (9)–(11) for $R$ come from a heuristic argument on a continuous approximation of the recursion
(Appendix A).

The hypothesis $N \ge 2$ is added: their lineage starts from one type $1$ cell among cells of type $0$ (p. 1573).
Why it is needed is in the Expansion.

## Proof sketch

Iwasa, Michor and Nowak's argument (p. 1574). The lineage $Y$ is absorbed at $0$ or at $N$, and on absorption at
$N$ the integral diverges and $P = 0$; so
$E[P \mid Y(0) = 1] = E[P \mid Y(0) = 1, Y(\infty) = 0]\Pr[Y(\infty) = 0]$, which turns the definition of $R$ into
$Nu_1\{\Pr[Y(\infty) = 0] - V_1\}$, and $R > 0$ because $P < 1$. For the recursion, expand $V_i$ over the events
of a short interval of length $\Delta t$: with $c = ru_2\rho(a)$,
$V_i = (1 - ci\Delta t)\{rV_{i+1} + V_{i-1}\}\frac{i(N - i)}{ir + (N - i)}\Delta t + (1 - ci\Delta t)V_i\bigl(1 - (r + 1)\frac{i(N - i)}{ir + (N - i)}\Delta t\bigr) + O((\Delta t)^2)$;
rearranging, dividing by $\Delta t$ and letting $\Delta t \to 0$ gives the recursion, divided by $i$. The values
$V_0 = 1$ and $V_N = 0$ hold because $Y$ stays at $0$, where the integral is $0$, and at $N$, where it diverges.

## Expansion

The following are derived here, not stated in the sources.

- For $N = 1$ the lineage starts at the absorbing state $N$, so $V_1 = 0$, $\Pr[Y(\infty) = 0] = 0$ and $R = 0$: the
  hypothesis $N \ge 2$ is needed for $R > 0$.
- With $c = ru_2\rho(a) > 0$, the recursion and its boundary values have only one solution, so they determine
  $V_1$: the difference $D$ of two solutions vanishes at $0$ and $N$ and satisfies
  $ciD_i = \lambda_i(D_{i+1} - D_i) + \mu_i(D_{i-1} - D_i)$ with the jump rates $\lambda_i, \mu_i > 0$ of $Y$, and at an
  index $i$ where $D_i$ is largest and positive the right side is at most $0$ while the left side is positive; the
  same holds for $-D$.
- The jump chain of $Y$ moves from each interior state $i$ to $i + 1$ with probability $r/(1 + r)$ and to $i - 1$
  with probability $1/(1 + r)$, so $\Pr[Y(\infty) = N]$ from $Y(0) = 1$ is the value $\varphi_1$ of the
  [fixation probability of the Moran process](../../moran-model/moran-fixation.md), which is $\rho(r)$ for $r < 1$
  and $1/N$ for $r = 1$.
- For $N = 2$, $Y$ leaves the state $1$ after an exponential time $T$ with rate $1$, during which
  $\int Y\,dt = T$, and then moves to $0$ with probability $1/(1 + r)$. So $V_1 = 1/((1 + r)(1 + c))$, which also
  solves the recursion at $i = 1$, $\Pr[Y(\infty) = 0] = 1/(1 + r)$, and $R = 2u_1c/((1 + r)(1 + c))$.
- Nothing in the argument above uses $r \le 1$, so the statement holds for every $r > 0$.

## Sources

- Y. Iwasa, F. Michor and M. A. Nowak, "Stochastic tunnels in evolutionary dynamics", *Genetics* 166 (2004),
  1571–1579, <https://doi.org/10.1534/genetics.166.3.1571>, read in the published article at PubMed Central
  (PMC1470783): p. 1572, the model; p. 1573, $\rho(r)$, the forward equation (1), (2) and (3); p. 1574, (4)–(8)
  and their derivation; Appendix A, pp. 1578–1579, the explicit formulas.

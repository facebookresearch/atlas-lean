# Tunneling rate through a neutral or deleterious intermediate in the Moran process

Let $N$ be the number of cells, let $0 < r \le 1$ and $a > 1$ be the fitnesses of cell types $1$ and $2$ relative
to type $0$, and let $u_1, u_2 > 0$ be the mutation rates: type $0$ mutates to type $1$ at rate $u_1$, and type $1$
to type $2$ at rate $u_2$. The page assumes $N \ge 2$. The lineage of one type $1$ cell arising in a population of
$N$ cells of type $0$ that evolves by the Moran process is the continuous-time Markov chain $Y$ on
$\{0, 1, \dots, N\}$ that jumps from $i$ to $i + 1$ at rate $(N - i)\,ir/(ir + N - i)$ and from $i$ to $i - 1$ at
rate $i(N - i)/(ir + N - i)$, so that $0$ and $N$ absorb. Let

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
mutation, and one cell chosen at random dies (p. 1572). They write: "Usually we are interested in the situation
where $r \le 1$ and $a > 1$." (p. 1572). They also write: "Throughout the article we assume that the population
size is less than the inverse of the mutation rate from type 0 to type 1. In this case, we can approximate the
evolutionary dynamics as a Markov process describing the transition from a population that contains only type 0
cells to one that contains only type 1 cells to one that contains only type 2 cells." (p. 1572). In that
approximation, with the forward equation (1), $R$ is the rate of the transition from all type $0$ to all type $2$
that never visits all type $1$, the stochastic tunnel (p. 1573). For a given trajectory $Y$, $1 - P$ is their
probability of appearance and fixation of a type $2$ mutant, whose exponent multiplies the cumulative number of type
$1$ cells by $ru_2$ and by $\rho(a)$, the probability of fixation of one type $2$ cell in a population of type $0$
cells; they add: "Note that using $\rho(a)$ is an approximation, because the type 2 cell arises in a population
that contains a mixture of type 0 and type 1 cells." (p. 1573). With $\Pr[Y(\infty) = 0] = 1 - \rho(r)$,
$\rho(r) = (1 - 1/r)/(1 - 1/r^N)$, and $\rho(1) = 1/N$, the fixation probability they quote for the Moran model
(p. 1573), the rate is their (6), $R = Nu_1\{1 - V_1 - \rho(r)\}$, and they compute $V_1$ from the recursion by
the iteration (8). For their explicit formulas (9)–(11) for $R$ they write "we can use a heuristic argument as
follows" (Appendix A, p. 1578).

Of the positivity of $R$ they write: "Note that the above expression for $R$ is always positive, because $P < 1$
and $P = 0$ if the intermediate mutant becomes fixed, $Y(\infty) = N$." (p. 1574). The page adds the assumption
$N \ge 2$; their lineage starts from one type $1$ cell among cells of type $0$ (p. 1573).

## Proof sketch

Iwasa, Michor and Nowak's argument (p. 1574). The lineage $Y$ is absorbed at $0$ or at $N$, and on absorption at
$N$ the integral diverges and $P = 0$; so
$E[P \mid Y(0) = 1] = E[P \mid Y(0) = 1, Y(\infty) = 0]\Pr[Y(\infty) = 0]$, which turns the definition of $R$ into
their (4), $R = Nu_1\{\Pr[Y(\infty) = 0] - V_1\}$, which they note is always positive. For the recursion, expand
$V_i$ over the events of a short interval of length $\Delta t$: with $c = ru_2\rho(a)$,
$V_i = (1 - ci\Delta t)\{rV_{i+1} + V_{i-1}\}\frac{i(N - i)}{ir + (N - i)}\Delta t + (1 - ci\Delta t)V_i\bigl(1 - (r + 1)\frac{i(N - i)}{ir + (N - i)}\Delta t\bigr) + O((\Delta t)^2)$;
rearranging, dividing by $\Delta t$ and letting $\Delta t$ be very small gives the recursion, their (7). They note
that $V_0 = 1$ and $V_N = 0$.

## Sources

- Y. Iwasa, F. Michor and M. A. Nowak, "Stochastic tunnels in evolutionary dynamics", *Genetics* 166 (2004),
  1571–1579, <https://doi.org/10.1534/genetics.166.3.1571>, read in the published article at PubMed Central
  (PMC1470783): p. 1572, the model; p. 1573, $\rho(r)$, the forward equation (1), (2) and (3); p. 1574, (4)–(8)
  and their derivation; Appendix A, pp. 1578–1579, the explicit formulas.

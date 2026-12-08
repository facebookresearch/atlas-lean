# Least M/M/c staffing for a service-level target

Consider first-come first-served M/M/$c$ queues with the same arrival rate $\lambda>0$ and service rate $\mu>0$ per server, varying the integer number of servers $c>\lambda/\mu$. Put $a=\lambda/\mu$, let $W_c$ be the stationary waiting time before service for an arrival, and let $C(c,a)$ be the Erlang-C delay probability. Each of the following service-level requirements, considered separately, is monotone in $c$: if it is met at one stable count, it is met at every larger count.

- $C(c,a)\le\varepsilon$ (delay probability).
- $\mathbb P(W_c>t)\le\varepsilon$ for a fixed $t\ge0$ (waiting-time tail).
- $\mathbb E W_c\le w$ (mean waiting time).

For a fixed one of these requirements and a nonempty finite set $A$ of allowed stable counts, the allowed counts meeting the requirement either form the empty set or are all allowed counts at or above their least element $c^*$. In the latter case, if staffing costs $\kappa c$ for $\kappa>0$, $c^*$ is the unique minimum-cost feasible count. If $\lambda=0$ and $c\ge1$, the stationary system is empty and a virtual arrival would wait zero; no criterion based on customer averages is defined without customer arrivals.

## Depends on

- [Stationary waiting-time tail in an M/M/c queue](stationary-waiting-time-tail-in-an-mm-c-queue.md): the tail and mean before service.

## Proof depends on

- [The Erlang-C delay probability and the mean wait in the M/M/s queue](erlang-c-delay-probability-and-mean-wait.md): the Erlang-C value for the probability that all $c$ servers are busy.
- [The Erlang C formula for a real number of servers](erlang-c-for-real-server-numbers.md): at fixed offered load $a$, $C(c,a)$ decreases as $c$ increases.

## Proof

The offered load is fixed, so increasing $c$ decreases $C(c,a)$. For each fixed $t\ge0$, it also makes $e^{-(c\mu-\lambda)t}$ nonincreasing, including the constant factor $1$ at $t=0$. The waiting-time tail is the product of these two positive nonincreasing factors. The mean wait is the product of $C(c,a)$ and the positive decreasing factor $1/(c\mu-\lambda)$. This proves monotonicity of all three criteria. The delay probability is also the tail criterion at $t=0$, by the waiting-time tail formula.

If no allowed count is feasible there is no feasible staffing choice. If any is feasible, finiteness and the integer order give a smallest one $c^*$. All allowed counts above it are feasible by monotonicity, and all allowed counts below it fail by minimality, even if $A$ has gaps. Every larger feasible count has strictly greater cost because $\kappa>0$. The virtual-arrival case at $\lambda=0$ follows from the waiting-time page and is not a statement about an arrival sample.

## Sources

- I. Adan and J. Resing, *Queueing Systems*, Eindhoven University of Technology, March 26, 2015 edition, <https://www.win.tue.nl/~iadan/queueing.pdf>, §§5.1–5.3, pp. 43–46, for the Erlang-C delay probability, waiting-time tail and mean.
- S. Borst, A. Mandelbaum and M. I. Reiman, “Dimensioning Large Call Centers,” *Operations Research* 52(1) (2004), 17–34, <https://doi.org/10.1287/opre.1030.0081>, §1.1, describes the least-feasible staffing count under a waiting-tail service constraint, separately from asymptotic cost optimization. See also their [CWI report PNA-R0015](https://ir.cwi.nl/pub/4385/04385D.pdf), §1.1, p. 3. The finite allowed-set conclusion above uses monotonicity directly, not an asymptotic staffing rule.

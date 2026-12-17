# Propp–Wilson coupling from the past

Propp and Wilson's coupling from the past simulates a Markov chain from ever more remote times in the past until all trajectories coalesce; the common value at time zero is an exact sample of the stationary distribution, and for monotone chains only the top and bottom states need to be tracked.

**Theorem (Propp and Wilson, 1996).** Let $P$ be an irreducible aperiodic transition matrix on a finite set $S$ with stationary distribution $\pi$. Let $\phi \colon S \times [0,1] \to S$ satisfy $\Pr[\phi(x, U) = y] = P(x, y)$ for $U$ uniform on $[0,1]$, let $U_{-1}, U_{-2}, \dots$ be i.i.d. uniform, put $f_t = \phi(\cdot, U_t)$ and $F_{-T}^0 = f_{-1} \circ f_{-2} \circ \dots \circ f_{-T}$. If with probability $1$ there is a finite $T$ for which $F_{-T}^0$ is constant, then the value $F_{-T}^0(x)$ (for any such $T$ and any $x$) has law exactly $\pi$. Suppose moreover that $S$ carries a partial order $\preceq$ with a least element $\hat 0$ and a greatest element $\hat 1$, and that $\phi(\cdot, u)$ is monotone for every $u$. Then $F_{-T}^0$ is constant if and only if $F_{-T}^0(\hat 0) = F_{-T}^0(\hat 1)$, so the procedure that tries $T = 1, 2, 4, 8, \dots$, reusing the same $U_t$, outputs an exact sample of $\pi$ after simulating $O(T^\ast)$ steps of two trajectories, where $T^\ast$ is the least $T$ with $F_{-T}^0(\hat 0) = F_{-T}^0(\hat 1)$. Finally, with $\ell$ the length of the longest chain in $(S, \preceq)$, $\bar d(k) = \max_{x, y \in S} \| P^k(x, \cdot) - P^k(y, \cdot) \|_{TV}$ and $T_{\mathrm{mix}} = \min\{k : \bar d(k) \le 1/e\}$,

$$
\mathbb{E}[T^\ast] \le 2\, T_{\mathrm{mix}}\, (1 + \ln \ell).
$$

## Expansion

Exactness: let $T_0$ be the almost surely finite coalescence time and $Y = F_{-T_0}^0(x)$; for every $T \ge T_0$ one has $F_{-T}^0 \equiv Y$. Fix a large $n$; then $Y = F_{-n}^0(X)$ for $X$ distributed as $\pi$ and independent of the maps on the event $T_0 \le n$, and $F_{-n}^0(X)$ has law $\pi$ by stationarity, so $\Pr[Y \in A]$ differs from $\pi(A)$ by at most $\Pr[T_0 > n] \to 0$. Monotonicity sandwiches every trajectory between those started at $\hat 0$ and $\hat 1$, which gives the criterion; doubling $T$ costs at most a constant factor more steps than the first successful $T$.

For the expectation bound, the backward time $T^\ast$ and the forward coalescence time from $\hat 0$ and $\hat 1$ have the same law, so $\Pr[T^\ast > k] = \Pr[X_k^{\hat 0} \ne X_k^{\hat 1}]$. Because the two trajectories are ordered, the height difference in a longest-chain rank function shows $\Pr[X_k^{\hat 0} \ne X_k^{\hat 1}] \le \ell\, \bar d(k)$, and submultiplicativity of $\bar d$ then sums the tail.

Key unstated prerequisites needed before this node is ready for formalization:

- Random mapping representation of a Markov chain and stationarity of $\pi$ under one step of the random map.
- The equality in law of the backward coalescence time and the forward coupling time of the grand coupling.
- Monotone sandwiching: for monotone update maps every trajectory stays between the trajectories from $\hat 0$ and $\hat 1$.
- Submultiplicativity $\bar d(s + t) \le \bar d(s)\, \bar d(t)$ and the rank-function bound $\Pr[X_k^{\hat 0} \ne X_k^{\hat 1}] \le \ell\, \bar d(k)$.

## Depends on

- [Distance to stationarity and total-variation mixing time](../../../../Probability/markov-chains/mixing-time-bounds/coupling-and-total-variation-mixing/distance-to-stationarity-and-mixing-time.md)
- [Uniqueness of the stationary distribution of a primitive chain](../../../../Probability/markov-chains/convergence-theorem-for-finite-markov-chains/stationary-unique.md)

## Proof depends on

- [Distance to stationarity and total-variation mixing time](../../../../Probability/markov-chains/mixing-time-bounds/coupling-and-total-variation-mixing/distance-to-stationarity-and-mixing-time.md)
- [Uniqueness of the stationary distribution of a primitive chain](../../../../Probability/markov-chains/convergence-theorem-for-finite-markov-chains/stationary-unique.md)
- [Markovian couplings bound total-variation mixing](../../../../Probability/markov-chains/mixing-time-bounds/coupling-and-total-variation-mixing/markovian-coupling-bound.md)

## Sources

- J. G. Propp and D. B. Wilson, "Exact sampling with coupled Markov chains and applications to statistical mechanics", Random Structures and Algorithms 9(1–2) (1996), 223–252, [https://doi.org/10.1002/(sici)1098-2418(199608/09)9:1/2<223::aid-rsa14>3.0.co;2-o](https://doi.org/10.1002/(sici)1098-2418(199608/09)9:1/2<223::aid-rsa14>3.0.co;2-o) (main results: exactness of coupling from the past, the monotone version, and the bound on the expected coalescence time in terms of the mixing time).

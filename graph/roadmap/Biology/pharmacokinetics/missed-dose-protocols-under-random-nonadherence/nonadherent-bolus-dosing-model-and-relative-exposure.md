# Nonadherent bolus dosing model and relative exposure

A one-compartment first-order elimination model with periodic scheduled bolus doses and
independent Bernoulli adherence defines finite-memory and consecutive-miss dosing protocols, their
large-time random pullback concentration, and dimensionless exposure statistics relative to perfect
adherence.

**One-compartment elimination and perfect adherence.** Fix dose size $D > 0$, bioavailability
$F \in (0, 1]$, distribution volume $V > 0$, elimination rate $k_e > 0$, and dosing interval
$\tau > 0$. Define the per-interval survival fraction

$$
\alpha = e^{-k_e \tau} \in (0, 1),
$$

which equals $2^{-\tau / t_{\mathrm{half}}}$ for the elimination half-life $t_{\mathrm{half}} = (\ln 2)/k_e$.

The impulsive one-compartment model is represented by exponential washout between scheduled boluses
and concentration jumps of $DF f_n/V$ at times $n\tau$. Fix a finite deterministic concentration
$c_0 \ge 0$ immediately before the bolus at time zero. Writing $c_N^+$ for concentration
immediately after dose $N$ (the [post-bolus concentration](post-bolus.md)), the model satisfies

$$
c_0^+ = c_0 + \frac{DF}{V}f_0,\qquad
c_{N+1}^+ = \alpha c_N^+ + \frac{DF}{V}f_{N+1},
$$

and

$$
c(N\tau+t)=\alpha^{t/\tau}c_N^+,\qquad 0\le t\lt \tau,
$$

where, for every $N$, the function $t \mapsto \alpha^{t/\tau} c_N^+$ has derivative $-k_e\,\alpha^{t/\tau} c_N^+$ at every real $t$.

A perfectly adherent patient ($f_n \equiv 1$) approaches the periodic limit

$$
C^{\mathrm{perf}}(t) = \alpha^{t/\tau} \frac{DF}{V} A^{\mathrm{perf}}, \qquad
A^{\mathrm{perf}} = \sum_{n=0}^\infty \alpha^n = \frac{1}{1 - \alpha}, \qquad
t \in [0, \tau),
$$

with single-interval exposure

$$
\mathrm{AUC}^{\mathrm{perf}} = \int_0^\tau C^{\mathrm{perf}}(t)\,dt = \frac{DF}{V k_e}.
$$

**Adherence process and Markov history chains.** Fix adherence probability $p \in (0, 1)$, and let
$\{\xi_n\}_{n \in \mathbb{Z}}$ be i.i.d. $\mathrm{Bernoulli}(p)$ random variables ($\xi_n = 1$
with probability $p$ if the $n$th dose is taken; $\xi_n = 0$ with probability $1 - p$ if
missed). Their law is the product of Bernoulli measures on $\{0,1\}^{\mathbb Z}$. Each of the two
history chains below is a stationary Markov chain with stationary law $\pi$ and transition matrix
$P$ in the following sense (a [history chain](history-chain.md)): each $X_n$ is measurable; $\pi$ is
nonnegative and sums to $1$; every row $P(x, \cdot)$ is nonnegative and sums to $1$;
$\sum_x \pi(x) P(x, y) = \pi(y)$ for every $y$; $\Pr(X_n = x) = \pi(x)$ for every integer $n$ and
state $x$; and for every integer $n$, every $r \ge 0$ and every sequence of states $h_0, h_1, \dots$,

$$
\Pr(X_{n+j} = h_j \text{ for } j \le r+1) = \Pr(X_{n+j} = h_j \text{ for } j \le r)\, P(h_r, h_{r+1}).
$$

The two chains are:

1. *Finite-memory history chain ($m \ge 0$).* Set
$X_n = (\xi_{n-m}, \dots, \xi_n) \in \{0, 1\}^{m+1}$ and index states as
$x = (x_{-m}, \dots, x_0) \in \{0, 1\}^{m+1}$. The transition matrix
$P \in \mathbb{R}^{2^{m+1} \times 2^{m+1}}$ has entries $P(x, y) = p$ if $y_0 = 1$, $1 - p$
if $y_0 = 0$, whenever $(x_{-m+1}, \dots, x_0) = (y_{-m}, \dots, y_{-1})$, and $0$ otherwise.
Its stationary distribution is

$$
\pi(x) = p^{s(x)}(1 - p)^{m + 1 - s(x)}, \qquad s(x) = \sum_{j=-m}^0 x_j.
$$

A finite-memory **dosing protocol** is a map $f : \{0, 1\}^{m+1} \to [0, \infty)$, with dose
multiplier $f_n = f(X_n)$.

2. *Consecutive-miss history chain on $\mathbb{Z}$.* Define $X_n \in \mathbb{Z}$ by
$X_n = 0$ if $\xi_n = \xi_{n-1} = 1$ (the [consecutive-miss history](miss-history.md)), $X_n = k \ge 1$ if $\xi_n = 1$,
$\xi_{n-1} = \dots = \xi_{n-k} = 0$, $\xi_{n-k-1} = 1$, and $X_n = -k \le -1$ if
$\xi_n = \dots = \xi_{n-k+1} = 0$, $\xi_{n-k} = 1$. If there is no preceding success, set
$X_n=0$ at a successful dose and $X_n=-1$ at a missed dose. Almost surely every integer time has
a success at or before it. The same conventions apply to deterministic sequences in the worst-case
supremum.

Its stationary law on $\mathbb{Z}$ is $\pi(k) = p^2(1 - p)^k$ for $k \ge 0$ and
$\pi(-k) = p(1 - p)^k$ for $k \ge 1$. Its transition matrix moves from state $k$, with
probability $p$ (dose taken), to $-k$ if $k < 0$ and to $0$ if $k \ge 0$, and with probability
$1 - p$ (dose missed), to $k - 1$ if $k < 0$ and to $-1$ if $k \ge 0$. A linearly bounded protocol is
$f : \mathbb{Z} \to [0, \infty)$ satisfying $0 \le f(k) \le B_0 |k| + B_1$ for constants
$B_0, B_1 > 0$.

**Canonical protocols.** Each protocol sets $f_n = 0$ whenever $\xi_n = 0$, and when
$\xi_n = 1$ specifies:

- *single dose* ($m = 0$): $f_n^{\mathrm{single}} = 1$;
- *boost* ($m = 1$, parameter $b \ge 0$): $f_n^{\mathrm{boost}} = 1$ if $\xi_{n-1} = 1$, and
$1 + b$ if $\xi_{n-1} = 0$ (specializing to *single* at $b = 0$, *double* at $b = 1$,
*fractional* at $b = \alpha$, and *$1.5$-dose* at $b = 1/2$);
- *triple dose* ($m = 2$): $f_n^{\mathrm{triple}} = 1$ if $\xi_{n-1} = 1$, $2$ if
$\xi_{n-1} = 0, \xi_{n-2} = 1$, and $3$ if $\xi_{n-1} = \xi_{n-2} = 0$;
- *all dose* (consecutive-miss chain): $f^{\mathrm{all}}(k) = k + 1$ for $k \ge 0$ and $0$ for
$k < 0$.

These canonical protocols satisfy their respective nonnegativity and boundedness conditions.

**Large-time concentration and relative exposure.** For any finite-memory or linearly bounded
protocol, the random pullback series (the [amplitude](amplitude.md))

$$
A = \sum_{n=0}^\infty \alpha^n f(X_{-n})
$$

converges almost surely. Its real-valued definition is assigned zero on nonsummable sequences. Doses
are measurable, $A$ is almost-everywhere measurable and nonnegative, and every positive absolute
moment of $A$ is finite.

With the deterministic initialization and post-bolus convention above, the finite-horizon
concentration is

$$
c(N\tau+t)
=
\alpha^{t/\tau}
\left(
c_0\alpha^N+\frac{DF}{V}\sum_{j=0}^{N}\alpha^{N-j}f(X_j)
\right).
$$

It converges in distribution as $N\to\infty$ to $C(t) = \alpha^{t/\tau} \frac{DF}{V} A$ for
$t \in [0, \tau)$. For every real $r>0$, both finite-horizon and limiting absolute moments are
finite, and

$$
\mathbb E\!\left[|c(N\tau+t)|^r\right]
\longrightarrow
\mathbb E\!\left[|C(t)|^r\right].
$$

This is convergence of moments of the laws, not convergence in $L^r$ on the original
forward-process coupling. For every adherence record $\xi$, the limiting concentration is interval
integrable on $[0, \tau]$, with interval exposure $\mathrm{AUC} = \int_0^\tau C(t)\,dt$ satisfying

$$
\mathrm{AUC}=\frac{DF}{Vk_e}(1-\alpha)A.
$$

and, for every adherence record $\xi$, the **relative exposure** random variable is

$$
Z = \frac{\mathrm{AUC}}{\mathrm{AUC}^{\mathrm{perf}}} = \frac{C(t)}{C^{\mathrm{perf}}(t)}
= \frac{A}{A^{\mathrm{perf}}} = (1 - \alpha) A,
$$

the ratio of concentrations holding for every $t \in [0, \tau)$, independent of $t$ and of $D, F, V$, with the
protocol and $\alpha$ fixed. Its mean and second moment, and the second moment of $Z-1$, are finite.
These large-time properties are those of a [protocol limit](protocol-limit.md).

The [extended sum](extended-exposure.md)
$Z_{\mathrm{ext}}(\xi) = \sum_{n \ge 0} \max\big(0, (1-\alpha)\alpha^n f(X_{-n}(\xi))\big) \in [0, \infty]$,
which keeps divergent sums, equals $Z$ almost surely. The summary statistics of $Z$ are the
**mean** $\mu = \mathbb{E}[Z]$, the **relative root-mean-square deviation**
$\Delta = \sqrt{\mathbb{E}[(Z - 1)^2]}$, the [coefficient of variation](coefficient-variation.md)
$c_{\mathrm{v}} = \sqrt{\mathrm{Var}(Z)} / \mathbb{E}[Z]$ (read as such when $\mathbb{E}[Z] > 0$),
and the **worst-case relative exposure** $\lambda = \sup_\xi Z_{\mathrm{ext}}(\xi)$, the supremum
over all deterministic adherence sequences $\xi \in \{0, 1\}^{\mathbb{Z}}$; the statement above
gives none of their values.

## Proof sketch

In the finite-memory chain, boundedness of $f$ on the finite state space $\{0, 1\}^{m+1}$ yields almost sure convergence of $A$ by the Weierstrass M-test; in the consecutive-miss chain, linear growth and Borel–Cantelli on $\pi$ yield almost sure convergence.

## Related topics

- [Moments of relative exposure for Markov dosing protocols](moments-of-relative-exposure-for-markov-dosing-protocols.md) computes $\mathbb{E}[Z]$ and $\mathbb{E}[Z^2]$ for general protocols.
- [Mean, deviation, and variability of missed-dose protocols](exposure-statistics-of-single-and-double-dose-protocols-under-random-missed-doses.md) evaluates $\mu$, $\Delta$, and $c_{\mathrm{v}}$ for the five canonical protocols.
- [Worst-case relative exposure of missed-dose protocols](worst-case-relative-exposure-of-missed-dose-protocols.md) determines $\lambda$ across these protocols.
- [Large-time drug concentration under random nonadherence](../medication-nonadherence/large-time-drug-concentration-under-random-nonadherence.md) treats the companion model with finite first-order absorption rate and correlated Markov adherence.

## Sources

- Elijah D. Counterman and Sean D. Lawley, "What should patients do if they miss a dose of medication? A theoretical approach", *Journal of Pharmacokinetics and Pharmacodynamics* 48 (2021), 873–892, <https://doi.org/10.1007/s10928-021-09777-6>; section and equation locators verified in the authors' manuscript arXiv:2102.05442 (2021), Section 2.1 (Eqs. (3), (7)–(20)), Section 3 (Eq. (24)), Section 3.5 (Eqs. (32)–(33)), Appendix Sections A.1–A.2 (Eqs. (34)–(47), (59)–(62)), and Section A.4 (Eq. (69)), <https://doi.org/10.48550/arXiv.2102.05442>.

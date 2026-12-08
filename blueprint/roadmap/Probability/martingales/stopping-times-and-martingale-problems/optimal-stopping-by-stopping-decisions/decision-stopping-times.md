# Stopping times built from stopping decisions

Let $N$ and $d$ be positive integers and $X = (X_n)_{n=0}^{N}$ an $\mathbb{R}^d$-valued discrete-time Markov process on a
probability space $(\Omega, \mathcal F, P)$, with $\mathcal F_n = \sigma(X_0, \dots, X_n)$: for every $n < N$ and bounded Borel $f$,
$E[f(X_{n+1}) \mid \mathcal F_n] = E[f(X_{n+1}) \mid X_n]$ almost surely.

An *$X$-stopping time* is a random variable $\tau : \Omega \to \{0, 1, \dots, N\}$ with $\{\tau = n\} \in \mathcal F_n$ for every $n$; for
$0 \le n \le N$ let $\mathcal T_n$ be the set of $X$-stopping times with $n \le \tau \le N$. With the index set $\{0, \dots, N\}$ and the
filtration $(\mathcal F_n)$, these are exactly the [stopping times](../filtrations-and-stopping-times.md) that take no value $\infty$, since
$\{\tau \le n\} = \bigcup_{m \le n}\{\tau = m\}$ and $\{\tau = n\} = \{\tau \le n\} \setminus \{\tau \le n - 1\}$ with $\mathcal F_m \subseteq \mathcal F_n$ for $m \le n$. Let
$g : \{0, 1, \dots, N\} \times \mathbb{R}^d \to \mathbb{R}$ be measurable with $E|g(n, X_n)| < \infty$ for every $n$, and let

$$
V_n = \sup_{\tau \in \mathcal T_n} E\,g(\tau, X_\tau),\qquad 0 \le n \le N .
$$

For $n \in \{0, \dots, N\}$ and measurable *stopping decisions* $f_n, f_{n+1}, \dots, f_N : \mathbb{R}^d \to \{0, 1\}$ with
$f_N \equiv 1$, the random variable

$$
\tau_n = \sum_{m=n}^{N} m\,f_m(X_m)\prod_{j=n}^{m-1}\bigl(1 - f_j(X_j)\bigr)
$$

(the empty product being $1$) is the first date $m \ge n$ with $f_m(X_m) = 1$, and it is a stopping time in
$\mathcal T_n$. For $n = N$ it is the constant $N$, the only element of $\mathcal T_N$.

## Depends on

- [Filtrations and stopping times](../filtrations-and-stopping-times.md)
- [Conditional expectation given a σ-field](../../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

None. That $\tau_n$ is a stopping time in $\mathcal T_n$ is immediate from the formula: $\{\tau_n = m\}$ is determined by $X_n, \dots, X_m$.

## Sources

- S. Becker, P. Cheridito and A. Jentzen, "Deep optimal stopping", *Journal of Machine Learning Research* 20(74):1–25, 2019, <https://jmlr.org/papers/v20/18-232.html>, Section 2: the set-up, problem (1), the integrability condition (2), the auxiliary problems (4), the representation (5) with its footnote on the empty product, and the statement that (5) defines a stopping time in $\mathcal T_n$. The source assumes that $X$ is a Markov process; the one-step form of the Markov property is written out here.

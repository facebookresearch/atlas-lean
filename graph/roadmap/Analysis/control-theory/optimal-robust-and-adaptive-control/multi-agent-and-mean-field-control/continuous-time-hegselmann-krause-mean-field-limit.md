# Clustering in continuous-time and Eulerian bounded-confidence opinion dynamics

In the continuous-time bounded-confidence model of Blondel–Hendrickx–Tsitsiklis, almost every initial opinion vector has a unique solution that preserves the mean and converges to clusters at least $1$ apart, with an agent-continuum limit on bounded time intervals; in the discrete-time Eulerian Krause model of Canuto–Fagnani–Tilli, measures converge to a limit made of atoms at least $R$ apart.

Both models are variants of the [Hegselmann–Krause bounded-confidence opinion model](../../../../Dynamics/topological-symbolic-dynamics/opinion-and-coordination-dynamics/hegselmann-krause-bounded-confidence-model.md).

**Continuous time, finitely many agents (Blondel–Hendrickx–Tsitsiklis, Section 2).** Opinions $x(t) = (x_1(t), \dots, x_n(t)) \in \mathbb{R}^n$ solve the integral equation

$$
x_i(t) = x_i(0) + \int_0^t \sum_{j :\, |x_i(\tau) - x_j(\tau)| < 1} \bigl(x_j(\tau) - x_i(\tau)\bigr)\, d\tau \qquad (1 \le i \le n), \tag{2.1}
$$

the integral form of $\dot{x}_i = \sum_{j : |x_i - x_j| < 1} (x_j - x_i)$. An initial condition $\tilde{x} \in \mathbb{R}^n$ is **proper** if (a) exactly one $x : \mathbb{R}_+ \to \mathbb{R}^n$ satisfies (2.1) with $x(0) = \tilde{x}$; (b) the set of times at which $x$ is not differentiable is at most countable and has no accumulation point; and (c) $x_i(t) = x_j(t)$ for some $t$ implies $x_i(t') = x_j(t')$ for all $t' \ge t$. Let $F$ be the set of $\tilde{s} \in \mathbb{R}^n$ such that, for all $i, j$, either $\tilde{s}_i = \tilde{s}_j$ or $|\tilde{s}_i - \tilde{s}_j| \ge 1$.

1. (**Theorem 1.**) Almost every $\tilde{x} \in \mathbb{R}^n$ (for Lebesgue measure) is a proper initial condition.
2. (**Proposition 1.**) Along a proper solution, the average $\bar{x}(t) = \frac{1}{n} \sum_i x_i(t)$ is constant and $V(x(t)) = \sum_i (x_i(t) - \bar{x}(t))^2$ is nonincreasing; outside a countable set of times, $\frac{d}{dt} V(x(t))$ is negative if $x(t) \notin F$ and zero if $x(t) \in F$.
3. (**Theorem 2.**) Every proper solution converges to a limit $x^* \in F$: if $x_i^* \ne x_j^*$ then $|x_i^* - x_j^*| \ge 1$.

**Continuous time, agent continuum (Blondel–Hendrickx–Tsitsiklis, Sections 3–4).** Agents are indexed by $I = [0, 1]$; $Y$ is the set of bounded measurable $\tilde{x} : I \to \mathbb{R}$, and $x : I \times \mathbb{R}_+ \to \mathbb{R}$, $(\alpha, t) \mapsto x_t(\alpha)$, solves

$$
x_t(\alpha) = \tilde{x}_0(\alpha) + \int_0^t \int_{\beta :\, |x_\tau(\alpha) - x_\tau(\beta)| < 1} \bigl(x_\tau(\beta) - x_\tau(\alpha)\bigr)\, d\beta\, d\tau \qquad \text{for every } t \text{ and every } \alpha \in I. \tag{3.2}
$$

For $m, M > 0$, $X_m^M$ is the set of nondecreasing $\tilde{x} : I \to \mathbb{R}$ with $m \le (\tilde{x}(\beta) - \tilde{x}(\alpha))/(\beta - \alpha) \le M$ for all $\beta \ne \alpha$; $\tilde{x}$ is **regular** if it lies in some $X_m^M$. For a nondecreasing vector $\xi \in \mathbb{R}^n$, $G(\xi)(\alpha) = \xi_i$ for $\alpha \in [\frac{i-1}{n}, \frac{i}{n})$ and $G(\xi)(1) = \xi_n$.

4. (**Theorem 4.**) If $\tilde{x}_0 \in X_m^M$, the differential model (3.1), $\frac{d}{dt} x_t(\alpha) = \int_{\beta :\, |x_t(\alpha) - x_t(\beta)| < 1} (x_t(\beta) - x_t(\alpha))\, d\beta$, and the integral model (3.2) have a unique and common solution $x$, and $m e^{-t} \le (x_t(\beta) - x_t(\alpha))/(\beta - \alpha) \le M e^{4t/m}$ for every $t$ and $\beta \ne \alpha$.
5. (**Theorem 7.**) Let $\tilde{x}_0$ be regular, with solution $x$, and let $(\xi^{\langle n \rangle})_{n > 0}$ be nondecreasing vectors $\xi^{\langle n \rangle}(0) \in \mathbb{R}^n$ with $\lim_{n \to \infty} \|G(\xi^{\langle n \rangle}(0)) - \tilde{x}_0\|_\infty = 0$, each a proper initial condition with unique solution $\xi^{\langle n \rangle}(t)$ of (2.1). Then for every $T$ and every $\varepsilon > 0$ there exists $n'$ such that $\|G(\xi^{\langle n \rangle}(t)) - x_t\|_\infty \le \varepsilon$ for all $t \in [0, T]$ and $n \ge n'$.

**Discrete time, Eulerian model (Canuto–Fagnani–Tilli, Sections 2–3).** Let $\xi : \mathbb{R}^q \to \mathbb{R}$ be nonnegative, bounded, measurable and symmetric ($\xi(x) = \xi(-x)$), and let $\tau > 0$ satisfy $\tau \|\xi\|_\infty < 1$. For a Borel probability measure $\mu_0$ on $\mathbb{R}^q$ set

$$
\mu_{t+1} = \gamma_t \# \mu_t, \qquad \gamma_t(x) = x + \tau V_t(x), \qquad V_t(x) = \int (y - x)\, \xi(y - x)\, d\mu_t(y) \qquad (t = 0, 1, 2, \dots).
$$

6. (**Theorem 3.1.**) If $\mu_0$ has finite second moment, the second moments of $\mu_t$ are nonincreasing and $\mu_t$ converges weak-$*$ as $t \to \infty$ to a probability measure $\mu_\infty$: $\lim_{t \to \infty} \int \eta\, d\mu_t = \int \eta\, d\mu_\infty$ for every continuous $\eta$ with compact support.
7. (**Remark 3.2.**) The convergence $\mu_t \to \mu_\infty$ holds in every Wasserstein distance $W_p$ with $p \in [1, 2)$.
8. (**Proposition 3.3.**) If there exist $R > 0$ and $\delta > 0$ with $\xi(x) \ge \delta$ whenever $\|x\| < R$, then $\mu_\infty$ is purely atomic and its atoms are at distance at least $R$ from one another.

## Remarks

The source's claims beyond the statement above. Canuto–Fagnani–Tilli (Section 2) on the continuous-time version: "There is a natural continuous-time version of the system we have introduced. It is sufficient to consider $\dot{x}_j(t) = u_j(t)$ where now $t \in \mathbb{R}_+$, with the same choice for the velocities $u_j(t)$ as in (2.2). In this paper we will not consider the continuous-time model, whose study is deferred to a future paper."

## Depends on

- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md): the distances $W_p$ in Remark 3.2.

## Proof depends on

None.

## Sources

- [V. D. Blondel, J. M. Hendrickx, and J. N. Tsitsiklis, Continuous-time average-preserving opinion dynamics with opinion-dependent communications, *SIAM J. Control Optim.* 48 (2010), 5214–5240](https://doi.org/10.1137/090766188), Section 2, Theorem 1, Proposition 1 and Theorem 2; Section 3, equation (3.2) and Theorem 4; Section 4, Theorem 7.
- [C. Canuto, F. Fagnani, and P. Tilli, An Eulerian approach to the analysis of Krause's consensus models, *SIAM J. Control Optim.* 50 (2012), 243–265](https://doi.org/10.1137/100793177), Section 2, equations (2.5)–(2.7); Section 3, Theorem 3.1, Remark 3.2 and Proposition 3.3.

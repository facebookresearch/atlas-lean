# Liggett's Hille–Yosida construction of infinite-volume interacting particle systems

For continuous local transition measures $c_T(\eta, d\zeta)$ on finite subsets $T \subset S$ with uniformly bounded total oscillation $M < \infty$, the closure of the pre-generator $\mathcal{L}$ generates a unique Feller Markov semigroup on $C(\{0, 1\}^S)$.

Let $S$ be a countable set and let $X = \{0, 1\}^S$ carry the compact product topology. For each finite subset $T \subset S$ and $\eta \in X$, let $c_T(\eta, d\zeta)$ be a finite nonnegative measure on $\{0, 1\}^T$ depending continuously on $\eta$, representing local transition rates on $T$ (encompassing both single-site spin flips $|T| = 1$ and two-site exchanges $|T| = 2$ such as simple exclusion). Let $c_T = \sup_\eta c_T(\eta, \{0, 1\}^T)$ and let $c_T(u)$ be the maximal total-variation difference of $c_T(\eta, \cdot)$ and $c_T(\zeta, \cdot)$ over configurations agreeing off $u$, assuming Liggett's bounds

$$
\sup_{x \in S} \sum_{T \ni x} c_T < \infty, \qquad M := \sup_{x \in S} \sum_{T \ni x} \sum_{u \ne x} c_T(u) < \infty.
$$

Let $D(X)$ be the dense space of $f \in C(X)$ with finite triple-norm $|\!|\!|f|\!|\!| := \sum_{x \in S} \Delta_f(x) < \infty$, where $\Delta_f(x) = \sup_\eta |f(\eta^x) - f(\eta)|$, and define the pre-generator on $D(X)$ by

$$
(\mathcal{L} f)(\eta) = \sum_{T \subset S \text{ finite}} \int_{\{0, 1\}^T} \bigl(f(\eta^\zeta) - f(\eta)\bigr)\, c_T(\eta, d\zeta),
$$

where $\eta^\zeta$ replaces $\eta$ by $\zeta$ on $T$. Then the closure $\overline{\mathcal{L}}$ in $C(X)$ generates a unique Feller Markov semigroup $(T_t)_{t \ge 0}$ on $C(X)$ satisfying the triple-norm growth bound $|\!|\!|T_t f|\!|\!| \le e^{(M - \varepsilon)t} |\!|\!|f|\!|\!|$ (where $\varepsilon \ge 0$ is the infimal self-flip rate).

## Depends on

- [Poisson construction of finite interacting particle systems](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/poisson-construction-of-finite-interacting-particle-systems.md)

## Proof depends on

- [Poisson construction of finite interacting particle systems](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/poisson-construction-of-finite-interacting-particle-systems.md)

## Sources

- T. M. Liggett, *Interacting Particle Systems*, Classics in Mathematics, Springer (2005), [Springer](https://link.springer.com/book/10.1007/b138374), Chapter I, Section 3, Theorem 3.9 (pp. 27–33).
- T. M. Liggett, *Stochastic Interacting Systems: Contact, Voter and Exclusion Processes*, Grundlehren der mathematischen Wissenschaften 324, Springer (1999), [Springer](https://link.springer.com/book/10.1007/978-3-662-03990-8), Chapter 1, Section 1.1.

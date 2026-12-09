# Superhedging outer measure on price paths

Fix $T \in (0, \infty)$, let $\Omega = C([0, T], \mathbb R^d)$ with coordinate process $S_t(\omega) = \omega(t)$ and natural filtration $\mathcal F_t = \sigma(S_s : s \le t)$, and write $S_{s,t} = S_t - S_s$. Inequalities between functions on $\Omega$ hold for every $\omega$.

- A *simple strategy* is

    $$H_t(\omega) = \sum_{n \ge 0} F_n(\omega)1_{(\tau_n(\omega), \tau_{n+1}(\omega)]}(t)$$

    with stopping times $0 = \tau_0 < \tau_1 < \cdots$, all but finitely many equal to $\infty$ at each $\omega$, and bounded $\mathcal F_{\tau_n}$-measurable $F_n : \Omega \to \mathbb R^d$; its integral is $(H \cdot S)_t = \sum_n F_n S_{\tau_n \wedge t, \tau_{n+1} \wedge t}$. For $\lambda > 0$, $H$ is *$\lambda$-admissible*, $H \in \mathcal H_\lambda$, if $(H \cdot S)_t(\omega) \ge -\lambda$ for all $\omega$ and $t$.

- The *superhedging expectation* of $X : \Omega \to [0, \infty]$ is

    $$\bar E[X] = \inf\{\lambda > 0 : \exists (H^n) \subseteq \mathcal H_\lambda,\ \liminf_n (\lambda + (H^n \cdot S)_T(\omega)) \ge X(\omega) \ \forall \omega\},$$

    and the *outer measure* of $A \subseteq \Omega$ is $\bar P(A) = \bar E[1_A]$.

- $A$ is a *null set* if $\bar P(A) = 0$, and a property holds *for typical price paths* if the set where it fails is a null set.
- On functionals identified when they agree for typical price paths, $d(X, Y) = \bar E[|X - Y| \wedge 1]$; on processes identified when they agree at all times for typical price paths, $d_\infty(X, Y) = \bar E[\|X - Y\|_\infty \wedge 1]$.
- For each $n$ and coordinate $i$, let $\sigma^{n,i}_0 = 0$ and

    $$\sigma^{n,i}_{k+1} = \inf\{t \ge \sigma^{n,i}_k : |S^i_t - S^i_{\sigma^{n,i}_k}| \ge 2^{-n}\}$$

    and set

    $$V^n_T = \sum_{i=1}^d \sum_k (S^i_{\sigma^{n,i}_{k+1} \wedge T} - S^i_{\sigma^{n,i}_k \wedge T})^2$$

    The event $\{\langle S\rangle_T \le c\}$ is the event that $\langle S\rangle_T = \lim_n V^n_T$ exists and is at most $c$.

- For $c > 0$,

    $$d_c(X, Y) = \bar E[(\|X - Y\|_\infty \wedge 1)1_{\{\langle S\rangle_T \le c\}}]$$

    and $d_{\mathrm{loc}}(X, Y) = \sum_{n \ge 1} 2^{-n} d_{2^n}(X, Y)$.

## Sources

- N. Perkowski and D. J. Prömel, "Pathwise stochastic integrals for model free finance", *Bernoulli* 22(4):2486–2520, 2016, <https://doi.org/10.3150/15-BEJ735>, read from the ISI/BS electronic reprint arXiv:1311.6187v4, which differs from the original only in pagination and typographic detail: Section 2.1, the definition of simple and $\lambda$-admissible strategies, Definitions 2.1 and 2.5; Section 2.4, the expectation operator and $d$; Section 3, the stopping times $\sigma^{n,i}_k$, Lemma 3.4's reading of $\{\langle S\rangle_T \le c\}$, and the distances $d_\infty$, $d_c$, $d_{\mathrm{loc}}$.

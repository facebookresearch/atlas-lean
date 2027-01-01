# Type 2 survival, subcritical Markov environment

A two-type decomposable branching process starts from one type 1 individual. Type 1 individuals reproduce in a subcritical random environment driven by a stationary Markov chain, and type 2 individuals reproduce critically in a constant environment. The page asks how fast the probability that type 2 individuals are still alive at time $n$ decays.

**Model.** A two-type Bienaymé–Galton–Watson process $(X_n, Z_n)$ starts from one type 1 individual. Here $X_n$ and $Z_n$ are the numbers of type 1 and type 2 individuals at time $n$, and $X_0 = 1$, $Z_0 = 0$. Type 1 individuals may produce daughters of both types, but type 2 individuals produce only type 2 daughters. Type 2 individuals reproduce independently with a fixed offspring generating function $h(s) = \mathbb E[s^{\eta}]$, where $\eta$ is the number of daughters of a type 2 mother. This function is critical with finite variance:

$$ m_1 = h'(1) = 1, \qquad m_2 = h''(1) \in (0, \infty). $$

The environment is an irreducible, aperiodic, positive recurrent Markov chain $(e_n)_{n \ge 0}$ on the states $\{1, 2, \dots\}$, started from its stationary distribution $(\pi_1, \pi_2, \dots)$. Each state $i$ has a bivariate generating function $f^{(i)}(s_1, s_2)$. Type 1 individuals in generation $n$ produce type 1 and type 2 daughters $(\xi_1, \xi_2)$ according to $f_n(s_1, s_2) = f^{(e_n)}(s_1, s_2) = \mathbb E[s_1^{\xi_1}s_2^{\xi_2}]$. Write $\mu_{1,k} = \partial_1 f_k(1,1)$ for the mean number of type 1 daughters in generation $k$, $\zeta_k = \log \mu_{1,k}$, and $\zeta = \log \mu_1$ for the stationary marginal of $\zeta_k$.

**Embedded process.** Let the return times of the environment be $\tau_0 = 0$ and $\tau_{k+1} = \min\{n > \tau_k : e_n = e_0\}$. Let $\tau = \tau_1$ and $a = \mathbb E[\tau]$. The embedded process $(\hat X_n, \hat Z_n) = (X_{\tau_n}, Z_{\tau_n})$ is a decomposable branching process in an IID environment with particle types $\hat 1$ and $\hat 2$. Its type $\hat 1$ particles reproduce according to the random generating function

$$ \hat f(s_1, s_2) = f^{(e_0)}\big(f^{(e_1)}\big(\dots\big(f^{(e_{\tau-1})}(s_1, s_2), h(s_2)\big)\dots\big), h_{\tau-1}(s_2)\big), $$

and its type $\hat 2$ particles reproduce according to $\hat h = h_\tau$, where $h_k$ is the $k$-fold iterate of $h$. Let $(\hat\xi_1, \hat\xi_2)$ be the numbers of type $\hat 1$ and type $\hat 2$ daughters of a type $\hat 1$ particle. Write $\hat\mu_1 = \partial_1 \hat f(1,1)$, $\hat\mu_2 = \partial_1^2 \hat f(1,1)$, $\hat\theta_1 = \partial_2 \hat f(1,1)$, $\hat\theta_2 = \partial_2^2 \hat f(1,1)$, with partial derivatives in $s_1$ and $s_2$ taken at $s_1 = s_2 = 1$. Write $\hat\zeta = \log \hat\mu_1 = \sum_{k=0}^{\tau-1} \zeta_k$.

**Assumptions.** The type 1 line is subcritical,

$$ \mathbb E[\zeta] < 0, \qquad \mathrm{Var}[\zeta] \in (0,\infty). $$

There is $\hat\kappa \in (0,\infty)$ with $\mathbb E[\hat\mu_1^{\hat\kappa}] = 1$. For some $\delta > 0$, $0 < \mathbb E[\hat\xi_2^{\hat\kappa+\delta}] < \infty$ and $\mathbb E[\hat\theta_1^{\hat\kappa}] < \infty$. Either $\hat\kappa > 1$ with $\mathbb E|\hat\xi_1|^{\hat\kappa} < \infty$, or $0 < \hat\kappa \le 1$ with $\mathbb E\big[|\hat\mu_2 - \hat\mu_1^2|^{\hat\kappa} + |\hat\theta_2 - \hat\theta_1^2|^{\hat\kappa}\big] < \infty$. Finally, the return times have the tail

$$ \mathbb P[\tau > x] = o\big(x^{-1-\min(\hat\kappa, 1)}\big), \qquad x \to \infty. $$

**The constant.** Let $\hat W_T$ be the total number of type $\hat 2$ daughters produced by all type $\hat 1$ particles that ever live. Let $\hat C \in (0,\infty)$ be the constant with $\mathbb P[\hat W_T > y] \sim \hat C y^{-\hat\kappa}$ as $y \to \infty$. Here $a(y) \sim b(y)$ means that $a(y)/b(y) \to 1$. Let $\Gamma$ be Euler's gamma function, and put

$$ \hat K = \begin{cases} \hat C\, \Gamma(1-\hat\kappa) \left(\dfrac{2}{m_2 a}\right)^{\hat\kappa}, & \hat\kappa < 1,\\ \dfrac{2}{m_2 a}\, \hat C, & \hat\kappa = 1,\\ \dfrac{2}{m_2 a}\displaystyle\int_0^\infty \mathbb P[\hat W_T > x]\,dx, & \hat\kappa > 1,\end{cases} \qquad q_{\hat\kappa}(n) = \begin{cases} n^{-\hat\kappa}, & \hat\kappa < 1,\\ n^{-1}\log n, & \hat\kappa = 1,\\ n^{-1}, & \hat\kappa > 1.\end{cases} $$

**Theorem.** An analogous statement holds when the environment is a Markov chain, with $\kappa$ replaced by the corresponding constant of the process embedded at the return times of the environment, under an additional tail condition on those return times. That is, as for an IID environment in [Type 2 survival, subcritical IID environment](type-2-survival-subcritical-iid-environment.md), under the assumptions above the constant $\hat K \in (0,\infty)$ satisfies

$$ \mathbb P[Z_n > 0] \sim a^{\min(1, \hat\kappa)}\, \hat K\, q_{\hat\kappa}(n), \qquad n \to \infty. $$

## Sources

- Vladimir Vatutin, Elena Dyakonova, Peter Jagers, Serik Sagitov, "A decomposable branching process in a Markovian environment", arXiv:1209.6596 (2012), Sections 2–3 (the decomposable process and its random environments); Section 3.2 (embedded process, (12)–(14)); Section 7, Theorem 6, (49)–(50), (54)–(55). <https://doi.org/10.48550/arXiv.1209.6596>. Published version: International Journal of Stochastic Analysis 2012 (2012), 1–24, <https://doi.org/10.1155/2012/694285>; the locator refers to the arXiv version.

# Finite-time error bounds for TD learning with linear function approximation

Linear TD(0) has explicit finite-time error bounds: of order 1/sqrt T with constant steps and 1/T with decaying steps for i.i.d. observations, and similar bounds with a mixing-time factor for projected TD on a single Markov trajectory.

**Theorem (finite-time analysis of linear TD).** Let a policy induce a Markov chain with stationary distribution $\pi$, rewards bounded by $r_{\max}$ and discount $\gamma \in [0, 1)$; let features satisfy $\|\phi(s)\|_2 \le 1$, let $\Sigma = \mathbb{E}_{s \sim \pi}[\phi(s)\phi(s)^\top]$ have smallest eigenvalue $\omega > 0$, and let $\theta^*$ be the TD fixed point. With $g_t(\theta) = \bigl( r_t + \gamma \phi(s_t')^\top \theta - \phi(s_t)^\top \theta \bigr) \phi(s_t)$, TD(0) is $\theta_{t+1} = \theta_t + \alpha_t g_t(\theta_t)$, and $\bar\theta_T = \frac1T \sum_{t < T} \theta_t$. Write $\|V_\theta - V_{\theta^*}\|_D^2 = \mathbb{E}_{s \sim \pi}[(\phi(s)^\top (\theta - \theta^*))^2]$.

1. (i.i.d. observations.) Suppose the transitions $(s_t, r_t, s_t')$ are i.i.d. with $s_t \sim \pi$, and let $\sigma^2 = \mathbb{E}\|g_t(\theta^*)\|_2^2$.
   (a) For $T \ge (8/(1 - \gamma))^2$ and $\alpha_t = 1/\sqrt T$: $\mathbb{E} \|V_{\theta^*} - V_{\bar\theta_T}\|_D^2 \le \dfrac{\|\theta^* - \theta_0\|_2^2 + 2\sigma^2}{\sqrt T (1 - \gamma)}$.

   (b) For a constant step $\alpha_t = \alpha_0 \le \omega (1 - \gamma)/8$:

$$
\mathbb{E}\|\theta^* - \theta_T\|_2^2 \le e^{-\alpha_0 (1 - \gamma) \omega T} \|\theta^* - \theta_0\|_2^2 + \alpha_0 \frac{2\sigma^2}{(1 - \gamma)\omega} .
$$

   (c) For $\alpha_t = \beta/(\lambda + t)$ with $\beta = 2/((1 - \gamma)\omega)$ and $\lambda = 16/((1 - \gamma)^2 \omega)$: $\mathbb{E}\|\theta^* - \theta_T\|_2^2 \le \nu / (\lambda + T)$ with $\nu = \max\Bigl\{ \dfrac{8\sigma^2}{(1 - \gamma)^2 \omega^2}, \dfrac{16 \|\theta^* - \theta_0\|_2^2}{(1 - \gamma)^2 \omega} \Bigr\}$.

   Each bound contains the initial error $\|\theta^* - \theta_0\|_2^2$, so none vanishes in the noiseless case $\sigma = 0$ unless $\theta_0 = \theta^*$.
2. (Markov observations.) Suppose the states come from a single trajectory of a chain satisfying the source's uniform geometric mixing assumption, with mixing time $\tau^{\mathrm{mix}}(\epsilon)$, and run projected TD(0), $\theta_{t+1} = \Pi_{R}\bigl( \theta_t + \alpha_t g_t(\theta_t) \bigr)$ onto the Euclidean ball of radius $R \ge \|\theta^*\|_2$; let $G = r_{\max} + 2R$. With $\alpha_t = 1/\sqrt T$,

$$
\mathbb{E} \bigl\| V_{\theta^*} - V_{\bar\theta_T} \bigr\|_D^2 \le \frac{\|\theta^* - \theta_0\|_2^2 + G^2 \bigl( 9 + 12 \, \tau^{\mathrm{mix}}(1/\sqrt T) \bigr)}{2 \sqrt T (1 - \gamma)} ;
$$

with a constant step $\alpha_0 < 1/(2\omega(1 - \gamma))$, $\mathbb{E}\|\theta^* - \theta_T\|_2^2 \le e^{-2\alpha_0 (1 - \gamma)\omega T} \|\theta^* - \theta_0\|_2^2 + \alpha_0 \frac{G^2 (9 + 12 \tau^{\mathrm{mix}}(\alpha_0))}{2(1 - \gamma)\omega}$; and with $\alpha_t = 1/(\omega (t + 1)(1 - \gamma))$, $\mathbb{E}\|V_{\theta^*} - V_{\bar\theta_T}\|_D^2 \le \dfrac{G^2 (9 + 24 \tau^{\mathrm{mix}}(\alpha_T))}{T (1 - \gamma)^2 \omega} (1 + \log T)$.

## Expansion

The analysis treats the expected TD direction $\bar g(\theta)$ as a pseudo-gradient: $\langle \theta^* - \theta, \bar g(\theta) \rangle \ge (1 - \gamma) \|V_{\theta^*} - V_\theta\|_D^2$, which plays the role of strong convexity in a standard SGD analysis, together with the bound $\mathbb{E}\|g_t(\theta)\|_2^2 \le 2\sigma^2 + 8\|V_\theta - V_{\theta^*}\|_D^2$ in the i.i.d. case. For Markov data, projection bounds the iterates and a coupling argument controls the bias between the Markov sample and a stationary one at lag $\tau^{\mathrm{mix}}$. Pages needed: the pseudo-gradient inequality, the i.i.d. distance recursion, the decaying-step analysis via the minimal eigenvalue $\omega$, the projection-bounded iterates, and the mixing-time bias lemma.

## Depends on

- [Discounted TD(0) with sampled rewards and transitions converges](../sampled-discounted-td0-converges.md)

## Proof depends on

- [Discounted TD(0) with sampled rewards and transitions converges](../sampled-discounted-td0-converges.md)

## Sources

- J. Bhandari, D. Russo and R. Singal, *A finite time analysis of temporal difference learning with linear function approximation*, Operations Research 69(3), 950-973, 2021, Theorems 2 and 3, with numbering as in arXiv:1806.02450v2. <https://doi.org/10.1287/opre.2020.2024>

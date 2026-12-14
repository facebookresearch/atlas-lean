# Message passing and edge-based models for non-Markovian SIR

**Setting.** Let $(p_k)_{k \ge 0}$ be a [degree distribution](is-degree-law.md) with finite positive mean $\langle k\rangle = \sum_k k p_k$, let $z \in [0, 1]$ be the initially susceptible fraction, and let $\tau$ (transmission delay) and $q$ (infectious duration) be [probability densities of nonnegative waiting times](is-waiting-density.md), extended by $0$ to negative ages. Put

$$G_0(x) = \sum_k p_k x^k, \qquad G_1(x) = \frac{1}{\langle k\rangle}\sum_k k p_k x^{k-1},$$

$\xi_r(a) = \int_a^\infty r$ for the survival function and $r/\xi_r$ for the [hazard](hazard.md) of a density $r$ (written $\zeta = \tau/\xi_\tau$ and $\rho = q/\xi_q$), and $f(a) = \tau(a)\,\xi_q(a)$.

**Random tree.** Under the [configuration tree law](is-configuration-tree-law.md), a rooted tree carries [independent marks](tree-marks.md): the root has $k$ children with probability $p_k$ and every other vertex has $k$ children with probability $(k+1)p_{k+1}/\langle k\rangle$; each vertex is initially infected with probability $1 - z$, and has a transmission delay with density $\tau$ and an infectious duration with density $q$. The [infection time](infection-time.md) of a vertex is the least, over the initially infected vertices among the vertex and its descendants, of the sum of the delays along the path from that vertex up to the given vertex (the given vertex excluded; $0$ when they coincide), and is infinite through a path on which some delay is not less than the duration of the same vertex. The [cavity attempt time](cavity-attempt-time.md) of the first child of the root is its infection time plus its delay if its delay is less than its duration, and is infinite otherwise.

**Message-passing (MP) model.** A [solution](mpcore.md) is a function $H$, continuous on $[0, \infty)$ with $H(0) = 1$ and values in $[0, 1]$, with functions $S, I, R$ such that for every $t \ge 0$

$$H(t) = 1 - \int_0^t f(a)\Big(1 - z\,G_1\big(H(t - a)\big)\Big)\,da, \qquad S(t) = z\,G_0\big(H(t)\big),$$

$$R(t) = \int_0^t q(a)\big(1 - S(t-a)\big)\,da, \qquad I(t) = 1 - S(t) - R(t).$$

It is the [greatest bounded solution](is-mp.md) if every solution $H'$ satisfies $H'(t) \le H(t)$ for $t \ge 0$.

**Edge-based compartmental model (EBCM), integrated form.** For a measure $B$ on $\mathbb R$, a weight $w$ and $t \ge 0$, let $A_w(B, t)$ be the [age distribution](age-measure.md) at time $t$: the image of $B$ restricted to $[0, t]$ under $s \mapsto t - s$, with density $w(t - s)$. A [solution](ebcmcore.md) is a function $\Theta$, continuous on $[0, \infty)$ with $\Theta(0) = 1$ and values in $[0, 1]$, with functions $S, I, R$ and measures $B$ (edge incidence) and $C$ (node incidence) that vanish on $(-\infty, 0)$ and have total mass at most $1$, such that for almost every $t \ge 0$ the hazards $\zeta$ and $\rho$ are integrable against $A_{\xi_\tau \xi_q}(B, t)$ and $A_{\xi_q}(C, t)$ respectively, and for every $t \ge 0$ the fluxes below are integrable on $[0, t]$ and

$$\Theta(t) = 1 - \int_0^t \!\int \zeta \, dA_{\xi_\tau\xi_q}(B, s)\, ds, \qquad B([0, t]) = 1 - z\,G_1\big(\Theta(t)\big), \qquad S(t) = z\,G_0\big(\Theta(t)\big),$$

$$C([0, t]) = 1 - S(t), \qquad I(t) = A_{\xi_q}(C, t)(\mathbb R), \qquad R(t) = \int_0^t \!\int \rho \, dA_{\xi_q}(C, s)\, ds .$$

It is the [greatest bounded solution](is-ebcm.md) if every solution $\Theta'$ satisfies $\Theta'(t) \le \Theta(t)$ for $t \ge 0$.

**Theorem.** A greatest bounded MP solution and a greatest bounded EBCM solution exist. For any greatest bounded MP solution $(H, S, I, R)$, any greatest bounded EBCM solution $(\Theta, S', I', R', B, C)$, and every $t \ge 0$: $\Theta(t) = H(t)$, $S'(t) = S(t)$, $I'(t) = I(t)$ and $R'(t) = R(t)$; and, for the random tree above, $\Theta(t)$ is the probability that the cavity attempt time exceeds $t$, $S'(t)$ the probability that the infection time of the root exceeds $t$, $I'(t)$ the probability that the root has been infected by time $t$ and its infection time plus its duration exceeds $t$, and $R'(t)$ the probability that its infection time plus its duration is at most $t$.

## Sources

- N. Sherborne, J. C. Miller, K. B. Blyuss, I. Z. Kiss, "Mean-field models for non-Markovian epidemics on networks", Journal of Mathematical Biology 76 (2018) 755–778, Section 2 (Eq. 1; MP model, Eqs. 2–5; hazards, Eq. 6; EBCM, Eqs. 8a–8k; Theorem 1 with proof), <https://doi.org/10.1007/s00285-017-1155-0> (PMC5772140). Theorem 1 states that the two models give identical trajectories; the sources do not prove the existence clauses or the characterization by greatest bounded solutions, and the EBCM is stated here in an integrated form, with incidence measures and age distributions, in place of the transport equations of Eqs. 8a–8k.
- B. Karrer, M. E. J. Newman, "Message passing approach for general epidemic models", Physical Review E 82 (2010) 016101, <https://doi.org/10.1103/PhysRevE.82.016101>.

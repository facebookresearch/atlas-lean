# Basic offspring number and feedback elimination by sterile male releases

**Model.** For *Aedes* mosquitoes, let $E$ be the aquatic phase, $M$ fertile males and $F$ females inseminated by fertile males. The uncontrolled system is

$$
\dot E = \beta_E F\Bigl(1 - \frac{E}{K}\Bigr) - (\nu_E + \delta_E)E, \qquad
\dot M = (1-\nu)\nu_E E - \delta_M M, \qquad
\dot F = \nu\nu_E E - \delta_F F,
$$

with positive parameters (egg-laying rate $\beta_E$, carrying capacity $K$, emergence rate $\nu_E$, female fraction $\nu \in (0,1)$, mortalities $\delta_E, \delta_M, \delta_F$). Releasing sterile males at rate $u(t) \ge 0$ adds $\dot M_s = u - \delta_s M_s$, with mortality $\delta_s > 0$, and replaces the female recruitment by $\nu\nu_E E\,M/(M + \gamma M_s)$, where $\gamma > 0$ is the relative mating competitiveness of sterile males; the fraction $M/(M + \gamma M_s)$ is read as $0$ when $M + \gamma M_s = 0$. A solution of the controlled system is a quadruple $(E, M, F, M_s)$ of functions that, at every $t \ge 0$, have right derivatives given by these equations at $(E(t), M(t), F(t), M_s(t))$ and $u(t) \ge 0$, and take nonnegative values. The basic offspring number is

$$
\mathcal{N} = \frac{\beta_E \nu \nu_E}{(\nu_E + \delta_E)\delta_F}.
$$

**Statement (state feedback).** Let $(E, M, F, M_s)$ be a solution of the controlled system with release rate $u$. If, for constants $\alpha > (\mathcal{N} - 1)/\gamma$ and $\omega > 0$,

$$
u(t) \ge \alpha\,\max\bigl(\dot M(t), 0\bigr) + \omega\alpha M(t) + (\delta_s - \omega) M_s(t), \qquad t \ge 0,
$$

where $\dot M(t) = (1-\nu)\nu_E E(t) - \delta_M M(t)$, then $(E, M, F)$ converges exponentially to the extinction state: there are constants $C$ and $\lambda > 0$ with $|E(t)|, |M(t)|, |F(t)| \le C e^{-\lambda t}$ for every $t \ge 0$.

## Remarks

The source's claims beyond the statement above. Other pages state them as follows.

- *Basic offspring number.* If $\mathcal{N} \le 1$, the extinction state is the only nonnegative equilibrium ([only the extinction equilibrium](../../../../vector-borne-disease-models/sterile-insect-release-feedback-control/is-equilibrium-iff-of-offspring-number-l.md)); if $\mathcal{N} > 1$, the nonnegative equilibria are the extinction state and $\mathbf{E}^* = K(1 - 1/\mathcal{N})\bigl(1, (1-\nu)\nu_E/\delta_M, \nu\nu_E/\delta_F\bigr)$ ([the two equilibria](../../../../vector-borne-disease-models/sterile-insect-release-feedback-control/is-equilibrium-iff-of-one-lt-offspring-n.md), [the positive equilibrium](../../../../vector-borne-disease-models/sterile-insect-release-feedback-control/positive-equilibrium.md)). The extinction state is globally exponentially stable when $\mathcal{N} < 1$ ([global exponential stability of extinction](../../../../vector-borne-disease-models/sterile-insect-release-feedback-control/exists-exp-bound-of-offspring-number-lt.md)) and globally asymptotically stable when $\mathcal{N} = 1$ ([global stability of extinction at $\mathcal{N} = 1$](../../../../vector-borne-disease-models/sterile-insect-release-feedback-control/globally-stable-zero-of-offspring-number.md)); when $\mathcal{N} > 1$, every solution with $E(0) \ne 0$ or $F(0) \ne 0$ tends to $\mathbf{E}^*$, which is exponentially stable ([global stability of the positive equilibrium](../../../../vector-borne-disease-models/sterile-insect-release-feedback-control/globally-stable-positive-equilibrium.md)).
- *Apparent reproduction number.* If $\mathcal{N}_{\mathrm{app}}(t) = \mathcal{N}\,M(t)/(M(t) + \gamma M_s(t)) \le \theta$ for all $t \ge T$, for some $\theta \in (0,1)$ and $T \ge 0$, then $(E, M, F)$ converges exponentially to the extinction state, with constants depending on the trajectory ([a subcritical apparent reproduction number forces elimination](../../../../vector-borne-disease-models/sterile-insect-release-feedback-control/converges-exp-of-apparent-number-le.md)). The source's statement (Theorem 2 of the preprint) adds uniformity with respect to initial values in a bounded order interval, which cannot hold when $\theta$ and $T$ are chosen per trajectory, since a late start $T$ delays convergence arbitrarily.
- *Robust versions.* The conclusion still holds when the release rate dominates the corresponding expression built only from lower and upper bounds on the parameters and on the states ([robustness of the state feedback](../../../../vector-borne-disease-models/sterile-insect-release-feedback-control/converges-exp-of-robust-feedback.md)), and for releases computed from an interval observer driven by measured male counts ([output feedback through an interval observer](../../../../vector-borne-disease-models/sterile-insect-release-feedback-control/converges-exp-of-observer-feedback.md)), whose order propagates in time ([the interval observer keeps its order](../../../../vector-borne-disease-models/sterile-insect-release-feedback-control/observer-order.md)).

## Proof sketch

$\mathcal{N}$ is the expected number of fertilized females produced by one fertilized female in an empty habitat: she lays at rate $\beta_E$ for a mean time $1/\delta_F$, and each egg survives the aquatic phase and becomes a female with probability $\nu\nu_E/(\nu_E + \delta_E)$. The system is monotone, so bounds propagate along trajectories. Sterile males act only by diluting the fertile mating pool, which multiplies $\mathcal{N}$ by $M/(M + \gamma M_s)$; keeping this apparent number below $1$ makes the population behave like a subcritical one. The feedback law achieves this by keeping $\gamma M_s \ge \alpha\gamma M$ with $\alpha\gamma > \mathcal{N} - 1$, which forces $\mathcal{N}_{\mathrm{app}} < 1$; the $|\dot M|_+$ term anticipates increases in the wild male population.

## Sources

- P.-A. Bliman, "Basic offspring number and robust feedback design for the biological control of vectors by sterile insect release technique", in *Proceedings of the 2025 European Control Conference (ECC)*, Thessaloniki, Greece, June 2025. Preprint version: arXiv:2410.23729 (2024), uncontrolled and controlled models, Theorems 1–4, 6, <https://doi.org/10.48550/arXiv.2410.23729>.

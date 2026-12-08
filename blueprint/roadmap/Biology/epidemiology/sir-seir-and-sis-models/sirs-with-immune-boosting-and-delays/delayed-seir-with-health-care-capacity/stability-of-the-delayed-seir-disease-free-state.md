# Stability of the delayed SEIR disease-free state

This page is about the disease-free equilibrium of a delayed SEIR model in which the recovery and disease-induced death rates depend on the available health-care capacity. It answers when this equilibrium is locally stable and when it is unstable, in terms of the basic reproduction number $R_0$.

**Model.** A population with births at constant rate $b > 0$ and natural death rate $d > 0$ is split into susceptible $S$, exposed $E$, infectious $I$ and recovered $R$ individuals. Transmission is mass action with rate $\beta > 0$, the latent period is a fixed delay $\tau \ge 0$ with survival factor $e^{-d\tau}$, $\gamma > 0$ is the progression factor into $I$, and $\delta \ge 0$ moves non-infectious exposed individuals to $R$. A constant $c \in [0, 1]$ measures how much of the health-care capacity is available to infectious individuals: the recovery rate is $\alpha_1 + \alpha_2 c$ and the disease-induced death rate is $\mu_1 + \mu_2 (1 - c)$, with $\alpha_1, \alpha_2, \mu_1, \mu_2 \ge 0$, so $c = 1$ gives the maximal recovery and minimal death rate. Write

$$K(c) = \mu_1 + \mu_2 (1 - c) + \alpha_1 + \alpha_2 c + d .$$

Since $E$ and $R$ do not feed back into the other equations, the dynamics reduce to the delay system

$$S'(t) = b - \beta S(t) I(t) - d S(t), \qquad I'(t) = \gamma \beta e^{-d\tau} S(t - \tau) I(t - \tau) - K(c)\, I(t),$$

whose states are written as pairs $(S, I)$. An equilibrium is a constant solution $(S, I)$ of this system, and the disease-free equilibrium is the one with $I = 0$. Let

$$R_0 = \frac{b \beta \gamma e^{-d\tau}}{d\, K(c)}$$

be the basic reproduction number of this system.

**Proposition.** The disease-free equilibrium $P_0 = (b/d, 0)$ always exists; it is locally asymptotically stable if $R_0 < 1$ and unstable if $R_0 > 1$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

None.

## Expansion

With infected variable $I$ only, the new-infection and transfer terms at $P_0$ are the scalars $F = \gamma\beta e^{-d\tau} b/d$ and $V = K(c)$, so $R_0 = F V^{-1}$. Linearizing the delay system at $P_0$ gives the eigenvalue $-d$ and the roots of $\lambda + K = K R_0 e^{-\lambda\tau}$, where $K = K(c)$. If $R_0 < 1$ and $\operatorname{Re}\lambda \ge 0$, then $|\lambda + K| \ge K > K R_0 \ge |K R_0 e^{-\lambda\tau}|$, a contradiction, so all roots lie in the left half-plane; if $R_0 > 1$, the real function $h(\lambda) = \lambda + K - K R_0 e^{-\lambda \tau}$ satisfies $h(0) < 0$ and $h(\lambda) \to \infty$, so a positive root exists. (The source computes the characteristic equation with the delay suppressed; the threshold is the same.)

## Sources

- S. Çakan, "Dynamic analysis of a mathematical model with health care capacity for COVID-19 pandemic", *Chaos, Solitons & Fractals* 139 (2020) 110033, Section 2.3 (disease-free equilibrium $P_0$) and Theorem 1 with its proof, Section 2.4; the delay-aware root argument is derived here. <https://doi.org/10.1016/j.chaos.2020.110033> (PMC7305938).

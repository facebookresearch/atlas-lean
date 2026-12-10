# Endemic equilibrium of the delayed SEIR model

This page is about the positive (endemic) equilibria of a delayed SEIR model in which the recovery and disease-induced death rates depend on the available health-care capacity. It answers when such an equilibrium exists, whether it is unique, and where it lies, in terms of the basic reproduction number $R_0$.

**Model.** A population with births at constant rate $b > 0$ and natural death rate $d > 0$ is split into susceptible $S$, exposed $E$, infectious $I$ and recovered $R$ individuals. Transmission is mass action with rate $\beta > 0$, the latent period is a fixed delay $\tau \ge 0$ with survival factor $e^{-d\tau}$, $\gamma > 0$ is the progression factor into $I$, and $\delta \ge 0$ moves non-infectious exposed individuals to $R$. A constant $c \in [0, 1]$ measures how much of the health-care capacity is available to infectious individuals: the recovery rate is $\alpha_1 + \alpha_2 c$ and the disease-induced death rate is $\mu_1 + \mu_2 (1 - c)$, with $\alpha_1, \alpha_2, \mu_1, \mu_2 \ge 0$, so $c = 1$ gives the maximal recovery and minimal death rate. Write

$$K(c) = \mu_1 + \mu_2 (1 - c) + \alpha_1 + \alpha_2 c + d .$$

Since $E$ and $R$ do not feed back into the other equations, the dynamics reduce to the delay system

$$S'(t) = b - \beta S(t) I(t) - d S(t), \qquad I'(t) = \gamma \beta e^{-d\tau} S(t - \tau) I(t - \tau) - K(c)\, I(t),$$

whose states are written as pairs $(S, I)$. An equilibrium is a constant solution $(S, I)$ of this system. It is positive (endemic) when $S > 0$ and $I > 0$, and it is then written $P^* = (S^*, I^*)$. Let

$$R_0 = \frac{b \beta \gamma e^{-d\tau}}{d\, K(c)}$$

be the basic reproduction number of this system.

**Proposition.** A positive (endemic) equilibrium exists if and only if $R_0 > 1$; it is unique and equals $P^* = (S^*, I^*) = \Big(\frac{b}{d R_0},\ \frac{d}{\beta}(R_0 - 1)\Big)$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

None.

## Expansion

At an endemic equilibrium the second equation forces $S^* = K e^{d\tau}/(\gamma\beta) = b/(d R_0)$, where $K = K(c)$, and the first gives $I^* = (b - d S^*)/(\beta S^*) = d(R_0 - 1)/\beta$, positive exactly when $R_0 > 1$.

## Sources

- S. Çakan, "Dynamic analysis of a mathematical model with health care capacity for COVID-19 pandemic", *Chaos, Solitons & Fractals* 139 (2020) 110033, Section 2.3 (endemic equilibrium $P^*$, rewritten in terms of $R_0$ after Eq. (8)). <https://doi.org/10.1016/j.chaos.2020.110033> (PMC7305938).

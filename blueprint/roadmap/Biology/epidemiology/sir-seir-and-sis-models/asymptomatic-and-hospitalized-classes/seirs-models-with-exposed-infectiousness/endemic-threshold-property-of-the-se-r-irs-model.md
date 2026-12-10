# Endemic threshold property of the SE(R)IRS model

This page asks how the basic reproduction number controls the local stability of the disease-free and endemic equilibria of the SE(R)IRS model. This is a closed-population epidemic model with transmitting exposed individuals, direct recovery from exposure, and waning immunity. The model is studied on the hyperplane where the total population equals $n$.

**Model.** In a closed population of size $n$, susceptibles $S$ become exposed $E$ through contact with infectious individuals $I$ and with exposed individuals, who transmit at a reduced relative rate $\alpha \in [0,1]$. Exposed individuals either become infectious at rate $\sigma$ or recover directly (asymptomatic course) at rate $\delta$; infectious individuals recover at rate $\gamma$; immunity wanes at rate $\omega$:

$$\begin{aligned}
\dot S &= -\beta S(I + \alpha E)/n + \omega R, & \dot E &= \beta S(I + \alpha E)/n - (\sigma + \delta)E,\\
\dot I &= \sigma E - \gamma I, & \dot R &= \delta E + \gamma I - \omega R,
\end{aligned}$$

with all parameters positive. Here $\beta$ is the transmission rate, which is the average rate at which an infectious individual infects susceptibles. $R$ counts the recovered (immune) individuals.

**Reduced system.** The total $S+E+I+R$ does not change along solutions, so each hyperplane $S+E+I+R = c$ is invariant. This page considers only the hyperplane $S+E+I+R = n$. On it, $R = n - S - E - I$, and the model becomes the reduced three-dimensional system

$$\begin{aligned}
\dot S &= -\beta S(I + \alpha E)/n + \omega(n - S - E - I),\\
\dot E &= \beta S(I + \alpha E)/n - (\sigma + \delta)E,\\
\dot I &= \sigma E - \gamma I.
\end{aligned}$$

A state $(S,E,I)$ of the reduced system stands for the state $(S,E,I,n-S-E-I)$ of the model.

**Reproduction number and equilibria.** Let

$$\mathfrak R_0 = \left(\frac{\alpha\gamma + \sigma}{\delta + \sigma}\right)\frac{\beta}{\gamma},$$

which is the basic reproduction number of the model, see [Basic reproduction number of the SE(R)IRS model](basic-reproduction-number-of-the-se-r-irs-model.md). The disease-free equilibrium is $(S,E,I,R) = (n,0,0,0)$, which is the point $(n,0,0)$ of the reduced system. An endemic equilibrium is an equilibrium of the reduced system other than $(n,0,0)$, that is, an equilibrium of the model on the hyperplane $S+E+I+R = n$ other than $(n,0,0,0)$. Such a point is

$$p = (S,E,I) = \frac{n}{\mathfrak R_0}\left(1,\ \omega\epsilon,\ \frac{\sigma\omega}{\gamma}\epsilon\right), \qquad R = n - S - E - I,$$

where

$$\epsilon = \frac{1}{\delta + \sigma}\,\frac{\beta(\alpha\gamma + \sigma) - \gamma(\delta + \sigma)}{\sigma\omega + \gamma(\delta + \sigma + \omega)}.$$

The feasible region is the set of states on the hyperplane $S+E+I+R = n$ with $S, E, I, R \ge 0$. An equilibrium outside this region has a negative number of individuals in some compartment, so it has no epidemiological meaning.

**Stability.** Stability is taken relative to the hyperplane $S+E+I+R = n$, that is, for the reduced system. An equilibrium is locally asymptotically stable when every solution that starts on this hyperplane close enough to the equilibrium stays close to it and converges to it. An equilibrium is unstable when it is not stable in this sense: there is a neighbourhood of it that some solutions starting on the hyperplane, arbitrarily close to the equilibrium, leave.

**Theorem.** On the hyperplane $S+E+I+R = n$, with the stability notions above: If $\mathfrak R_0 < 1$, the disease-free equilibrium $(n,0,0,0)$ is locally asymptotically stable and no endemic equilibrium exists in the feasible region. If $\mathfrak R_0 > 1$, the disease-free equilibrium is unstable and the unique endemic equilibrium is locally asymptotically stable.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Basic reproduction number of the SE(R)IRS model](basic-reproduction-number-of-the-se-r-irs-model.md)

## Proof depends on

- [Routh–Hurwitz criterion for cubic polynomials](../../../../../Analysis/control-theory/feedback-stability-and-classical-design/routh-hurwitz-criterion-for-cubic-polynomials.md)
- [$R_0$ as a threshold for the linearized infected subsystem](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md)

## Expansion

Waning immunity makes the endemic state an equilibrium rather than a transient, so herd immunity in this model means a stable endemic level, not eradication. Local stability of the endemic equilibrium follows from the Routh–Hurwitz conditions on the reduced three-dimensional system.

## Sources

- Monique Chyba, Taylor Klotz, Yuriy Mileyko and Corey Shanbrom, "A look at endemic equilibria of compartmental epidemiological models and model control via vaccination and mitigation", Mathematics of Control, Signals, and Systems 36 (2023), 297–327, <https://doi.org/10.1007/s00498-023-00365-2>; numbering as in arXiv:2109.01738: Theorem 2.

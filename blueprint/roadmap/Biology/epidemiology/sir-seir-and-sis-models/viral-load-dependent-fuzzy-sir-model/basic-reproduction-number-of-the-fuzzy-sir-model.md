# Basic reproduction number of the fuzzy SIR model

This page computes the reproduction number that the next-generation matrix method assigns to the fuzzy SIR model for COVID-19 with vaccination, protocol adherence and treatment. The computation is done at each fixed viral load of an infective.

**Model.** Let $S, I, R \ge 0$ be population proportions and let $\Omega \ge 0$ denote the viral load of an infective. Fix a birth/death rate $\mu > 0$, vaccine effectiveness $\tau \in [0,1)$, adherence to health protocols $\pi \in [0,1)$ and treatment effectiveness $\theta \in [0,1]$, and put $c = (1-\tau)(1-\pi) > 0$. Transmission $\beta(\Omega) \ge 0$, recovery $\gamma(\Omega) \ge 0$ and disease-induced death $\mu_C(\Omega) \ge 0$ are functions of $\Omega$ (fuzzy membership functions), and

$$\begin{aligned}
\dot S &= \mu - c\,\beta(\Omega) S I - (\mu+\tau+\pi) S,\\
\dot I &= c\,\beta(\Omega) S I - \big(\mu + \mu_C(\Omega) + \theta + \gamma(\Omega)\big) I,\\
\dot R &= \big(\theta + \gamma(\Omega)\big) I + (\pi+\tau) S - \mu R.
\end{aligned}$$

Write $K(\Omega) = \theta + \mu_C(\Omega) + \gamma(\Omega) + \mu$.

**Lemma.** For each fixed $\Omega$, the next-generation reproduction number of the system is
$$\mathfrak{R}_0(\Omega) = \frac{c\,\beta(\Omega)\,\mu}{(\pi+\tau+\mu)\,K(\Omega)}.$$

## Depends on

- [Basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [Basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Disease-free equilibrium of the fuzzy SIR model](disease-free-equilibrium-of-the-fuzzy-sir-model.md)

## Sources

- Muhammad Abdy, Syafruddin Side, Suwardi Annas, Wahyuddin Nur, Wahidah Sanusi, "An SIR epidemic model for COVID-19 spread with fuzzy parameter: the case of Indonesia", *Advances in Difference Equations* (2021), Section "The equilibrium points and the basic reproduction number", Equation (21). <https://doi.org/10.1186/s13662-021-03263-6>. PMCID: PMC7877290.

# Equilibrium equations for SEIRS with concave incidence

**Lemma (Korobeinikov and Maini, Section 3.2, p. 119, Eq. (3.6), and p. 120, equilibrium equalities preceding Lemma 3.7).** Let $S$, $E$, and $I$ denote the susceptible, exposed, and infectious populations, let $N$ be the constant total population, and let $f(S,I,N)$ be the incidence. Write $\mu$ for the common birth and death rate, $\delta$ for the recovery rate, $\alpha$ for the loss-of-immunity rate, and $\theta$ for the rate of progression from exposed to infectious. The reduced SEIRS system is

$$
\begin{aligned}
\dot{S} &= (\alpha+\mu)N-f(S,I,N)-\alpha I-\alpha E-(\alpha+\mu)S, \\
\dot{E} &= f(S,I,N)-(\theta+\mu)E, \\
\dot{I} &= \theta E-(\delta+\mu)I.
\end{aligned}
$$

Dots denote time derivatives. An equilibrium is a triple $(S,E,I)$ at which $\dot{S}=\dot{E}=\dot{I}=0$. Assume $\theta>0$ and $\alpha+\mu>0$. At every equilibrium,

$$
\begin{aligned}
f(S,I,N) &= \frac{\theta+\mu}{\theta}(\delta+\mu)I, \\
N &= S+\left(1+\frac{\delta}{\alpha+\mu}+\frac{\delta+\mu}{\theta}\right)I, \\
\theta E &= (\delta+\mu)I.
\end{aligned}
$$

**Proof.** Setting the displayed equations for $\dot{E}$ and $\dot{I}$ to zero gives $f(S,I,N)=(\theta+\mu)E$ and $\theta E=(\delta+\mu)I$. Substituting $E=(\delta+\mu)I/\theta$ into the first equality gives the incidence relation. Adding the three displayed right-hand sides and setting the sum to zero gives $(\alpha+\mu)(N-S-E-I)=\delta I$. Dividing by $\alpha+\mu$ and substituting the same expression for $E$ gives the linear balance.

## Depends on

- [Basic reproduction number for SEIRS with concave incidence](seirs-basic-reproduction-number-with-concave-incidence.md) for the reduced SEIRS model and its notation.

## Sources

- A. Korobeinikov and P. K. Maini, *Non-linear incidence and stability of infectious disease models*, Mathematical Medicine and Biology **22** (2005), 113–128. Section 3.2, p. 119, Eq. (3.6), and p. 120, the equilibrium equalities immediately preceding Lemma 3.7. <https://doi.org/10.1093/imammb/dqi001>

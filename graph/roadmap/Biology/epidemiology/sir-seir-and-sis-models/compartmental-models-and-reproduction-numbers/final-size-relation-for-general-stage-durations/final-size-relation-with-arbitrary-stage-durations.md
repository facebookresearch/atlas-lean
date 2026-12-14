# Final size relation with arbitrary stage durations

Consider the age-of-infection (Kermack–McKendrick) model in a closed, homogeneously mixing population of size $N > 0$. An individual infected $\tau \ge 0$ time units earlier has infectiousness $A(\tau)$, where $A(\tau) \ge 0$ for $\tau \ge 0$ and $A$ is integrable on $(0, \infty)$, so that the [basic reproduction number](r0.md) $R_0 = \int_0^\infty A(\tau)\, d\tau$ is finite. Let $S$ be a function of $t \in \mathbb R$ that is positive and nonincreasing, with a continuous derivative integrable over $\mathbb R$, and that [solves the model](is-solution.md): for every $t$,

$$S'(t) = -F(t)\, S(t), \qquad F(t) = \frac{1}{N} \int_{-\infty}^{t} A(t - s)\, \iota(s)\, ds,$$

where $\iota(s) = -S'(s)$ is the [incidence](incidence.md) and $F$ the [force of infection](force-of-infection.md). Suppose that $S(t) \to S_0$ as $t \to -\infty$ and $S(t) \to S_\infty$ as $t \to \infty$, with $S_0 > 0$ and $S_\infty > 0$.

**Theorem (final size relation).**

$$\ln \frac{S_0}{S_\infty} = R_0 \, \frac{S_0 - S_\infty}{N} .$$

If moreover $S_0 = N$, the attack fraction $Z = 1 - S_\infty / N$ satisfies

$$1 - Z = e^{-R_0 Z},$$

and this equation has exactly one root $Z \in (0, 1)$ if and only if $R_0 > 1$.

## Sources

- J. Ma and D. J. D. Earn, "Generality of the final size formula for an epidemic of a newly invading infectious disease", Bulletin of Mathematical Biology 68 (2006), 679–702, abstract and main results, <https://doi.org/10.1007/s11538-005-9047-7> (PMC7088645). They prove $Z = 1 - e^{-R_0 Z}$ (Eq. (5), with the population normalised to $1$) in the limit of a vanishing initial number of infectives, with $R_0 = \beta T$ (Theorem 6.1) and, for $n$ stages, $R_0 = \sum_i \beta_i T_i$ (Theorem 7.1, Eq. (14)); they do not state the continuity of $S'$ assumed here.
- Brauer F. Mathematical epidemiology: past, present, and future. *Infectious Disease Modelling* 2:113–127 (2017), Section 5.1, "The infection age epidemic model", equations (4) and (5), <https://doi.org/10.1016/j.idm.2017.02.001> (PMC6001967).
- W. O. Kermack and A. G. McKendrick, "A contribution to the mathematical theory of epidemics", Proceedings of the Royal Society of London A 115 (1927), 700–721, <https://doi.org/10.1098/rspa.1927.0118>.

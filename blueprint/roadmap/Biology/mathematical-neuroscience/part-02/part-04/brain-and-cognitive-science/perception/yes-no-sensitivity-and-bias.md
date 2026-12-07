# Sensitivity and response bias in the equal-variance Gaussian yes/no model

Two observers can have the same sensory sensitivity yet make different numbers of false alarms. In the equal-variance Gaussian model, the hit and false-alarm rates separate sensitivity from the response criterion.

**Theorem.** Let $\Phi$ be the standard normal distribution function and $z = \Phi^{-1}$ its inverse. In a yes/no detection task, suppose that on each trial the observer receives a decision variable $X$ with $X \sim N(0, 1)$ on noise trials and $X \sim N(d', 1)$ on signal trials, for some $d' \in \mathbb{R}$, and responds "yes" exactly when $X > k$ for a fixed criterion $k \in \mathbb{R}$. Write $H$ for the hit rate $P(\text{yes} \mid \text{signal})$ and $F$ for the false-alarm rate $P(\text{yes} \mid \text{noise})$, and define the criterion location $c = k - d'/2$ and the likelihood ratio at the criterion

$$
\beta = \frac{\varphi(k - d')}{\varphi(k)},
$$

where $\varphi$ is the standard normal density. Then:

1. $H = \Phi(d' - k)$ and $F = \Phi(-k)$, so every pair $(H, F) \in (0,1)^2$ arises from exactly one pair $(d', k)$.
2. The parameters are recovered from the rates by $d' = z(H) - z(F)$ and $c = -\tfrac{1}{2}\bigl(z(H) + z(F)\bigr)$.
3. $\ln \beta = c\, d' = \tfrac{1}{2}\bigl(z(F)^2 - z(H)^2\bigr)$.

In particular, changing the criterion $k$ with $d'$ fixed moves $(z(F), z(H))$ along the line $z(H) = z(F) + d'$ of slope one, so $d'$ does not depend on the criterion, while $c$ does.

## Derivation

Since $X - d' \sim N(0,1)$ on signal trials, $H = P(X > k) = 1 - \Phi(k - d') = \Phi(d' - k)$, and likewise $F = 1 - \Phi(k) = \Phi(-k)$. Hence $z(F) = -k$ and $z(H) = d' - k$. Subtracting gives $d' = z(H) - z(F)$; adding gives $z(H) + z(F) = d' - 2k = -2c$. Because $\Phi$ is a strictly increasing bijection from $\mathbb{R}$ onto $(0,1)$, these equations determine $(d', k)$ uniquely from $(H, F)$. Finally,

$$
\ln \beta = \frac{k^2 - (k - d')^2}{2} = d' \Bigl(k - \frac{d'}{2}\Bigr) = c\, d',
$$

and substituting $k = -z(F)$ and $k - d' = -z(H)$ gives $\ln \beta = \tfrac{1}{2}\bigl(z(F)^2 - z(H)^2\bigr)$.

## Example

With $H = 0.90$ and $F = 0.30$, $z(H) \approx 1.2816$ and $z(F) \approx -0.5244$, so $d' \approx 1.806$, $c \approx -0.379$ and $\ln \beta \approx -0.684$. The negative $c$ is a liberal criterion: the observer says "yes" more often than an observer with the same $d'$ and $c = 0$, who would have $H = \Phi(d'/2) \approx 0.817$ and $F \approx 0.183$.

## Expansion

Statement prerequisites:

- [Standard normal cumulative distribution](../../../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)

Proof prerequisites:

- [Standard normal cumulative distribution](../../../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)

## Sources

- H. Stanislaw and N. Todorov, "Calculation of signal detection theory measures", *Behavior Research Methods, Instruments, & Computers* 31(1) (1999), 137–149: section "Formulae for calculating signal detection theory measures", Yes/No Tasks, Equation 1 ($d'$), Equations 5–6 ($\beta$ and $\ln\beta$) and the criterion formula, pp. 141–142; equal-variance Gaussian model and Figure 1, p. 138; slope of the $z$-space ROC as the ratio of the noise and signal standard deviations, p. 143.

- [Source text or publication record](https://pubmed.ncbi.nlm.nih.gov/10495845/).

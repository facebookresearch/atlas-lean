# Freeman–Hutchison prevalence–incidence–duration relation

In a stationary population where disease-free individuals acquire a disease at constant incidence $I$ and cases last on average $D$, the prevalence $P$ satisfies $P/(1-P)=ID$; age dependence or non-stationarity requires an integral generalization of this identity.

Let a closed stationary population be divided into non-diseased and diseased individuals, let non-diseased individuals develop the disease at constant rate $I>0$, and let diseased individuals leave the diseased state (recovery or death, with replacement keeping the population stationary) at constant rate $1/D$ with mean duration $D>0$. Let $P(t)$ be the prevalence, so $P'=I(1-P)-P/D$, and let $P$ be at steady state.

**Theorem (Freeman and Hutchison, 1980).** Under the hypotheses above, the steady-state prevalence satisfies

$$
\frac{P}{1-P}=I\,D ,
$$

so $P\approx ID$ when $P$ is small; when incidence and duration depend on age $a$ the age-specific prevalence satisfies a transport equation in age whose solution relates $P(a)$ to the incidence and duration distributions over ages below $a$.

## Depends on

None.

## Proof depends on

- [Duhamel's formula (variation of constants)](../../../../Analysis/ordinary-differential-equations/duhamel-variation-of-constants.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Illness-death compartmental model in a stationary population.
2. Balance of inflow $I(1-P)$ and outflow $P/D$ at steady state.
3. Age-specific generalization and conditions for $P\approx ID$.

## Sources

- [J. Freeman and G. B. Hutchison, *PREVALENCE, INCIDENCE AND DURATION*, American Journal of Epidemiology 112 (1980), 707-723](https://doi.org/10.1093/oxfordjournals.aje.a113043)

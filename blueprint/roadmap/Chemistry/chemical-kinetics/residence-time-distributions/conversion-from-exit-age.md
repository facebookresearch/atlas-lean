# Conversion from a residence-time distribution

A reactor's exit-age distribution gives weights, not reaction rates. In the segregation model, elements keep their identities until exit. One averages their batch conversions, not their residence times.

Consider steady flow with constant density and the same positive inlet concentration $c_0$ in every entering element. Assume all elements exit, remain segregated, and follow the same batch kinetics. Let $P$ be their outlet-flow-weighted probability law of residence time on $[0,\infty)$. If the measurable batch conversion is $X_b(t)\in[0,1]$, the outlet conversion is

$$
X_{\rm out}=\int_{[0,\infty)}X_b(t)\,dP(t).
$$

Indeed, an element exiting at age $t$ carries concentration $c_0(1-X_b(t))$. Taking its flow-weighted mean and dividing by $c_0$ gives the formula, which also applies when $P$ has atoms. For irreversible first-order loss at constant $k\ge0$, this becomes

$$
1-X_{\rm out}=\int_{[0,\infty)}e^{-kt}\,dP(t).
$$

For this linear rate law, mixing does not change the survival fraction of material with a given residence time. This argument does not infer nonlinear conversion from the age law alone without specifying a mixing model. At $k=0$ the outlet conversion is zero for every $P$.

## Depends on

- [Exit-age distribution of a steady flow](exit-age-distribution.md)
- [First-order batch concentration](../rate-laws/first-order-sol-unique.md), for the first-order specialization.

## Proof depends on

- [Exit-age distribution of a steady flow](exit-age-distribution.md), for the outlet-flow weighting.
- [First-order batch concentration](../rate-laws/first-order-sol-unique.md), divided by the common inlet concentration.

## Sources

- H. S. Fogler, *Elements of Chemical Reaction Engineering*, 5th ed., [Chapter 17, Predicting Conversion Directly from the Residence Time Distribution](https://websites.umich.edu/~elements/5e/17chap/Fogler_Web_Ch17.pdf), §§17.1.2 and 17.2.1, especially Eq. (17-2) and the first-order case. Integration against the age law writes the density formula and its discrete counterpart in one notation.

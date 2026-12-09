# Conversion from a residence-time distribution

A reactor's exit-age distribution gives weights, not reaction rates. In the segregation model, elements keep their identities until exit. One averages their batch conversions, not their residence times.

Consider steady flow with constant density and the same positive inlet concentration $c_0$ in every entering element. Assume all elements exit, remain segregated, and follow the same batch kinetics. Let $P$ be their outlet-flow-weighted probability law of residence time on $[0,\infty)$. If the almost-everywhere measurable batch conversion satisfies $X_b(t)\in[0,1]$ for $P$-almost every $t$, write

$$
c_{\rm out}=\int_{[0,\infty)}c_0(1-X_b(t))\,dP(t),
\qquad
X_{\rm out}=1-\frac{c_{\rm out}}{c_0}.
$$

Then the outlet conversion is

$$
X_{\rm out}=\int_{[0,\infty)}X_b(t)\,dP(t).
$$

Indeed, an element exiting at age $t$ carries concentration $c_0(1-X_b(t))$. Taking its flow-weighted mean and dividing by $c_0$ gives the formula, which also applies when $P$ has atoms. For irreversible first-order loss at constant $k\ge0$, let the batch concentration satisfy $c_b'(t)=-k c_b(t)$ for every $t\ge0$, $c_b(0)=c_0$, and $c_b(t)=c_0(1-X_b(t))$ for $P$-almost every $t$. This becomes

$$
1-X_{\rm out}=\int_{[0,\infty)}e^{-kt}\,dP(t).
$$

For this linear rate law, mixing does not change the survival fraction of material with a given residence time, here stated for a finite convex mixture at one intermediate age: for $n\in\mathbb N$, weights $w_i\ge0$ with $\sum_i w_i=1$, initial concentrations $a_i\ge0$, and $0\le s\le t$,

$$
C_k\!\left(\sum_i w_i C_k(a_i,s),t-s\right)
=\sum_i w_i C_k(a_i,t),
\qquad C_k(a,u)=a e^{-ku}.
$$

At $k=0$ the outlet conversion is zero for every $P$.

## Expansion

Statement prerequisites:

- [Exit-age distribution of a steady flow](exit-age-distribution.md)
- [First-order batch concentration](../rate-laws/first-order-sol-unique.md), for the first-order specialization.

Proof prerequisites:

- [Exit-age distribution of a steady flow](exit-age-distribution.md), for the outlet-flow weighting.
- [First-order batch concentration](../rate-laws/first-order-sol-unique.md), divided by the common inlet concentration.

## Sources

- H. S. Fogler, *Elements of Chemical Reaction Engineering*, 5th ed., [Chapter 17, Predicting Conversion Directly from the Residence Time Distribution](https://websites.umich.edu/~elements/5e/17chap/Fogler_Web_Ch17.pdf), §§17.1.2 and 17.2.1, especially Eq. (17-2) and the first-order case. Integration against the age law writes the density formula and its discrete counterpart in one notation.

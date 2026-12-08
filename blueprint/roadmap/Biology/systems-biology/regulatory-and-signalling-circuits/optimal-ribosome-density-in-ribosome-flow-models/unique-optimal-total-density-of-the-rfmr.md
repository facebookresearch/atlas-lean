# Unique optimal total density of the RFMR

In the ribosome flow model on a ring, the total ribosome density $s$ is conserved, and it fixes the steady-state translation rate $R(s)$. This page concerns the total density that maximizes $R$, and the steady-state occupancies and rate at that optimum.

**Ribosome flow model on a ring (RFMR).** For $n\ge2$ sites with occupancies $x_i(t)\in[0,1]$ and rates $\lambda_1,\dots,\lambda_n>0$, indices taken modulo $n$ (so $x_0=x_n$, $x_{n+1}=x_1$, $\lambda_0=\lambda_n$),

$$\dot x_i=\lambda_{i-1}x_{i-1}(1-x_i)-\lambda_i x_i(1-x_{i+1}),\qquad i=1,\dots,n.$$

The total density $s=\sum_i x_i$ is conserved. For each $s\in[0,n]$ the RFMR has a unique steady state $e(s)=(e_1(s),\dots,e_n(s))$ with $\sum_i e_i=s$, attracting all solutions on that level set. The steady-state translation rate is $R(s)=\lambda_ie_i(1-e_{i+1})$ (the same for every $i$).

**Proposition.** For any rates $\lambda_i>0$ there is a unique $s^*\in(0,n)$ maximizing $R(s)$. With $e^*=e(s^*)$ and $R^*=R(s^*)$,

$$e_1^*\cdots e_n^*=(1-e_1^*)\cdots(1-e_n^*),\qquad (R^*)^n=(\lambda_1\cdots\lambda_n)\,(e_1^*\cdots e_n^*)^2.$$

At the optimum, the product of site occupancies equals the product of site vacancies.

## Expansion

The steady state $e(s)$ is strictly increasing in $s$ (the RFMR is cooperative). By [Sign of the slope of the RFMR translation rate](sign-of-the-slope-of-the-rfmr-translation-rate.md), $R'(s)$ has the sign of $\prod(1-e_i)-\prod e_i$ for almost every $s$. The difference of products is positive at $s=0$, negative at $s=n$ and strictly decreasing in $s$, so $R$ increases then decreases with a single maximizer where the products agree. Multiplying $R^*=\lambda_ie_i^*(1-e_{i+1}^*)$ over $i$ and using the equality of products gives the formula for $(R^*)^n$.

## Sources

- Y. Zarai, M. Margaliot, T. Tuller, "On the ribosomal density that maximizes protein translation rate", PLoS ONE 11 (2016) e0166481. <https://doi.org/10.1371/journal.pone.0166481>, PMCID PMC5115748. Section 2.1, Proposition 1, Eqs. (5)–(6).

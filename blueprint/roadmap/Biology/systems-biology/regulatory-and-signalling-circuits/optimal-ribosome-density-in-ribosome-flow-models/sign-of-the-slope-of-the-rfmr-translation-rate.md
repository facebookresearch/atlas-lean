# Sign of the slope of the RFMR translation rate

In the ribosome flow model on a ring, the total ribosome density $s$ is conserved. Each value of $s$ fixes a steady state and a steady-state translation rate $R(s)$. This page asks when $R$ increases or decreases as $s$ grows, in terms of the steady-state occupancies.

**Ribosome flow model on a ring (RFMR).** For $n\ge2$ sites with occupancies $x_i(t)\in[0,1]$ and rates $\lambda_1,\dots,\lambda_n>0$, indices taken modulo $n$ (so $x_0=x_n$, $x_{n+1}=x_1$, $\lambda_0=\lambda_n$),

$$\dot x_i=\lambda_{i-1}x_{i-1}(1-x_i)-\lambda_i x_i(1-x_{i+1}),\qquad i=1,\dots,n.$$

The total density $s=\sum_i x_i$ is conserved. For each $s\in[0,n]$ the RFMR has a unique steady state $e(s)=(e_1(s),\dots,e_n(s))$ with $\sum_i e_i=s$, attracting all solutions on that level set. The steady-state translation rate is $R(s)=\lambda_ie_i(1-e_{i+1})$ (the same for every $i$).

Here $R'(s)=dR/ds$ is the derivative of $R$ with respect to $s$ where it exists. The sign function $\operatorname{sgn}$ takes the value $+1$, $0$ or $-1$ when its argument is positive, zero or negative.

**Proposition.** For almost every $s\in[0,n]$,

$$\operatorname{sgn}R'(s)=\operatorname{sgn}\Bigl(\prod_{i=1}^n(1-e_i(s))-\prod_{i=1}^n e_i(s)\Bigr).$$

## Expansion

The steady state $e(s)$ is strictly increasing in $s$ (the RFMR is cooperative), so $e_i'(s)>0$ almost everywhere. Differentiating $R=\lambda_ie_i(1-e_{i+1})$ gives $R'=\lambda_i\bigl(e_i'(1-e_{i+1})-e_ie_{i+1}'\bigr)$ for every $i$. If $R'>0$, multiplying the $n$ inequalities $e_i'(1-e_{i+1})>e_ie_{i+1}'$ and cancelling $\prod e_i'$ gives $\prod(1-e_i)>\prod e_i$. Conversely, that inequality forces $e_\ell'(1-e_{\ell+1})>e_\ell e_{\ell+1}'$ for some $\ell$, hence $R'>0$.

## Sources

- Y. Zarai, M. Margaliot, T. Tuller, "On the ribosomal density that maximizes protein translation rate", PLoS ONE 11 (2016) e0166481. <https://doi.org/10.1371/journal.pone.0166481>, PMCID PMC5115748. Proposition 5 (Appendix B).

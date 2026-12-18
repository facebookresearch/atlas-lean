# Ruoff's balance condition for temperature compensation of oscillators

For a kinetic oscillator with Arrhenius rate constants, the period has zero temperature derivative exactly when the period control coefficients weighted by activation energies sum to zero; since the coefficients sum to $-1$, compensation needs opposing contributions.

Let $\dot x=\sum_{i=1}^nk_iv_i(x)$ with smooth $v_i$, let $K\subset(0,\infty)^n$ be an open cone ($\lambda K=K$ for $\lambda>0$), and let $k\mapsto\gamma_k$ be a $C^1$ family of hyperbolic limit cycles on $K$ with periods $P(k)>0$, chosen so that $\gamma_{\lambda k}=\gamma_k$ for $\lambda>0$. Put $C_i=\partial\ln P/\partial\ln k_i$, and let $k_i(T)=A_ie^{-E_i/(RT)}$ with $k(T)\in K$ for $T$ in an interval $J$.

**Theorem (Ruoff, 1992).** Under the hypotheses above $P(\lambda k)=\lambda^{-1}P(k)$, hence by Euler's identity

$$
\sum_{i=1}^nC_i=-1,\qquad \frac{d\ln P(k(T))}{dT}=\frac{1}{RT^2}\sum_{i=1}^nC_iE_i .
$$

Thus $dP/dT=0$ at $T$ iff $\sum_iC_iE_i=0$ there, $P$ is constant on $J$ iff this sum vanishes on all of $J$, and if all $E_i>0$ compensation requires coefficients of both signs.

## Depends on

None.

## Proof depends on

- [Euler's identity in coordinates](../../../../Analysis/real-functions/multivariable-calculus/euler-s-identity-for-positively-homogeneous-func/sum-mul-fderiv-single.md)
- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. A smooth branch of hyperbolic limit cycles of a kinetic system on an open cone of rate constants and its period function
2. Invariance of the branch under uniform rescaling of all rates (time rescaling), giving homogeneity of degree minus one, and Euler's identity
3. Arrhenius chain rule: first-order compensation at a temperature, and compensation on an interval iff the balance sum vanishes throughout it

## Sources

- [P. Ruoff, *Introducing temperature-compensation in any reaction kinetic oscillator model*, J. Interdiscipl. Cycle Res. 23 (1992), 92-99](https://doi.org/10.1080/09291019209360133)

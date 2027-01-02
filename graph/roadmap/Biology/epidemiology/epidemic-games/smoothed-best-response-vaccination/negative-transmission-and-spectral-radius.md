# Negative transmission separates the signed threshold from the spectral radius

Use the logit SIRV field with recruitment $A>0$, death rate $d>0$,
incidence exponent $0\le q\le1$, vaccination cost $\alpha>0$,
rationality $k\ge0$ and decision fraction $0<\phi<1$. For a state
$x=(S,I,R,V)$ put $N=S+I+R+V$ and
$\Gamma=\{x\in\mathbb R^4_{\ge0}:N\le A/d\}$.

Suppose the transmission coefficient $\beta<0$ and the recovery rate
$r\ge0$. Write $s(W)=1/(1+\exp(-kW))$, $S_0^*=A/(d+\phi s(-\alpha))$ and

$$
\mathcal R_0=\frac{\beta S_0^*}{(A/d)^q(r+d)}.
$$

Here $\mathcal R_0$ is the signed algebraic expression, not a spectral radius.

For the one-by-one matrices $F=(\beta S_0^*/(A/d)^q)$ and
$\mathsf V=(r+d)$, the spectral radius satisfies

$$
\rho(F\mathsf V^{-1})=|\mathcal R_0|\ne\mathcal R_0.
$$

## Depends on

- [SIRV parameters](params.md)
- [SIRV vector field](field.md)
- [Logit response](vacc-prob.md)
- [Disease-free state](dfe.md)
- [SIRV reproduction number](r0.md)
- [Next-generation matrix and spectral radius](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [Positive real powers of a positive base](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-pos-of-pos.md)
- [Basic reproduction number for scalar matrices](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0-smul-one.md)

## Sources

This result is derived here from the [logit SIRV field](field.md).

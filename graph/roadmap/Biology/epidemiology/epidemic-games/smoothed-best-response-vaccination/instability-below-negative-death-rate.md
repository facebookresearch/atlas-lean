# Instability of the disease-free state when recovery is below −d

Use the logit SIRV field with recruitment $A>0$, death rate $d>0$,
incidence exponent $0\le q\le1$, vaccination cost $\alpha>0$,
rationality $k\ge0$ and decision fraction $0<\phi<1$. For a state
$x=(S,I,R,V)$ put $N=S+I+R+V$ and
$\Gamma=\{x\in\mathbb R^4_{\ge0}:N\le A/d\}$.

Suppose the transmission coefficient $\beta>0$ and the recovery rate
$r<-d$. Write $s(W)=1/(1+\exp(-kW))$, $S_0^*=A/(d+\phi s(-\alpha))$ and

$$
\mathcal R_0=\frac{\beta S_0^*}{(A/d)^q(r+d)}.
$$

Here $\mathcal R_0$ is the signed algebraic expression, not a spectral radius.

Let $E_0=(S_0^*,0,0,\phi s(-\alpha)S_0^*/d)$. Then $\mathcal R_0<0$
and $E_0$ is unstable in the following sense. There exists
$\varepsilon>0$ such that for every $\delta>0$ there are $T>0$ and a
solution on $[0,T]$ with

$$
x(0)\in\Gamma,\qquad \|x(0)-E_0\|_\infty<\delta,\qquad
\|x(T)-E_0\|_\infty\ge\varepsilon
$$

and $N(t)>0$ throughout. The solution need not stay in $\Gamma$.

## Depends on

- [SIRV parameters](params.md)
- [SIRV vector field](field.md)
- [Solutions on a time interval](is-solution-on.md)
- [Logit response](vacc-prob.md)
- [Disease-free state](dfe.md)
- [SIRV reproduction number](r0.md)

## Proof depends on

- [Solutions of locally Lipschitz ODEs that leave every compact set](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md)
- [Positive real powers of a positive base](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-pos-of-pos.md)
- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Sources

This result is derived here from the [logit SIRV field](field.md).

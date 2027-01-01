# Negative recovery breaks positive invariance in the logit SIRV model

Use the logit SIRV field with recruitment $A>0$, death rate $d>0$,
incidence exponent $0\le q\le1$, vaccination cost $\alpha>0$,
rationality $k\ge0$ and decision fraction $0<\phi<1$. For a state
$x=(S,I,R,V)$ put $N=S+I+R+V$ and
$\Gamma=\{x\in\mathbb R^4_{\ge0}:N\le A/d\}$.

Suppose the transmission coefficient $\beta$ is positive and the recovery
rate $r$ is negative. Then $\Gamma$ is not positively invariant. In fact,
there is a solution on some $[0,T]$, $T>0$, starting at
$(0,A/(2d),0,0)\in\Gamma$ with $N(t)>0$ throughout and $R(t)<0$
for all $0<t\le T$.

## Depends on

- [SIRV parameters](params.md)
- [SIRV vector field](field.md)
- [Solutions on a time interval](is-solution-on.md)

## Proof depends on

- [Solutions of locally Lipschitz ODEs that leave every compact set](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md)

## Sources

This result is derived here from the [logit SIRV field](field.md).

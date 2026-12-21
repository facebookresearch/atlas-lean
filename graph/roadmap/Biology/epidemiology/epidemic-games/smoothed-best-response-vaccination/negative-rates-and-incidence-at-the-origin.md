# Negative rates and incidence at the origin in the logit SIRV model

Consider the [SIRV vector field](field.md) with recruitment $A>0$, death rate $d>0$,
incidence exponent $q\in[0,1]$, vaccination cost $\alpha>0$, rationality $k\ge 0$ and
decision fraction $0<\phi<1$. The transmission coefficient $\beta$ and recovery rate $r$
are positive except where specified below. Write $x=(S,I,R,V)$ for the susceptible,
infected, recovered and vaccinated populations, $N=S+I+R+V$ for their sum and
$\Gamma=\{(S,I,R,V)\in\mathbb R^4_{\ge 0}:N\le A/d\}$. Let
$E_0=(S_0^*,0,0,V_0^*)$ be the [disease-free state](dfe.md). For $r\ne-d$, let
$\mathcal R_0$ denote the [algebraic expression for the reproduction number](r0.md),
without taking an absolute value.

- For $r<0$, $\Gamma$ is not positively invariant.
- For $\beta>0$ and $-d<r<0$ sufficiently close to $-d$ with the other parameters fixed,
  $\mathcal R_0>1$ but $\Gamma$ contains no equilibrium with $I>0$.
- For $\beta>0$ and $r<-d$, $\mathcal R_0<0$ and $E_0$ is unstable: for some
  $\varepsilon>0$, every neighbourhood of $E_0$ contains the initial state of a solution
  on an interval $[0,T]$ with $T>0$, $N(t)>0$ throughout and $\|x(T)-E_0\|_\infty\ge\varepsilon$.
- For $\beta<0$ and $r\ge 0$, the new-infection and transfer matrices
  $F=(\beta S_0^*/(A/d)^q)$ and $\mathsf V=(r+d)$ satisfy
  $\rho(F\mathsf V^{-1})=|\mathcal R_0|\ne\mathcal R_0$, where $\rho$ denotes spectral radius.
- For $q>0$, the incidence $\beta SI/N^q$ on the nonnegative orthant with $N>0$
  extends continuously by zero at the origin.

## Depends on

- [SIRV parameters](params.md)
- [Logit response](vacc-prob.md)
- [SIRV vector field](field.md)
- [Solutions on a time interval](is-solution-on.md)
- [Disease-free state](dfe.md)
- [SIRV reproduction number](r0.md)
- [Basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [Solutions of locally Lipschitz ODEs that leave every compact set](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md)
- [Basic reproduction number for scalar matrices](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0-smul-one.md)

## Expansion

Separate the three failures for negative recovery rates, the spectral-radius comparison
for negative transmission rates and the extension of incidence at the origin.

## Sources

- Model and notation only: F. Xu and R. Cressman, *Disease control through voluntary vaccination decisions based on the smoothed best response*, Computational and Mathematical Methods in Medicine 2014 (2014) 825734, Eqs. (1)–(8) (not read; unverified). The counterexamples and the extension at the origin are derived here.

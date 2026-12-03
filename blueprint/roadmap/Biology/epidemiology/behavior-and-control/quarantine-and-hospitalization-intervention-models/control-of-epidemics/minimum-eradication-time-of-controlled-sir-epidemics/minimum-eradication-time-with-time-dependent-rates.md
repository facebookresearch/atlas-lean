# Minimum eradication time of an SIR epidemic with time-dependent rates

Fix continuous rates $\beta:[0,\infty)\to[\underline\beta,\overline\beta]$ and $\gamma:[0,\infty)\to[\underline\gamma,\overline\gamma]$ with $0<\underline\beta\le\overline\beta$, $0<\underline\gamma\le\overline\gamma$, and vaccination controls $\alpha\in\mathcal{A}=\{\alpha\in L^\infty([0,\infty)):0\le\alpha\le1\}$. For a starting time $t\ge0$ and initial state $(x,y)$, let $(S,I)$ solve the controlled SIR system

$$\dot S = -\beta(s+t)\,S I - \alpha(s+t)\,S, \qquad \dot I = \beta(s+t)\,S I - \gamma(s+t)\,I, \qquad S(0)=x,\ I(0)=y.$$

Because the rates vary in time, $I$ may oscillate, so for a threshold $\mu>0$ there are two natural eradication times:

$$\overline u^{\alpha}(x,y,t) = \sup\{s\ge0: I(s)\ge\mu\}, \qquad \underline u^{\alpha}(x,y,t) = \inf\{s\ge0: I(s+a)\le\mu\ \ \forall a\ge0\},$$

with value functions $\overline u = \inf_{\alpha}\overline u^{\alpha}$ and $\underline u = \inf_{\alpha}\underline u^{\alpha}$ on $[0,\infty)\times[\mu,\infty)\times[0,\infty)$.

**Theorem.**

1. $\overline u$ is upper semicontinuous and a viscosity subsolution, and $\underline u$ is lower semicontinuous and a viscosity supersolution, of the time-dependent Hamilton-Jacobi equation

$$-\partial_t u + \beta(t)\,x y\,\partial_x u + x\,(\partial_x u)_+ + \bigl(\gamma(t)-\beta(t)x\bigr)\,y\,\partial_y u = 1$$

in $(0,\infty)\times(\mu,\infty)\times(0,\infty)$.

2. (Choice of threshold.) For every $\mu_0>0$ there is $\mu_1\in(0,\mu_0]$, depending only on $\mu_0$ and the rate functions $\beta$, $\gamma$ (not only on their bounds: rates that keep $I$ decaying for a long time and then raise $\beta$ produce a local minimum of $I$ below any threshold fixed in advance), such that for every threshold $\mu\in(0,\mu_1]$ the two eradication times agree, $u:=\overline u=\underline u$ on $[0,\infty)\times[\mu_0,\infty)\times[0,\infty)$; $u$ is then a viscosity solution of the equation above in $(0,\infty)\times(\mu_0,\infty)\times(0,\infty)$, and it is the unique nonnegative viscosity solution that agrees with $u$ on $\{y=\mu_0,\ 0\le x\le\overline\gamma/\underline\beta\}$, on $\{x=0\}$ and on $\{t=0,\ 0\le x\le\overline\gamma/\underline\beta\}$; only this part of the boundary is needed.

3. If moreover the rates are constant, $\beta\equiv\beta_0$ and $\gamma\equiv\gamma_0$, after time $\frac{1}{2\overline\gamma}\log(\mu_0/\mu)$, then $u$ is locally semiconcave.

## Expansion

1. Continuity of the flow in the data (with the weak-$*$ topology on controls) and existence of optimal controls give the semicontinuity and the dynamic programming principle.
2. The dynamic programming principle yields the sub- and supersolution properties in the usual way; the Hamiltonian is convex in $\partial_x u$ through the term $x(\partial_x u)_+$, which encodes the optimal bang-bang vaccination choice.
3. Uniqueness follows from a comparison principle with the given boundary data. The source derives item 2 from its Proposition 5, a lower bound $\mu_1>0$ on the critical values of $I$ along all controlled trajectories started with $I\ge\mu_0$; its proof reduces a positive starting time to time $0$ with shifted rates and then argues by compactness for fixed rates, which gives no bound uniform in the starting time. Over all starting times no such bound exists for some admissible rates: with rates in $[1,2]$, alternate decay phases ($\beta=1$, $\gamma=2$) of growing length $k$ with growth phases ($\beta=2$, $\gamma=1$); started at the $k$-th decay phase with $I=0.01$ and $S\ge0.99$, a trajectory has a local minimum of $I$ at most $0.01e^{-k}$. The page therefore does not state Proposition 5.

## Sources

- J. Jang, Y. Kim, *On a minimum eradication time for the SIR model with time-dependent coefficients*, arXiv:2311.14657 (Theorems 1, 2 and 3; Section 3). <https://doi.org/10.48550/arXiv.2311.14657> Published version: Proceedings of the American Mathematical Society 153 (2025) 2965–2980, <https://doi.org/10.1090/proc/17156>.

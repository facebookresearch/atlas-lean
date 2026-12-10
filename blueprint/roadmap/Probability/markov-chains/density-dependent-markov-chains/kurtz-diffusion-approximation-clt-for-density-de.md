# Kurtz's diffusion approximation for density-dependent chains

Let $X^N$ be the density-dependent chains of [Kurtz's law of large numbers](kurtz-law-of-large-numbers-for-density-dependent.md), with finitely many jump directions $l\in\Lambda\subset\mathbb Z^d$, bounded rates $\beta_l$ and globally Lipschitz drift $F(x)=\sum_ll\,\beta_l(x)$, constructed from independent unit Poisson processes $Y_l$ as in the [random time-change representation](poisson-clock-construction-on-the-lattice.md). Let $x$ solve $\dot x=F(x)$, $x(0)=x_0$. Assume in addition:

- each $\beta_l$ is continuously differentiable with bounded derivatives, so that $F$ is $C^1$ with Jacobian $DF$;
- the initial fluctuations converge: $\sqrt N(X^N_0-x_0)\to V_0$ in distribution;
- $X^N_0$ is independent of $(Y_l)_l$.

Put $G(x)=\sum_{l\in\Lambda}l\,l^{\mathsf T}\beta_l(x)$, a positive semidefinite matrix, and let $W$ be a standard $d$-dimensional Brownian motion independent of $V_0$. Then, for every $T>0$,

$$\sqrt N\bigl(X^N-x\bigr)\Longrightarrow V\qquad\text{in distribution in }D([0,T],\mathbb R^d),$$

where $V$ is the unique solution of the linear stochastic differential equation

$$dV_t=DF(x(t))\,V_t\,dt+G(x(t))^{1/2}\,dW_t,\qquad V(0)=V_0 .$$

The limit $V$ is Gaussian when $V_0$ is Gaussian or deterministic; in general it is conditionally Gaussian given $V_0$. Convergence $X^N_0\to x_0$ alone is not sufficient: with all rates zero and $X^N_0=\lfloor N^{3/4}\rfloor/N$, one has $X^N_0\to0$ but $\sqrt N\,X^N_0\to\infty$, and $\sqrt N(X^N-x)$ has no limit. With the deterministic start $X^N_0=\lfloor Nx_0\rfloor/N$ (coordinatewise), $V_0=0$ and the limit is a centred Gaussian process.

## Depends on

- [Kurtz's law of large numbers for density-dependent chains](kurtz-law-of-large-numbers-for-density-dependent.md)
- [Random time-change representation of density-dependent chains](poisson-clock-construction-on-the-lattice.md)

## Proof depends on

- [Functional law of large numbers for the unit Poisson process](../../point-processes/poisson-processes/functional-lln-and-clt-for-the-unit-poisson-proc.md)

## Expansion

**Rescale the clocks.** On $[0,T]$ set $V^N_t=\sqrt N(X^N_t-x(t))$. Divide the internal
clock times in the [random time-change representation](poisson-clock-construction-on-the-lattice.md)
by $N$ and write

$$A_l^N(t)=\int_0^t\beta_l(X^N_s)\,ds,\qquad U_l^N(a)=\frac{Y_l(Na)-Na}{\sqrt N}.$$

The centred noise is $M^N(t)=\sum_l l\,U_l^N(A_l^N(t))$. Subtracting the fluid equation
from the chain gives $V^N_t=V^N_0+M^N(t)+\sqrt N\int_0^t(F(X^N_s)-F(x(s)))\,ds$.
The bounded rates keep each $A_l^N$ in $[0,H_l]$, where $H_l=\max(1,T\sup\beta_l)$ is deterministic.
Use the functional central limit theorem for a unit Poisson process on each $[0,H_l]$;
this is separate from the [Poisson functional law of large numbers](../../point-processes/poisson-processes/functional-lln-and-clt-for-the-unit-poisson-proc.md).
The finite product of the independent clock laws and the independent initial law converges jointly
to $(V_0,(W_l)_l)$, with the $W_l$ independent standard Brownian motions, also independent of $V_0$.

**Pass to the time-changed noise.** Tightness of $V^N_0$ gives $X^N_0\to x_0$ in probability.
By [Kurtz's law of large numbers](kurtz-law-of-large-numbers-for-density-dependent.md),
$\sup_{s\le T}\|X^N_s-x(s)\|\to0$ in probability. The bounded derivatives of the rates then give
uniform convergence in probability of $A_l^N$ to $A_l(t)=\int_0^t\beta_l(x(s))\,ds$. Add these
deterministic limits by Slutsky's theorem. Convergence of the clock paths in J1 at continuous
limits is uniform, and Brownian paths are uniformly continuous on the deterministic clock horizons.
Thus composition is continuous at the limiting inputs, even when a limiting clock has a flat
interval. The noise converges jointly with $V^N_0$ to $M(t)=\sum_l l\,W_l(A_l(t))$ and $V_0$.

**Bound the fluctuations before Taylor expansion.** The supremum of $M^N$ is bounded by
$\sum_l\|l\|\sup_{a\le H_l}|U_l^N(a)|$, which is bounded in probability by the clock limit.
Using the global Lipschitz bound for $F$, Gronwall's inequality in the centred equation shows
that $\sup_{t\le T}\|V^N_t\|$ is bounded in probability. This uses only tightness of $V^N_0$,
not a moment bound. Write $\delta_N=\sup_{s\le T}\|X^N_s-x(s)\|$. With probability tending to
one, the chain and the segments joining it to the fluid path stay in a fixed compact tube about
$x([0,T])$. On that tube $DF$ has a modulus of continuity $\omega$. The integral Taylor formula
then bounds the supremum of the scaled integrated remainder, after replacing the drift by
$DF(x(s))V^N_s$, by $T\,\omega(\delta_N)\sup_{s\le T}\|V^N_s\|=o_{\mathbb P}(1)$.

**Identify the law and solve the linear equation.** Independence of the Brownian drivers and
monotonicity of $A_l$ give the centred continuous Gaussian noise $M$ cross-time covariance
$\sum_l l\,l^{\mathsf T}A_l(\min(s,t))=\int_0^{\min(s,t)}G(x(r))\,dr$. Thus $M$ has the same law as
$\int_0^tG(x(r))^{1/2}\,dW_r$, also jointly with $V_0$ when $W$ is independent of $V_0$.
This identification uses only the covariance, so it still holds when $G$ is singular.
For initial value $v$ and noise path $m$, solve
$z(t)=v+m(t)+\int_0^tDF(x(s))z(s)\,ds$. Successive approximations give existence, and Gronwall's
inequality gives uniqueness and continuity in the uniform norm, hence continuity at continuous
noise inputs for J1 convergence. Apply this map to $V^N_0$ and the noise plus the negligible
remainder. For the limiting stochastic equation, variation of constants gives
$V_t=\Phi(t,0)V_0+\int_0^t\Phi(t,s)G(x(s))^{1/2}\,dW_s$, where $\Phi$ is the fundamental
matrix for $\dot y=DF(x(t))y$.

The expansion should also retain:

- The two guards above, and the linear birth–death example $\beta_1(x)=\lambda x$, $\beta_{-1}(x)=\mu x$, $\lambda\ne\mu$, $V_0=0$: $\operatorname{Var}V_t=\frac{\lambda+\mu}{\lambda-\mu}\,x_0\,e^{(\lambda-\mu)t}\bigl(e^{(\lambda-\mu)t}-1\bigr)$, which agrees with the exact variance of the linear birth–death process scaled by $N$. Its rates are unbounded, so it needs the version of the theorem localized to a neighbourhood of the trajectory.

## Sources

- T. G. Kurtz, *Approximation of Population Processes*, CBMS-NSF Regional Conference Series in Applied Mathematics 36, SIAM (1981), <https://books.google.com/books?id=DOl9i1uN6QEC>, diffusion approximation (statement and proof).
- Adrien Prodhomme, *Strong Gaussian approximation of metastable density-dependent Markov chains on large time scales*, [arXiv:2010.06861v3](https://arxiv.org/pdf/2010.06861) (December 2020), §1, printed pp. 2–3: the fixed-horizon functional CLT and the linear Gaussian equation with one Brownian driver per jump direction, for a deterministically rounded start and under the source's rate assumptions.

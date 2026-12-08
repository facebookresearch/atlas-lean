# Local solution of a white-noise transmission model

Environmental noise is introduced into a deterministic compartmental model by perturbing transmission rates, $\beta_1\mapsto\beta_1+\eta_1\dot B(t)$ and $\beta_2\mapsto\beta_2+\eta_2\dot B(t)$, where $B$ is a standard Brownian motion on a filtered probability space and $\eta_1,\eta_2>0$ are noise intensities. For an SIR model with an environmental reservoir $w$ (virus shed at rate $\alpha$ and removed at rate $\eta$) this gives the Itô system

$$
\begin{aligned}
ds&=\big(\Pi-(\beta_1 i+\beta_2 w)s-ds\big)\,dt-(\eta_1 si+\eta_2 sw)\,dB(t),\\
di&=\big((\beta_1 i+\beta_2 w)s-(d+d_1+\sigma)i\big)\,dt+(\eta_1 si+\eta_2 sw)\,dB(t),\\
dr&=(\sigma i-dr)\,dt,\qquad dw=(\alpha i-\eta w)\,dt,
\end{aligned}
$$

with recruitment $\Pi$, natural and disease death rates $d,d_1$, and recovery rate $\sigma$. With $\eta_1=\eta_2=0$ it reduces to the deterministic model, whose basic reproduction number is

$$
R_0=\frac{\Pi\beta_1}{d(d+d_1+\sigma)}+\frac{\alpha\Pi\beta_2}{d\,\eta\,(d+d_1+\sigma)} .
$$

**Proposition (local solution).** The coefficients of the system are locally Lipschitz, so for every initial value $(s(0),i(0),r(0),w(0))\in\mathbb{R}^4_{+}$ there is a unique local solution $(s,i,r,w)$ on $[0,\tau_e)$, where $\tau_e$ is the explosion time.

## Expansion

The drift and diffusion coefficients are polynomials in $(s,i,r,w)$, hence locally Lipschitz, and the standard existence theorem for Itô equations with locally Lipschitz coefficients gives a unique solution up to the explosion time $\tau_e$. The noise enters $ds$ and $di$ with opposite signs, so $s+i+r$ satisfies the noise-free equation $d(s+i+r)=(\Pi-d(s+i+r)-d_1 i)\,dt$; this gives $d(s+i+r)\le(\Pi-d(s+i+r))\,dt$ only while $i\ge 0$, and the noise can drive $i$ below zero (see the Remarks). Setting $\eta_1=\eta_2=0$ gives the deterministic model; at its disease-free state $(\Pi/d,0,0,0)$ the new-infection and transition matrices for $(i,w)$ are $F=\begin{pmatrix}\beta_1\Pi/d & \beta_2\Pi/d\\ 0 & 0\end{pmatrix}$ and $V=\begin{pmatrix}d+d_1+\sigma & 0\\ -\alpha & \eta\end{pmatrix}$, and $R_0$ is the spectral radius of $FV^{-1}$.

Statement prerequisites:

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Remarks

Khan, Zaman and El-Khatib (2021), Theorem 2, also claim that the solution is global and remains in $\mathbb{R}^4_{+}$ almost surely, and their Remark 1 with Eq. (30) claims that $\Omega=\{(s,i,r,w)\in\mathbb{R}^4_{+}: s+i+r\le\Pi/d,\ w\le\alpha\Pi/(\eta d)\}$ is positively invariant. The positivity and invariance claims fail for every $\eta_2>0$. At $i=0$ the diffusion coefficient of $i$ is $\eta_2 s w$, which is positive when $s,w>0$; started from $(s,i,r,w)=(1,0,0,1)$, the martingale part of $i$ behaves near $t=0$ like $\eta_2 B(t)$ and, by the law of the iterated logarithm, dominates the drift, which is of order $t$, so $i$ is negative at arbitrarily small times almost surely. The error in their proof is the step from Eq. (18) to Eq. (19): since $(di)^2=s^2(\eta_1 i+\eta_2 w)^2\,dt$, the Itô term in $\mathcal{L}H$ is $s^2(\eta_1 i+\eta_2 w)^2/(2i^2)$, which is unbounded as $i\to 0$ when $\eta_2 w>0$, but Eq. (19) replaces it by $\tfrac12(\eta_1^2 i^2+\eta_2^2 w^2)$. Their global-existence argument uses this bound and positive components, so it does not settle global existence either. The variation-of-constants formula in the proof of their Theorem 3 does not repair the gap, since its expression for $i(t)$ contains the stochastic integral $\int_0^t \eta_2 s w\,\xi^{-1}\,dB$, which takes negative values. The source assumes $\eta_1^2,\eta_2^2>0$ and does not treat the case $\eta_2=0$ (noise on $\beta_1$ only, where the diffusion coefficient of $i$ vanishes at $i=0$).

## Sources

- T. Khan, G. Zaman, Y. El-Khatib, "Modeling the dynamics of novel coronavirus (COVID-19) via stochastic epidemic model", *Results in Physics* 24 (2021) 104004. <https://doi.org/10.1016/j.rinp.2021.104004>. PMCID: PMC7999738. (Model (1), Eqs. (5)-(6), proof of Theorem 2 with Eqs. (18)-(19), Theorem 3, Remark 1, Eq. (30).)

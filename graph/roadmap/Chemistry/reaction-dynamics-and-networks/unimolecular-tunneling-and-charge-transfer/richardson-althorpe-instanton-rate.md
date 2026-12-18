# Richardson–Althorpe Ring-Polymer Instanton Rate Theorem

Below the crossover temperature, a steepest-descent evaluation of ring-polymer path integrals about the ring-polymer instanton yields, as the bead number tends to infinity, the semiclassical instanton rate with exponent $S_{\mathrm{inst}}/\hbar$, linking ring-polymer transition-state theory to instanton theory.

Let a particle of mass $m>0$ move in one dimension in a smooth potential $V$ with a reactant minimum at energy $0$ and a single barrier of height $V_0>0$ with barrier frequency $\omega_b>0$. Let $\beta=1/(k_BT)$ and suppose $\beta\hbar>2\pi/\omega_b$, that is $T<T_c=\hbar\omega_b/(2\pi k_B)$. For $N\ge 2$ beads put $\beta_N=\beta/N$ and define the ring-polymer potential

$$
U_N(\mathbf x)=\sum_{i=1}^{N}\Big[\frac{m}{2\beta_N^2\hbar^2}(x_{i+1}-x_i)^2+V(x_i)\Big],\qquad x_{N+1}=x_1 .
$$

Assume that the inverted potential $-V$ has, up to time translation, a unique nonconstant periodic orbit $\tilde x(\tau)$ of period $\beta\hbar$ straddling the barrier, with Euclidean action $S_{\mathrm{inst}}=\int_0^{\beta\hbar}\big[\tfrac12m\dot{\tilde x}^2+V(\tilde x)\big]\,d\tau$, and that this orbit is nondegenerate apart from its time-translation zero mode.

**Statement.** (i) For all sufficiently large $N$, $U_N$ has a first-order saddle point $\tilde{\mathbf x}_N$ (the ring-polymer instanton), with exactly one negative Hessian eigenvalue and one near-zero eigenvalue, whose beads converge to samples of $\tilde x$ at times $i\beta\hbar/N$, and $\beta_NU_N(\tilde{\mathbf x}_N)\to S_{\mathrm{inst}}/\hbar$ as $N\to\infty$.

(ii) Evaluating the ring-polymer representation of the Boltzmann flux–side correlation function by steepest descent about $\tilde{\mathbf x}_N$, treating the near-zero mode exactly and the remaining modes harmonically, and letting $N\to\infty$, gives the semiclassical instanton rate

$$
k_{\mathrm{inst}}Q_r=\frac{1}{\beta\hbar}\sqrt{\frac{B_{\mathrm{inst}}}{2\pi\hbar}}\;\Big|\textstyle\prod_k{}'\lambda_k\Big|^{-1/2}e^{-S_{\mathrm{inst}}/\hbar},\qquad B_{\mathrm{inst}}=\int_0^{\beta\hbar}m\dot{\tilde x}^2\,d\tau ,
$$

where $Q_r$ is the reactant partition function and $\prod'\lambda_k$ is the limit of the suitably normalized product of the nonzero Hessian eigenvalues of $U_N$ at $\tilde{\mathbf x}_N$.

(iii) The same steepest-descent evaluation applied to ring-polymer transition-state theory with a cyclically symmetric dividing surface through $\tilde{\mathbf x}_N$ gives a rate with the same exponential factor $e^{-S_{\mathrm{inst}}/\hbar}$ and an instanton-type fluctuation prefactor, so ring-polymer transition-state theory is a semiclassical approximation to the instanton rate in the deep-tunneling regime.

## Context

Instanton theory is the semiclassical description of deep tunneling in chemical reactions below the crossover temperature. This result explains why ring-polymer molecular dynamics captures deep-tunneling rates and gives a practical bead-based route to computing instantons.

## Depends on

- [Bell Parabolic-Barrier Thermal Tunneling Formula](bell-parabolic-tunneling-crossover.md)

## Proof depends on

None.

## Expansion

The discretized action is a Riemann sum for the Euclidean action, so saddle points of $U_N$ approximate periodic orbits of the inverted potential; nondegeneracy and the implicit function theorem give existence and convergence of $\tilde{\mathbf x}_N$. The flux–side correlation function is written as a ring-polymer integral with the flux operator splitting the polymer into two halves, and Gaussian integration about the saddle with a collective coordinate for the zero mode produces the prefactor $\sqrt{B_{\mathrm{inst}}/(2\pi\hbar)}$. The relation to ring-polymer transition-state theory follows because the optimal cyclically symmetric dividing surface passes through the instanton, where the ring-polymer free energy is dominated by the same saddle. Prerequisites include convergence of discretized Euclidean actions and their Hessian determinants (Gelfand–Yaglom type theorems), the collective-coordinate treatment of zero modes, and rigorous Laplace asymptotics in dimension growing with $N$. The limiting prefactors of ring-polymer transition-state theory and instanton theory need not coincide for asymmetric barriers.

## Sources

- [J. O. Richardson and S. C. Althorpe, Ring-polymer molecular dynamics rate-theory in the deep-tunneling regime: Connection with semiclassical instanton theory, J. Chem. Phys. 131 (2009) 214106](https://doi.org/10.1063/1.3267318)

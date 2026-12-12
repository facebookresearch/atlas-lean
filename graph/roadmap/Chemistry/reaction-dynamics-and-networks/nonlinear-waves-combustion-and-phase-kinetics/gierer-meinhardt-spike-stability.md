# Iron–Ward–Wei Gierer–Meinhardt Spike Stability Thresholds

For the one-dimensional Gierer–Meinhardt model with small activator diffusivity, symmetric K-spike equilibria with instantaneous inhibitor are stable on the fast time scale exactly when the inhibitor diffusivity is below an explicit threshold that decreases in K.

On the interval $(-1,1)$ with homogeneous Neumann boundary conditions consider, for $0<\varepsilon\ll1$,

$$
a_t = \varepsilon^2 a_{xx} - a + \frac{a^p}{h^q}, \qquad \tau h_t = D h_{xx} - h + \varepsilon^{-1}\frac{a^r}{h^s},
$$

with constants $D>0$, $\tau \ge 0$, and exponents satisfying $p>1$, $q>0$, $r>0$, $s \ge 0$ and

$$
\zeta := \frac{qr}{p-1} - (s+1) > 0 .
$$

Assume moreover that either $r=2$ and $1<p\le5$, or $r = p+1$. Let $w$ be the positive even homoclinic solution of $w'' - w + w^p = 0$ on $\mathbb{R}$. For each integer $K \ge 1$ and $\varepsilon$ small there is a symmetric $K$-spike equilibrium, whose activator is concentrated near $x_j = -1 + (2j-1)/K$, $j=1,\dots,K$, with $a \approx H^{q/(p-1)} w((x-x_j)/\varepsilon)$ for a common inhibitor level $H$. Define $D_1 = +\infty$ and, for $K \ge 2$,

$$
D_K = \frac{4}{K^2 \left[ \operatorname{arccosh}\!\left( 1 + \frac{1 + \cos(\pi/K)}{\zeta} \right) \right]^2 } .
$$

(i) Threshold for $\tau=0$. In the limit $\varepsilon\to0$, the symmetric $K$-spike equilibrium with $\tau = 0$ is linearly stable with respect to the large eigenvalues (those of order one) if $D<D_K$ and unstable if $D>D_K$. The sequence $D_K$ is strictly decreasing in $K \ge 2$; for the classical exponents $(p,q,r,s) = (2,1,2,0)$ one has $\zeta = 1$ and $D_2 = 1/\ln^2(2+\sqrt3)$.

(ii) Small $\tau$. For $D<D_K$ the stability with respect to large eigenvalues persists for $0 \le \tau < \tau_0(D)$ for some $\tau_0(D)>0$, and for sufficiently large $\tau$ it is lost through a Hopf bifurcation of the synchronous mode at a threshold $\tau_H(D) \ge \tau_0(D)$.

(iii) Mechanism. For $D>D_K$ the unstable eigenvector of (i) is the mode with the most oscillating amplitude pattern across the spikes, which drives some spikes to collapse (competition instability).

## Context

Gierer–Meinhardt spikes are prototypes of localized activator patterns in autocatalytic chemistry and morphogenesis, and these thresholds quantify how many spikes a domain can sustain. The result is a model application of nonlocal eigenvalue problems to far-from-equilibrium patterns.

## Depends on

None.

## Proof depends on

None.

## Expansion

Linearizing about the $K$-spike state and eliminating the inhibitor perturbation through the Neumann Green's matrix on the spike lattice leads, for each eigenvector of that matrix, to a nonlocal eigenvalue problem $\Phi'' - \Phi + p w^{p-1}\Phi - \chi\, w^p \int w^{r-1}\Phi / \int w^r = \lambda\Phi$. The Green's matrix has eigenvalues proportional to $1/(\cosh(2\theta/K) - \cos(\pi j/K))$, $j=0,\dots,K-1$, with $\theta = D^{-1/2}$, which gives $\chi_j = qr\mu_j/(1+s\mu_j)$ with $\mu_j = (\cosh(2\theta/K)-1)/(\cosh(2\theta/K)-\cos(\pi j/K))$. Wei's theorem on this nonlocal problem (valid in the stated $(p,r)$ ranges) gives stability iff $\chi_j/(p-1) > 1$ for every $j$, the worst mode being $j=K-1$, and solving $\cosh(2\theta/K) > 1 + (1+\cos(\pi/K))/\zeta$ yields $D<D_K$. The time constant $\tau$ enters only through $\lambda$-dependence of the Green's function and leads to a Hopf crossing for the $j=0$ mode. Prerequisites are the construction of the equilibrium by Lyapunov–Schmidt reduction, the reduction of the spectral problem to the nonlocal eigenvalue problem with error control as $\varepsilon\to0$, the spectral theorem for the Neumann Green's matrix on the symmetric lattice, and Wei's stability criterion for nonlocal eigenvalue problems.

## Sources

- [D. Iron, M. J. Ward and J. Wei, The stability of spike solutions to the one-dimensional Gierer–Meinhardt model, Physica D 150 (2001) 25–62](https://doi.org/10.1016/s0167-2789%2800%2900206-2)

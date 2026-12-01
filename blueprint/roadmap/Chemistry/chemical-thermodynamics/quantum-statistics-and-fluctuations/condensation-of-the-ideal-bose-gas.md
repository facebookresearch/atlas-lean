# Condensation of the ideal Bose gas

In a periodic box at fixed density $n$ and temperature $T$, the fraction of ideal spinless bosons in the zero-momentum state tends, as the box grows, to $\max\{0,\,1-\zeta(3/2)/(n\lambda_T^3)\}$, where $\lambda_T$ is the thermal wavelength: a finite fraction condenses exactly when $n\lambda_T^3>\zeta(3/2)$.

Let $m,\hbar,k,T,n>0$, $\beta=1/(kT)$, and

$$\lambda_T=\sqrt{\frac{2\pi\hbar^2}{mkT}},\qquad g_{3/2}(z)=\sum_{j\ge1}\frac{z^j}{j^{3/2}}\quad(0\le z\le1),\qquad g_{3/2}(1)=\zeta(3/2).$$

For $L>0$ let $K_L=(2\pi/L)\mathbb Z^3$ and $\varepsilon_{\mathbf k}=\hbar^2|\mathbf k|^2/(2m)$ for $\mathbf k\in K_L$ (free particles in the cube of side $L$ with periodic boundary conditions). For $\mu<0$ the grand canonical ideal Bose gas has mean occupations

$$\bar n_{\mathbf k}(\mu)=\frac1{e^{\beta(\varepsilon_{\mathbf k}-\mu)}-1},$$

and $\mu\mapsto\sum_{\mathbf k\in K_L}\bar n_{\mathbf k}(\mu)$ increases strictly and continuously from $0$ to $\infty$ on $(-\infty,0)$, so there is a unique $\mu_L<0$ with mean particle number $nL^3$. Then, as $L\to\infty$:

1. if $n\lambda_T^3<\zeta(3/2)$, then $\mu_L\to\mu_\infty<0$, the unique solution of $g_{3/2}(e^{\beta\mu_\infty})=n\lambda_T^3$, and $\bar n_{\mathbf 0}(\mu_L)/(nL^3)\to0$;
2. if $n\lambda_T^3\ge\zeta(3/2)$, then $\mu_L\to0$ and

$$\frac{\bar n_{\mathbf 0}(\mu_L)}{nL^3}\to1-\frac{\zeta(3/2)}{n\lambda_T^3}.$$

At fixed density the condensed fraction is therefore $1-(T/T_c)^{3/2}$ for $T\le T_c$ and $0$ above, with

$$T_c=\frac{2\pi\hbar^2}{mk}\Big(\frac n{\zeta(3/2)}\Big)^{2/3}.$$

## Depends on

None.

## Proof depends on

None.

## Expansion

Strict monotonicity and the limits of the mean particle number in $\mu$ are termwise, the $\mathbf k=\mathbf 0$ term alone diverging as $\mu\to0^-$. For fixed $\mu<0$, $L^{-3}\sum_{\mathbf k}\bar n_{\mathbf k}(\mu)$ is a Riemann sum converging to $(2\pi)^{-3}\int_{\mathbb R^3}\bar n(\mathbf k)\,d\mathbf k=g_{3/2}(e^{\beta\mu})/\lambda_T^3$, by expanding $\bar n=\sum_j e^{-j\beta(\varepsilon-\mu)}$ and integrating Gaussians. For every $\mu<0$ the excited-state density $L^{-3}\sum_{\mathbf k\ne\mathbf 0}\bar n_{\mathbf k}(\mu)$ is at most its value at $\mu=0$, a Riemann sum of the integrable function $1/(e^{\beta\varepsilon}-1)$ (its singularity at $\mathbf k=\mathbf 0$ is integrable in three dimensions) converging to $\zeta(3/2)/\lambda_T^3$. Below the critical density, if $\mu_L$ approached $0$ along a subsequence, monotonicity would make the total density exceed any $g_{3/2}(z)/\lambda_T^3$ with $z<1$ in the limit, a contradiction; so $\mu_L$ stays away from $0$, $\bar n_{\mathbf 0}$ stays bounded and $\mu_L\to\mu_\infty$. At or above it, $\mu_L$ cannot stay below some $-\delta<0$ (the total density would tend to at most $g_{3/2}(e^{-\beta\delta})/\lambda_T^3<n$), the excited states hold at most $\zeta(3/2)L^3/\lambda_T^3+o(L^3)$ particles and at least that many in the limit, and the rest occupy $\mathbf k=\mathbf 0$. Ziff, Uhlenbeck and Kac give the full argument and the comparison with the canonical ensemble. Tong's Section 3.5.3 derives $g_{3/2}$, $g_{3/2}(1)=\zeta(3/2)$, $T_c$ and the condensed fraction $1-(T/T_c)^{3/2}$ by keeping the $\mathbf k=\mathbf 0$ term beside the integral, without the limit argument.

## Sources

- A. Einstein, Quantentheorie des einatomigen idealen Gases. Zweite Abhandlung, *Sitzungsberichte der Preußischen Akademie der Wissenschaften, Physikalisch-mathematische Klasse* (1925) 3–14. English translation: Quantum Theory of the Monatomic Ideal Gas. Second Paper (1925), in D. K. Buchwald and T. Sauer (eds.), *The Essential Einstein: Scientific Writings*, Princeton University Press (2025) 354–368, [doi:10.1515/9780691272184-026](https://doi.org/10.1515/9780691272184-026).
- D. Tong, *Statistical Physics*, University of Cambridge lecture notes, [online](https://www.damtp.cam.ac.uk/user/tong/statphys.html), Section 3.5.3, "Bose-Einstein Condensation", with the thermal wavelength of Section 2.2.
- R. M. Ziff, G. E. Uhlenbeck and M. Kac, The ideal Bose–Einstein gas, revisited, *Physics Reports* 32 (1977) 169–248, [doi:10.1016/0370-1573(77)90052-7](https://doi.org/10.1016/0370-1573%2877%2990052-7).

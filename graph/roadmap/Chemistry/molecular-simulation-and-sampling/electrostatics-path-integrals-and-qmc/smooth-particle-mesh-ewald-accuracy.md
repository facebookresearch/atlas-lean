# Smooth Particle-Mesh Ewald with Cardinal B-Splines

Smooth particle-mesh Ewald interpolates complex exponentials by cardinal B-splines of even order $p$, with error $O((|m|/K)^p)$. Its reciprocal energy is a $C^{p-2}$ function of the positions, so forces are its exact gradient, and FFTs evaluate it in $O(N\log N)$ operations.

**Cardinal B-splines.** Let $M_2(u)=\max(0,1-|u-1|)$ and, for $p\ge 3$,

$$
M_p(u)=\frac{u}{p-1}M_{p-1}(u)+\frac{p-u}{p-1}M_{p-1}(u-1).
$$

Then $M_p$ is supported in $[0,p]$, is a polynomial of degree at most $p-1$ on each interval $[l,l+1]$, and is of class $C^{p-2}$.

**Euler exponential spline.** Fix an even integer $p\ge 2$ and an integer $K\ge p$. For an integer $m$ with $|m|\le K/2$ put

$$
b(m)=\frac{e^{2\pi\mathrm{i}(p-1)m/K}}{\sum_{l=0}^{p-2}M_p(l+1)e^{2\pi\mathrm{i}ml/K}} ,
$$

where the denominator is nonzero for even $p$.

**Theorem.** (a) There is a constant $C_p$ depending only on $p$ such that, for all real $u$ and all integers $m$ with $|m|\le K/2$,

$$
\Bigl|e^{2\pi\mathrm{i}mu/K}-b(m)\sum_{l\in\mathbb{Z}}M_p(u-l)e^{2\pi\mathrm{i}ml/K}\Bigr|\le C_p\Bigl(\frac{|m|}{K}\Bigr)^p ,
$$

with equality to zero when $u$ is an integer.

(b) Consider a periodic cell with reciprocal basis $a_1^{\ast},a_2^{\ast},a_3^{\ast}$ (so $a_\beta\cdot a_\gamma^{\ast}=\delta_{\beta\gamma}$), charges $q_i$ at $r_i$, mesh sizes $K_1,K_2,K_3$ and scaled coordinates $u_{\beta i}=K_\beta\,a_\beta^{\ast}\cdot r_i$. Define the mesh charge array

$$
\mathcal{Q}(l_1,l_2,l_3)=\sum_{i=1}^Nq_i\sum_{n\in\mathbb{Z}^3}\prod_{\beta=1}^3M_p(u_{\beta i}-l_\beta-n_\beta K_\beta).
$$

For each $m=(m_1,m_2,m_3)$ with $|m_\beta|\le K_\beta/2$ and $k=2\pi\sum_\beta m_\beta a_\beta^{\ast}$, the approximation $b_1(m_1)b_2(m_2)b_3(m_3)\widehat{\mathcal{Q}}(m)$, where $\widehat{\mathcal{Q}}$ is the discrete Fourier transform, approximates the structure factor $S(k)=\sum_iq_ie^{\mathrm{i}k\cdot r_i}$ with error at most $C'_p\sum_i|q_i|\max_\beta(|m_\beta|/K_\beta)^p$.

(c) The approximate reciprocal energy

$$
\widetilde{E}_{\mathrm{rec}}=\frac{2\pi}{V}\sum_{m\ne 0}\frac{e^{-|k|^2/(4\alpha^2)}}{|k|^2}\prod_{\beta=1}^3|b_\beta(m_\beta)|^2\,|\widehat{\mathcal{Q}}(m)|^2 ,
$$

summed over the mesh frequencies, is a $C^{p-2}$ function of $(r_1,\dots,r_N)$. For $p\ge 4$ its gradient exists everywhere, and the smooth-PME forces $F_i=-\nabla_{r_i}\widetilde{E}_{\mathrm{rec}}$ are computed exactly by differentiating the B-splines.

(d) $\widetilde{E}_{\mathrm{rec}}$ and all forces are obtained from $O(Np^3)$ spreading and interpolation operations and two fast Fourier transforms of size $K_1K_2K_3$. When $K_1K_2K_3$ is proportional to $N$, the total cost is $O(N\log N)$.

## Context

Smooth particle-mesh Ewald is the default long-range electrostatics method in biomolecular simulation. Its accuracy and its energy-conserving forces come from the spline interpolation identity and the smoothness of B-splines stated here.

## Depends on

- [Ewald Summation and the de Leeuw-Perram-Smith Surface Term](ewald-summation-boundary-term.md)

## Proof depends on

- [Ewald Summation and the de Leeuw-Perram-Smith Surface Term](ewald-summation-boundary-term.md)

## Expansion

For (a), Poisson summation gives $\sum_lM_p(u-l)e^{\mathrm{i}\omega l}=\sum_{j\in\mathbb{Z}}\widehat{M_p}(\omega+2\pi j)e^{\mathrm{i}(\omega+2\pi j)u}$ with $\widehat{M_p}(\xi)=(\sin(\xi/2)/(\xi/2))^pe^{-\mathrm{i}p\xi/2}$ and $\omega=2\pi m/K\in[-\pi,\pi]$. For even $p$ all aliased terms share one phase, so the denominator is bounded below by the $j=0$ term, which gives $C_p=4\zeta(p)2^p$ after bounding $\sum_{j\ne0}|\omega/(\omega+2\pi j)|^p$ by $2\zeta(p)(|\omega|/\pi)^p$. Part (b) follows by tensorizing the three one-dimensional bounds. Part (c) follows because $\widehat{\mathcal{Q}}$ is a finite linear combination of products of $M_p$ values. Part (d) writes $\widetilde{E}_{\mathrm{rec}}$ as $\frac12\langle\mathcal{Q},\theta\ast\mathcal{Q}\rangle$ with a precomputed kernel $\theta$. Prerequisites: the B-spline recursion and its Fourier transform, Poisson summation for compactly supported piecewise polynomials, discrete Fourier transform convolution identities, and FFT complexity bounds.

## Sources

- U. Essmann, L. Perera, M. L. Berkowitz, T. Darden, H. Lee, L. G. Pedersen, A smooth particle mesh Ewald method, J. Chem. Phys. 103 (1995) 8577-8593. [doi:10.1063/1.470117](https://doi.org/10.1063/1.470117)
- T. Darden, D. York, L. Pedersen, Particle mesh Ewald: An N log(N) method for Ewald sums in large systems, J. Chem. Phys. 98 (1993) 10089-10092. [doi:10.1063/1.464397](https://doi.org/10.1063/1.464397)

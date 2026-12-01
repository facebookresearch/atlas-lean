# Capacitance of a sphere with small absorbing surface traps

Let $\Omega_0$ be the unit ball in $\mathbb{R}^3$. As explicit page domains, take an integer $N\ge1$, fixed radii
$a_k>0$, distinct fixed centers, and $\sigma\to0^+$. Use local angular coordinates with $0<\theta_k<\pi$ at each center,
and take $\sigma$ small enough that the patches are disjoint and remain in their coordinate neighborhoods.
On its surface place $N$ non-overlapping, well-separated, locally circular absorbing patches ("nanotraps") $\partial\Omega_k = \{(\theta,\phi) : (\theta - \theta_k)^2 + \sin^2\theta_k\,(\phi - \phi_k)^2 \le \sigma^2 a_k^2\}$ centred at $y_k = (\sin\theta_k\cos\phi_k, \sin\theta_k\sin\phi_k, \cos\theta_k)$, $k = 1, \dots, N$, with union $\Gamma_a$; the rest of the sphere, $\Gamma_r$, is reflecting. The **capacitance** $C_0$ of this target is defined through the exterior problem

$$\Delta v = 0 \ \text{in } \mathbb{R}^3 \setminus \Omega_0, \qquad v = 0 \ \text{on } \Gamma_a, \qquad \partial_n v = 0 \ \text{on } \Gamma_r, \qquad \lim_{R\to\infty}\int_{|y| = R}\partial_n v\,ds = -4\pi,$$

by the far-field behaviour $v = \frac{1}{|y|} - \frac{1}{C_0}\left[1 - \frac{p\cdot y}{|y|^3}\right] + \cdots$ as $|y| \to \infty$, with $p$ a dipole vector. Let

$$G(y; y_0) = \frac{1}{2\pi}\left[\frac{1}{|y - y_0|} - \frac12\log\left(\frac{1 - y\cdot y_0 + |y - y_0|}{|y| - y\cdot y_0}\right)\right]$$

with $|y_0|=1$, only where $|y|-y\cdot y_0>0$. The source's closed-form expression is $0/0$ on the exterior ray
$\{r y_0:r\ge1\}$; this page does not evaluate it there. For distinct surface points its value is
$G(y_j;y_k)=g(|y_j-y_k|)/(2\pi)$ with $g$ defined below, which is all the pair sum uses. The exterior surface Green's
function itself is characterized by $\Delta G=0$ for $|y|>1$, $G\sim1/(4\pi|y|)$ at infinity and
$-\partial_rG|_{r=1}=\delta(\phi-\phi_0)\delta(\theta-\theta_0)/\sin\theta_0$.
Set $c_k = 2a_k/\pi$, $\bar c = N^{-1}\sum_k c_k$, $b_k = \frac{c_k}{2}\left(\log(4a_k) - \frac32\right)$, $\zeta = \frac{(\sum_k c_k^2)^2}{N\bar c} - \sum_k c_k^3$ and $\mathcal{F}(y_1, \dots, y_N) = 2\pi\sum_{j=1}^N\sum_{k=j+1}^N c_j c_k\,G(y_j; y_k)$.

**Result (Lindsay, Bernoff and Ward 2017, Principal Result 3.1; formal matched asymptotics).** As $\sigma \to 0$ with $N$ fixed,

$$\frac{1}{C_0} = \frac{2}{N\bar c\,\sigma}\left[1 + \sigma\log\left(\frac{\sigma}{2}\right)\frac{\sum_{j=1}^N c_j^2}{2N\bar c} + \frac{\sigma}{N\bar c}\left(\sum_{k=1}^N c_k b_k + 2\mathcal{F}(y_1, \dots, y_N)\right) + \sigma^2\left[\log\left(\frac{\sigma}{2}\right)\right]^2\frac{\zeta}{4N\bar c} + O\left(\sigma^2\log\frac{\sigma}{2}\right)\right].$$

For traps of a common radius ($a_k = 1$) this becomes

$$\frac{1}{C_0} = \frac{\pi}{N\sigma}\left[1 + \frac{\sigma}{\pi}\left(\log\left(2e^{-3/2}\sigma\right) + \frac{4}{N}\mathcal{H}(y_1, \dots, y_N)\right) + O\left(\sigma^2\log\frac{\sigma}{2}\right)\right], \qquad \mathcal{H} = \sum_{j=1}^N\sum_{k=j+1}^N g(|y_j - y_k|),\ \ g(\mu) = \frac{1}{\mu} + \frac12\log\left(\frac{\mu}{2 + \mu}\right),$$

so that, to this order, trap configurations minimizing the discrete energy $\mathcal{H}$ maximize the capacitance.

## Context

The capacitance controls capture of a Brownian particle by a small structured target of radius $\varepsilon$ centred at $x_0$ in a confining domain $\Omega$: the source's Principal Result 2.1 gives the average MFPT $\frac{|\Omega|}{4\pi C_0 D\varepsilon}[1 + 4\pi\varepsilon C_0 R_m(x_0) + O(\varepsilon^2)]$ with $R_m$ the regular part of the Neumann Green's function of $\Omega$. The term $\zeta$ vanishes for equal radii and measures the spread of trap sizes. The source checks the single-trap case against a high-order expansion of an exact solution and the general formula against boundary-element computations.

## Depends on

None.

## Proof depends on

None.

## Expansion

The source obtains the result by matched asymptotics with logarithmic switchback terms (Section 3, Eqs. (3.13), (3.20), (3.31), (3.36)). Missing for a ready node: a page for the exterior surface Green's function of the sphere (the source cites it from earlier work), the local electrified-disk problem whose capacitance is $c_k = 2a_k/\pi$, and an error analysis of the expansion, which the source does not give.

## Sources

- A. E. Lindsay, A. J. Bernoff and M. J. Ward, "First passage statistics for the capture of a Brownian particle by a structured spherical target with multiple surface traps", *Multiscale Modeling & Simulation* 15 (2017), 74–109, <https://doi.org/10.1137/16M1077659>. Edition read: an author-hosted copy of the published version; Section 1, Eqs. (1.2)–(1.8), and Section 3, Principal Result 3.1 (Eqs. (3.37a)–(3.37b)), read from the typeset PDF pages 3–4 and 15–16 (journal pages 76–77 and 88–89).

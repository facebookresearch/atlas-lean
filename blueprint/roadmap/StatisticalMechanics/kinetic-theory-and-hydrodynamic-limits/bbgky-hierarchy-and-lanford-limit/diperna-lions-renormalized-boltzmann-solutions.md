# DiPerna–Lions global existence of renormalized Boltzmann solutions

For any nonnegative initial density $f_0$ on $\mathbb{R}^3 \times \mathbb{R}^3$ with finite mass, second spatial/velocity moments, and Boltzmann entropy, DiPerna and Lions proved global-in-time existence of renormalized solutions of the inhomogeneous Boltzmann equation.

Let $B(|v - v_*|, \cos\theta) \ge 0$ be an elastic Boltzmann collision kernel satisfying Grad's angular cutoff and the weak growth condition

$$
\lim_{|v| \to \infty} \frac{1}{1 + |v|^2} \int_{|w - v| \le R} \int_{\mathbb{S}^2} B(|w|, \cos\theta)\, d\sigma\, dw = 0
$$

for every $R > 0$ (which includes hard spheres $\gamma = 1$ and Maxwell molecules $\gamma = 0$). Let $f_0 : \mathbb{R}^3 \times \mathbb{R}^3 \to [0, \infty)$ satisfy the finite physical bounds

$$
\iint_{\mathbb{R}^3 \times \mathbb{R}^3} f_0(x, v)\, \big(1 + |x|^2 + |v|^2 + |\log f_0(x, v)|\big)\, dx\, dv < \infty.
$$

**Theorem (DiPerna–Lions, 1989).** There exists a global-in-time nonnegative *renormalized solution* $f \in C([0, \infty); L^1(\mathbb{R}^3 \times \mathbb{R}^3))$ of $\partial_t f + v \cdot \nabla_x f = Q(f, f)$ with initial datum $f_0$, meaning that for every $C^1$ function $\beta : [0, \infty) \to \mathbb{R}$ with $|\beta'(s)| \le C / (1 + s)$, $\beta'(f) Q(f, f)$ is locally integrable on $[0, \infty) \times \mathbb{R}^6$ and

$$
\partial_t \beta(f) + v \cdot \nabla_x \beta(f) = \beta'(f)\, Q(f, f)
$$

in the sense of distributions. Moreover, $f$ conserves total mass ($\iint f(t)\,dx\,dv = \iint f_0\,dx\,dv$), satisfies the global kinetic-energy bound $\iint |v|^2 f(t)\,dx\,dv \le \iint |v|^2 f_0\,dx\,dv$, and satisfies the global entropy dissipation inequality

$$
\iint f(t) \log f(t)\, dx\, dv + \int_0^t \int_{\mathbb{R}^3} D(f(s, x, \cdot))\, dx\, ds \le \iint f_0 \log f_0\, dx\, dv
$$

for every $t \ge 0$.

## Depends on

- [Local conservation laws and entropy inequality of the Boltzmann equation](../boltzmann-theory-and-chapman-enskog/boltzmann-local-conservation-laws.md): local conservation laws and entropy dissipation functional $D(f)$

## Proof depends on

- [Local conservation laws and entropy inequality of the Boltzmann equation](../boltzmann-theory-and-chapman-enskog/boltzmann-local-conservation-laws.md): a priori mass, energy, and entropy dissipation bounds

## Expansion

Expand into: (1) construction of truncated approximate collision operators $Q_n$ with global mild solutions $f_n \ge 0$; (2) Dunford–Pettis weak $L^1$ compactness from the uniform mass, energy, and $f \log f$ entropy bounds; (3) Golse–Lions–Perthame–Sentis velocity-averaging lemma giving strong compactness of velocity averages $\int f_n(t,x,v)\psi(v)\,dv$; (4) passage to the limit in the renormalized equation $\beta(f_n)$ using weak-strong convergence of the collision gain and loss terms.

## Sources

- R. J. DiPerna and P.-L. Lions, "On the Cauchy problem for Boltzmann equations: Global existence and weak stability", *Annals of Mathematics* 130 (1989), 321–366, Theorem I.1, [doi:10.2307/1971423](https://doi.org/10.2307/1971423).
- C. Villani, "A review of mathematical topics in collisional kinetic theory", in *Handbook of Mathematical Fluid Dynamics*, Vol. I, North-Holland, 2002, Chapter 2, §3 (Theorem 5 and Corollary 5.1) and Chapter 1, §5.6, [doi:10.1016/S1874-5792(02)80004-0](https://doi.org/10.1016/S1874-5792(02)80004-0).

# Groenewold-Moyal Phase-Space Evolution Theorem

Weyl quantization turns operator products into the Groenewold star product and commutators into the Moyal bracket, so Wigner functions evolve by the Moyal equation, which agrees with classical Liouville transport up to second order in Planck's constant and exactly for quadratic Hamiltonians.

**Star product.** Let $d\ge1$, $\hbar>0$, $z=(q,p)\in\mathbb{R}^{2d}$, and let $\mathrm{Op}(f)$ denote the Weyl quantization of a symbol $f$ on $L^2(\mathbb{R}^d)$. Let $\Lambda=\overleftarrow{\nabla}_q\cdot\overrightarrow{\nabla}_p-\overleftarrow{\nabla}_p\cdot\overrightarrow{\nabla}_q$ be the Poisson bivector, so that $f\Lambda g=\{f,g\}=\nabla_qf\cdot\nabla_pg-\nabla_pf\cdot\nabla_qg$. For $f,g\in\mathcal{S}(\mathbb{R}^{2d})$ there is a unique $f\star g\in\mathcal{S}(\mathbb{R}^{2d})$ with $\mathrm{Op}(f)\mathrm{Op}(g)=\mathrm{Op}(f\star g)$; the product $\star$ is associative, and

$$
f\star g\sim\sum_{n\ge0}\frac{1}{n!}\Bigl(\frac{i\hbar}{2}\Bigr)^n f\Lambda^n g ,
$$

as an asymptotic expansion in $\hbar$, the sum being finite and exact when $f$ or $g$ is a polynomial. The Moyal bracket $\{\!\{f,g\}\!\}=(f\star g-g\star f)/(i\hbar)$ satisfies

$$
\{\!\{f,g\}\!\}=\frac{2}{\hbar}\,f\sin\Bigl(\frac{\hbar\Lambda}{2}\Bigr)g=\{f,g\}-\frac{\hbar^2}{24}\,f\Lambda^3g+O(\hbar^4).
$$

**Evolution.** Let $H=\mathrm{Op}(h)$ with $h(q,p)=\tfrac12|p|^2+V(q)$, $V\in C^\infty(\mathbb{R}^d;\mathbb{R})$ with $\partial^\alpha V$ bounded for $|\alpha|\ge2$, let $\rho(t)$ be a density operator solving $i\hbar\dot\rho=[H,\rho]$, and let $W(t)$ be its Wigner function, normalized so that $\rho(t)=(2\pi\hbar)^d\mathrm{Op}(W(t))$ and $\int W\,dz=1$. If $W(t)\in\mathcal{S}(\mathbb{R}^{2d})$ for all $t$, then

$$
\partial_tW=\{\!\{h,W\}\!\},
$$

and for each fixed $a\in\mathcal{S}(\mathbb{R}^{2d})$ one has $\sup_z|\{\!\{h,a\}\!\}-\{h,a\}|\le C_a\hbar^2$. If $h$ is a real polynomial of degree at most $2$ in $(q,p)$, then $\{\!\{h,\cdot\}\!\}=\{h,\cdot\}$ exactly, and $W(t,z)=W(0,\Phi^{-t}(z))$, where $\Phi^t$ is the Hamiltonian flow of $h$.

## Context

Phase-space quantum mechanics underlies the Wigner-function approach to molecular dynamics, semiclassical initial-value methods, the linearized semiclassical approximation for reaction rates and spectra, and quantum-classical correspondence for nuclear motion.

## Depends on

None.

## Proof depends on

None.

## Expansion

The integral kernel of $\mathrm{Op}(f)\mathrm{Op}(g)$ computed from the Weyl kernels gives the twisted-convolution formula for $f\star g$ as an oscillatory integral with phase given by the symplectic form, whose Taylor expansion in $\hbar$ yields the exponential bidifferential series and its remainder estimate. Antisymmetrizing uses $g\Lambda^nf=(-1)^nf\Lambda^ng$, so even powers cancel and the sine series remains. Applying the Weyl symbol map to the von Neumann equation gives the Moyal equation, and for quadratic $h$ all terms $h\Lambda^ng$ with $n\ge3$ vanish, leaving the classical Liouville equation solved by transport along the flow, which is equivalently the metaplectic covariance of Weyl quantization. Prerequisites include Weyl quantization on Schwartz space, oscillatory integrals with remainder bounds, the Wigner transform of trace-class operators, and the metaplectic representation.

## Sources

- [J. E. Moyal, Quantum mechanics as a statistical theory, Proc. Camb. Phil. Soc. 45, 99-124 (1949)](https://doi.org/10.1017/S0305004100000487)
- [H. J. Groenewold, On the principles of elementary quantum mechanics, Physica 12, 405-460 (1946)](https://doi.org/10.1016/S0031-8914%2846%2980059-4)

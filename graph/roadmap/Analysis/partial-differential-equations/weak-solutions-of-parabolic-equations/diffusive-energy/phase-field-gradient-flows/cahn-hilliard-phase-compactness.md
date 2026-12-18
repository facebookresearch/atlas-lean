# Subsequential compactness of the Cahn–Hilliard phase

Let $d\in\{2,3\}$, let $\Omega\subset\mathbb R^d$ be a bounded smooth domain, and set $F(r)=(r^2-1)^2/4$. For $0<\varepsilon\le1$, let $(u^\varepsilon,v^\varepsilon)$ be smooth on $\overline\Omega\times[0,\infty)$ and solve

$$
\partial_t u^\varepsilon=\Delta v^\varepsilon,\qquad v^\varepsilon=-\varepsilon\Delta u^\varepsilon+\varepsilon^{-1}F'(u^\varepsilon),\qquad \partial_\nu u^\varepsilon=\partial_\nu v^\varepsilon=0\text{ on }\partial\Omega,
$$

with $\partial_\nu$ the outward normal derivative. Suppose the initial energies $\int_\Omega(\varepsilon|\nabla u^\varepsilon(x,0)|^2/2+F(u^\varepsilon(x,0))/\varepsilon)\,dx$ are uniformly bounded and the initial spatial average is a fixed $m_0\in(-1,1)$ for all $\varepsilon$. From every sequence $\varepsilon_j\downarrow0$ one can extract a single subsequence $\varepsilon_{j_k}$ and a measurable set $E\subset\Omega\times[0,\infty)$ such that $u^{\varepsilon_{j_k}}\to -1+2\mathbf 1_E$ almost everywhere on $\Omega\times(0,\infty)$ and in $C^{1/9}([0,T];L^2(\Omega))$ for every finite $T>0$. Here $\mathbf 1_E$ is the indicator of $E$, and convergence in $C^{1/9}$ means convergence in the supremum-in-time $L^2$ norm and in the $L^2$-valued time Hölder seminorm of exponent $1/9$.

## Depends on

- [Ginzburg–Landau free energy and phase-field gradient flows](ginzburg-landau-free-energy-and-phase-field-flows.md)

## Proof depends on

- [Energy dissipation, mass conservation, and well-posedness of Allen–Cahn and Cahn–Hilliard equations](allen-cahn-and-cahn-hilliard-energy-dissipation.md)
- [Uniform time continuity of the Cahn–Hilliard phase](cahn-hilliard-phase-time-modulus.md)

## Sources

- X. Chen, "Global asymptotic limit of solutions of the Cahn–Hilliard equation", Journal of Differential Geometry 44(2) (1996), 262–311, doi:10.4310/jdg/1214458973, Section 3.2, phase convergence in Lemma 3.3, pp. 278–279.

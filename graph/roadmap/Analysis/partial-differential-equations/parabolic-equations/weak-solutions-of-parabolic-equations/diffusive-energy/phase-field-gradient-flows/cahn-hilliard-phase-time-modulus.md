# Uniform time continuity of the Cahn–Hilliard phase

Let $d\in\{2,3\}$, let $\Omega\subset\mathbb R^d$ be a bounded smooth domain, and set $F(r)=(r^2-1)^2/4$. For each $0<\varepsilon\le1$, let $(u^\varepsilon,v^\varepsilon)$ be a smooth solution on $\overline\Omega\times[0,\infty)$ of

$$
\partial_t u^\varepsilon=\Delta v^\varepsilon,\qquad v^\varepsilon=-\varepsilon\Delta u^\varepsilon+\varepsilon^{-1}F'(u^\varepsilon),\qquad \partial_\nu u^\varepsilon=\partial_\nu v^\varepsilon=0\text{ on }\partial\Omega,
$$

where $\nu$ is the outward unit normal and $\partial_\nu$ denotes differentiation in that direction. Assume the initial energies $\int_\Omega (\varepsilon|\nabla u^\varepsilon(x,0)|^2/2+F(u^\varepsilon(x,0))/\varepsilon)\,dx$ are bounded by a common finite constant, and that $|\Omega|^{-1}\int_\Omega u^\varepsilon(x,0)\,dx=m_0$ for a fixed $m_0\in(-1,1)$, where $|\Omega|$ is the volume of $\Omega$. There is a constant $C$ independent of $\varepsilon$, $s$, and $t$ such that

$$
\|u^\varepsilon(\cdot,t)-u^\varepsilon(\cdot,s)\|_{L^2(\Omega)}\le C|t-s|^{1/8}\qquad(0\le s<t<\infty).
$$

## Depends on

- [Ginzburg–Landau free energy and phase-field gradient flows](ginzburg-landau-free-energy-and-phase-field-flows.md)

## Proof depends on

- [Energy dissipation, mass conservation, and well-posedness of Allen–Cahn and Cahn–Hilliard equations](allen-cahn-and-cahn-hilliard-energy-dissipation.md)

## Sources

- X. Chen, "Global asymptotic limit of solutions of the Cahn–Hilliard equation", Journal of Differential Geometry 44(2) (1996), 262–311, doi:10.4310/jdg/1214458973, Section 3.2, proof of Lemma 3.2, equations (3.2)–(3.5), pp. 276–277.

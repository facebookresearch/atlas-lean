# Uniform elliptic bound for the Cahn–Hilliard chemical potential

Let $d\in\{2,3\}$ and let $\Omega\subset\mathbb R^d$ be a bounded connected smooth domain. Fix $E_*>0$ and $m_0\in(-1,1)$, and define

$$
F(r)=\frac14(r^2-1)^2,\qquad E_\varepsilon(u)=\int_\Omega\left(\frac{\varepsilon}{2}|\nabla u|^2+\frac{F(u)}{\varepsilon}\right)dx.
$$

There are constants $C>0$ and $\varepsilon_*\in(0,1]$, depending only on $\Omega$, $E_*$, and $m_0$, such that the following holds. If $0<\varepsilon\le\varepsilon_*$, $u$ is smooth on $\overline\Omega$, its outward normal derivative vanishes, $E_\varepsilon(u)\le E_*$, and $|\Omega|^{-1}\int_\Omega u\,dx=m_0$, then $v=-\varepsilon\Delta u+\varepsilon^{-1}F'(u)$ satisfies

$$
\|v\|_{H^1(\Omega)}\le C\bigl(E_\varepsilon(u)+\|\nabla v\|_{L^2(\Omega)}\bigr),
$$

where $\|v\|_{H^1(\Omega)}^2=\|v\|_{L^2(\Omega)}^2+\|\nabla v\|_{L^2(\Omega)}^2$.

## Depends on

- [Ginzburg–Landau free energy and phase-field gradient flows](ginzburg-landau-free-energy-and-phase-field-flows.md)

## Proof depends on

- [Diffuse stress identity for the Cahn–Hilliard chemical potential](cahn-hilliard-diffuse-stress-identity.md)

## Sources

- X. Chen, "Global asymptotic limit of solutions of the Cahn–Hilliard equation", Journal of Differential Geometry 44(2) (1996), 262–311, doi:10.4310/jdg/1214458973, Section 3.3, Lemma 3.4 and its proof, pp. 279–281.

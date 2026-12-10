# Alessandrini's logarithmic stability estimate for Calderón's problem

For conductivities in a bounded Sobolev ball $H^s(\Omega)$ ($s > d/2 + 2$) on a smooth domain $\Omega \subset \mathbb{R}^d$ ($d \ge 3$), the inverse map $\Lambda_\gamma \mapsto \gamma$ is globally stable with a logarithmic modulus of continuity $|\log \|\Lambda_{\gamma_1} - \Lambda_{\gamma_2}\||^{-\sigma}$.

**Theorem (Alessandrini, 1988).** Let $d \ge 3$, let $\Omega \subset \mathbb{R}^d$ be a nonempty bounded connected open domain with smooth ($C^\infty$) boundary, and fix $s > d/2 + 2$, $\lambda \ge 1$, and $E > 0$. Suppose $\gamma_1, \gamma_2 \in H^s(\Omega)$ satisfy $\lambda^{-1} \le \gamma_j(x) \le \lambda$ on $\Omega$ and $\|\gamma_j\|_{H^s(\Omega)} \le E$ ($j = 1, 2$). Then there exist constants $C > 0$ and $\sigma \in (0, 1)$, depending only on $\Omega, d, s, \lambda, E$, such that

$$
\|\gamma_1 - \gamma_2\|_{L^\infty(\Omega)} \le C\, \omega\bigl(\|\Lambda_{\gamma_1} - \Lambda_{\gamma_2}\|_{H^{1/2}(\partial\Omega) \to H^{-1/2}(\partial\Omega)}\bigr),
$$

where $\omega(t) := |\log t|^{-\sigma}$ for $0 < t < e^{-1}$, $\omega(0) := 0$, and $\omega(t) := 1$ for $t \ge e^{-1}$.

## Expansion

Split the proof into four quantitative components: (1) Hölder-stable boundary determination $\|\gamma_1 - \gamma_2\|_{L^\infty(\partial\Omega)} + \|\partial_\nu(\gamma_1 - \gamma_2)\|_{L^\infty(\partial\Omega)} \le C \|\Lambda_{\gamma_1} - \Lambda_{\gamma_2}\|^{\theta}$ via singular solutions; (2) low-frequency Fourier estimate $|\widehat{q_1 - q_2}(\xi)| \le C (e^{c \rho} \|\Lambda_{q_1} - \Lambda_{q_2}\| + \rho^{-1})$ for $|\xi| \le R$ obtained by inserting Sylvester–Uhlmann CGO solutions of parameter $\rho = |\zeta| \ge R$ into Alessandrini's identity; (3) high-frequency tail control via the a priori $H^s(\Omega)$ bound $\|q_1 - q_2\|_{H^{s-2}} \le C(E, \lambda)$; and (4) optimization over $R$ and $\rho$ balancing $e^{c\rho} t$ against $\rho^{-\alpha}$ to produce $|\log t|^{-\sigma}$, followed by elliptic interpolation back from $q_1 - q_2$ to $\gamma_1 - \gamma_2$.

## Depends on

- [Weak Dirichlet-to-Neumann map for electrical impedance tomography](dirichlet-to-neumann-map.md)

## Proof depends on

- [Alessandrini's identity for conductivity Dirichlet-to-Neumann maps](alessandrini-identity.md)
- [Boundary determination of conductivity and normal derivatives](boundary-determination-of-conductivity.md)
- [Existence and asymptotics of Sylvester–Uhlmann CGO solutions](complex-geometrical-optics-solutions.md)
- [Schrödinger Dirichlet-to-Neumann map and Alessandrini identity](schrodinger-dtn-map-and-alessandrini.md)

## Sources

- G. Alessandrini, [*Stable determination of conductivity by boundary measurements*](https://doi.org/10.1080/00036818808839730), Appl. Anal. 27(1–3) (1988), 153–172: Theorem 1.
- G. Uhlmann, [*Electrical impedance tomography and Calderón's problem*](https://doi.org/10.1088/0266-5611/25/12/123011), Inverse Problems 25(12) (2009), 123011: Section 4, Theorem 4.1.

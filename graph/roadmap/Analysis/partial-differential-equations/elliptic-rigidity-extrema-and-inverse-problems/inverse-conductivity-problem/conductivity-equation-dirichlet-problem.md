# Weak solvability of the isotropic conductivity Dirichlet problem

For a bounded strictly positive conductivity $\gamma \in L^\infty(\Omega)$ on a bounded Lipschitz domain $\Omega \subset \mathbb{R}^n$, the elliptic Dirichlet problem $\nabla \cdot (\gamma \nabla u) = 0$ with $u|_{\partial\Omega} = f \in H^{1/2}(\partial\Omega)$ has a unique weak solution $u \in H^1(\Omega)$ depending continuously on $f$.

**Theorem.** Let $n \ge 2$, let $\Omega \subset \mathbb{R}^n$ be a nonempty bounded connected open domain with Lipschitz boundary, let $\gamma_{\min} > 0$ and $\gamma_{\max}$ be real numbers, and let $C_{\mathrm{tr}} \ge 0$. There is a constant $C \ge 0$, depending only on $n$, $\Omega$, $\gamma_{\min}$, $\gamma_{\max}$ and $C_{\mathrm{tr}}$, with the following property. Let $\gamma \in L^\infty(\Omega)$ satisfy $\gamma_{\min} \le \gamma(x) \le \gamma_{\max}$ for a.e. $x \in \Omega$; let $F \in H^1(\Omega)$, which stands for an extension of the boundary voltage $f$ (so that $u|_{\partial\Omega} = f$ means $u - F \in H_0^1(\Omega)$); and let $\mathrm{bndNorm} \ge 0$, which stands for $\|f\|_{H^{1/2}(\partial\Omega)}$, satisfy $\|F\|_{H^1(\Omega)} \le C_{\mathrm{tr}}\, \mathrm{bndNorm}$, where $\|v\|_{H^1(\Omega)} = \|v\|_{L^2(\Omega)} + \sum_i \|\partial_i v\|_{L^2(\Omega)}$. Then there exists a unique weak solution $u \in H^1(\Omega)$ to

$$
\nabla \cdot (\gamma \nabla u) = 0 \text{ in } \Omega, \qquad u - F \in H_0^1(\Omega),
$$

meaning that $\int_\Omega \gamma(x) \nabla u(x) \cdot \nabla \varphi(x)\, dx = 0$ for all $\varphi \in H_0^1(\Omega)$. Moreover, $u$ is independent of the choice of extension $F$, uniquely minimizes the Dirichlet energy $\int_\Omega \gamma |\nabla v|^2\, dx$ over $\{v \in H^1(\Omega) : v - F \in H_0^1(\Omega)\}$, and satisfies $\|u\|_{H^1(\Omega)} \le C\, \mathrm{bndNorm}$. Uniqueness, independence of $F$ and uniqueness of the minimizer hold up to equality almost everywhere on $\Omega$.

## Sources

- G. Uhlmann, [*Electrical impedance tomography and Calderón's problem*](https://doi.org/10.1088/0266-5611/25/12/123011), Inverse Problems 25(12) (2009), 123011: Section 2.
- A. Kirsch, [*An Introduction to the Mathematical Theory of Inverse Problems*](https://doi.org/10.1007/978-3-030-63343-1), 3rd ed., Springer, 2021: Chapter 6.

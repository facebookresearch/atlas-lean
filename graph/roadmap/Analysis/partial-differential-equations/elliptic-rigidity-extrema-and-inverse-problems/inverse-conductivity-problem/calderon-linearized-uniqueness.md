# Calderón's linearized uniqueness theorem

The Fréchet derivative of the Dirichlet-to-Neumann map $\gamma \mapsto \Lambda_\gamma$ at the constant conductivity $\gamma \equiv 1$ is injective on $L^\infty(\Omega)$ in every dimension $d \ge 2$, proved using complex harmonic exponentials whose gradient products recover the Fourier transform.

**Theorem (Calderón, 1980).** Let $d \ge 2$ and let $\Omega \subset \mathbb{R}^d$ be a nonempty bounded connected open domain with Lipschitz boundary. The map $\gamma \mapsto \Lambda_\gamma$ from the open cone $\{\gamma \in L^\infty(\Omega) : \operatorname{ess\,inf}_\Omega \gamma > 0\}$ into $\mathcal{B}(H^{1/2}(\partial\Omega), H^{-1/2}(\partial\Omega))$ is Fréchet differentiable at $\gamma \equiv 1$, with derivative $d\Lambda|_{\gamma=1}(h)$ satisfying

$$
\bigl\langle d\Lambda|_{\gamma=1}(h) f_1, f_2 \bigr\rangle = \int_\Omega h(x)\, \nabla u_1(x) \cdot \nabla u_2(x)\, dx
$$

for all harmonic functions $u_1, u_2 \in H^1(\Omega)$ with traces $f_1, f_2 \in H^{1/2}(\partial\Omega)$. Moreover, $d\Lambda|_{\gamma=1}$ is injective: if $h \in L^\infty(\Omega)$ satisfies $d\Lambda|_{\gamma=1}(h) = 0$, then $h = 0$ a.e. in $\Omega$.

**Proof.** By Alessandrini's identity applied to $\gamma_1 = 1 + t h$ and $\gamma_2 = 1$, dividing by $t \ne 0$ and letting $t \to 0$ gives the derivative formula (using continuous dependence of $u_{1+th}$ on $t$ in $H^1(\Omega)$). For any nonzero $\xi \in \mathbb{R}^d$, choose a unit vector $\eta \in \mathbb{R}^d$ with $\eta \perp \xi$ (possible since $d \ge 2$) and set $\zeta_1 := \frac{1}{2}(|\xi|\eta - i\xi)$ and $\zeta_2 := \frac{1}{2}(-|\xi|\eta - i\xi)$ in $\mathbb{C}^d$. Then $\zeta_j \cdot \zeta_j = 0$, so $u_j(x) := e^{\zeta_j \cdot x}$ are smooth complex-valued harmonic functions, with $\nabla u_1(x) \cdot \nabla u_2(x) = (\zeta_1 \cdot \zeta_2) e^{-i \xi \cdot x} = -\frac{1}{2}|\xi|^2 e^{-i \xi \cdot x}$. Extending $h$ by $0$ outside $\Omega$, $d\Lambda|_{\gamma=1}(h) = 0$ implies $\widehat{h}(\xi) = \int_\Omega h(x) e^{-i\xi\cdot x}\, dx = 0$ for all $\xi \ne 0$, whence $h = 0$ a.e. by Fourier inversion.

## Depends on

- [Weak Dirichlet-to-Neumann map for electrical impedance tomography](dirichlet-to-neumann-map.md)
- [Alessandrini's identity for conductivity Dirichlet-to-Neumann maps](alessandrini-identity.md)

## Proof depends on

- [Alessandrini's identity for conductivity Dirichlet-to-Neumann maps](alessandrini-identity.md)

## Sources

- A. P. Calderón, [*On an inverse boundary value problem*](https://doi.org/10.1590/S0101-82052006000200002), Comput. Appl. Math. 25(2–3) (2006), 133–138 (reprint of 1980 seminar paper).
- G. Uhlmann, [*Electrical impedance tomography and Calderón's problem*](https://doi.org/10.1088/0266-5611/25/12/123011), Inverse Problems 25(12) (2009), 123011: Section 2.

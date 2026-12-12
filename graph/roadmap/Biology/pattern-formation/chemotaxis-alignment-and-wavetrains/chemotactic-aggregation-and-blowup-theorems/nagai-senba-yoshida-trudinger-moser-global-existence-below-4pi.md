# Nagai-Senba-Yoshida and Gajewski-Zacharias theorem: global existence of Keller-Segel on bounded planar domains below mass 4 pi

On a bounded planar domain the fully parabolic Keller–Segel system has global bounded classical solutions whenever $\chi\int u_0 < 4\pi$ ($8\pi$ for radial data), because the Trudinger–Moser inequality bounds its Lyapunov functional from below.

Let $\Omega \subset \mathbb{R}^2$ be a bounded domain with smooth boundary, $\chi, \tau > 0$, and consider $u_t = \Delta u - \chi\nabla\cdot(u\nabla v)$, $\tau v_t = \Delta v - v + u$ in $\Omega \times (0, \infty)$ with $\partial_\nu u = \partial_\nu v = 0$ and smooth initial data $u_0 \ge 0$, $u_0 \not\equiv 0$, $v_0 \ge 0$. Let $m = \int_\Omega u_0\,dx$ and $\mathcal{F}(u, v) = \int_\Omega u\log u - \chi\int_\Omega uv + \tfrac{\chi}{2}\int_\Omega \left( \lvert\nabla v\rvert^2 + v^2 \right)$.

**Theorem (Nagai–Senba–Yoshida 1997; Gajewski–Zacharias 1998).** Under the hypotheses above $\mathcal{F}$ is nonincreasing along solutions, and if $\chi m < 4\pi$ (or $\chi m < 8\pi$ when $\Omega$ is a disc and the data are radially symmetric) the solution exists globally and

$$
\sup_{t > 0} \left( \lVert u(t) \rVert_{L^\infty(\Omega)} + \lVert v(t) \rVert_{L^\infty(\Omega)} \right) < \infty .
$$

The constant $4\pi$ is the sharp Moser–Trudinger constant for functions with Neumann data on smooth planar domains (boundary points halve the interior constant $8\pi$).

## Depends on

None.

## Proof depends on

- [Gagliardo–Nirenberg interpolation inequality](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/gagliardo-nirenberg-interpolation-inequality.md)
- [Mass conservation and free-energy dissipation in Keller–Segel](../../../../Biology/pattern-formation/chemotaxis-alignment-and-wavetrains/keller-segel-critical-mass-and-blow-up/keller-segel-mass-conservation-and-free-energy.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Local existence, mass conservation and the Lyapunov identity for the fully parabolic system
2. Moser–Trudinger inequality on bounded planar domains and the lower bound of the functional
3. From an L log L bound to uniform bounds by Moser iteration

## Sources

- [H. Gajewski and K. Zacharias, *Global Behaviour of a Reaction-Diffusion System Modelling Chemotaxis*, Math. Nachr. 195 (1998), 77-114](https://doi.org/10.1002/mana.19981950106)

# Differentiable SIRS control-to-state maps

This page is about the maps that send a time-dependent infection rate of the reaction–diffusion SIRS model to the densities of its weak solution. It asks whether these maps are differentiable in the infection rate, and which linear system gives their derivative in a given direction.

**Model.** Let $\Omega \subset \mathbb{R}^2$ be a bounded Lipschitz domain, $Q = (0,T)\times\Omega$, and let $y_1, y_2, y_3$ be the densities of susceptible, infected and recovered hosts with total density $y = y_1 + y_2 + y_3$. With positive diffusion coefficients $d_i$, birth/death rate $\mu$, recovery rate $\gamma$, loss-of-immunity rate $\kappa$ and a time-dependent infection rate $\beta(t)$,

$$\partial_t y_1 - d_1\Delta y_1 = \mu(y - y_1) - \beta\frac{y_1 y_2}{y} + \kappa y_3, \qquad \partial_t y_2 - d_2\Delta y_2 = \beta\frac{y_1 y_2}{y} - (\gamma + \mu) y_2, \qquad \partial_t y_3 - d_3\Delta y_3 = \gamma y_2 - (\kappa + \mu) y_3,$$

with homogeneous Neumann (no-flux) boundary conditions and initial data $y_{i,0} \in L^2(\Omega)$, $i = 1,2,3$. Set $y_1y_2/y := 0$ when $y_1 = 0$ or $y_2 = 0$. Write $f_1, f_2, f_3$ for the reaction terms, that is, the right-hand sides above. With $V = H^1(\Omega)$ and $W(0,T) = \{v \in L^2(0,T;V) : \partial_t v \in L^2(0,T;V^*)\}$, a **weak solution** is a triple with $y_i \in W(0,T)$ such that $\int_\Omega \partial_t y_i\,\varphi + d_i\int_\Omega \nabla y_i\cdot\nabla\varphi = \int_\Omega f_i\,\varphi$ for a.e. $t \in (0,T)$ and every $\varphi \in V$, and $y_i(0) = y_{i,0}$.

**Derivatives of the reaction terms.** Write $\partial_{y_j} f_i$ for the partial derivative of $f_i$ in $y_j$, and $\partial_\beta f_i$ for its partial derivative in $\beta$, both evaluated at the weak solution for the given $\beta$. Since $f_i$ is affine in $\beta$, $\partial_\beta f_1 = -y_1y_2/y$, $\partial_\beta f_2 = y_1y_2/y$ and $\partial_\beta f_3 = 0$.

**Control-to-state maps.** A rate $\beta$ is admissible when $\beta \in L^\infty(0,T)$ and $\beta_{\min} \le \beta \le \beta_{\max}$ a.e., where $\beta_{\min}, \beta_{\max} \in L^\infty(0,T)$ satisfy $0 \le \beta_{\min} \le \beta_{\max}$ a.e. The control-to-state map $\beta \mapsto y_i$ sends $\beta$ to the $i$-th component $y_i$ of the weak solution of the model for that $\beta$. $C(\bar Q)$ is the space of continuous functions on the closure $\bar Q = [0,T]\times\bar\Omega$ of $Q$. A function in $C(\bar Q)$ has a continuous trace at $t = 0$, so this target needs initial data that are continuous on $\bar\Omega$; such data lie in $L^2(\Omega)$.

**Linearized system.** Fix a direction $h \in L^\infty(0,T)$. Its unknowns are three functions $u_1, u_2, u_3$ on $Q$; the function $u_i$ is the derivative of the map $\beta \mapsto y_i$ in the direction $h$, that is, the first-order change of $y_i$ when $\beta$ changes to $\beta + h$. The index $j$ in the sum below runs over $1, 2, 3$. Zero Neumann data means $\partial_\nu u_i = 0$ on $(0,T)\times\partial\Omega$, with $\nu$ the outward unit normal, and zero initial data means $u_i(0,\cdot) = 0$.

**Lemma.** Let the $y_{i,0}$ be nonnegative and continuous on $\bar\Omega$ (added: the source's Lemma 5.1 states no hypothesis on the initial data; the $C(\bar Q)$ target needs continuous data). The control-to-state maps $\beta \mapsto y_i$ from $L^\infty(0,T)$ to $W(0,T) \cap C(\bar Q)$ are Fréchet differentiable at every admissible $\beta$; the derivative in a direction $h \in L^\infty(0,T)$ is the solution $(u_1,u_2,u_3)$ of the linearized system $\partial_t u_i - d_i\Delta u_i = \sum_j \partial_{y_j} f_i\, u_j + (\partial_\beta f_i)\, h$ with zero Neumann and initial data, where $f_i$ are the reaction terms.

## Depends on

- [Solution of the Kermack–McKendrick SIR system](../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/is-solution.md)
- [Existence of bounded weak SIRS solutions](existence-of-bounded-weak-sirs-solutions.md)
- [Unique nonnegative weak SIRS solutions](unique-nonnegative-weak-sirs-solutions.md)

## Proof depends on

- [Existence of bounded weak SIRS solutions](existence-of-bounded-weak-sirs-solutions.md)
- [Unique nonnegative weak SIRS solutions](unique-nonnegative-weak-sirs-solutions.md)

## Remarks

The source's claims beyond the statement above. The source uses the adjoint gradient in a projected gradient method to fit the model to hospitalization data (Section 5.1, Indirect method; Section 2).

## Sources

- Karunia Putra Wijaya, "Estimation of time-space-varying parameters in dengue epidemic models", Communication in Biomathematical Sciences 1 (2017), 13, <https://doi.org/10.5614/cbms.2017.1.1.2>. Published version of arXiv:1711.04341, cited next; locators there refer to the arXiv version.
- Karunia Putra Wijaya, Thomas Goetz, "Estimation of time-space-varying parameters in dengue epidemic models", arXiv (2017). Section 2 (model and estimation problem), Lemma 5.1, Section 5.1. <https://doi.org/10.48550/arXiv.1711.04341>

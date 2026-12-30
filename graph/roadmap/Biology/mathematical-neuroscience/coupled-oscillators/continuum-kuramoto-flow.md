# Continuum Kuramoto flow and order parameter

Let $K>0$ and let $g$ be a probability density on $\mathbb R$. At time $t\ge 0$ the state is a probability measure on $\mathbb T\times\mathbb R$, where $\mathbb T=\mathbb R/(2\pi\mathbb Z)$. Write it as

$$
f_t(d\theta,d\omega)=\rho_t(d\theta\mid\omega)\,g(\omega)\,d\omega
$$

with a measurable family of conditional phase laws. Initial data independent of frequency mean $\rho_0(\cdot\mid\omega)=h$ for a single probability measure $h$ on the circle. Write

$$
Z_j(t,\omega)=\int_{\mathbb T}e^{ij\theta}\rho_t(d\theta\mid\omega),\qquad
h_j=\int_{\mathbb T}e^{ij\theta}h(d\theta)\quad(j\ge 0).
$$

The complex order parameter and its modulus are

$$
\eta(t)=\int_{\mathbb R} Z_1(t,\omega)g(\omega)\,d\omega,\qquad r(t)=|\eta(t)|.
$$

The continuum equation is transport at the undriven phase velocity in the nonrotating frame:

$$
\partial_t f_t+\partial_\theta(v_t f_t)=0,\qquad
v_t(\theta,\omega)=\omega+K\operatorname{Im}(\eta(t)e^{-i\theta}).
$$

Use the weak, characteristic formulation: $\eta$ is continuous and $f_t$ is the pushforward of $f_0$ by $(\theta,\omega)\mapsto (x(t),\omega)$, where $\dot x=v_t(x,\omega)$ and $x(0)=\theta$. A stationary state is a constant solution. It is partially locked if $r>0$.

## Depends on

- [Phase velocity](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/velocity.md)

## Proof depends on

None.

## Sources

- H. Chiba, [A proof of the Kuramoto conjecture for a bifurcation structure of the infinite dimensional Kuramoto model](https://arxiv.org/abs/1008.0249v2), *Ergodic Theory and Dynamical Systems* 35 (2015), §2, (2.1), (2.3), (2.5)–(2.6), and (3.1), (6.1).
- H. Dietert, B. Fernandez and D. Gérard-Varet, [Landau damping to partially locked states in the Kuramoto model](https://arxiv.org/abs/1606.04470v1), *Communications on Pure and Applied Mathematics* 71 (2018), §§1.1–1.2, pp. 2–3 of the preprint.

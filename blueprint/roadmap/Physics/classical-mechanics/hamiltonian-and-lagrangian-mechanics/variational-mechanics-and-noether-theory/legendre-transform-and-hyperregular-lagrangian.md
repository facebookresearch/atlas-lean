# Legendre transform and hyperregular Lagrangians

The fiber derivative $\mathbb{F}L : TQ \to T^*Q$ maps velocities to canonical momenta; when it is a global diffeomorphism, the Lagrangian is hyperregular and induces a smooth Hamiltonian on the cotangent bundle.

Let $Q$ be a finite-dimensional smooth manifold ($\dim Q = n \ge 1$) with tangent bundle $\tau_Q : TQ \to Q$ and cotangent bundle $\pi_Q : T^*Q \to Q$, carrying the tautological $1$-form $\theta_0$ and canonical symplectic $2$-form $\omega_0 = -d\theta_0$ (in local bundle coordinates $(q^i, p_i)$, $\theta_0 = p_i\,dq^i$ and $\omega_0 = dq^i \wedge dp_i$).

Given a smooth Lagrangian $L \in C^\infty(TQ)$, its fiber derivative (Legendre transform) is the smooth bundle map $\mathbb{F}L : TQ \to T^*Q$ over $\mathrm{id}_Q$ defined for $v_q, w_q \in T_q Q$ by

$$
\langle \mathbb{F}L(v_q), w_q \rangle = \left.\frac{d}{ds}\right|_{s=0} L(v_q + s w_q).
$$

In local coordinates $(q^i, v^i)$ on $TQ$, the fiber derivative takes the form $(q^i, v^i) \mapsto (q^i, \partial_{v^i} L(q, v))$. The Lagrangian energy is $E \in C^\infty(TQ)$, $E(v_q) = \langle \mathbb{F}L(v_q), v_q \rangle - L(v_q)$, and the Lagrangian $1$-form and $2$-form are $\theta_L = (\mathbb{F}L)^*\theta_0$ and $\omega_L = (\mathbb{F}L)^*\omega_0 = -d\theta_L$.

1. $L$ is **regular** if $\mathbb{F}L$ is a local diffeomorphism, equivalently if the fiber Hessian matrix $\left(\frac{\partial^2 L}{\partial v^i \partial v^j}(q, v)\right)$ is nonsingular at every $(q, v) \in TQ$ (so $\omega_L$ is symplectic on $TQ$).
2. $L$ is **hyperregular** if $\mathbb{F}L : TQ \to T^*Q$ is a global diffeomorphism.

When $L$ is hyperregular, its associated Hamiltonian $H \in C^\infty(T^*Q)$ is defined by $H = E \circ (\mathbb{F}L)^{-1}$; the inverse fiber derivative $\mathbb{F}H : T^*Q \to TQ$ satisfies $\mathbb{F}H = (\mathbb{F}L)^{-1}$ and $L(v) = \langle \mathbb{F}L(v), v \rangle - H(\mathbb{F}L(v))$.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Abraham and J. E. Marsden, *Foundations of Mechanics*, 2nd ed., Addison-Wesley / AMS Chelsea Publishing, 1978. https://doi.org/10.1090/chel/364, Chapter 3, §§3.5–3.6, Definitions 3.5.1 and 3.6.1 (fiber derivative, regular and hyperregular Lagrangians).
- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in Mathematics 60, Springer, 1989. https://doi.org/10.1007/978-1-4757-2063-1, Chapter 3, §§14–15 (Legendre transformation and Hamilton's equations).

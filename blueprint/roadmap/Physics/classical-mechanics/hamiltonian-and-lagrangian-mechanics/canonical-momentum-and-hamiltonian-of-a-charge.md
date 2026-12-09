# Canonical momentum and Hamiltonian of a charge

This page takes the Lagrangian of a charged particle in an electromagnetic field and computes the momentum conjugate to position. It then passes to the Hamiltonian description by the Legendre transform and compares Hamilton's equations with the Lagrangian equation of motion.

Let $m > 0$ be the mass of the particle and $e \in \mathbb{R}$ its charge. Let $\phi \colon \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}$ and $A \colon \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}^3$ be of class $C^2$, and set

$$
E = -\nabla \phi - \frac{\partial A}{\partial t}, \qquad B = \nabla \times A .
$$

The Lagrangian of a particle at position $x$ with velocity $v$ is

$$
L(x, v, t) = \tfrac12 m |v|^2 + e\, v \cdot A(x, t) - e\, \phi(x, t) .
$$

Here $\partial L / \partial v$ is the gradient of $L$ in $v$. When $v \mapsto \partial L / \partial v$ is a bijection, the Legendre transform is $H(x, p, t) = p \cdot v - L(x, v, t)$, with $v$ the velocity for which $\partial L / \partial v = p$. Its Hamilton equations for a path $(x(t), p(t))$ are $\dot x = \partial H / \partial p$ and $\dot p = -\partial H / \partial x$, where dots are time derivatives and $\times$ is the cross product.

**Theorem.** The canonical momentum is $p = \partial L / \partial v = m v + e A(x, t)$; the map $v \mapsto p$ is a bijection of $\mathbb{R}^3$ for each $(x, t)$, and the Legendre transform is

$$
H(x, p, t) = \frac{|p - e A(x, t)|^2}{2m} + e\, \phi(x, t) ,
$$

whose Hamilton equations are equivalent to the equation $m \ddot x = e\,(E + \dot x \times B)$ of [Lorentz force from a charged-particle Lagrangian](lorentz-force-from-a-charged-particle-lagrangian.md).

## Depends on

- [Lorentz force from a charged-particle Lagrangian](lorentz-force-from-a-charged-particle-lagrangian.md)

## Proof depends on

None.

## Expansion

The proof is a direct Legendre transform, followed by a computation of $\dot x = \partial H / \partial p$ and $\dot p = -\partial H / \partial x$. Subgoal for an expansion: the Legendre transform.

## Sources

- D. Tong, *Classical Dynamics*, [lecture notes](https://www.damtp.cam.ac.uk/user/tong/dynamics/clas.pdf), University of Cambridge, §2.5.7 (the canonical momentum) and §4.1.3, Eqs. (4.21)–(4.26) (the Hamiltonian).

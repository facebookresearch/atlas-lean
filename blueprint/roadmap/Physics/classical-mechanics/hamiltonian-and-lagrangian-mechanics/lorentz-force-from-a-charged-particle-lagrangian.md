# Lorentz force from a charged-particle Lagrangian

This page concerns a nonrelativistic charged particle moving in given electric and magnetic potentials. It asks which equation of motion follows from the velocity-dependent Lagrangian built from those potentials.

Let $m > 0$ be the mass of the particle and $e \in \mathbb{R}$ its charge. Let $\phi \colon \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}$ and $A \colon \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}^3$ be of class $C^2$, and set

$$
E = -\nabla \phi - \frac{\partial A}{\partial t}, \qquad B = \nabla \times A .
$$

The Lagrangian of a particle at position $x$ with velocity $v$ is

$$
L(x, v, t) = \tfrac12 m |v|^2 + e\, v \cdot A(x, t) - e\, \phi(x, t) .
$$

For a path $x(t)$, $\dot x$ and $\ddot x$ are its first and second time derivatives, and $\times$ is the cross product of $\mathbb{R}^3$. The Euler–Lagrange equations of $L$ along the path are $\frac{d}{dt} \frac{\partial L}{\partial v}(x(t), \dot x(t), t) = \frac{\partial L}{\partial x}(x(t), \dot x(t), t)$, with $\partial L / \partial v$ and $\partial L / \partial x$ the gradients of $L$ in $v$ and in $x$.

**Theorem.** A $C^2$ path $x(t)$ satisfies the Euler–Lagrange equations of $L$ if and only if $m \ddot x = e\,(E + \dot x \times B)$ along it.

## Depends on

None.

## Proof depends on

None.

## Expansion

$\partial L / \partial x_i = e\, v \cdot \partial_i A - e\, \partial_i \phi$ and $\frac{d}{dt} \partial L / \partial v_i = m \ddot x_i + e(\partial_t A_i + (v \cdot \nabla) A_i)$; the identity $v \times (\nabla \times A) = \nabla(v \cdot A) - (v \cdot \nabla) A$ for fixed $v$ turns the difference into the Lorentz force. Subgoal for an expansion: the vector identity. The relativistic form, with the free action replaced by the one of [a free relativistic particle](../special-relativity/action-of-a-free-relativistic-particle.md), gives the same force law with $m \dot x$ replaced by $\gamma m \dot x$.

## Sources

- D. Tong, *Classical Dynamics*, [lecture notes](https://www.damtp.cam.ac.uk/user/tong/dynamics/clas.pdf), University of Cambridge, §2.5.7.
- L. Susskind and G. Hrabovsky, *The Theoretical Minimum: What You Need to Know to Start Doing Physics*, Basic Books, New York, 2013, ISBN 978-0-465-02811-5, Lecture 11. [publisher series page](https://www.hachettebookgroup.com/series/the-theoretical-minimum/)
- L. Susskind and A. Friedman, *Special Relativity and Classical Field Theory: The Theoretical Minimum*, Basic Books, New York, 2017, ISBN 978-0-465-09334-2, Lecture 6. [publisher series page](https://www.hachettebookgroup.com/series/the-theoretical-minimum/)
- L. Susskind, The Theoretical Minimum, Classical Mechanics (Fall 2011), lectures 9 and 10, "Electric and magnetic fields". [lecture page](https://theoreticalminimum.com/courses/classical-mechanics/2011/fall/lecture-9)

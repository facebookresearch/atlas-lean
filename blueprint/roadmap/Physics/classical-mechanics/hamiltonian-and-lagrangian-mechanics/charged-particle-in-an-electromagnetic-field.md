# Lagrangian and Hamiltonian of a charged particle in an electromagnetic field

The velocity-dependent Lagrangian $\tfrac12 m|\dot x|^2 + e\,\dot x \cdot A - e\phi$ yields the Lorentz force law, its canonical momentum is $m\dot x + eA$, and a gauge transformation of the potentials changes it only by a total time derivative.

Let $m > 0$ and $e \in \mathbb{R}$. Let $\phi \colon \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}$ and $A \colon \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}^3$ be of class $C^2$, and set

$$
E = -\nabla \phi - \frac{\partial A}{\partial t}, \qquad B = \nabla \times A .
$$

The Lagrangian of a particle at position $x$ with velocity $v$ is

$$
L(x, v, t) = \tfrac12 m |v|^2 + e\, v \cdot A(x, t) - e\, \phi(x, t) .
$$

1. A $C^2$ path $x(t)$ satisfies the Euler–Lagrange equations of $L$ if and only if $m \ddot x = e\,(E + \dot x \times B)$ along it.
2. The canonical momentum is $p = \partial L / \partial v = m v + e A(x, t)$; the map $v \mapsto p$ is a bijection of $\mathbb{R}^3$ for each $(x, t)$, and the Legendre transform is

    $$
    H(x, p, t) = \frac{|p - e A(x, t)|^2}{2m} + e\, \phi(x, t) ,
    $$

    whose Hamilton equations are equivalent to the equation of part 1.

3. For $\lambda \colon \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}$ of class $C^3$, the potentials $A' = A + \nabla \lambda$ and $\phi' = \phi - \partial \lambda / \partial t$ give the same $E$ and $B$, and $L' = L + e\, \frac{d}{dt} \lambda(x(t), t)$ along every path. The equations of motion are unchanged, while the canonical momentum shifts to $p' = p + e \nabla \lambda$.
4. For $e \ne 0$, a time-independent vector potential $A$ with uniform curl $B = B_0 \hat z$, $B_0 \neq 0$, and $\phi = 0$ (for instance $A = \tfrac12 B_0(-y, x, 0)$), every solution moves uniformly along $\hat z$ while its projection on the $xy$-plane runs around a circle (a point if the transverse velocity vanishes) at the angular frequency $|e B_0| / m$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part 1: $\partial L / \partial x_i = e\, v \cdot \partial_i A - e\, \partial_i \phi$ and $\frac{d}{dt} \partial L / \partial v_i = m \ddot x_i + e(\partial_t A_i + (v \cdot \nabla) A_i)$; the identity $v \times (\nabla \times A) = \nabla(v \cdot A) - (v \cdot \nabla) A$ for fixed $v$ turns the difference into the Lorentz force. Part 2 is a direct Legendre transform, then a computation of $\dot x = \partial H / \partial p$ and $\dot p = -\partial H / \partial x$. Part 3 uses $\nabla \times \nabla \lambda = 0$, equality of mixed partials and the chain rule $\frac{d}{dt} \lambda(x(t), t) = \dot x \cdot \nabla \lambda + \partial_t \lambda$; a Lagrangian changed by a total time derivative has the same Euler–Lagrange equations. Part 4 integrates the linear system $m \dot v = e B_0 (v_y, -v_x, 0)$. For the relativistic cyclotron frequency $|eB_0|/(\gamma m)$ and helix radius, see [helical motion in a uniform magnetic field](../../fields-electromagnetism/charged-particle-motion/helical-motion-in-a-uniform-magnetic-field.md). Subgoals for an expansion: the vector identity, the total-derivative invariance of Euler–Lagrange equations, and the Legendre transform. The relativistic form, with the free action replaced by the one of [a free relativistic particle](../special-relativity/action-of-a-free-relativistic-particle.md), gives the same force law with $m \dot x$ replaced by $\gamma m \dot x$.

## Sources

- D. Tong, *Classical Dynamics*, [lecture notes](https://www.damtp.cam.ac.uk/user/tong/dynamics/clas.pdf), University of Cambridge, §2.5.7, Eqs. (2.104)–(2.112) (the Lagrangian, the canonical momentum, the Lorentz force law and gauge invariance; parts 1–3), and §4.1.3, Eqs. (4.21)–(4.26) (the Hamiltonian; part 2) and Eqs. (4.27)–(4.33) (circular motion at the frequency $eB/m$ in a uniform field; part 4).
- L. Susskind and G. Hrabovsky, *The Theoretical Minimum: What You Need to Know to Start Doing Physics*, Basic Books, New York, 2013, ISBN 978-0-465-02811-5, Lecture 11 (electric and magnetic forces, the vector potential and gauge invariance). [publisher series page](https://www.hachettebookgroup.com/series/the-theoretical-minimum/)
- L. Susskind and A. Friedman, *Special Relativity and Classical Field Theory: The Theoretical Minimum*, Basic Books, New York, 2017, ISBN 978-0-465-09334-2, Lecture 6 (the Lorentz force law) and Lecture 7 (gauge invariance). [publisher series page](https://www.hachettebookgroup.com/series/the-theoretical-minimum/)
- L. Susskind, The Theoretical Minimum, Classical Mechanics (Fall 2011), lectures 9 and 10, "Electric and magnetic fields". [lecture page](https://theoreticalminimum.com/courses/classical-mechanics/2011/fall/lecture-9)

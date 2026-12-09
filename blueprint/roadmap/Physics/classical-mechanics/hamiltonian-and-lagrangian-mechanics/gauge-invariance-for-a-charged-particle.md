# Gauge invariance for a charged particle

The potentials of an electromagnetic field aren't unique. This page compares the fields, the Lagrangian of a charged particle, its equations of motion and its canonical momentum before and after a gauge transformation of the potentials by a scalar function.

Let $m > 0$ be the mass of the particle and $e \in \mathbb{R}$ its charge. Let $\phi \colon \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}$ and $A \colon \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}^3$ be of class $C^2$, and set

$$
E = -\nabla \phi - \frac{\partial A}{\partial t}, \qquad B = \nabla \times A .
$$

The Lagrangian of a particle at position $x$ with velocity $v$ is

$$
L(x, v, t) = \tfrac12 m |v|^2 + e\, v \cdot A(x, t) - e\, \phi(x, t) .
$$

The potentials $A'$ and $\phi'$ give fields by the same formulas, and $L'$ is the Lagrangian $L$ with $A$ and $\phi$ replaced by $A'$ and $\phi'$. The canonical momenta are $p = \partial L / \partial v$ and $p' = \partial L' / \partial v$, the gradients in $v$. The equations of motion are the Euler–Lagrange equations $\frac{d}{dt} \frac{\partial L}{\partial v} = \frac{\partial L}{\partial x}$ along a path $x(t)$, evaluated at $(x(t), \dot x(t), t)$.

**Theorem.** For $\lambda \colon \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}$ of class $C^3$, the potentials $A' = A + \nabla \lambda$ and $\phi' = \phi - \partial \lambda / \partial t$ give the same $E$ and $B$, and $L' = L + e\, \frac{d}{dt} \lambda(x(t), t)$ along every path. The equations of motion are unchanged, while the canonical momentum shifts to $p' = p + e \nabla \lambda$.

## Depends on

None.

## Proof depends on

None.

## Expansion

The proof uses $\nabla \times \nabla \lambda = 0$, equality of mixed partials and the chain rule $\frac{d}{dt} \lambda(x(t), t) = \dot x \cdot \nabla \lambda + \partial_t \lambda$. A Lagrangian changed by a total time derivative has the same Euler–Lagrange equations. Subgoal for an expansion: the total-derivative invariance of Euler–Lagrange equations.

## Sources

- D. Tong, *Classical Dynamics*, [lecture notes](https://www.damtp.cam.ac.uk/user/tong/dynamics/clas.pdf), University of Cambridge, §2.5.7.
- L. Susskind and G. Hrabovsky, *The Theoretical Minimum: What You Need to Know to Start Doing Physics*, Basic Books, New York, 2013, ISBN 978-0-465-02811-5, Lecture 11. [publisher series page](https://www.hachettebookgroup.com/series/the-theoretical-minimum/)
- L. Susskind and A. Friedman, *Special Relativity and Classical Field Theory: The Theoretical Minimum*, Basic Books, New York, 2017, ISBN 978-0-465-09334-2, Lecture 7. [publisher series page](https://www.hachettebookgroup.com/series/the-theoretical-minimum/)
- L. Susskind, The Theoretical Minimum, Classical Mechanics (Fall 2011), lectures 9 and 10, "Electric and magnetic fields". [lecture page](https://theoreticalminimum.com/courses/classical-mechanics/2011/fall/lecture-9)

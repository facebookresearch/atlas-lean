# Classical solution of the Cauchy problem for the wave equation on the line

Let $f, g : \mathbb{R} \to \mathbb{R}$ and $h : \mathbb{R}^2 \to \mathbb{R}$, and write points of $\mathbb{R}^2$ as $(t, x)$, with $t$ the time and $x$ the position. A classical solution of the Cauchy problem

$$
u_{tt} = u_{xx} + h, \qquad u(0, \cdot) = f, \qquad u_t(0, \cdot) = g
$$

is a twice continuously differentiable function $u : \mathbb{R}^2 \to \mathbb{R}$ such that $u_{tt}(t, x) = u_{xx}(t, x) + h(t, x)$ for every $(t, x) \in \mathbb{R}^2$, and $u(0, x) = f(x)$ and $u_t(0, x) = g(x)$ for every $x \in \mathbb{R}$. Time runs over all of $\mathbb{R}$, negative times included. When $h = 0$ this is the Cauchy problem for the homogeneous wave equation $u_{tt} = u_{xx}$; for nonzero $h$ the equation is forced.

## Depends on

- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative along a coordinate axis](../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Sources

- B. K. Driver, *Analysis Tools with Applications*, lecture notes, University of California San Diego (June 9, 2003), §37.1, (37.12), p. 791, (37.14), p. 793, and proofs of Theorems 37.9 and 37.11, pp. 791–794. For the forced and homogeneous equations with both initial traces and either sign of time, see Ivrii, §§2.4.3–2.5.1, (2.4.6)–(2.4.8), Remark 2.4.1 and (2.5.1)–(2.5.3), pp. 54–56, 60; for the classical $C^2$ convention see the Dyatlov locators below.
- S. Dyatlov, [*Lecture notes for 18.155: distributions, elliptic regularity, and applications to PDEs*](https://math.mit.edu/~dyatlov/18.155/155-notes.pdf#page=116), 1 December 2026, §10.2.2, (10.32) and the classical-solution assumption immediately below it, p. 116 (the forward problem with a twice continuously differentiable solution). The whole-plane problem with a solution in $C^2(\mathbb R^2)$ and the two initial traces is posed as an exercise in §9.3, Exercise 9.4, p. 104; no result from the exercise is used here.
- V. Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=64), APM346, PDF snapshot of 7 June 2021, §§2.4.3–2.5.1, (2.4.6)–(2.4.8), Remark 2.4.1(a)–(b), and (2.5.1)–(2.5.3), pp. 54–56, 60 (constant-speed forced and homogeneous problems, including both signs of time; take $c=1$).

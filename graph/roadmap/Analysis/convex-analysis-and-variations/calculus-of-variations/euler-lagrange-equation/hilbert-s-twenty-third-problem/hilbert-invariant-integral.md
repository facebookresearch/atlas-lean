# Hilbert's invariant integral

Let $G \subseteq \mathbb{R}^2$ be a simply connected open set, let $F(x, y, v)$ be a twice continuously differentiable real function on $G \times \mathbb{R}$, and let $p \colon G \to \mathbb{R}$ be continuously differentiable. For an interval $[a, b]$ and a continuously differentiable function $y$ on $[a, b]$ whose graph lies in $G$ put

$$J(y) = \int_a^b F\bigl(x, y, y'\bigr)\, dx, \qquad J^*(y) = \int_a^b \Bigl\{ F(x, y, p) + (y' - p)\, F_v(x, y, p) \Bigr\}\, dx,$$

where $y = y(x)$, $y' = y'(x)$ and $p = p(x, y(x))$ under the integral signs, and $F_v$ is the partial derivative of $F$ in its third argument.

1. (Independence.) The value $J^*(y)$ depends only on the endpoints $(a, y(a))$ and $(b, y(b))$ of the graph of $y$, for every interval $[a, b]$ and every such $y$, if and only if $p$ satisfies in $G$ the partial differential equation

    $$\frac{\partial}{\partial x} F_v\bigl(x, y, p(x, y)\bigr) + \frac{\partial}{\partial y} \Bigl( p(x, y)\, F_v\bigl(x, y, p(x, y)\bigr) - F\bigl(x, y, p(x, y)\bigr) \Bigr) = 0 .$$

2. (Fields.) If $p$ satisfies this equation, then every twice continuously differentiable solution $\bar{y}$ of the ordinary differential equation $\bar{y}' = p(x, \bar{y})$ satisfies the Euler–Lagrange equation $\frac{d}{dx} F_v(x, \bar{y}, \bar{y}') = F_y(x, \bar{y}, \bar{y}')$ of $J$. Conversely, if $p$ is the slope function of a family of twice continuously differentiable solutions of the Euler–Lagrange equation whose graphs cover $G$ simply, that is, if exactly one curve of the family passes through each point $(x, y)$ of $G$ and its slope there is $p(x, y)$, then $p$ satisfies the equation.

3. (Weierstrass's formula.) Let $p$ satisfy the equation, let $\bar{y}$ be a solution of $\bar{y}' = p(x, \bar{y})$ on $[a, b]$ with graph in $G$, and let $y$ be continuously differentiable on $[a, b]$ with graph in $G$ and with $y(a) = \bar{y}(a)$, $y(b) = \bar{y}(b)$. Then

    $$J(y) - J(\bar{y}) = \int_a^b E\bigl(x, y, y', p(x, y)\bigr)\, dx, \qquad E(x, y, v, p) = F(x, y, v) - F(x, y, p) - (v - p)\, F_v(x, y, p).$$

    In particular, if $E(x, y, v, p(x, y)) \ge 0$ for all $(x, y) \in G$ and all $v$, then $J(\bar{y}) \le J(y)$ for all such $y$.

**Proof.** The integral $J^*$ is the integral, along the graph of $y$, of the differential form $(F - p F_v)\, dx + F_v\, dy$ with the functions evaluated at $(x, y, p(x, y))$. Its integrals along graphs depend only on the endpoints exactly when the form is closed, since $G$ is simply connected, and this is the equation of part 1. Part 3 follows from part 1: $J^*(y) = J^*(\bar{y})$ because the endpoints agree, $J^*(\bar{y}) = J(\bar{y})$ because $\bar{y}' = p$, and $J(y) - J^*(y)$ is the integral of $E$.

The function $E$ is Weierstrass's excess function. Part 3 gives a sufficient condition for a minimum that uses no second variation.

## Depends on

- [Euler–Lagrange equation](../euler-lagrange-equation.md)

## Expansion

This page is still to be broken down. A good expansion fixes the classes of functions as a modern text does, and has a definition page for fields of extremals and their slope functions, statement pages for the independence theorem, for the relation between fields and the Euler–Lagrange equation and for Weierstrass's formula, and a statement page for the resulting sufficient condition for a strong minimum. Hilbert also states the independence theorem for double integrals, with two slope functions; that case belongs on a page of its own.

## Sources

- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 23, pp. 473–476: the integral $J^*$ and the question of its independence of the path on p. 473, the partial differential equation (1*) and its relation to the Euler–Lagrange equation (1) on pp. 474–475, the identity (3), Weierstrass's formula (4) and the function $E$ on p. 475, and double integrals from p. 476 on. Hilbert does not state the classes of functions; the hypotheses of smoothness and on $G$ above are those under which his argument is complete. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
- M. Giaquinta and S. Hildebrandt, *Calculus of Variations I*, Grundlehren der mathematischen Wissenschaften, Springer, 2004, Chapter 6, *Weierstrass field theory for one-dimensional integrals and strong minimizers*.

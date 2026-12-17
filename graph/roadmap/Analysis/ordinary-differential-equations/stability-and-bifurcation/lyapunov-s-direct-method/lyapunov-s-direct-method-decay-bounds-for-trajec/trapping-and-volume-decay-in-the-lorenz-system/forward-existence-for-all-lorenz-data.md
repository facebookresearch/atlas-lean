# Forward existence for all Lorenz initial data

For any positive parameters $\sigma,r,b$ and any initial point in $\mathbb R^3$ at time $0$, the Lorenz solution is defined for every $t\ge0$.

## Depends on

- [Lorenz system with positive parameters](lorenz-system-with-positive-parameters.md)
- [Forward solution of an autonomous ODE](../../../lyapunov-s-indirect-method/is-forward-solution.md)

## Proof depends on

- [Derivative of the shifted Lorenz quadratic](derivative-of-the-shifted-quadratic.md): the derivative of $L$ along Lorenz solutions, used in the Expansion step.
- [Uniform decrease outside the Lorenz ellipsoid](uniform-decrease-outside-the-ellipsoid.md)
- [Solutions of locally Lipschitz ODEs that leave every compact set](../../../../existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md)

## Expansion

Attach the forward-existence argument using the trapping region $E_1$ (Teschl, §8.2, p. 236, around (8.27)).

- Prove that along solutions of the Lorenz system $\dot x = -\sigma(x - y)$, $\dot y = rx - y - xz$, $\dot z = xy - bz$, the function $L(x, y, z) = rx^2 + \sigma y^2 + \sigma(z - 2r)^2$ satisfies $\dot L = -2\sigma\bigl(rx^2 + y^2 + b(z - r)^2 - br^2\bigr)$ ([Derivative of the shifted Lorenz quadratic](derivative-of-the-shifted-quadratic.md)).
- Prove that, with $E = \{\dot L \ge 0\}$, $M = \max_E L$ and $E_1 = \{L < M + 1\}$, there is $\delta > 0$ with $\dot L \le -\delta$ on $\mathbb R^3 \setminus E_1$ ([Uniform decrease outside the Lorenz ellipsoid](uniform-decrease-outside-the-ellipsoid.md)).
- Prove that every maximal forward trajectory of the Lorenz system starting outside $E_1$ enters $E_1$ after a finite time (Teschl, 2012, §8.2, p. 236).
- Prove that $E_1$ is forward invariant for the Lorenz system: a solution starting in $E_1$ stays in $E_1$ for all later times at which it is defined (stated without proof in Teschl, 2012, §8.2, before (8.27), p. 236).
- Prove that if $U \subseteq \mathbb R \times \mathbb R^n$ is open, $(t_0, x_0) \in U$, and $f$ is continuous on $U$ and locally Lipschitz in the state variable uniformly in time, then $\dot x = f(t, x)$, $x(t_0) = x_0$ has a solution on an open interval $I \ni t_0$ that leaves every compact $K \subseteq U$ at both ends of $I$ ([Solutions of locally Lipschitz ODEs that leave every compact set](../../../../existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md)).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=247), AMS Graduate Studies in Mathematics 140, §8.2, p. 236, forward-existence assertion after (8.27) and the preceding trapping argument; §2.6, pp. 52–53, Corollaries 2.15–2.16 on finite-time escape.

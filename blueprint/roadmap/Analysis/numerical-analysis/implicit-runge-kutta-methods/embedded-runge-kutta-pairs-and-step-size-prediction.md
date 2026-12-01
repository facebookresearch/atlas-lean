# Embedded Runge–Kutta pairs and step-size prediction

An *embedded Runge–Kutta pair* of orders $p$ and $p + 1$ consists of one strictly lower-triangular matrix $A$ and nodes $c$ shared by two explicit Runge–Kutta methods with weights $b$ and $\tilde b$, of orders $p$ and $p + 1$ respectively, order having its usual meaning, a local error $O(h^{p+1})$ for smooth vector fields. From a state $u_i$ at time $t_i$ and a step $h$, the common stages $k_1, \dots, k_s$ give two candidates

$$u_{i+1} = u_i + h \sum_j b_j k_j, \qquad \tilde u_{i+1} = u_i + h \sum_j \tilde b_j k_j ,$$

and the *error estimate* is $E_i(h) = \|\tilde u_{i+1} - u_{i+1}\|$, an estimate of the local error of the order-$p$ method. For a tolerance $\epsilon > 0$, *step-size prediction* replaces $h$ by $qh$ with

$$q = \Bigl(\frac{\epsilon}{E_i(h)}\Bigr)^{1/(p+1)} \quad\text{or}\quad q = \Bigl(\frac{\epsilon}{E_i(h)}\Bigr)^{1/p},$$

the first aiming at a local error $\epsilon$ per step, the second at an error $\epsilon$ per unit time; a step is accepted, and the solution advanced with $\tilde u_{i+1}$, when $E_i(h)$ is small enough, and retried with the new step otherwise. The predictions come from the model $E_i(h) \approx C h^{p+1}$, which holds as $h \to 0$ but is a heuristic at the steps actually used. The Bogacki–Shampine pair, of orders 2 and 3 with four stages, is an example.

## Depends on

- [Explicit Runge–Kutta method](../runge-kutta-methods/explicit-rk.md)
- [One Runge–Kutta step](../runge-kutta-methods/rk-step.md)

## Proof depends on

## Related topics

- [Order-two conditions for Runge–Kutta methods](../runge-kutta-methods/order-two.md) and [order-three conditions](../runge-kutta-methods/order-three.md): the conditions a pair of orders 2 and 3, such as Bogacki–Shampine, satisfies.

## Sources

- T. A. Driscoll and R. J. Braun, *Fundamentals of Numerical Computation*, online edition, Section 6.5, "Adaptive Runge–Kutta": Section 6.5.1 (the estimate (6.5.1), the predictions (6.5.3) and (6.5.4), Algorithm 6.5.1, whose step 2 adopts $\tilde u_{i+1}$ when the error is small enough) and Section 6.5.2 (embedded formulas and the Bogacki–Shampine table (6.5.5)). <https://fncbook.com/adaptive-rk>

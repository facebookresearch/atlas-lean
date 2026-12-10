# Expected time in the supermarket model versus one choice

As the arrival rate tends to $1$, $d \ge 2$ choices cut the expected time in the system of the supermarket model's equilibrium from order $1/(1 - \lambda)$ to order $\log(1/(1 - \lambda))/\log d$.

Consider the [supermarket mean-field ODE system](supermarket-queueing-model-sq-d.md) with arrival rate $\lambda \in (0, 1)$ and integer choices $d \ge 1$:

$$
\frac{d s_i}{dt} = \lambda\bigl(s_{i-1}^d - s_i^d\bigr) - (s_i - s_{i+1}) \qquad (i \ge 1), \qquad s_0 = 1.
$$

**Theorem (Mitzenmacher, Theorem 4).** For $d = 1$ (independent $M/M/1$ queues), the unique finite-mean fixed point is $s_i^* = \lambda^i$, whereas for $d \ge 2$ the tail $s_i^*$ decreases doubly exponentially in $i$, reducing the expected time in the system as $\lambda \to 1^-$ from $\Theta\bigl(\frac{1}{1 - \lambda}\bigr)$ to $O\bigl(\frac{\log(1/(1-\lambda))}{\log d}\bigr)$.

## Proof sketch

By Little's law the expected time in the system at the equilibrium is $\frac{1}{\lambda}\sum_{i \ge 1} s_i^*$. For $d = 1$ this is $\sum_{i \ge 1} \lambda^{i-1} = 1/(1 - \lambda)$. For $d \ge 2$, the [equilibrium](supermarket-mean-field-ode-and-doubly-exponential-tail.md) $s_i^* = \lambda^{(d^i - 1)/(d - 1)}$ stays close to $1$ for $O(\log(1/(1 - \lambda))/\log d)$ indices and then decreases doubly exponentially, so the sum is of that order.

## Depends on

- [Doubly exponential equilibrium tail of the supermarket mean-field ODE](supermarket-mean-field-ode-and-doubly-exponential-tail.md)

## Proof depends on

- [Doubly exponential equilibrium tail of the supermarket mean-field ODE](supermarket-mean-field-ode-and-doubly-exponential-tail.md)

## Sources

- M. Mitzenmacher, "The Power of Two Choices in Randomized Load Balancing", *IEEE Transactions on Parallel and Distributed Systems* 12(10):1094–1104, 2001, [doi:10.1109/71.963420](https://doi.org/10.1109/71.963420), Section 2.4 (Theorem 4).

# Doubly exponential equilibrium tail of the supermarket mean-field ODE

For $\lambda \in (0, 1)$ and $d \ge 2$, the supermarket mean-field ODE has a unique finite-mean fixed point $s_i^* = \lambda^{(d^i - 1)/(d - 1)}$, whose queue-length tail decays doubly exponentially in $i$—in stark contrast to the geometric tail $\lambda^i$ for $d = 1$.

Consider the [supermarket mean-field ODE system](supermarket-queueing-model-sq-d.md) with arrival rate $\lambda \in (0, 1)$ and integer choices $d \ge 2$:

$$
\frac{d s_i}{dt} = \lambda\bigl(s_{i-1}^d - s_i^d\bigr) - (s_i - s_{i+1}) \qquad (i \ge 1), \qquad s_0 = 1.
$$

**Theorem (Mitzenmacher Lemma 2 and Theorem 4; Vvedenskaya–Dobrushin–Karpelevich).**

**1. Unique finite-mean equilibrium (Lemma 2).** Among all sequences $s = (s_i)_{i \ge 0}$ with $s_0 = 1$ and $\sum_{i=1}^\infty s_i < \infty$ (finite mean queue length), the system has a unique fixed point $s^*$, given explicitly for every $i \ge 0$ by

$$
s_i^* = \lambda^{\frac{d^i - 1}{d - 1}}.
$$

(The finiteness condition $\sum_{i=1}^\infty s_i < \infty$ is essential because the constant sequence $(1, 1, 1, \dots)$ also satisfies $\frac{ds_i}{dt} = 0$.)

**2. Comparison with $d = 1$ (Theorem 4).** For $d = 1$ (independent $M/M/1$ queues), the unique finite-mean fixed point is $s_i^* = \lambda^i$, whereas for $d \ge 2$ the tail $s_i^*$ decreases doubly exponentially in $i$, reducing the expected time in the system as $\lambda \to 1^-$ from $\Theta\bigl(\frac{1}{1 - \lambda}\bigr)$ to $O\bigl(\frac{\log(1/(1-\lambda))}{\log d}\bigr)$.

## Proof sketch

Direct substitution checks that $s_i^* = \lambda^{(d^i - 1)/(d - 1)}$ satisfies $s_i^* = \lambda (s_{i-1}^*)^d$ for every $i \ge 1$, so $\lambda((s_{i-1}^*)^d - (s_i^*)^d) = s_i^* - s_{i+1}^*$, making every derivative vanish. Conversely, at any fixed point with $\sum_{i=1}^\infty s_i < \infty$, both $s_i \to 0$ and $s_i^d \to 0$ as $i \to \infty$. Summing the equilibrium equations $\lambda(s_{j-1}^d - s_j^d) = s_j - s_{j+1}$ over $j = i, i+1, \dots$ telescopes to

$$
\lambda s_{i-1}^d = s_i \qquad \text{for all } i \ge 1.
$$

Induction from $s_0 = 1$ yields $s_1 = \lambda$, $s_2 = \lambda^{1 + d}$, and in general $s_i = \lambda^{\sum_{k=0}^{i-1} d^k} = \lambda^{(d^i - 1)/(d - 1)}$.

## Depends on

- [Supermarket queueing model SQ(d) and mean-field tail ODEs](supermarket-queueing-model-sq-d.md)
- [The power of two choices](../the-power-of-two-choices.md)

## Proof depends on

- [Supermarket queueing model SQ(d) and mean-field tail ODEs](supermarket-queueing-model-sq-d.md)

## Sources

- M. Mitzenmacher, "The Power of Two Choices in Randomized Load Balancing", *IEEE Transactions on Parallel and Distributed Systems* 12(10):1094–1104, 2001, [doi:10.1109/71.963420](https://doi.org/10.1109/71.963420), Section 2.2 (Lemma 2) and Section 2.4 (Theorem 4).
- N. D. Vvedenskaya, R. L. Dobrushin and F. I. Karpelevich, "Queueing System with Selection of the Shortest of Two Queues: An Asymptotic Approach", *Problems of Information Transmission* 32(1):15–27, 1996, Section 2, Theorem 1.

# Subordinators and the Lévy–Khintchine Laplace exponent

A subordinator is an almost surely nondecreasing real-valued Lévy process; its Laplace transform satisfies $\mathbb{E}[e^{-\lambda S_t}] = e^{-t \Phi(\lambda)}$ with drift $d \ge 0$ and Lévy measure $\Pi$ on $(0, \infty)$ integrating $\min(1, x)$.

A **subordinator** is a real-valued Lévy process $(S_t)_{t \ge 0}$ whose sample paths are almost surely nondecreasing. Equivalently, $S$ has generating triplet with zero Gaussian part ($A = 0$), Lévy measure $\Pi$ supported on $(0, \infty)$ satisfying $\int_{(0, \infty)} \min(1, x)\, \Pi(dx) < \infty$, and nonnegative drift $d = b - \int_{(0, 1]} x\, \Pi(dx) \ge 0$. Its Laplace transform is given for all $t \ge 0$ and $\lambda \ge 0$ by

$$
\mathbb{E}\bigl[e^{-\lambda S_t}\bigr] = e^{-t \Phi(\lambda)}, \qquad \Phi(\lambda) = d\lambda + \int_{(0, \infty)} (1 - e^{-\lambda x})\, \Pi(dx),
$$

where $\Phi$ is a Bernstein function called the **Laplace exponent**. When $S$ is independent of a Lévy process $Y$, the time-changed process $t \mapsto Y_{S_t}$ is again a Lévy process (Bochner subordination) with characteristic exponent $\Phi(\Psi_Y(\xi))$, where $\Phi$ extends continuously to $\{\operatorname{Re} z \ge 0\}$ since $\operatorname{Re} \Psi_Y(\xi) \ge 0$ for every Lévy process $Y$.

## Depends on

- [Lévy process and characteristic exponent](levy-process-definition.md)
- [Sample-path variation and jump-activity classification of Lévy processes](variation-and-activity-classification-of-levy-paths.md)

## Proof depends on

- [Lévy–Itô path decomposition](levy-ito-path-decomposition.md)
- [Sample-path variation and jump-activity classification of Lévy processes](variation-and-activity-classification-of-levy-paths.md)

## Sources

- J. Bertoin, *Lévy Processes*, Cambridge Tracts in Mathematics 121, Cambridge University Press (1996), [Cambridge University Press](https://www.cambridge.org/9780521646321), Chapter III, Section 1 (pp. 71–74).
- K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in Advanced Mathematics 68, Cambridge University Press (1999), [Cambridge University Press](https://www.cambridge.org/9780521553025), Chapter 4, Theorem 21.5 and Chapter 6, Theorem 30.1.

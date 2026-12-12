# Unbounded solutions despite decaying linear solutions

For Perron’s triangular system suppose

$$\frac12<\alpha<\frac12+\frac14e^{-\pi}.$$

Every solution of the linearized equation decays exponentially as $t\to\infty$ from a fixed starting time. In contrast, every solution of the full equation with $u(t)=c_1e^{-\alpha t}$ and $c_1\ne0$ is unbounded as $t\to\infty$, regardless of $c_2$.

Thus exponential decay of each linearized solution cannot replace the hypothesis $\|\Pi(t,s)\|\le C e^{-a(t-s)}$ with the same $C,a>0$ for every $t\ge s$ in the perturbation theorem. Here $\Pi(t,s)$ sends linear data at $s$ to their value at $t$, and its norm is the operator norm for the Euclidean vector norm.

## Depends on

- [Perron’s triangular system](perrons-triangular-system.md)

## Proof depends on

- [Linear propagator and decay from a fixed time](linear-propagator-and-decay-from-a-fixed-time.md)
- [Solution of Perron’s quadratically forced system](solution-of-perrons-quadratically-forced-system.md)
- [A lower bound for the accumulated quadratic forcing](a-lower-bound-for-the-accumulated-quadratic-forcing.md): this estimate bounds the accumulated forcing, not the full solution evaluated at the same time.

## Expansion

Attach the comparison of accumulated forcing on a negative sine arc with the outside exponential factor at a later positive sine maximum, needed for the unboundedness assertion at the end of the example on p. 102.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=113), AMS Graduate Studies in Mathematics 140, §3.7, p. 102, conclusion of the Perron example, with the sufficient two-time hypothesis (3.166) of Theorem 3.26, p. 101.

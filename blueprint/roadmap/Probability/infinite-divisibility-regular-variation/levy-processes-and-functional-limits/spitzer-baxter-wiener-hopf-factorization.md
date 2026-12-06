# Wiener–Hopf factorization for real Lévy processes

At an independent exponential time $\mathbf{e}_q$ ($q > 0$), the running supremum $\overline{X}_{\mathbf{e}_q}$ and the reflected process $\overline{X}_{\mathbf{e}_q} - X_{\mathbf{e}_q}$ of a real Lévy process are independent and factor $q / (q + \Psi(\xi))$.

Let $X = (X_t)_{t \ge 0}$ be a real-valued Lévy process with characteristic exponent $\Psi(\xi)$, write $\overline{X}_t = \sup_{0 \le s \le t} X_s$ and $\underline{X}_t = \inf_{0 \le s \le t} X_s$, and let $\mathbf{e}_q$ be an exponential random variable of rate $q > 0$ independent of $X$. Then:

1. $\overline{X}_{\mathbf{e}_q}$ and $\overline{X}_{\mathbf{e}_q} - X_{\mathbf{e}_q}$ are independent, and $\overline{X}_{\mathbf{e}_q} - X_{\mathbf{e}_q}$ has the same law as $-\underline{X}_{\mathbf{e}_q}$.

2. Both $\overline{X}_{\mathbf{e}_q}$ and $-\underline{X}_{\mathbf{e}_q}$ are infinitely divisible, and for every $\xi \in \mathbb{R}$,

    $$
    \frac{q}{q + \Psi(\xi)} = \Phi_q^+(\xi)\, \Phi_q^-(\xi),
    $$

    where $\Phi_q^+(\xi) = \mathbb{E}[e^{i \xi \overline{X}_{\mathbf{e}_q}}]$ and $\Phi_q^-(\xi) = \mathbb{E}[e^{i \xi \underline{X}_{\mathbf{e}_q}}]$ admit the Fristedt–Spitzer integral formula

    $$
    \Phi_q^+(\xi) = \exp\left(\int_0^\infty t^{-1} e^{-qt}\, \mathbb{E}\bigl[(e^{i \xi X_t} - 1)\mathbf{1}_{\{X_t > 0\}}\bigr]\, dt\right).
    $$

## Depends on

- [Infinitely divisible measures](../infinitely-divisible-distributions/is-infinitely-divisible.md)
- [Lévy process and characteristic exponent](levy-process-definition.md)
- [Subordinators and the Lévy–Khintchine Laplace exponent](subordinators-and-laplace-exponent.md)

## Proof depends on

- [Infinitely divisible measures](../infinitely-divisible-distributions/is-infinitely-divisible.md)
- [Lévy process and characteristic exponent](levy-process-definition.md)
- [Subordinators and the Lévy–Khintchine Laplace exponent](subordinators-and-laplace-exponent.md)

## Expansion

Break down via two routes in Bertoin Chapter VI:
1. **Discrete skeleton (Spitzer's identity):** prove the discrete-time Wiener–Hopf factorization for random walks killed at a geometric time using duality (time reversal).
2. **Continuous-time passage or excursion theory:** pass to the limit along dyadic grids $X_{k 2^{-n}}$ using càdlàg paths, or derive directly from the ladder-time and ladder-height bivariate subordinator.

## Sources

- J. Bertoin, *Lévy Processes*, Cambridge Tracts in Mathematics 121, Cambridge University Press (1996), [Cambridge University Press](https://www.cambridge.org/9780521646321), Chapter VI, Section 2, Theorem 5 (pp. 165–167).
- K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in Advanced Mathematics 68, Cambridge University Press (1999), [Cambridge University Press](https://www.cambridge.org/9780521553025), Chapter 9, Theorem 45.2 and Theorem 45.7.

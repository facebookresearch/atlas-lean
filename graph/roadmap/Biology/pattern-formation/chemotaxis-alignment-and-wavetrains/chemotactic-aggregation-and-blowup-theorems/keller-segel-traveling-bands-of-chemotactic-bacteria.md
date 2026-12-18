# Keller-Segel theorem on traveling bands of chemotactic bacteria with singular sensitivity

With a consumed substrate and logarithmic chemotactic sensitivity stronger than diffusion, the Keller–Segel model has traveling bands of bacteria whose speed is fixed by consumption: $c = kN/s_\infty$.

Let $\mu, \delta, k > 0$ and consider on $\mathbb{R}$ the system $b_t = \left( \mu b_x - \delta b\,(\log s)_x \right)_x$, $s_t = -kb$, for bacteria density $b > 0$ and substrate $s > 0$. A traveling band is a solution $b = B(x - ct)$, $s = S(x - ct)$ with $c > 0$, $B > 0$ integrable with $\int B = N > 0$, $S$ increasing with $S(-\infty) = 0$ and $S(+\infty) = s_\infty > 0$.

**Theorem (Keller–Segel 1971).** Under the hypotheses above traveling bands exist if and only if $\delta > \mu$, in which case for every $N, s_\infty > 0$ there is a band, unique up to translation, with speed

$$
c = \frac{kN}{s_\infty} .
$$

The speed follows by integrating $-cS' = -kB$ over $\mathbb{R}$; the band profile is explicit, $B$ decays exponentially on both sides and $S$ vanishes behind the band at an algebraic-exponential rate governed by $\mu/(\delta - \mu)$.

## Depends on

None.

## Proof depends on

- [Picard–Lindelöf theorem with an explicit existence interval](../../../../Analysis/ordinary-differential-equations/picard-iteration/picard-lindelof-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Model with substrate consumption and logarithmic sensitivity
2. Reduction to an ODE system in the moving frame and its first integrals
3. Explicit band profile, the condition delta > mu and the speed formula

## Sources

- [E. F. Keller and L. A. Segel, *Traveling bands of chemotactic bacteria: A theoretical analysis*, J. Theoret. Biol. 30 (1971), 235-248](https://doi.org/10.1016/0022-5193(71)90051-8)

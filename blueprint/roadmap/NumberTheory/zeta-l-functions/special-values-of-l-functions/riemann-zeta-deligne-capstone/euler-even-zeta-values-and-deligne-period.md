# Euler's even zeta formula and Deligne's period prediction

For every integer $k \ge 1$, Euler's formula in Deligne-period normalization reads $\zeta(2k)/(2\pi i)^{2k} = -B_{2k}/(2\,(2k)!) \in \mathbb{Q}^\times$, yielding $\zeta(2)/\pi^2 = 1/6$ at $k = 1$ and matching Deligne's period prediction $c^+(\mathbb{Q}(2k)) \sim (2\pi i)^{2k}$.

**Theorem (Euler's formula in Deligne-period form).** Let $k \ge 1$ be an integer and $B_{2k} \in \mathbb{Q}^\times$ the $2k$-th Bernoulli number. Then:

1. dividing $\zeta(2k) = \sum_{n=1}^{\infty} n^{-2k}$ by the nonzero period $(2\pi i)^{2k} = (-1)^k (2\pi)^{2k}$ gives

$$
\frac{\zeta(2k)}{(2\pi i)^{2k}} = -\frac{B_{2k}}{2\,(2k)!} \in \mathbb{Q}^\times;
$$

2. in particular, for $k = 1$ ($B_2 = 1/6$, $(2\pi i)^2 = -4\pi^2$) and $k = 2$ ($B_4 = -1/30$, $(2\pi i)^4 = 16\pi^4$),

$$
\frac{\zeta(2)}{(2\pi i)^2} = -\frac{1}{24} \iff \frac{\zeta(2)}{\pi^2} = \frac{1}{6}, \qquad \frac{\zeta(4)}{(2\pi i)^4} = \frac{1}{1440} \iff \frac{\zeta(4)}{\pi^4} = \frac{1}{90};
$$

3. this verifies Deligne's period conjecture for $\mathbb{Q}(2k)$, since $L(\mathbb{Q}(2k), 0) = \zeta(2k)$ and $c^+(\mathbb{Q}(2k)) \equiv (2\pi i)^{2k} \pmod{\mathbb{Q}^\times}$.

## Proof sketch

From the classical identity $\zeta(2k) = (-1)^{k+1}\frac{2^{2k-1}\pi^{2k} B_{2k}}{(2k)!}$ and $(2\pi i)^{2k} = (-1)^k 2^{2k}\pi^{2k} \ne 0$, dividing both sides by $(2\pi i)^{2k}$ cancels $2^{2k-1}\pi^{2k}$ and leaves $(-1)^{k+1}/((-1)^k \cdot 2) = -1/2$, giving $\zeta(2k)/(2\pi i)^{2k} = -B_{2k}/(2\,(2k)!)$. For $k = 1$, $-B_2/(2 \cdot 2!) = -(1/6)/4 = -1/24$, so $\zeta(2) = (-4\pi^2)(-1/24) = \pi^2/6$; for $k = 2$, $-B_4/(2 \cdot 4!) = (1/30)/48 = 1/1440$, so $\zeta(4) = 16\pi^4/1440 = \pi^4/90$.

## Depends on

- [Even zeta values and Bernoulli numbers](../../riemann-zeta/zeta-even-integers-bernoulli.md)
- [Deligne periods of a pure motive](../deligne-and-beilinson-conjectures/deligne-periods-of-a-motive.md)

## Proof depends on

- [Even zeta values and Bernoulli numbers](../../riemann-zeta/zeta-even-integers-bernoulli.md)

## Sources

- Pierre Deligne, *Valeurs de fonctions $L$ et périodes d'intégrales*, Proceedings of Symposia in Pure Mathematics 33, Part 2, American Mathematical Society, 1979, §6.1, <https://doi.org/10.1090/pspum/033.2/546622>.
- Kenneth Ireland and Michael Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Graduate Texts in Mathematics 84, Springer, 1990, Chapter 15, §2, <https://doi.org/10.1007/978-1-4757-2103-4>.

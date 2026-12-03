# Grating equation and chromatic resolving power

A grating of $N$ slits with spacing $d$ under normal incidence has principal maxima at $d\sin\theta = m\lambda$; by the Rayleigh criterion, wavelengths $\lambda$ and $\lambda+\Delta\lambda$ are resolved in order $m\ge1$ exactly when $\Delta\lambda\ge\lambda/(mN)$, so the resolving power is $mN$.

Use [the $N$-source intensity](intensity-of-n-equally-spaced-coherent-sources.md) with $\varphi = 2\pi d\sin\theta/\lambda$, $N\ge2$, $d>0$, $\lambda>0$.

1. Principal maxima ($I = N^2$) occur exactly at $\sin\theta = m\lambda/d$ for integers $m$ with $|m\lambda|\le d$.
2. The zeros adjacent to the order-$m$ maximum lie at $d\sin\theta = m\lambda\pm\lambda/N$ (where $|\sin\theta|\le1$).
3. Rayleigh criterion: for an order $m\ge1$ and $\Delta\lambda>0$, the order-$m$ maximum of $\lambda+\Delta\lambda$ lies at or beyond the first zero of $\lambda$ next to its order-$m$ maximum, $m(\lambda+\Delta\lambda)\ge m\lambda+\lambda/N$, iff $\Delta\lambda\ge\lambda/(mN)$, provided both positions satisfy $|\sin\theta|\le1$.

## Depends on

- [Intensity of N equally spaced coherent sources](intensity-of-n-equally-spaced-coherent-sources.md)

## Proof depends on

- [Intensity of N equally spaced coherent sources](intensity-of-n-equally-spaced-coherent-sources.md)

## Expansion

Item 1: $I_N = N^2$ iff $\varphi\in2\pi\mathbb Z$. Item 2: the zeros nearest $\varphi = 2\pi m$ are $2\pi m\pm2\pi/N$. Item 3 is rearrangement for $m\ge1$. The spacing from a principal maximum to an adjacent reachable zero is $\lambda/(Nd)$ in $\sin\theta$; the maximum moves at rate $m/d$ in the same variable as $\lambda$ changes. For a fixed interior order, the angular half-width is asymptotic to $\lambda/(Nd\cos\theta_m)$ as $N\to\infty$, with $-\pi/2<\theta_m<\pi/2$. At a grazing maximum it is $\arccos(1-\lambda/(Nd))$, asymptotic to $\sqrt{2\lambda/(Nd)}$.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Secs. 30-2 and 30-3: [Chapter 30](https://www.feynmanlectures.caltech.edu/I_30.html).

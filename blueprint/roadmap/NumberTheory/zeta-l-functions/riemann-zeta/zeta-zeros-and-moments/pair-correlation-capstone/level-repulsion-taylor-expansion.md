# Quadratic level repulsion of the pair-correlation kernel versus Poisson zeros

The Dyson pair-correlation kernel $K(u) = 1 - (\sin(\pi u)/(\pi u))^2$ is entire with Taylor expansion $K(u) = \frac{\pi^2}{3} u^2 - \frac{2\pi^4}{45} u^4 + O(u^6)$ as $u \to 0$, exhibiting quadratic level repulsion ($K(0) = 0$) in contrast to the Poisson kernel $K_{\mathrm{Poisson}}(u) \equiv 1$.

Let $K(u) = 1 - \bigl(\frac{\sin(\pi u)}{\pi u}\bigr)^2$ for $u \ne 0$ and $K(0) = 0$. Then:

1. **Exact power series**: For every $u \in \mathbb{C}$, $K(u)$ is entire and represented by the everywhere convergent power series

$$
K(u) = \sum_{m=1}^{\infty} (-1)^{m-1} \frac{2^{2m+1} \pi^{2m}}{(2m + 2)!} u^{2m} = \frac{\pi^2}{3} u^2 - \frac{2\pi^4}{45} u^4 + \frac{\pi^6}{315} u^6 + O(u^8) \qquad (u \to 0).
$$

2. **Quadratic level repulsion**: $K(0) = 0$, $K'(0) = 0$, and $K''(0) = \frac{2\pi^2}{3} > 0$, so $K(u) = \frac{\pi^2}{3} u^2 + O(u^4)$ as $u \to 0$.

3. **Range and contrast with Poisson**: For all $u \in \mathbb{R}$, $0 \le K(u) \le 1$, with $K(u) = 0$ if and only if $u = 0$ and $K(u) = 1$ if and only if $u \in \mathbb{Z} \setminus \{0\}$. By contrast, a unit-intensity stationary Poisson point process (independent zero spacings) has constant pair-correlation kernel $K_{\mathrm{Poisson}}(u) \equiv 1$ for all $u \in \mathbb{R}$, with $K_{\mathrm{Poisson}}(0) = 1 > 0$ and no repulsion at small spacings.

## Proof sketch

Using the half-angle identity $\sin^2(\pi u) = \frac{1 - \cos(2\pi u)}{2}$ and the Taylor series $\cos(2\pi u) = \sum_{k=0}^{\infty} (-1)^k \frac{(2\pi u)^{2k}}{(2k)!}$ valid for all $u \in \mathbb{C}$, we obtain for $u \ne 0$:

$$
\left(\frac{\sin(\pi u)}{\pi u}\right)^2 = \frac{1 - \cos(2\pi u)}{2\pi^2 u^2} = \sum_{k=1}^{\infty} (-1)^{k-1} \frac{2^{2k-1} \pi^{2k-2}}{(2k)!} u^{2k-2} = 1 + \sum_{m=1}^{\infty} (-1)^m \frac{2^{2m+1} \pi^{2m}}{(2m + 2)!} u^{2m},
$$

after substituting $k = m + 1$. Subtracting from $1$ yields the stated power series for $K(u)$ on $\mathbb{C} \setminus \{0\}$, and continuity at $u = 0$ with $K(0) = 0$ shows equality everywhere on $\mathbb{C}$.

Evaluating the first three terms gives: for $m = 1$, $\frac{8\pi^2}{4!} = \frac{\pi^2}{3}$; for $m = 2$, $-\frac{32\pi^4}{6!} = -\frac{2\pi^4}{45}$; for $m = 3$, $\frac{128\pi^6}{8!} = \frac{\pi^6}{315}$. Thus $K(0) = K'(0) = 0$ and $K''(0) = \frac{2\pi^2}{3} > 0$.

For real $u \ne 0$, $|\sin(\pi u)| < |\pi u|$ gives $0 \le (\sin(\pi u)/(\pi u))^2 < 1$, whence $0 < K(u) \le 1$, with $K(u) = 1$ if and only if $\sin(\pi u) = 0$, i.e. $u \in \mathbb{Z} \setminus \{0\}$. For a stationary unit-intensity Poisson process on $\mathbb{R}$, disjoint intervals have independent point counts, so its second factorial moment density is identically $1$, yielding $K_{\mathrm{Poisson}}(u) \equiv 1$.

## Depends on

- [Fourier duality and nonnegativity of the pair-correlation kernel and form factor](pair-correlation-kernel-fourier-duality.md)

## Proof depends on

- [Fourier duality and nonnegativity of the pair-correlation kernel and form factor](pair-correlation-kernel-fourier-duality.md)

## Sources

- H. L. Montgomery, *The pair correlation of zeros of the zeta function*, in *Analytic Number Theory* (St. Louis, 1972), [Proc. Symp. Pure Math. 24 (1973), 181–193](https://public.websites.umich.edu/~hlm/paircor1.pdf), Section 1, pp. 184–185.
- F. J. Dyson, *Statistical theory of the energy levels of complex systems. III*, [J. Math. Phys. 3 (1962), 166–175](https://doi.org/10.1063/1.1703775).
- M. L. Mehta, [*Random Matrices*](https://doi.org/10.1016/C2009-0-22297-5), 3rd ed., Academic Press (2004), Chapter 6.

# Population over flux for a Smoluchowski point source

Let $a<c$ be real, $U\in C^2(\mathbb R;\mathbb R)$ a potential, $\gamma>0$ the friction and $D>0$ the diffusivity. Let $P$ be a nonnegative continuous density on $(-\infty,c]$, continuously differentiable on each side of $a$, with $P(c)=0$ and finite total population $N=\int_{-\infty}^c P(x)\,dx$. Suppose a point source at $a$ supplies a steady current $J>0$ to the absorbing endpoint $c$, with no current to the left:

$$
-\frac{U'(x)}{\gamma}P(x)-D P'(x)=
\begin{cases}
0 & x<a,\\
J & a<x<c.
\end{cases}
$$

Let $t\in C^2((-\infty,c];\mathbb R)$ solve the backward first-passage equation

$$
D t''(x)-\frac{U'(x)}{\gamma}t'(x)=-1\quad(x<c),
\qquad t(c)=0.
$$

Assume the boundary term at the infinite end vanishes: $\lim_{x\to-\infty}P(x)t'(x)=0$. Then the value at the source is

$$
t(a)=\frac{N}{J}.
$$

## Depends on

- [Probability Current](../brownian-ratchets-and-molecular-motors/probability-current.md) with no external force

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)

## Sources

- P. Hänggi, P. Talkner and M. Borkovec, [*Reaction-rate theory: fifty years after Kramers*](https://www.physik.uni-augsburg.de/theo1/hanggi/Papers/112.pdf#page=81), *Reviews of Modern Physics* 62 (1990), Appendix B, pp. 331–332, Eqs. (B1)–(B5), for the point-source identity. This is the one-dimensional form with the boundary term at $-\infty$ made explicit. The forward and backward operators are those of Eqs. (4.9) and (7.6), pp. 270 and 291, with $\gamma$ here denoting their $M\gamma$ and $D$ their $k_B T/(M\gamma)$.

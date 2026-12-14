# Hankel integrals of a monomial against the algebraic kernel

Let $\mathcal H$ be the oriented path that starts at $+\infty-i$, runs along the line $\operatorname{Im}t=-1$ to $-i$, follows the left half of the unit circle through $-1$ to $i$, and runs along the line $\operatorname{Im}t=1$ towards $+\infty+i$. For $a\in\mathbb C$ put $(-t)^{-a}=\exp(-a\operatorname{Log}(-t))$ on $\mathcal H$, with the principal logarithm. Let $G(s)=1/\Gamma(s)$ for $s\notin\{0,-1,-2,\ldots\}$ and $G(s)=0$ at those points. For every $a\in\mathbb C$ and every integer $r\ge0$,

$$
\frac1{2\pi i}\int_{\mathcal H}t^r\,(-t)^{-a}e^{-t}\,dt=(-1)^r\,G(a-r),
$$

where the integral along each of the two horizontal rays is an absolutely convergent improper integral. If moreover $a\notin\{0,-1,-2,\ldots\}$, the right side equals $(-1)^r(a-1)(a-2)\cdots(a-r)/\Gamma(a)$, the empty product being $1$ when $r=0$.

## Depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)
- [The complex gamma function has no zeros away from its poles](../../../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md)

## Proof depends on

- [Hankel integral for the reciprocal gamma function](hankel-reciprocal-gamma.md)
- [Recurrence of the gamma function](../../../../../Analysis/special-functions/gamma-function/gamma-function-recurrence.md)

## Proof outline

For an integer $r$, $(-t)^r=\exp(r\operatorname{Log}(-t))$, so $t^r(-t)^{-a}=(-1)^r(-t)^{-(a-r)}$ on $\mathcal H$. The Hankel integral with $s=a-r$, taken in the orientation of $\mathcal H$ (prefactor $1/(2\pi i)$), gives $(-1)^rG(a-r)$. For $a\notin\{0,-1,-2,\ldots\}$, the recurrence $\Gamma(s+1)=s\Gamma(s)$ applied $r$ times gives $G(a-r)=(a-1)\cdots(a-r)\,G(a)$, both sides vanishing when $a-r$ is a pole.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009. The source says that a term $t^r/n^s$ of the kernel expansion induces "a term of the form" $n^{-s}/\Gamma(\alpha-r)$; the sign $(-1)^r$ is derived here from $t^r=(-1)^r(-t)^r$. Hankel's formula and its contour: [§B.3, Theorem B.1, Eq. (13), and Note B.8, Eq. (14), p. 745](https://ac.cs.princeton.edu/home/AC.pdf). Its use on the terms of the kernel expansion, and the identity for the reciprocal gamma function at shifted arguments: [§VI.2, proof of Theorem VI.1, p. 383](https://ac.cs.princeton.edu/home/AC.pdf).

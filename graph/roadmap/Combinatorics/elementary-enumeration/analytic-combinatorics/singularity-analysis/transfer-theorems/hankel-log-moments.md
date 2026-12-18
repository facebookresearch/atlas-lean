# Logarithmic moments of the Hankel integral for the reciprocal gamma function

Take the oriented path $\mathcal H$ from $+\infty+i$ along the line $\operatorname{Im}t=1$ to $i$, then around the left half of the unit circle to $-i$, then along $\operatorname{Im}t=-1$ towards $+\infty-i$. The path avoids $[0,\infty)$, and $\operatorname{Log}(-t)$ denotes the principal logarithm of $-t$ along it. Let $G$ be the entire function equal to $1/\Gamma(s)$ for $s\notin\{0,-1,-2,\ldots\}$ and to $0$ at $s=0,-1,-2,\ldots$, and let $G^{(k)}$ be its $k$th complex derivative, with $G^{(0)}=G$. For every integer $k\ge0$ and every $s\in\mathbb C$,

$$
-\frac{1}{2\pi i}\int_{\mathcal H}e^{-t}\exp\bigl(-s\operatorname{Log}(-t)\bigr)\bigl(\operatorname{Log}(-t)\bigr)^k\,dt=(-1)^kG^{(k)}(s).
$$

The integral converges absolutely along the two horizontal rays. Reversing the path gives the orientation used for coefficient extraction and changes the prefactor to $1/(2\pi i)$.

## Depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponential-and-logarithmic-functions/principal-logarithm-holomorphic.md)
- [The complex gamma function has no zeros away from its poles](../../../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md)

## Proof depends on

- [Hankel integral for the reciprocal gamma function](hankel-reciprocal-gamma.md), the case $k=0$.
- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md), on each ray with a majorant that is a polynomial in $|t|$ times $e^{-\operatorname{Re}t}$, locally uniform in $s$.
- [Integrability of $e^{-t} t^n$ on $(0, \infty)$](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponential-logarithmic-and-sine-integrals/exponential-integral/integrable-on-exp-neg-mul-pow.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.2, proof of Theorem VI.2, the Hankel integrals with a factor $(\log(-t))^k$ and their reduction to derivatives of $1/\Gamma(s)$ by differentiation under the integral sign, p. 385](https://ac.cs.princeton.edu/home/AC.pdf), with the orientation of [Eqs. (16)–(18), p. 382](https://ac.cs.princeton.edu/home/AC.pdf), the reverse of the path in the statement; [§B.3, Theorem B.1, Eq. (13), p. 745](https://ac.cs.princeton.edu/home/AC.pdf); [§B.3, the reciprocal gamma function is entire, with zeros at the nonpositive integers, p. 746](https://ac.cs.princeton.edu/home/AC.pdf).
- Philippe Flajolet and Andrew Odlyzko, [*Singularity Analysis of Generating Functions*](https://doi.org/10.1137/0403019), SIAM J. Discrete Math. 3 (1990), 216–240, proof of Theorem 3A, p. 229: the integrals $G_k$ and $G_0=1/\Gamma(-\alpha)$, with $G_k$ the $k$th derivative of $G_0$ in $\alpha$; their exponent $\alpha$ is $-s$ here.

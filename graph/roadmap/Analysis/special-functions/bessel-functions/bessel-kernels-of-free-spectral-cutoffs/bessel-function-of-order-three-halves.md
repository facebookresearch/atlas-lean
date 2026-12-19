# Bessel function of order three halves

**Lemma (Teschl, §7.5, p. 204, Problem 7.13 and the three-dimensional case following (7.64)).** For orders $\nu\in\{1/2,3/2\}$ and real $z>0$, define the Bessel function of the first kind by

$$J_\nu(z)=\sum_{j=0}^\infty\frac{(-1)^j}{j!\,\Gamma(\nu+j+1)}\left(\frac z2\right)^{2j+\nu},$$

where $\Gamma(s)=\int_0^\infty t^{s-1}e^{-t}\,dt$ for $s>0$. Then for every $z>0$,

$$J_{3/2}(z)=\sqrt{\frac{2}{\pi z}}\left(\frac{\sin z}{z}-\cos z\right).$$

**Proof.** Integration by parts gives $\Gamma(s+1)=s\Gamma(s)$ for $s>0$. Substituting $t=u^2$ gives $\Gamma(1/2)=\int_{\mathbb R} e^{-u^2}\,du$; squaring this integral and using polar coordinates gives $\Gamma(1/2)^2=2\pi\int_0^\infty e^{-\rho^2}\rho\,d\rho=\pi$. Thus the recurrence gives, for every integer $j\ge 0$,

$$2^{2j+1/2}j!\,\Gamma(j+3/2)=\sqrt{\frac{\pi}{2}}\,(2j+1)!.$$

Set $h(z)=z^{-1/2}J_{1/2}(z)$. Comparing its defining series with the Taylor series for sine gives

$$h(z)=\sqrt{\frac{2}{\pi}}\sum_{j=0}^\infty\frac{(-1)^j z^{2j}}{(2j+1)!}=\sqrt{\frac{2}{\pi}}\,\frac{\sin z}{z}.$$

The power series for $h$ has infinite radius of convergence by the ratio test. In the defining series, differentiate term by term, cancel $j$ against $j!$ in the terms with $j\ge1$, and reindex by $k=j-1$. This gives the needed case of the differentiation identity in Problem 7.13(i):

$$h'(z)=-\sum_{k=0}^\infty\frac{(-1)^k z^{2k+1}}{2^{2k+3/2}k!\,\Gamma(k+5/2)}=-z^{-1/2}J_{3/2}(z).$$

Differentiating the sine quotient and multiplying by $-\sqrt z$ gives the claimed formula.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=216), 2nd ed., AMS Graduate Studies in Mathematics 157, §7.5, p. 204, Problem 7.13 (defining series and part (i)) and the three-dimensional elementary case following (7.64).

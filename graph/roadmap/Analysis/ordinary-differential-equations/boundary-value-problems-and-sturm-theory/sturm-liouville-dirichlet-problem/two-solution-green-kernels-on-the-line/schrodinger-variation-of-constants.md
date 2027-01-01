# Variation of constants for the Schrödinger equation

Let $J$ be a nonempty open interval, $t_0\in J$, and $z\in\mathbb C$. Let $q$ be real-valued and $g$ complex-valued, both locally integrable on $J$. Let $u_1,u_2$ solve $-u''+(q-z)u=0$ on $J$ with Wronskian $W(u_1,u_2)=u_1u_2'-u_1'u_2=1$. A solution and its first derivative are locally absolutely continuous, and the equation holds almost everywhere. The solutions of $-f''+(q-z)f=g$ are precisely the functions

$$f(t)=u_1(t)\left(\alpha+\int_{t_0}^{t}u_2(s)g(s)\,ds\right)+u_2(t)\left(\beta-\int_{t_0}^{t}u_1(s)g(s)\,ds\right),\qquad t\in J,$$

where $\alpha,\beta\in\mathbb C$ and the Lebesgue integrals are oriented from $t_0$ to $t$.

## Depends on

- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Wronskian](../../../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/wronskian.md)

## Proof depends on

None.

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics, 2nd ed., American Mathematical Society, Graduate Studies in Mathematics 157 (2014), §9.1, Lemma 9.2, (9.10), pp. 219–220. https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf

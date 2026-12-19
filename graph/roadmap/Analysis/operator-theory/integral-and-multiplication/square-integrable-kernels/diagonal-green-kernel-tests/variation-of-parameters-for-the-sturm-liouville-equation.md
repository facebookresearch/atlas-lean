# Variation of parameters for the Sturm–Liouville equation

**Lemma (Teschl, §9.1, Lemma 9.2, (9.10), pp. 219–220).** Let $I=(a,b)\subseteq\mathbb R$. Assume $1/p,q,r$ are real and locally integrable on $I$, with $p,r>0$ almost everywhere. Write $u^{[1]}=pu'$ and $\tau u=(-(u^{[1]})'+qu)/r$, with $u$ and $u^{[1]}$ locally absolutely continuous. Fix $z\in\mathbb C$ and a measurable forcing $g:I\to\mathbb C$ with $rg$ locally integrable. Suppose $u_1,u_2$ solve $(\tau-z)u=0$ and satisfy $u_1u_2^{[1]}-u_1^{[1]}u_2=1$ on $I$.

Fix $c\in I$. For constants $\alpha,\beta\in\mathbb C$, set

$$C_1(x)=\alpha+\int_c^x u_2(y)g(y)r(y)\,dy,\qquad C_2(x)=\beta-\int_c^x u_1(y)g(y)r(y)\,dy.$$

Every solution of $(\tau-z)f=g$ is obtained in this way, and every choice of the constants gives a solution, with

$$f(x)=u_1(x)C_1(x)+u_2(x)C_2(x),\qquad f^{[1]}(x)=u_1^{[1]}(x)C_1(x)+u_2^{[1]}(x)C_2(x).$$

When differentiating the formula for $f$, the terms containing the derivatives of $C_1$ and $C_2$ cancel. In the derivative of $f^{[1]}$, those terms instead give $-rg$ by the Wronskian normalization, so $(f^{[1]})'=(q-zr)f-rg$ (proof of Lemma 9.2, p. 220).

## Depends on

- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Wronskian](../../../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/wronskian.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=236), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.1, (9.1) and (9.5)–(9.6), pp. 217–218, and Lemma 9.2, (9.10) and its proof, pp. 219–220.

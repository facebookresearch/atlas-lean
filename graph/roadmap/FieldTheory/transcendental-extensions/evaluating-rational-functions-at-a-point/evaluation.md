# Point evaluation using a reduced fraction

Let $K$ and $L$ be fields, $\varphi:K\to L$ a unital field homomorphism and $a\in L$. For $P\in K[X]$ write $P_\varphi(a)$ for substitution of $a$ after applying $\varphi$ to every coefficient. For $r\in K(X)$ take its normalized numerator $N_r$ and monic denominator $D_r$ in lowest terms. The **total evaluation** of $r$ at $a$ is

$$E_{\varphi,a}(r)=N_{r,\varphi}(a)/D_{r,\varphi}(a).$$

Here the quotient in $L$ uses $u/0=0$. If the reduced denominator vanishes, this assigns a value by convention; it is not an ordinary value of the rational function at that pole.

## Sources

- A. Gathmann, [*Commutative Algebra*](https://agag-gathmann.math.rptu.de/class/commalg-2013/commalg-2013.pdf), TU Kaiserslautern, 2013/14, Remark 6.1(b), p. 51, for ordinary evaluation of a fraction whose denominator does not vanish. The source leaves poles undefined; assigning zero there belongs to the pinned definition.
- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (1.3), p. 2, for polynomial substitution after a coefficient-ring homomorphism.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [RatFunc.eval](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/RatFunc/AsPolynomial.lean#L145 "RatFunc.eval").

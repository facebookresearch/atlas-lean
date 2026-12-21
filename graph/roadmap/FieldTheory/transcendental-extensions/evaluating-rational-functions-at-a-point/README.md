# Evaluating rational functions at a point

Let $K$ and $L$ be fields, $\varphi:K\to L$ a unital field homomorphism and $a\in L$. For $P\in K[X]$ write $P_\varphi(a)$ for substitution of $a$ after applying $\varphi$ to every coefficient. For $r\in K(X)$ take its normalized numerator $N_r$ and monic denominator $D_r$ in lowest terms. The **total evaluation** of $r$ at $a$ is

$$E_{\varphi,a}(r)=N_{r,\varphi}(a)/D_{r,\varphi}(a).$$

Here the quotient in $L$ uses $u/0=0$. If the reduced denominator vanishes, this assigns a value by convention; it is not an ordinary value of the rational function at that pole.

## Idea

A rational function is represented by many fractions. Reducing to its chosen coprime numerator and denominator separates evaluation from the question of which denominator conditions justify a sum or product rule.

Related reading: [The extension degree given by a reduced rational function](../luroth-and-rational-function-fields/extension-degree.md).

## Statements

- [Point evaluation using a reduced fraction](evaluation.md) — `RatFunc.eval`.
- [The normalized numerator and denominator are coprime](coprime-representatives.md) — specifies the reduced representatives used for evaluation.
- [The reduced denominator divides the original denominator](reducing-a-denominator.md) — compares the chosen denominator with that of a given representative.
- [Evaluation of elements mapped through a polynomial ring](polynomial-specialization.md) — recovers ordinary polynomial evaluation.
- [The reduced denominator of a sum divides the product of the denominators](denominator-of-a-sum.md) — controls the denominator needed for the sum rule.
- [Evaluation of a sum at a common regular point](evaluating-a-sum.md) — states when evaluation respects addition.
- [The reduced denominator of a product divides the product of the denominators](denominator-of-a-product.md) — controls the denominator needed for the product rule.
- [Evaluation of a product at a common regular point](evaluating-a-product.md) — states when evaluation respects multiplication.

## Sources

- A. Gathmann, [*Commutative Algebra*](https://agag-gathmann.math.rptu.de/class/commalg-2013/commalg-2013.pdf), TU Kaiserslautern, 2013/14, Remark 6.1(b), p. 51, for fractions regular at a point; the universal property of localization is posed as an exercise in Exercise 6.12, p. 55.
- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), proof of Lemma 9.24, p. 118, for coprime polynomial representatives.

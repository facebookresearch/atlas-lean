# The λ-term that tests a tail of Church numerals

Let $A=\lambda a b.b(a\,a\,b)$ and $\Theta=A\,A$ be Turing's fixed-point combinator. Intrigila and
Statman use the term $Z=\Theta G_y$, where

$$
G_y=\lambda a x f.\,[f\,x,\;x\,(\lambda u.u\,\Omega)\,y\,(a\,(x^+)\,f)].
$$

Here $[U,V]$ denotes the ordered pair $\lambda c.c\,U\,V$ with $c$ fresh, $x^+$ applies Church successor
to $x$, and application associates to the left. The variable $y$ is free in $G_y$ and in $Z$; it is
not a fourth argument bound by the abstraction.

## Depends on

- [Fixed point theorem for the λ-calculus](../../beta-reduction-and-confluence/fixed-point-theorem-for-the-lambda-calculus.md)
- [Omega](../../../../programming-language-semantics/omega-and-normalization-examples/omega-2.md)

## Proof depends on

None.

## Sources

- B. Intrigila and R. Statman, “Solution of a Problem of Barendregt on Sensible λ-Theories”, *Logical Methods in Computer Science* 2(4:5) (2006), [published text (arXiv:cs/0609080v2)](https://arxiv.org/pdf/cs/0609080v2), §8, p. 14, displayed construction (1)–(2).
- B. Intrigila, G. Manzonetto and A. Polonsky, “Degrees of Extensionality in the Theory of Böhm Trees and Sallé’s Conjecture”, *Logical Methods in Computer Science* 15(1:6) (2019), [published text (arXiv:1802.07320v3)](https://arxiv.org/pdf/1802.07320v3), §1.3 (pairing and Church numerals).

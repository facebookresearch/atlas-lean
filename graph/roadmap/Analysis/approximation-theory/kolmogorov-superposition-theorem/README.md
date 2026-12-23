# Hilbert's thirteenth problem: the Kolmogorov superposition theorem

Let $n \ge 2$. There are continuous functions $\psi_{q,p} \colon [0,1] \to \mathbb{R}$, for $0 \le q \le 2n$ and $0 \le p < n$, depending only on $n$, such that every continuous function $f \colon [0,1]^n \to \mathbb{R}$ can be written as

$$f(x_0, \dots, x_{n-1}) = \sum_{q=0}^{2n} \varphi_q\Bigl(\sum_{p=0}^{n-1} \psi_{q,p}(x_p)\Bigr)$$

with continuous functions $\varphi_q \colon \mathbb{R} \to \mathbb{R}$. So every continuous function of several variables on a cube is a finite superposition of continuous functions of one variable and of addition. This is Kolmogorov's superposition theorem (1957).

Hilbert asked for a proof that a root of the equation $f^7 + x f^3 + y f^2 + z f + 1 = 0$, as a function of $x$, $y$ and $z$, cannot be obtained by finitely many insertions of continuous functions of two arguments into one another (Problem 13, pp. 461–462). For continuous functions the theorem gives the opposite of what he expected: every continuous function of three variables on a cube is such a superposition, as Arnold showed in 1957 using Kolmogorov's work of 1956. For algebraic functions the question is open, and its standard modern form is that [the resolvent degree of the general polynomial of degree seven is three](../../../FieldTheory/galois-theory/essential-dimension-of-symmetric-groups/resolvent-degree-of-the-general-septic.md).

## Idea

The problem comes from nomography, the art of solving equations with charts of curves, which handles functions of two parameters well. The four operations of arithmetic are functions of two arguments and the extraction of a root is a function of one, so every formula in radicals is a superposition of functions of at most two variables. By Tschirnhaus transformations the general equations of degree 5 and 6 can be brought to forms with one and two parameters, and the equation of degree 7 to the form above with three. Hilbert expected that three parameters are really needed.

For $n = 2$ the theorem reads $f(x, y) = \sum_{q=0}^{4} \varphi_q(\psi_{q,0}(x) + \psi_{q,1}(y))$: the only function of two variables that is needed is the sum. The inner functions $\psi_{q,p}$ are the same for all $f$; they are continuous and cannot be taken continuously differentiable. Vitushkin had shown that smooth functions of three variables are not in general superpositions of equally smooth functions of two variables, so the result is special to continuous functions and says little about the algebraic functions Hilbert had in mind. For these, [resolvent degree](../../../FieldTheory/galois-theory/essential-dimension-of-symmetric-groups/resolvent-degree.md) makes the number of parameters precise, and no cover is known whose resolvent degree is greater than one.

## Statements

- [Kolmogorov superposition theorem](kolmogorov-superposition.md)
- [Kolmogorov–Arnold superposition with a single outer function](kolmogorov-arnold.md): a weaker form with one outer function, whose inner functions may depend on $f$

## Sources

- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 13, pp. 461–462. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
- A. N. Kolmogorov, *On the representation of continuous functions of several variables by superposition of continuous functions of one variable and addition*, Dokl. Akad. Nauk SSSR 114 (1957), 953–956, and V. I. Arnold, *On functions of three variables*, Dokl. Akad. Nauk SSSR 114 (1957), 679–681, as cited on the statement pages.
- G. G. Lorentz, *The 13th problem of Hilbert*, in *Mathematical Developments Arising from Hilbert Problems*, Proc. Sympos. Pure Math. 28, Amer. Math. Soc., 1976, pp. 419–430.
- A. G. Vitushkin, *On Hilbert's thirteenth problem and related questions*, Russian Math. Surveys 59 (2004), 11–25.
- B. Farb and J. Wolfson, *Resolvent degree, Hilbert's 13th Problem and geometry*, Enseign. Math. 65 (2019), 303–376; Problem 1.5 for the algebraic form and Problem 1.13 for what is not known (numbering read in arXiv:1803.04063v2).

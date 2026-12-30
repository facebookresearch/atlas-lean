# Diophantine equations reduce to common zeros of exponential expressions in several variables

An *expression* in the complex variables $z_1,\ldots,z_N$ is a term built from these variables and
integer constants by $+$, $\cdot$ and $\exp$; it denotes a function $\mathbb C^N\to\mathbb C$.

Let $P=\sum_\alpha c_\alpha x^\alpha\in\mathbb Z[x_1,\ldots,x_n]$ with $n\ge1$, let $d\ge0$ be an
integer that is at least the degree of $P$, and put
$P^h(u,w)=\sum_\alpha c_\alpha u^\alpha w^{d-|\alpha|}$, so that $P^h(u,w)=w^dP(u/w)$ for $w\ne0$.
Take $N=n+2$, name the variables $w,r,u_1,\ldots,u_n$, and consider the $2n+3$ expressions

$$
e^{w}-1,\qquad e^{rw}-2,\qquad e^{u_j}-1,\quad e^{w\,e^{r u_j}}-1\quad(1\le j\le n),\qquad P^h(u_1,\ldots,u_n,w).
$$

1. The equation $P(x)=0$ has a solution in $\mathbb Z^n$ if and only if these expressions have a
   common zero in $\mathbb C^{n+2}$. At every common zero $w\ne0$, and
   $(u_1/w,\ldots,u_n/w)$ is a solution in $\mathbb Z^n$.
2. No multi-stack machine decides, for a finite list of expressions in finitely many variables,
   whether they have a common zero. The number of variables is part of the input and is not bounded.

   Here the input is coded with the pair and list codes and the integer coefficient codes of
   [Hilbert's tenth problem over the integers is undecidable](../../../NumberTheory/diophantine-equations/undecidable-diophantine-problems-over-the-integers/h10-over-z.md). An expression has a
   tagged code: $\langle0,i\rangle$ for the variable $z_{i+1}$, $\langle1,c\rangle$ for the integer
   with coefficient code $c$, $\langle2,\langle e,f\rangle\rangle$ for a sum, $\langle3,\langle e,f\rangle\rangle$
   for a product and $\langle4,e\rangle$ for $\exp$, where $e,f$ are the codes of the parts and
   $\langle a,b\rangle$ is the pair code. A finite list of expressions in $N$ variables is the pair
   code of $N$ and the list code of their codes. A natural number that is not such a code, or whose
   variable indices are not all less than $N$, is a negative instance. The machine reads codes in
   binary as on that page.

The number of variables grows with $n$ here. Nothing is claimed for expressions in one variable.

## Depends on

- [Hilbert's tenth problem over a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The rational numbers are the ratios of zeros of $e^z - 1$](rationals-as-ratios-of-zeros-of-the-exponential-minus-one.md) and [the integers among the rationals through $e^z = 2$](integers-among-the-rationals-through-the-exponential.md), to see that each $u_j/w$ is an integer
- [Equality of complex exponential values](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/equality-of-complex-exponential-values.md) and [exponential of the principal logarithm](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/exponential-of-the-principal-logarithm.md), for a common zero from a solution
- [Natural powers of the complex exponential](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/natural-powers-of-the-complex-exponential.md) and [reciprocal of the complex exponential](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/reciprocal-of-the-complex-exponential.md), for $e^{x\operatorname{Log}2}=2^x$ with integers $x$
- [Hilbert's tenth problem over the integers is undecidable](../../../NumberTheory/diophantine-equations/undecidable-diophantine-problems-over-the-integers/h10-over-z.md) and [decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md), for item 2
- [Mapping reductions are computed by multi-stack machines](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) and [recursive functions are Turing-computable](../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/tm2-computable-of-computable.md), for the passage from the primitive recursive map of codes to a machine

## Expansion

Compare the statement with Theorem 1 of Adler's article: the number of variables there, and the
functions that are allowed.

## Sources

- B. Poonen, "Undecidable problems: a sampler", in *Interpreting Gödel: Critical Essays* (J. Kennedy, ed.), Cambridge University Press, 2014, pp. 211–241, <https://doi.org/10.1017/CBO9780511756306.015>; in arXiv:1204.0299v2, <https://arxiv.org/abs/1204.0299v2>, Remark 9.1 in Section 9.1.2, for the two observations. The list of expressions and the proof are derived here.
- Andrew Adler, "Some recursively unsolvable problems in analysis", *Proceedings of the American Mathematical Society* 22(2), 1969, pp. 523–526, <https://doi.org/10.1090/S0002-9939-1969-0248020-7>, Theorem 1: background.

# Diophantine equations reduce to common zeros of exponential expressions

Let $\mathcal E$ be the smallest set of functions $\mathbb C \to \mathbb C$ that contains the
identity $z \mapsto z$ and the constant functions with integer values and is closed under sums,
products and $f \mapsto e^{f}$. An *expression* is a term built from $z$ and integer constants by
$+$, $\cdot$ and $\exp$; it denotes a function in $\mathcal E$, and every function in $\mathcal E$
is denoted by one.

Given an instance of Hilbert's tenth problem with $A = R = \mathbb Z$, namely an equation
$P(x_1, \ldots, x_n) = 0$ with $n \geq 1$ and integer coefficients, one can effectively construct
finitely many expressions $f_1, \ldots, f_k$ such that

$$
\text{the equation has a solution in } \mathbb Z \quad\Longleftrightarrow\quad f_1(z) = \cdots = f_k(z) = 0 \text{ for some } z \in \mathbb C.
$$

Here *effectively* means that a multi-stack machine computes the code of the list
$f_1, \ldots, f_k$ from the code of the equation, as for
[mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md).

## Depends on

- [Hilbert's tenth problem over a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Mapping reductions are computed by multi-stack machines](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [The rational numbers are the ratios of zeros of $e^z - 1$](rationals-as-ratios-of-zeros-of-the-exponential-minus-one.md): the rationals inside $\mathbb C$.
- [The integers among the rationals through $e^z = 2$](integers-among-the-rationals-through-the-exponential.md): the integers inside $\mathbb Q$.

Its proof also uses the inputs listed under Expansion.

## Related results

- [Diophantine equations reduce to common zeros of exponential expressions in several variables](reduction-to-exponential-expressions-in-several-variables.md): the reduction with a complex variable of its own for each unknown. It is not a proof prerequisite of the one-variable statement on this page.

## Expansion

The page under Related results proves the reduction for expressions in several complex variables. The passage
to one variable is missing: the $n$ integers would have to be read off from a single complex number
$z$ by functions in $\mathcal E$. The two observations named by the survey do not give this, since
they use a new complex number for each integer, and no proof of it is known on these pages.

So the first step is to compare the statement with Theorem 1 of Adler's article, which the page under
Related results cites, for the number of variables. If that theorem covers only several variables, it
does not settle the one-variable claim of this page, which then stays open here.

## Sources

- B. Poonen, "Undecidable problems: a sampler", in *Interpreting Gödel: Critical Essays* (J. Kennedy, ed.), Cambridge University Press, 2014, pp. 211–241, <https://doi.org/10.1017/CBO9780511756306.015>; read as arXiv:1204.0299v2, <https://arxiv.org/abs/1204.0299v2>: Remark 9.1 in Section 9.1.2, which says that Adler's theorem can be proved by a reduction from Hilbert's tenth problem with these two observations. The source fixes no coding, and the page adds it.

# Satisfiability of Presburger arithmetic with one finite unary predicate is undecidable

Use the standard integers $\mathbb Z$ with equality, order, addition, constants $0,1$, and one extra unary predicate $P$. All first-order variables range over $\mathbb Z$. A sentence is satisfiable if it is true for some interpretation of $P$ as a finite subset of $\mathbb Z$. The notation $(\exists^*\forall^*\cap\forall^*\exists^*)\text{-}\mathsf{LIA}$ here means sentences formed by conjoining two prenex sentences with quantifier-free matrices, the first with an existential block followed by a universal block, the second with a universal block followed by an existential block. Each block may be empty. The two conjuncts share the same interpretation of $P$.

**Theorem (Reynolds, Iosif and Serban).** Satisfiability for this fragment is undecidable.

## Proof

Reduce solvability of a linear and squaring system over $\mathbb N=\{0,1,2,\ldots\}$. To force $P$ to be a finite initial segment of the squares, require $P(0)$ and $P(1)$, require $P(t)\Rightarrow t\ge0$ for every integer $t$, and impose

$$
\forall x,y,z\;\exists w\;\left[
\bigl(P(x)\land P(y)\land P(z)\land x<y<z\bigr)
\Rightarrow
\bigl(z-y=y-x+2\lor(P(w)\land(x<w<y\lor y<w<z))\bigr)
\right].
$$

All differences in linear equalities can be eliminated by rearranging terms. The last clause says that three consecutive members have gaps differing by $2$: otherwise a member strictly between two of them must witness that the triple is not consecutive. Together these requirements can be put in a single $\forall^*\exists^*$ conjunct. In the increasing enumeration $p_0<\cdots<p_N$ of the finite set denoted by $P$, nonnegativity and the two required members give $N\ge1$, $p_0=0$, and $p_1=1$. The clause gives $p_{i+2}-p_{i+1}=p_{i+1}-p_i+2$ for each $0\le i\le N-2$. Induction yields $p_i=i^2$ for $0\le i\le N$. Conversely, every such square prefix satisfies the requirements.

For nonnegative integers $x,y$, use the test

$$
\Theta_P(x,y)\;\equiv\; P(x)\land P(x+2y+1)\land
\forall z\;\bigl(x<z<x+2y+1\Rightarrow\neg P(z)\bigr).
$$

In a square prefix this test holds exactly when $x=y^2$ and the prefix includes $(y+1)^2$. Indeed, the two specified members must be consecutive, and the gap from $i^2$ to $(i+1)^2$ is $2i+1$, so the first index must be $y$. Conversely, if both specified consecutive squares are in the prefix, no member lies strictly between them.

Existentially quantify the system variables, enforce their nonnegativity, keep the linear equations, and replace each squaring equation by this test. Moving the tests' universal quantifiers after the system variables gives the $\exists^*\forall^*$ conjunct. Any solution of the system yields a model by choosing a common square prefix that contains $0,1$ and the successor square for every test, even if there are no tests. Conversely, the two conjuncts force every test to give a true squaring equation. This is an effective reduction, with no variable-by-variable multiplication in the resulting sentence.

## Depends on

- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Solvability of linear and squaring systems over the naturals is undecidable](diophantine-linear-and-square-systems.md)

## Sources

- Andrew Reynolds, Radu Iosif and Cristina Serban, *Reasoning in the Bernays-Schönfinkel-Ramsey Fragment of Separation Logic*, VMCAI 2017, [published version](https://doi.org/10.1007/978-3-319-52234-0_25). See [arXiv:1610.04707v2](https://arxiv.org/pdf/1610.04707v2), §3.4, pp. 12–14, Theorem 3, the square-prefix clause, and Fact 2 on p. 13.

# Solvability of linear and squaring systems over the naturals is undecidable

A linear and squaring system is a finite conjunction of equations in finitely many variables, all ranging over $\mathbb N=\{0,1,2,\ldots\}$. Each equation is either linear, of the form $\sum_{i=1}^{k}a_i x_i=b$ with integer coefficients $a_i,b$, or a squaring equation $x=y^2$ with variables $x,y$. Linear equations are evaluated in $\mathbb Z$ at the given natural-number values. Solvability asks whether a single assignment satisfies every equation; an empty system is solvable.

**Theorem.** There is no algorithm that decides solvability of linear and squaring systems over $\mathbb N$.

## Proof

Given a polynomial $R$ with integer coefficients, write it as the difference of two polynomials with nonnegative coefficients. Introduce a variable for each intermediate value in evaluating those two polynomials by additions and multiplications. Constants and additions give linear equations, and the two output variables are required to be equal. Intermediate values lie in $\mathbb N$, so this system has a solution exactly when $R=0$ has a natural-number solution.

For each equation $x=yz$, where $y$ and $z$ are distinct variables, introduce fresh natural-number variables $s,a,b,c$ and impose

$$
s=y+z,\qquad a=y^2,\qquad b=z^2,\qquad c=s^2,\qquad 2x+a+b=c.
$$

Every solution to the product equation extends to a solution of these equations. Conversely, the equations imply $2x=(y+z)^2-y^2-z^2=2yz$ in $\mathbb Z$, hence $x=yz$. If both factors are the same variable, the equation is already a squaring equation.

Hilbert's tenth problem over $\mathbb N$ is undecidable: the halting set, encoded in $\mathbb N$, is computably enumerable but not decidable. The Davis–Putnam–Robinson–Matiyasevich theorem makes that set Diophantine, so substituting an input code for the parameter of its representing polynomial reduces halting to the existence of a natural-number root. The effective transformation above then reduces that root-existence problem to solvability of linear and squaring systems.

## Depends on

- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Halting is undecidable](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- Andrew Reynolds, Radu Iosif and Cristina Serban, *Reasoning in the Bernays-Schönfinkel-Ramsey Fragment of Separation Logic*, VMCAI 2017, [published version](https://doi.org/10.1007/978-3-319-52234-0_25). See [arXiv:1610.04707v2](https://arxiv.org/pdf/1610.04707v2), §3.4, p. 13, the opening of the proof of Theorem 3.

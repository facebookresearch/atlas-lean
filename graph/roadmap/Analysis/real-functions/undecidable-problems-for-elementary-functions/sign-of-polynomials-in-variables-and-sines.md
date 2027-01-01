# Everywhere positivity of polynomials in the variables and their sines is undecidable

There is an integer polynomial P such that, for an integer parameter a, the function P(a, x, sin πx) on ℝⁿ is either everywhere greater than 1 or takes values below −1 and above 1, and no algorithm decides which, given a. This is a form of Richardson's theorem.

**Theorem (a variant of Richardson's theorem).** There is a polynomial $P \in \mathbb Z[t, x_1, \ldots, x_n, y_1, \ldots, y_n]$ such that for each $a \in \mathbb Z$ the real analytic function

$$
x \mapsto P(a, x_1, \ldots, x_n, \sin \pi x_1, \ldots, \sin \pi x_n)
$$

on $\mathbb R^n$ is either everywhere greater than $1$, or else takes values less than $-1$ and values greater than $1$, and it is impossible to decide, given $a$, which of the two cases holds.

In particular, no algorithm decides whether a function in $\mathbb Z[x_1, \ldots, x_n, \sin \pi x_1, \ldots, \sin \pi x_n]$ is everywhere nonnegative on $\mathbb R^n$, although Tarski's quantifier elimination decides nonnegativity of real polynomials. The number $n$ of variables is fixed by the construction.

## Depends on

- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Halting is undecidable](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [A fixed integer polynomial has an undecidable integer-root predicate](fixed-polynomial-undecidable-fibers.md)
- [Sine-penalty function for an integer polynomial](diophantine-sine-penalty.md)
- [The sine-penalty function equals minus two at integer roots](sine-penalty-at-integer-roots.md)

## Expansion

The Davis–Putnam–Robinson–Matiyasevich theorem applied to a computably enumerable but undecidable set gives a fixed polynomial $p$ for which membership in $A=\{a\in\mathbb Z:\exists m\in\mathbb Z^n,\ p(a,m)=0\}$ is undecidable. The sine-penalty function $L_a$ equals $-2$ at each such integer root.

The analytic step is to choose a positive integer-coefficient multiplier $G$ with sufficient growth to confine the sublevel set $L_a\le 1$ to quantitatively specified neighborhoods of the integer roots of $p(a,\cdot)$. In particular, this estimate must give $L_a>1$ throughout $\mathbb R^n$ when $a\notin A$. When $a\in A$, the integer-root evaluation gives the value below $-1$; the argument also needs a half-integer point where $L_a>1$.

As Poonen notes in Remark 9.3, Richardson’s original proof predates the solution of Hilbert’s tenth problem and instead uses undecidability for exponential Diophantine equations.

## Sources

- Daniel Richardson, "Some undecidable problems involving elementary functions of a real variable", *Journal of Symbolic Logic* 33(4), 1968, pp. 514–520, <https://doi.org/10.2307/2271358>: Section 1, Corollary to Theorem One (cited after the survey below, which presents the result as established).
- B. Poonen, "Undecidable problems: a sampler", in *Interpreting Gödel: Critical Essays* (J. Kennedy, ed.), Cambridge University Press, 2014, pp. 211–241, <https://doi.org/10.1017/CBO9780511756306.015>; read as arXiv:1204.0299v2, <https://arxiv.org/abs/1204.0299v2>: Theorem 9.2 and the sketch of its proof, with Remark 9.3, in Section 9.1.3 ("Adjoining the sine function") of that version.

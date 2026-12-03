# Lovász-Schrijver proof systems LS and LS+

Work over $\mathbb{R}$ with variables $X_i$ and twins $\bar{X}_i$ for $i$ in an index set (in the source $1, \dots, n$), subject to the axioms

$$
X_i^2 - X_i = 0, \qquad \bar{X}_i^2 - \bar{X}_i = 0, \qquad X_i + \bar{X}_i - 1 = 0 ,
$$

and the semialgebraic axioms $X_i \ge 0$, $\bar{X}_i \ge 0$, $1 - X_i \ge 0$, $1 - \bar{X}_i \ge 0$, $1 \ge 0$. Hypotheses are polynomial equations $P = 0$ and inequalities $P \ge 0$, an equation, axiom or hypothesis, being read as the two inequalities $P \ge 0$ and $-P \ge 0$.

- An **LS proof** of $Q \ge 0$ from hypotheses $H$ is a nonempty sequence of inequalities $P_1 \ge 0, \dots, P_m \ge 0$ with $P_m = Q$, each a hypothesis, an axiom, or obtained from earlier lines by *addition* ($P \ge 0, R \ge 0 \vdash P + R \ge 0$) or by *multiplication* ($P \ge 0, R \ge 0 \vdash PR \ge 0$) with $R$ a positive scalar or a variable $X_i$ or $\bar X_i$.
- An **LS+ proof** (positive semidefinite Lovász-Schrijver) may also use *positivity of squares* ($\vdash P^2 \ge 0$ for any polynomial $P$).

## Remarks

In the source (Atserias and Ochremiak, Section 2.3), Lovász-Schrijver (LS) proofs are dynamic semialgebraic derivations over $\{0,1\}$-valued variables in which an inequality may be multiplied only by a positive scalar or by a variable or its twin; LS+ also admits squares $P^2 \ge 0$. Degree, size and rank are the main measures. A **semi-algebraic proof** of $Q \ge 0$ from hypotheses $H$ (equations read as two inequalities) is a sequence of inequalities, each a hypothesis, an axiom, or obtained by the rules *addition* ($P \ge 0, Q \ge 0 \vdash P + Q \ge 0$), *multiplication* ($P \ge 0, Q \ge 0 \vdash PQ \ge 0$) and *positivity of squares* ($\vdash P^2 \ge 0$); a **refutation** ends with $-1 \ge 0$. LS and LS+ proofs are the semi-algebraic proofs whose multiplication rule has $Q$ a positive scalar or a variable and, for LS, no positivity of squares. The source takes the variables indexed by $1, \dots, n$; over any index set the systems are the same, each proof using finitely many variables.

$\mathrm{LS}_d$ and $\mathrm{LS}^+_d$ denote the degree-$d$ versions; the original systems of Lovász and Schrijver manipulate quadratic polynomials only and are $\mathrm{LS}_2$ and $\mathrm{LS}^+_2$.

Size is the number of symbols needed to write the polynomials as explicit sums of monomials, degree the maximum total degree in the proof, and **rank** the maximum nesting depth of multiplications by a variable; because of cancellations the degree can be much smaller than the rank.

## Proof sketch

Sherali-Adams and positive semidefinite Sherali-Adams are the static subsystems of LS and LS+ in which all multiplications precede all additions, and an LS proof of degree $d$ and rank $k$ converts into an SA proof of degree $d + k$ by reordering the rules. Each positive semidefinite SA proof converts into a Sums-of-Squares proof of twice the degree by replacing multiplication by $X$ with multiplication by $X^2$ and subtracting a multiple of $X^2 - X$. Sherali-Adams and Sums-of-Squares of sublinear degree cannot refute all unsatisfiable systems of linear equations over $\mathbb{Z}_2$, whereas bounded-degree LS simulates Gaussian elimination over $\mathbb{Z}_2$ in polynomial size.

## Sources

- Albert Atserias, Joanna Ochremiak, "Proof complexity meets algebra", *ACM Transactions on Computational Logic* 20(1), 2019, https://doi.org/10.1145/3265985; numbering of arXiv:1711.07320v2 (Section 2.3: the axioms (2) and (4), the rules (5), semi-algebraic proofs and refutations, size and degree, and, under "Some proof systems from the literature", LS, LS+, their degree-$d$ versions and rank).

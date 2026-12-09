# Week 11: Support enumeration for bimatrix games

For two players with general (not zero-sum) payoffs there is no linear program for an equilibrium, but the support condition of week 6 turns each guess of supports into a system of linear equations and inequalities. Trying all guesses is an algorithm. This unit states it precisely, proves it correct, and is exact about what it does and does not establish about running time.

## Learning objectives

After this unit you can:

1. write the support system of a bimatrix game for a pair of supports, with free payoff levels;
2. prove that a solution for $(I,J)$ is an equilibrium whose supports may be smaller, and that every equilibrium solves the system for its own supports;
3. run support enumeration by hand on 2 × 2 games, and verify rational solutions exactly;
4. prove that a feasible support system of a rational game has a rational solution of polynomial bit size, and explain why that solution may have smaller supports than the pair queried;
5. state the correctness theorem of support enumeration together with its hypothesis on the feasibility oracle;
6. explain why counting support pairs does not give a polynomial bound.

## Prerequisites

- Week 6: the support condition for bimatrix games. Week 7: Nash's existence theorem, used to guarantee some query succeeds.
- Week 10: feasibility of linear constraints; free versus nonnegative variables.
- Rational arithmetic; Gaussian elimination and Cramer's rule; determinants.

## Lesson

### The support system

Let $A, B$ be real $m \times n$ matrices (row's and column's utilities), and let $I \subseteq \{1, \dots, m\}$, $J \subseteq \{1, \dots, n\}$. The **support system** $S(I, J)$ has unknowns $x \in \mathbb{R}^m$, $y \in \mathbb{R}^n$ and free levels $u, v \in \mathbb{R}$:

- $x \ge 0$, $\sum_i x_i = 1$, $x_i = 0$ for $i \notin I$; and $y \ge 0$, $\sum_j y_j = 1$, $y_j = 0$ for $j \notin J$;
- $(A y)_i = u$ for $i \in I$, and $(A y)_i \le u$ for every $i$;
- $(B^{\mathsf T} x)_j = v$ for $j \in J$, and $(B^{\mathsf T} x)_j \le v$ for every $j$.

Zeros inside $I$ or $J$ are allowed, and no nondegeneracy is assumed. The two blocks are normalized separately: the row conditions compare the entries of $Ay$, the row player's payoffs against $y$, and constrain the support of $x$; the column conditions compare the entries of $B^{\mathsf T} x$, the column player's payoffs $\sum_i x_i B_{ij}$ against $x$, and constrain the support of $y$. Swapping $A$ for $B$, or $Ay$ for $A^{\mathsf T} x$, is the most common error.

**Theorem (soundness and completeness of support systems).** (i) If $(x, y, u, v)$ solves $S(I, J)$ for some $I, J$, then $(x, y)$ is a Nash equilibrium. (ii) A pair $(x, y)$ is a Nash equilibrium iff for some $u, v$ it solves the support system of its own supports.

*Proof.* (i) Every $i$ with $x_i > 0$ lies in $I$, so $(A y)_i = u \ge (A y)_{i'}$ for all $i'$: it is a best reply. Likewise for the columns. By the support condition (Savani and von Stengel, Lemma 1), $(x, y)$ is an equilibrium. (ii) "If" is (i). "Only if": at an equilibrium take $I, J$ the supports and $u = \max_i (Ay)_i$, $v = \max_j (B^{\mathsf T} x)_j$; the support condition says the support actions attain these maxima. ∎

### Rational solutions of support systems

For a feasible system, neither $I$ nor $J$ is empty: the nonnegative weights on each side sum to one and vanish outside the named sets. The set $S(I, J)$ of solutions is a **closed** polytope: it is cut out by finitely many linear equalities and weak inequalities, and it is bounded because $x$ and $y$ lie in simplices and, when $I$ and $J$ are nonempty, $u = (Ay)_i$ for some $i \in I$ and $v = (B^{\mathsf T} x)_j$ for some $j \in J$. It is *not* the set of equilibria whose supports are exactly $I$ and $J$: that set adds the strict conditions $x_i > 0$ for $i \in I$ and $y_j > 0$ for $j \in J$, and need not be closed.

**Lemma (rational vertex).** Let $A, B$ have rational entries and let $L$ be the bit length of the game. If $S(I, J)$ is nonempty, it has a solution $(x, y, u, v)$ with rational entries whose numerators and denominators have bit length bounded by a polynomial in $L$. By soundness, $(x, y)$ is a Nash equilibrium. Its supports are contained in $I$ and $J$ and may be strictly smaller.

*Proof.* Write the unknowns as one vector $z \in \mathbb{R}^{m + n + 2}$, and call a constraint tight at $z$ if it holds with equality there (equalities are always tight). Choose $z \in S(I, J)$ for which the normals of the tight constraints span a subspace of largest possible dimension $r$. If $r < m + n + 2$, pick $d \ne 0$ orthogonal to all those normals. For small $|\lambda|$, $z + \lambda d$ still satisfies every constraint, since tight ones stay tight and the others have slack. Because $S(I, J)$ is bounded and closed, there is a largest $\lambda^\ast > 0$ (replacing $d$ by $-d$ if needed) with $z + \lambda^\ast d \in S(I, J)$, and at that point some constraint that had slack at $z$ is tight. Its normal $a$ satisfies $a \cdot d \ne 0$, so it is not in the span of the old tight normals, which stay tight because they are orthogonal to $d$. The point $z + \lambda^\ast d$ therefore has tight normals spanning a larger subspace, contradicting the choice of $z$. Hence $r = m + n + 2$, and $z$ is the unique solution of a square, nonsingular system formed by $m + n + 2$ of its tight constraints, with rational coefficients. Multiply each equation by the product of its denominators. Their bit lengths sum to at most the encoding length $L$ for the input entries in that row; the other coefficients are $0,1,-1$. The resulting integers therefore have $O(L)$ bits. The matrix dimension is $D=m+n+2=O(L)$ because both $m\times n$ tables are listed explicitly and $m,n\ge1$. Hadamard's inequality bounds each determinant by the product of $D$ row norms, so its bit length is $O(D(L+\log D))$, including when a column is replaced by the right-hand side. Cramer's rule writes each coordinate as a quotient of two such integers with nonzero denominator; reducing the fraction cannot increase its length. ∎

Two remarks on degeneracy.
- The vertex found may lie on the boundary of the region where all of $I$ and $J$ is used. In the constant 2 × 2 game, $S(\{1, 2\}, \{1, 2\})$ is the whole square of mixtures, and its vertices are the four pure pairs (exercise B2).
- Without a bound on the candidate, a rational equilibrium can have arbitrarily large bit length: in the constant game every rational pair is an equilibrium. The lemma says that *some* equilibrium is short, not that all are.

### The algorithm

**Support enumeration:** for each pair of nonempty sets $(I, J)$, in a fixed order, ask whether $S(I, J)$ is feasible; return the solution for the first feasible pair.

There are $(2^m - 1)(2^n - 1)$ pairs. Feasibility of each system is a linear-programming question; in this unit it is answered by an **exact feasibility oracle**: on a query $(A, B, I, J)$ it returns a rational solution, or "infeasible". The correctness theorem is conditional on two laws of the oracle: a returned solution solves the queried system, and "infeasible" is returned only when the system has no real solution.

**Theorem (correctness under the oracle laws).** For rational $A, B$ and a lawful oracle, (i) any returned solution's $x, y$ form a Nash equilibrium of the real game, and (ii) the procedure returns something iff the game has an equilibrium. (Savani and von Stengel, §§1–2.)

*Proof.* (i) is soundness above, after casting the rational solution to the reals. (ii) If the procedure returns, (i) gives an equilibrium. Conversely, an equilibrium solves the system of its own supports, which are nonempty, so that pair is in the list; the oracle, being lawful, cannot answer "infeasible" there, so the procedure returns at that pair or earlier. ∎

With Nash's theorem, (ii) says the procedure always returns.

### What this does and does not show about time

- The theorem is about the *answers*, given a lawful oracle. It is not an implementation of the oracle, and it does not count the work of answering queries.
- The number of support pairs is exponential in $m$ and $n$. A count of pairs is not a bound in the bit length of the input: the input size also counts the bits of the entries, and the oracle's work depends on them.
- Some exact rational equilibrium has polynomial bit length. Given an exact linear-feasibility solver, enumeration finds one of the feasible support-system witnesses after finitely many queries; the count does not imply polynomial search time. The [frontier page](frontier-exact-equilibria-of-rational-bimatrix-games.md) states the open question.

Casting a rational witness to the reals preserves feasibility. The short-witness bound instead comes from the determinant estimate at a vertex; neither argument bounds the running time of a feasibility oracle.

## Worked example: matching pennies

$A = \begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}$, $B = -A$. With supports $I = J = \{1, 2\}$: row equalities $y_1 - y_2 = -y_1 + y_2 = u$ give $y_1 = y_2 = \tfrac12$ and $u = 0$; column equalities give $x_1 = x_2 = \tfrac12$ and $v = 0$. The eight other pairs are infeasible (exercise B1). So the procedure returns $x = y = (\tfrac12, \tfrac12)$, $u = v = 0$.

## Exercises

**A1.** List the nine support pairs of a 2 × 2 game.

**A2.** Check that $x = y = (\tfrac12, \tfrac12)$, $u = v = 0$ solves $S(\{1, 2\}, \{1, 2\})$ for matching pennies.

**B1.** For matching pennies, show that each of the other eight support pairs is infeasible.

**B2.** In a 2 × 2 game where both players' utilities are constant, show that $S(\{1\}, \{1, 2\})$ is feasible. Conclude that unequal support sizes can occur. Describe $S(\{1, 2\}, \{1, 2\})$ and its vertices.

**B3.** How many support pairs does a 10 × 10 game have? Explain why this number is not a running-time bound.

**C1.** Show that, because zeros inside $I$ are allowed, a feasible $S(I, J)$ with $I \subsetneq I'$ need not make $S(I', J)$ infeasible, and that the theorem is still correct.

**C2.** Give a 2 × 2 game in which some equilibrium has supports of sizes 1 and 2, and find it by enumeration.

## Solutions

**A1.** Nonempty subsets of $\{1, 2\}$ are $\{1\}, \{2\}, \{1, 2\}$; the nine pairs are all combinations, $(2^2 - 1)^2 = 9$.

**A2.** $(A y)_1 = \tfrac12 - \tfrac12 = 0 = u$ and $(A y)_2 = -\tfrac12 + \tfrac12 = 0 = u$. $B^{\mathsf T} x$: column 1 gets $-\tfrac12 + \tfrac12 = 0$, column 2 gets $\tfrac12 - \tfrac12 = 0$, both equal $v = 0$. Nonnegativity and sums hold.

**B1.** If $J = \{1\}$ then $y = (1, 0)$ and row's payoffs are $(Ay) = (1, -1)$, so only row 1 can be in $I$ with $u = 1$, giving $x = (1, 0)$; then column's payoffs are $B^{\mathsf T} x = (-1, 1)$, and column 1 in $J$ needs $-1 = v \ge 1$: infeasible. $I = \{1, 2\}$ needs $(Ay)_1 = (Ay)_2$, false for $y = (1, 0)$. The cases $J = \{2\}$, and $I$ a singleton with $J = \{1, 2\}$, are the same by symmetry: a pure action of one player gives the other a unique strict best reply, which in turn is answered by the opposite action. That covers all eight.

**B2.** With row's constant $a$ and column's constant $b$: $x = (1, 0)$, $y = (\tfrac12, \tfrac12)$, $u = a$, $v = b$. Every row earns $a$ and every column earns $b$, so all equalities and inequalities hold; the supports have sizes 1 and 2. For $S(\{1, 2\}, \{1, 2\})$ every row earns $a$ against every $y$ and every column earns $b$ against every $x$, so the solutions are all $(x, y)$ in the product of the two simplices with $u = a$, $v = b$: a square, whose four vertices are the pure pairs. The rational-vertex lemma may return a pure pair here even though the query allowed full supports.

**B3.** $(2^{10} - 1)^2 = 1023^2 = 1046529$. It counts queries, not work: each query solves a linear system whose cost depends on the entries' bit lengths, and the count grows exponentially as $m, n$ grow, while the input grows only like $mn$ times the bit length of entries.

**C1.** In B2, $S(\{1\}, \{1, 2\})$ and $S(\{1, 2\}, \{1, 2\})$ are both feasible, the second also by $x = (1, 0)$ with a zero inside $I$. The procedure returns the first feasible pair in its order, and soundness only uses that positive weights lie in $I$, so any returned solution is an equilibrium.

**C2.** Row's utility $\begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$, column's utility 0 everywhere. Row 1 strictly beats row 2 against every column, so $I = \{1\}$ and $x = (1, 0)$, $u = 1$. Column is indifferent, so any $J$ works: $S(\{1\}, \{1, 2\})$ with $y = (\tfrac12, \tfrac12)$, $v = 0$ is feasible.

## Sources

- Rahul Savani and Bernhard von Stengel, *Econometrica* 74 (2006), §1 (support enumeration) and §2, Lemma 1 (best responses are characterized by supports).

## Library pointers

- [Support enumeration](../support-enumeration/README.md): [support system](../support-enumeration/support-system.md), [laws of an exact oracle](../support-enumeration/lawful.md), [support enumeration](../support-enumeration/support-enumeration.md), [support pairs](../support-enumeration/support-pairs.md), and the matching-pennies [oracle](../support-enumeration/matching-pennies-oracle.md).
- [Correctness of support enumeration for bimatrix games](../bimatrix-games-and-the-lemke-howson-algorithm/correctness-of-support-enumeration-for-bimatrix-games.md) and [explicit bimatrix game size](../size-2.md).
- Lean names: `MathlibExt.GameTheory.SupportEnumeration.SupportSystem`, `MathlibExt.GameTheory.SupportEnumeration.SupportSystem.ratCast` (a rational solution is a real solution of the cast system), `MathlibExt.GameTheory.SupportEnumeration.SupportSystem.exists_isBimatrixNash` (soundness), [`MathlibExt.GameTheory.SupportEnumeration.isBimatrixNash_iff_exists_supportSystem`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/SupportEnumeration.lean#L206), [`MathlibExt.GameTheory.SupportEnumeration.supportEnumeration_sound`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/SupportEnumeration.lean#L511) and `MathlibExt.GameTheory.SupportEnumeration.isSome_supportEnumeration_iff` (both assume the oracle laws as a hypothesis), [`MathlibExt.GameTheory.SupportEnumeration.length_supportPairs`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/SupportEnumeration.lean#L463), [`MathlibExt.GameTheory.SupportEnumeration.supportEnumeration_matchingPennies`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/SupportEnumeration.lean#L731), `MathlibExt.GameTheory.ExplicitBimatrix.size`.

- [`SupportSystem.ratCast`](https://github.com/facebookresearch/atlas-lean/blob/a27414b51430c88e326728ec5c8e036fcf04d7f8/MathlibExt/GameTheory/SupportEnumeration.lean#L90), [`SupportSystem.exists_isBimatrixNash`](https://github.com/facebookresearch/atlas-lean/blob/a27414b51430c88e326728ec5c8e036fcf04d7f8/MathlibExt/GameTheory/SupportEnumeration.lean#L119), [`isSome_supportEnumeration_iff`](https://github.com/facebookresearch/atlas-lean/blob/a27414b51430c88e326728ec5c8e036fcf04d7f8/MathlibExt/GameTheory/SupportEnumeration.lean#L507).

- [`supportPairs_two_two`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExtTest/GameTheory/MatrixCertificateExercises.lean#L257), [`matchingPennies_feasible_iff`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExtTest/GameTheory/MatrixCertificateExercises.lean#L271), [`degenerate_system_top_univ`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExtTest/GameTheory/MatrixCertificateExercises.lean#L330), [`degenerateOracle_lawful`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExtTest/GameTheory/MatrixCertificateExercises.lean#L382).

- [`SupportSystem.bilinPayoff_eq_rowLevel`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/SupportEnumeration.lean#L163), [`SupportSystem.bilinPayoff_eq_colLevel`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/SupportEnumeration.lean#L177).

- Rational witness size for integer linear systems: [`exists_rat_nonneg_mulVec_eq_size_le`](https://github.com/facebookresearch/atlas-lean/blob/0e5d90723eac2bb5b8a1bbe9ae823fff13e69765/MathlibExt/Analysis/Convex/RationalLinearFeasibilityBound.lean#L315) bounds the numerator and denominator lengths of a nonnegative rational solution to an integer system `Az = b`, given a nonnegative real solution and bounds on the entries. Applying this result to a game also requires encoding its support constraints.

- For a solution of the support equations and inequalities, [`intMatrix_mulVec_encode`](https://github.com/facebookresearch/atlas-lean/blob/a47343d80e43ba649c885a185ad8dc8e76f20fed/MathlibExt/GameTheory/SupportSystemEncoding.lean#L566) shows that its encoding is a nonnegative solution of the integer-coefficient system. Conversely, [`supportSystem_decode_int`](https://github.com/facebookresearch/atlas-lean/blob/a47343d80e43ba649c885a185ad8dc8e76f20fed/MathlibExt/GameTheory/SupportSystemEncoding.lean#L579) decodes any such solution into game weights and payoff levels. For the same outer supports, [`exists_rat_supportSystem_of_real`](https://github.com/facebookresearch/atlas-lean/blob/a47343d80e43ba649c885a185ad8dc8e76f20fed/MathlibExt/GameTheory/SupportSystemEncoding.lean#L349) gives a rational solution from a real one. The stronger [`exists_short_supportSystem`](https://github.com/facebookresearch/atlas-lean/blob/a47343d80e43ba649c885a185ad8dc8e76f20fed/MathlibExt/GameTheory/ShortRationalNash.lean#L64) gives one for which the total bit length of both weight vectors and both levels is polynomial in the input size. Weights inside the chosen supports may be zero.

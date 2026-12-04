# Week 7. Unanimity games, existence and uniqueness

Week 6 showed that the Shapley value satisfies four axioms. This week shows that nothing else does: on a fixed finite player set, an efficient, additive value that respects interchangeable players and pays dummies their own worth is the Shapley value. The proof writes every game as a combination of unanimity games, and it needs no assumption that values scale with the game.

**Objectives.** After this week you can expand a game in the unanimity basis and compute its dividends, derive the Shapley value from them, prove that efficiency, SYM, DUM and additivity force the Shapley value without any homogeneity assumption, and show that efficiency cannot be dropped.

**Uses.** The subset formula (5.3), interchangeability (6.3) and the axioms (6.4).

**Sources.** OR Proposition 293.1 and its proof, pp. 293–294 (basis of unanimity games, linear independence by a minimal coalition, shares of $\alpha v_T$, and moving the negative terms to the other side); OR Example 294.1 (an explicit decomposition with negative coefficients); OR p. 290 (a value is feasible); OR Exercise 294.2, p. 294.

## Lesson

**7.1 Unanimity games.** For a nonempty coalition $T$, $u_T(S) = 1$ if $T \subseteq S$ and $0$ otherwise. OR writes $v_T$. We exclude $T = \varnothing$: the formula would give $u_\varnothing(\varnothing) = 1$, which is not a normalized game. ATLAS's `MathlibExt.GameTheory.ShapleyValue.unanimity T` is $u_T$ for nonempty $T$ and is defined to be the zero game for $T = \varnothing$ (`unanimity_zero`) (**ATLAS**).

> **Theorem 7.2 (basis and dividends; ATLAS; course proof).** The $2^n - 1$ games $u_T$, $T \ne \varnothing$, form a basis of the real vector space of games on $N$. The coefficients of $v$ are the *dividends*
> $$\alpha_T(v) = \sum_{R \subseteq T} (-1)^{|T| - |R|}\, v(R),$$
> so $v = \sum_{T \ne \varnothing} \alpha_T(v)\, u_T$.

In ATLAS the dividends are `MathlibExt.GameTheory.ShapleyValue.mobiusCoeff v T`. `MathlibExt.GameTheory.ShapleyValue.game_expansion` writes $v$ as the sum over nonempty $T$ of `mobiusCoeff v T • unanimity T`, `MathlibExt.GameTheory.ShapleyValue.mobius_inversion` gives $v(S) = \sum_{T \subseteq S} \alpha_T(v)$, `MathlibExt.GameTheory.ShapleyValue.linearIndependent_unanimity` is the linear independence, and `MathlibExt.GameTheory.ShapleyValue.mobiusCoeff_unique` says any expansion over nonempty coalitions has these coefficients (**ATLAS**).

> **Theorem 7.3 (ATLAS; course proof).** $\varphi_i(v) = \sum_{T \ni i} \alpha_T(v)/|T|$.

In ATLAS it is `MathlibExt.GameTheory.ShapleyValue.shapleyFormula_eq_sum_mobiusCoeff_div`, the sum over the coalitions containing $i$ of `mobiusCoeff v T / T.card` ([ShapleyValueAxiomBridges.lean](../../../MathlibExt/GameTheory/ShapleyValueAxiomBridges.lean)); it rests on the value of each basis game, `MathlibExt.GameTheory.ShapleyValue.shapleyFormula_unanimity`: $\varphi_i(u_T) = 1/|T|$ for $i \in T$ and $0$ otherwise (**ATLAS**).

> **Lemma 7.4 (forced shares; ATLAS; course proof).** Let $\psi$ satisfy EFF, SYM and DUM. For every nonempty $T$ and every real $c$, $\psi_i(c\, u_T) = c/|T|$ if $i \in T$ and $0$ otherwise.

No homogeneity of $\psi$ is used: the lemma applies the axioms to each game $c\,u_T$ separately. In ATLAS it is `MathlibExt.GameTheory.ShapleyValue.eq_ite_of_smul_unanimity`, whose hypotheses are efficiency, symmetry for interchangeable players and the dummy axiom for the single game $c\,u_T$ (**ATLAS**).

> **Theorem 7.5 (OR Proposition 293.1, with efficiency; ATLAS; course proof).** Fix $N$. A map $\psi$ from games on $N$ to $\mathbb{R}^N$ that is efficient and additive and satisfies SYM and DUM is the Shapley value.

In ATLAS: `MathlibExt.GameTheory.ShapleyValue.eq_shapleyFormula_of_additive` (any such $\psi$, an arbitrary function, equals `shapleyFormula`), `MathlibExt.GameTheory.ShapleyValue.eq_average_marginal_of_additive` (the same with OR's random-order Definition 291.2), and `MathlibExt.GameTheory.ShapleyValue.shapley_additive_characterization` (existence and uniqueness) (**ATLAS**; [ShapleyValueAxioms.lean](../../../MathlibExt/GameTheory/ShapleyValueAxioms.lean)).

**OR's domain.** OR states 293.1 for values on the games it studies, which are cohesive (Definition 258.1), and $c\,u_T$ with $c < 0$ is not cohesive when $|T| \ge 2$. OR's proof therefore uses Lemma 7.4 only for $c \ge 0$ and writes $v = \sum_{\alpha_T > 0} \alpha_T u_T - \sum_{\alpha_T < 0} (-\alpha_T) u_T$; additivity applied to $v + \sum_{\alpha_T < 0} (-\alpha_T) u_T = \sum_{\alpha_T > 0} \alpha_T u_T$ then determines $\psi(v)$. Both sums of nonnegative multiples of unanimity games are superadditive, hence cohesive (Exercise 6). ATLAS proves this version as `MathlibExt.GameTheory.ShapleyValue.eq_shapleyFormula_of_additive_on_cohesive`, with the four axioms assumed only on cohesive games, additivity included, and the cohesiveness of the two sums from `MathlibExt.GameTheory.ShapleyValue.isCohesive_smul_unanimity` and `IsCohesive.add` (**ATLAS**). It is not a corollary of Theorem 7.5: a map constrained only on cohesive games is unconstrained elsewhere. On the whole vector space of games the course proof of Theorem 7.5 is shorter, because Lemma 7.4 holds for every real $c$.

**The linear characterization.** ATLAS also proves `MathlibExt.GameTheory.ShapleyValue.shapley_characterization`, which states that there is exactly one *linear* map from games to payoff vectors that is efficient (`IsEfficient`), symmetric in the permutation sense (`IsSymmetric`), and pays null players $0$ (`SatisfiesNullPlayerAxiom`); `MathlibExt.GameTheory.ShapleyValue.eq_shapleyFormula` identifies it with `shapleyFormula` (**ATLAS**). It is a linear relative of Theorem 7.5, under different hypotheses: linearity includes real homogeneity, which Theorem 7.5 does not assume, and the null-player axiom is weaker than OR's DUM. Its proof uses unanimity games and Möbius inversion, as the module docstring says; the source-fidelity note at the top of [ShapleyValue.lean](../../../MathlibExt/GameTheory/ShapleyValue.lean) explains how it adapts Shapley's 1953 theorem.

**7.6 Efficiency is indispensable.** Drop EFF and uniqueness fails once there are enough players, in two different ways depending on which dummy axiom you keep. With no players every map is the Shapley value, since $\mathbb{R}^\varnothing$ has one point.

- With OR's DUM, the *standalone rule* $\psi_i(v) = v(\{i\})$ is additive and satisfies SYM and DUM. With one player it *is* the Shapley value, since $v(\{i\}) = v(N)$; with $n \ge 2$ it is not efficient (take $u_N$), so it differs from the Shapley value.
- With the null-player axiom, the *zero rule* $\psi = 0$ is linear, symmetric, and pays null players $0$; for $n \ge 1$ it differs from the Shapley value (take $u_N$). It fails OR's DUM whenever a dummy has $v(\{i\}) \ne 0$, which is why the standalone rule is the right counterexample for Theorem 7.5.

OR Exercise 294.2 shows that SYM, DUM and ADD are also each needed.

## Exercises

1. **(a)** Compute the dividends of the majority game $[2; 1, 1, 1]$ and use Theorem 7.3 to find $\varphi$.
2. **(a)** For OR Example 294.1, $[3; 1, 1, 1, 2]$, compute all nonzero dividends and check OR's decomposition $v = u_{14} + u_{24} + u_{34} + u_{123} - u_{124} - u_{134} - u_{234}$. Recompute $\varphi_4$ from Theorem 7.3.
3. **(b)** Write the two-player game $v(\{1\}) = 3$, $v(\{2\}) = -1$, $v(N) = 2$ of Week 1 in the unanimity basis.
4. **(b)** Show that the standalone rule satisfies SYM: if $i$ and $j$ are interchangeable then $v(\{i\}) = v(\{j\})$.
5. **(c)** Prove Theorem 7.2: linear independence by a minimal coalition with a nonzero coefficient, then the dividend formula.
6. **(c)** Prove that $\sum_T c_T u_T$ with all $c_T \ge 0$ is superadditive.
7. **(c)** Prove Lemma 7.4 and Theorem 7.5, and deduce Theorem 7.3 from them and Theorem 6.4.

## Solutions

1. $\alpha_{\{i\}} = v(\{i\}) = 0$; $\alpha_{\{i,j\}} = v(\{i,j\}) - v(\{i\}) - v(\{j\}) + v(\varnothing) = 1$; $\alpha_N = v(N) - \sum_{\text{pairs}} v + \sum_i v(\{i\}) - v(\varnothing) = 1 - 3 = -2$. So $v = u_{12} + u_{13} + u_{23} - 2u_{123}$ and $\varphi_i = 2 \cdot \tfrac12 - \tfrac{2}{3} = \tfrac13$.
2. The winning coalitions are those of weight at least 3: the pairs containing 4, the triple $\{1, 2, 3\}$, all triples and $N$. Computing $\alpha_T$ for every $T$ gives $1$ for $\{1,4\}, \{2,4\}, \{3,4\}, \{1,2,3\}$, $-1$ for $\{1,2,4\}, \{1,3,4\}, \{2,3,4\}$, and $0$ otherwise (including $\alpha_N = 1 - 4 + 3 = 0$, from the four winning triples and the three winning pairs). Then $\varphi_4 = 3 \cdot \tfrac12 - 3 \cdot \tfrac13 = \tfrac12$, as in OR.
3. $\alpha_{\{1\}} = 3$, $\alpha_{\{2\}} = -1$, $\alpha_N = 2 - 3 + 1 = 0$: $v = 3u_1 - u_2$.
4. Interchangeability with $S = \varnothing$ gives $\Delta_i(\varnothing) = \Delta_j(\varnothing)$, i.e. $v(\{i\}) = v(\{j\})$.
5. Suppose $\sum_T \beta_T u_T = 0$ with some $\beta_T \ne 0$, and pick such a $T$ minimal under inclusion. Evaluate at $T$: $u_S(T) = 1$ exactly when $S \subseteq T$, and $\beta_S = 0$ for $S \subsetneq T$, so the value is $\beta_T \ne 0$, a contradiction. The space of games has dimension $2^n - 1$ (one coordinate per nonempty coalition), so the $u_T$ form a basis. For the coefficients: $\sum_{T \ne \varnothing} \alpha_T u_T(S) = \sum_{\varnothing \ne T \subseteq S} \sum_{R \subseteq T} (-1)^{|T|-|R|} v(R) = \sum_{R \subseteq S} v(R) \sum_{R \subseteq T \subseteq S} (-1)^{|T|-|R|}$, adding the $T = \varnothing$ term, which is $v(\varnothing) = 0$. The inner sum is $(1 - 1)^{|S \setminus R|}$, which is $1$ if $R = S$ and $0$ otherwise. So the sum is $v(S)$.
6. If $S \cap S' = \varnothing$, no nonempty $T$ is contained in both, so $u_T(S) + u_T(S') \le 1$, and $u_T(S \cup S') = 1$ whenever $T \subseteq S$ or $T \subseteq S'$. Hence $u_T(S) + u_T(S') \le u_T(S \cup S')$; multiply by $c_T \ge 0$ and sum.
7. Lemma 7.4: in $c\,u_T$ every $i \notin T$ has $\Delta_i(S) = 0$ and $v(\{i\}) = c\,u_T(\{i\}) = 0$ (since $T \not\subseteq \{i\}$), so DUM gives $\psi_i = 0$. Any two members of $T$ are interchangeable, so SYM gives them a common share $a$. EFF gives $|T|\, a = c\, u_T(N) = c$. Theorem 7.5: by Theorem 7.2, $v = \sum_T \alpha_T u_T$, a finite sum; additivity (applied $2^n - 2$ times) gives $\psi(v) = \sum_T \psi(\alpha_T u_T)$, and each term is forced by Lemma 7.4. The Shapley value satisfies the hypotheses (Theorem 6.4), so $\psi = \varphi$, and reading off the forced terms gives Theorem 7.3.

## Checked in Lean

[ShapleyValueAxioms.lean](../../../MathlibExtTest/GameTheory/ShapleyValueAxioms.lean) checks:

- Theorem 7.2 on the game of OR Example 294.3 (`market`, the Week 13 capstone game under other names): its dividends are $1$ at $\{1, 2\}$ and $\{1, 3\}$ and $-1$ at $N$, the empty index has coefficient $0$ and `unanimity ∅ = 0`, any expansion has these coefficients, and the unanimity games are linearly independent.
- Theorem 7.3 on the same game: the Shapley value is $(2/3, 1/6, 1/6)$.
- Lemma 7.4 with a negative coefficient: any efficient, symmetric, dummy-respecting payoff for $-2\,u_{\{1,2\}}$ on three players is $(-1, -1, 0)$.
- Theorem 7.5 at its exact type, and in random-order form.
- 7.6: the standalone rule satisfies SYM, DUM and ADD and is not efficient on two players; the zero rule violates DUM on two players.
- OR's domain: a sum of unanimity games is cohesive, $-u_N$ is not, the market game is cohesive although its dividend at $N$ is $-1$, and the cohesive form of Proposition 293.1 determines the value of the market game.
- Theorem 7.3 on the game $u_{\{1,2\}} + 2u_N - u_{\{3\}}$ of Week 11, Exercise 2: [ShapleyValueAxiomBridges.lean](../../../MathlibExtTest/GameTheory/ShapleyValueAxiomBridges.lean) checks its dividends, $\varphi_1 = 1/2 + 2/3 = 7/6$ and $\varphi_3 = 2/3 - 1 = -1/3$, and that summing every dividend over its size over *all* coalitions gives $1/6$, not a player's payoff.
- Exercise 6: [UnanimitySuperadditive.lean](../../../MathlibExt/GameTheory/UnanimitySuperadditive.lean) proves that each unanimity game is superadditive (`MathlibExt.GameTheory.ShapleyValue.isSuperadditive_unanimity`), that nonnegative combinations are (`MathlibExt.GameTheory.ShapleyValue.isSuperadditive_sum_smul_unanimity`), and that they are cohesive (`MathlibExt.GameTheory.ShapleyValue.isCohesive_sum_smul_unanimity`).
- Exercises 1–4 have written solutions only.

## Boundary mistakes

- **Including $T = \varnothing$ in the basis.** $u_\varnothing(\varnothing) = 1$ breaks normalization; the basis has $2^n - 1$ elements.
- **Assuming dividends are nonnegative.** $[2; 1, 1, 1]$ has $\alpha_N = -2$, OR Example 294.1 has three dividends equal to $-1$.
- **Invoking homogeneity.** Additivity on the real vector space of games gives $\psi(r v) = r\, \psi(v)$ for every rational $r$ (from $\psi(0) = 0$, $\psi(-v) = -\psi(v)$ and $m\, \psi(v/m) = \psi(v)$), but not for irrational $r$ without a further hypothesis such as continuity. Lemma 7.4 avoids needing any homogeneity.
- **Citing the linear characterization for OR's theorem.** `shapley_characterization` assumes linearity and the null-player axiom; it is a corollary-shaped statement, not OR 293.1.
- **Dropping efficiency.** The standalone rule (with OR's DUM) differs from the Shapley value when $n \ge 2$, and the zero rule (with the null-player axiom) when $n \ge 1$; with fewer players each coincides with it.

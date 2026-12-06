# Graduate combinatorial auctions

Three bidders and two goods. $A$ gets value 5 from any bundle containing $a$ and zero otherwise; $B$ gets 5 from any bundle containing $b$ and zero otherwise; $C$ gets 8 from the pair and zero from every other bundle. Item prices $(4,4)$ clear this market and charge $A$ and $B$ 4 each. The Vickrey–Clarke–Groves mechanism, run on the same reports, charges $(3,3,0)$. Neither number is wrong: one is a price that supports an allocation, the other is the harm a bidder does to everyone else. This fourteen-week course builds the theory needed to say exactly what each object is, when it exists, and what it costs to compute or communicate. It covers bundle demand and the valuation hierarchy with separating examples, the configuration linear program and both welfare theorems, market-clearing prices under gross substitutes, the bundle form of VCG, the single-minded approximation boundary, and a dated reading on truthful mechanisms with limited communication.

Graded exercises with worked solutions are in the [companion problem set](combinatorial-auctions-graduate-exercises.md). Every week ends with a *boundary model*: a small market in which one hypothesis of the week's theorem is dropped and the conclusion fails.

**Prerequisites.** Finite combinatorics (sums over finite sets, induction on cardinality), linear-programming duality with complementary slackness, compactness of closed bounded subsets of $\mathbb{R}^m$, and dominant-strategy mechanism design at the level of the [Vickrey auction](../../blueprint/roadmap/GameTheory/mechanism-design/vickrey-clarke-groves-mechanisms/README.md). Diagnostic, before week 1: (1) write the dual of $\max\{c^\top x : Ax\le b,\ x\ge 0\}$ and prove weak duality; (2) prove that truthful bidding is weakly dominant in a second-price auction; (3) show that a sequence in $[0,1]^2$ whose terms carry labels from a finite set has a subsequence with one label whose points converge. Students who need more than an hour on (1) should review LP duality before week 7.

**Reading.** Public versions only; section and theorem locators refer to these versions.

- [A] L. Blumrosen and N. Nisan, "Combinatorial Auctions", chapter 11 of N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge University Press, 2007; chapter 9 (N. Nisan, "Introduction to Mechanism Design (for Computer Scientists)") for VCG. [Public PDF of the book](https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf).
- [L] B. Lehmann, D. Lehmann and N. Nisan, "Combinatorial auctions with decreasing marginal utilities", *Games and Economic Behavior* 55 (2006), 270–296, [doi:10.1016/j.geb.2005.02.006](https://doi.org/10.1016/j.geb.2005.02.006). Theorem and example numbers refer to the author version [arXiv:cs/0202015v2](https://arxiv.org/abs/cs/0202015v2).
- [G] F. Gul and E. Stacchetti, "Walrasian Equilibrium with Gross Substitutes", *Journal of Economic Theory* 87 (1999), 95–124, §3, [author copy](https://www.cs.huji.ac.il/w~noam/econcs/2002/gs.pdf); existence goes back to A. S. Kelso and V. P. Crawford, "Job Matching, Coalition Formation, and Gross Substitutes", *Econometrica* 50 (1982), Theorem 3.
- [R] T. Roughgarden, CS364A *Algorithmic Game Theory*, Stanford, Fall 2013, Lecture 7 §2 and Lecture 8 §§1–2, [course page](https://timroughgarden.org/f13/f13.html).
- [LOS] D. Lehmann, L. I. O'Callaghan and Y. Shoham, "Truth revelation in approximately efficient combinatorial auctions", *Journal of the ACM* 49 (2002), 577–602, [doi:10.1145/585265.585266](https://doi.org/10.1145/585265.585266), Theorems 7.2, 9.6 and 10.2.
- [RTWZ] S. Ron, C. Thomas, S. M. Weinberg and Q. Zhang, "Communication Separations for Truthful Auctions: Breaking the Two-Player Barrier", [arXiv:2409.08241v1](https://arxiv.org/abs/2409.08241v1) (12 September 2024), for the frontier reading only.

## Lean companion

Each week names the Atlas declarations that carry its definitions and results, with the abbreviations `CA` = `MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction`, `VCG` = `MathlibExt.GameTheory.MechanismDesign.VCG` and `LP` = `MathlibExt.Analysis.Convex.LPDuality`. The declaration index below gives the modules and theorem names used in the course. A roadmap page states a result precisely; it is not a proof, and neither is a week title. The course builds on these modules:

| Module | Declarations |
|---|---|
| [CombinatorialAuctionDemand](../../MathlibExt/GameTheory/MechanismDesign/CombinatorialAuctionDemand.lean) | `CA.demand`, `CA.demand_nonempty`, `CA.IsGrossSubstitutes`, `CA.IsWalrasian.mem_demand`, `CA.mem_demand_sum_iff`, `CA.isGrossSubstitutes_sum` |
| [CombinatorialAuctionLP](../../MathlibExt/GameTheory/MechanismDesign/CombinatorialAuctionLP.lean) | `CA.configurationLP`, `CA.mem_primalFeasible_iff`, `CA.primalObjective_eq_welfare`, `CA.mem_dualFeasible_iff`, `CA.dualObjective_eq`, `CA.IsWalrasian` |
| [VCG](../../MathlibExt/GameTheory/MechanismDesign/VCG.lean) | `VCG.welfare`, `VCG.othersWelfare`, `VCG.welfare_eq`, `VCG.othersWelfare_update`, `VCG.IsIncentiveCompatible`, `VCG.grovesPayment`, `VCG.isIncentiveCompatible_groves`, `VCG.clarkePivot`, `VCG.isIncentiveCompatible_clarke`, `VCG.clarkePayment_nonneg`, `VCG.clarke_utility_nonneg` |

**Conventions used throughout.** Goods $M$ and bidders $I$ are finite and may be empty. There is one copy of each good, no endowments and no reserve prices, and goods may stay unallocated. A valuation is any function $v$ from finite subsets of $M$ to $\mathbb{R}$; *normalized* means $v(\emptyset)=0$ and *free disposal* means $v$ is monotone for inclusion. A bundle's item price is $p(S)=\sum_{j\in S}p_j$, and utility is quasi-linear, $v(S)-p(S)$. A feasible allocation $A$ gives bidder $i$ the bundle $A_i$, with the bundles pairwise disjoint; it need not cover $M$. Equilibrium prices are nonnegative and unallocated goods have price zero, with no other normalization of prices. Demand is a set of bundles, never a chosen one. Keep four things apart that are easy to blur: integer-valued valuations, an integral allocation, an LP that has an integral optimal solution, and an LP all of whose vertices are integral.

In numerical examples that list bundle values, every bundle not covered by a listed value or rule has value zero unless stated otherwise. This convention fills in example tables; it is not a normalization or sign assumption on general valuations.

## Course sequence

### Week 1. Bundles and free disposal

**Learning objective.** Distinguish normalization from free disposal, tabulate a coverage valuation, and derive nonnegativity from the two assumptions.

*Prerequisites:* the diagnostic. *Reading:* [A] Definitions 11.1–11.2.

A valuation assigns a number to every bundle, so with $m$ goods it is a table of $2^m$ numbers; no structure is assumed until we name it. Two hypotheses carry most of the course's weight. Normalization fixes the outside option: $v(\emptyset)=0$. Free disposal says that more goods never hurt: $S\subseteq T$ implies $v(S)\le v(T)$. Together they give $0=v(\emptyset)\le v(S)$ for every $S$. Nonnegativity is therefore a theorem, not an axiom, and each later use of it should be traced to one of the two hypotheses. Coverage valuations are the standard monotone example: each good covers a set of elements and $v(S)$ counts the union of what $S$ covers.

The degenerate markets matter. With no goods, the only bundle is $\emptyset$ and a normalized valuation is identically zero. With no bidders, every welfare sum is the empty sum $0$.

*Lean.* No new definitions are needed: bundles are Mathlib `Finset M`, free disposal is Mathlib `Monotone` on the inclusion order, and normalization is the equation `v ∅ = 0`. The derivation of $0\le v(S)$ is one application of monotonicity to `∅ ⊆ S`.

*Worked example.* Goods $a,b,c$ cover $\{1,2\}$, $\{2,3\}$ and $\{3\}$. Then $v(\{a,b\})=v(\{a,c\})=v(\{a,b,c\})=3$ and $v(\{b,c\})=2$.

*Boundary model.* The valuation with $v(\emptyset)=0$ and $v(\{a\})=-1$ on one good is normalized and not monotone, and nonnegativity fails. The constant valuation $-1$ is monotone and not normalized, and it fails too. Neither hypothesis can be dropped. *Exercises 1.1–1.3.*

### Week 2. Price-taking, demand and queries

**Learning objective.** Compute the entire demand correspondence including ties, then simulate one demand answer by enumerating an explicit value table.

*Prerequisites:* week 1. *Reading:* [A] Definition 11.11 and §11.5.1; [R] Lecture 8 §1.

At item prices $p$, a price-taking bidder picks a bundle that maximizes $v(S)-p(S)$. The demand $D(v,p)$ is the set of *all* such maximizers. It is nonempty because there are finitely many bundles, and it can be computed exactly from the $2^m$ table entries by enumeration. When several bundles tie, an oracle may return any maximizer. A guarantee about its answer must hold for every such choice. An existence theorem can instead name a property of *some* maximizer: an arbitrary oracle answer need not witness it.

Two query models recur. A *value query* asks for the number $v(S)$. A *demand query* asks for some bundle in $D(v,p)$: it returns a bundle, not a surplus, and not $v$ of anything. A proof that reads the objective off a demand answer has used information the oracle never gave. Prices come in two kinds as well. Item prices are anonymous and additive. *Personalized bundle prices* $P_i(S)$ may differ across bidders and need not add up, so they can price a complement premium directly.

*Lean.* `CA.demand v p` is the set of $S$ with $v(T)-\sum_{j\in T}p_j \le v(S)-\sum_{j\in S}p_j$ for every $T$, for arbitrary real $v$ and $p$; `CA.demand_nonempty` proves nonemptiness for any finite set of goods, including none; `CA.queryTable_argmax` (module `CombinatorialAuctionQueries`) is the exact enumeration over an explicit table.

*Worked example.* One good with $v(\emptyset)=0$ and $v(\{a\})=2$ at price $2$: both bundles have surplus $0$, so $D=\{\emptyset,\{a\}\}$ and both answers are correct.

*Boundary model.* Additive valuations with weight $2$ and with weight $3$ both answer $\{a\}$ at price $1$, so one demand answer cannot reveal the value. Adding a constant to $v$ changes no demand set at any price. *Exercises 2.1–2.3.*

### Week 3. Additive and unit-demand valuations

**Learning objective.** Characterize additive demand by net margins and give a substitutable valuation that is not additive.

*Prerequisites:* week 2. *Reading:* [A] Definitions 11.17 and 11.28 and the discussion after them; [L] §§3–4.

*Gross substitutes* (GS) is the condition that makes item prices work. It says that raising some prices never destroys demand for the goods whose prices did not move. Precisely: for all nonnegative $p\le q$ and every $S\in D(v,p)$ there is some $T\in D(v,q)$ with $\{j\in S : p_j=q_j\}\subseteq T$. Read the quantifiers carefully: *every* old maximizer, *some* new maximizer. The stronger statement "every new maximizer keeps the unchanged goods" is false already at $q=p$ whenever demand has a tie.

For an additive valuation $v(S)=\sum_{j\in S}w_j$ the demand is explicit: a demanded bundle contains every good with $w_j>p_j$, excludes every good with $w_j<p_j$, and may go either way on goods with $w_j=p_j$. To prove GS, choose at the new prices the bundle of all goods with $q_j\le w_j$. An unchanged good that was demanded had $p_j\le w_j$, hence $q_j=p_j\le w_j$, so it is kept even when its margin is zero.

The two-good unit-demand valuation $v(S)=1$ for every nonempty $S$ is GS but not additive: $v(\{a,b\})=1\ne 2$. GS is a property of the demand correspondence, not the identity $v(S)=\sum_{j\in S}v(\{j\})$. Its proof uses $p\ge 0$ at one step (Exercise 3.2).

*Lean.* `CA.IsGrossSubstitutes` is the definition above (nonnegative old prices); `CA.mem_demand_sum_iff` characterizes additive demand with no sign hypotheses; `CA.isGrossSubstitutes_sum` proves additive valuations GS. See Exercise 3.2 for a proof of the strict inclusion.

*Worked example (tie probe).* Unit-demand, $p=(0,0)$: $D=\{\{a\},\{b\},\{a,b\}\}$. Raise $p_b$ to $1/2$: $D=\{\{a\}\}$. From the old maximizer $\{a,b\}$, the unchanged good $a$ is kept. From the old $\{b\}$ nothing is required, since $b$'s price moved.

*Boundary model.* At $q=p=(0,0)$ the old maximizer $\{a,b\}$ keeps both goods unchanged; $\{a,b\}\in D(q)$ satisfies GS, but $\{a\}\in D(q)$ drops $b$. So a proof that applies GS to whatever bundle an oracle returns, instead of to an existential witness, is wrong. *Exercises 3.1–3.3.*

### Week 4. Gross substitutes implies submodularity

**Learning objective.** Turn a price increase into a diminishing-returns inequality and exhibit a budget-capped valuation that separates the two classes.

*Prerequisites:* week 3. *Reading:* Gul and Stacchetti [G] for the implication from gross substitutes to submodularity; [A] Exercise 11.6 and [L] Theorem 6, item 2, and Example 2.

A valuation has *diminishing marginal values* if $v(T\cup\{j\})-v(T)\le v(S\cup\{j\})-v(S)$ whenever $S\subseteq T$ and $j\notin T$. The technique to prove that a monotone GS valuation has this property is *isolation by prices*: price the goods of $S$ at zero, price every good outside $S\cup\{a,b\}$ above $v(M)-v(\emptyset)$ so that no maximizer contains it, and use the two remaining prices as dials.

Suppose, for a contradiction, that $a$'s marginal value at $S\cup\{b\}$ exceeds its marginal value at $S$: $\Delta_a=v(S+a+b)-v(S+b) > \delta_a=v(S+a)-v(S)$. Set $p_b=0$ and pick $p_a$ strictly between $\delta_a$ and $\Delta_a$. Then $S+a+b$ is demanded. Now raise only $p_b$, to the prohibitive level. GS, applied to the old maximizer $S+a+b$, gives *some* new maximizer $T$ containing $a$; it avoids every prohibitive good, so $T\subseteq S+a$, and its surplus is at most $v(S+a)-p_a<v(S)$, the surplus of $S$. That contradicts $T$ being a maximizer. The proof chooses the old maximizer and never chooses the new one; that is exactly the freedom the GS quantifiers allow.

The pairwise inequality $v(S+a+b)+v(S)\le v(S+a)+v(S+b)$ extends to all $S\subseteq T$ by adding the goods of $T\setminus S$ one at a time, and then to the lattice form $v(X\cup Y)+v(X\cap Y)\le v(X)+v(Y)$ by telescoping over $Y\setminus X$.

*Lean.* `CA.IsGrossSubstitutes.diminishing_marginal`. For the lattice form, CSLib's `Cslib.Algorithms.Lean.MaxNTimesCoverage.IsSubmodular` is the diminishing-returns definition and `Cslib.Algorithms.Lean.Submodularity.isSubmodular_iff_union_inter_le_and_marginal_sum` relates it to the union–intersection inequality.

*Worked example and boundary model.* The budget-additive valuation $v(S)=\min(4,\,2[a\in S]+2[b\in S]+4[c\in S])$ is submodular. At $p=(0,1,2)$ its unique demanded bundle is $\{a,b\}$, with surplus $3$. Raise $p_a$ to $2$: the unique demanded bundle is $\{c\}$. Good $b$ kept its price and was dropped, so $v$ is not GS. Submodularity does not imply GS. *Exercises 4.1–4.3.*

### Week 5. Submodular, XOS, subadditive

**Learning objective.** Construct a supporting additive clause and distinguish lattice submodularity, XOS and subadditivity on three goods.

*Prerequisites:* week 4. *Reading:* [L] Theorems 4 and 6, Examples 3–4.

A valuation is *XOS* if it is the maximum of a finite nonempty family of nonnegative additive clauses, $v(S)=\max_k\sum_{j\in S}w_k(j)$. An equivalent and often more useful form: for every bundle $S$ there is a nonnegative additive *supporting clause* $a_S$ with $a_S(S)=v(S)$ and $a_S(T)\le v(T)$ for all $T$. The two forms are equivalent because the supporting clauses form a finite family whose maximum is $v$, and conversely the maximizing clause at $S$ supports $v$ at $S$.

*Submodular implies XOS.* List the goods of $S$ first, as $s_1,\dots,s_k$, then the rest. Give $s_i$ the weight $v(\{s_1,\dots,s_i\})-v(\{s_1,\dots,s_{i-1}\})$ and every other good weight $0$. Monotonicity makes the weights nonnegative, telescoping gives $a(S)=v(S)$ (here $v(\emptyset)=0$ is used), and diminishing marginal values give $a(T)\le v(T\cap S)\le v(T)$.

*XOS implies subadditive.* Take the supporting clause $a$ at $S\cup T$: $v(S\cup T)=a(S\cup T)\le a(S)+a(T)\le v(S)+v(T)$. The middle step counts $S\cap T$ twice and uses nonnegative weights.

Both inclusions are strict. On three goods, write a symmetric valuation as the vector $(v_0,v_1,v_2,v_3)$ of values by cardinality.

*Lean.* `CA.IsXOS`, `CA.isXOS_iff_eq_sup'` (the two forms agree), `CA.isXOS_of_diminishing_marginal` and `CA.IsXOS.subadditive`. Exercises 5.1 and 5.3 reconstruct the separating witnesses.

*Worked example.* $(0,2,2,3)$ is the maximum of three clauses that each put weight $2$ on one good and the all-ones clause, so it is XOS. Its marginal values rise from $0$ (second good) to $1$ (third good), so it is not submodular.

*Boundary model.* $(0,2,3,5)$ is monotone and subadditive. A supporting clause at the grand bundle would need $a(M)=5$ and $a(P)\le 3$ for each of the three pairs $P$; summing the pair constraints gives $2a(M)\le 9$, a contradiction. So it is not XOS. *Exercises 5.1–5.3.*

### Week 6. Winner determination

**Learning objective.** Construct an optimal disjoint allocation, including when goods are discarded, and count the feasible outcomes.

*Prerequisites:* week 1. *Reading:* [A] Definitions 11.2 and 11.4; [R] Lecture 7 §2.

The winner-determination problem maximizes $\sum_i v_i(A_i)$ over feasible allocations. With finitely many goods and bidders there are finitely many allocations, and the empty allocation is always feasible, so an actual maximizer exists. No premise about an efficient algorithm is needed for existence, and none should be smuggled in as a hypothesis. Feasibility is disjointness: an allocation that gives good $a$ to two bidders is not a weaker solution, it is not a solution.

To reuse VCG, turn the bundle market into an outcome market. The alternatives are the feasible allocations, and bidder $i$'s valuation of an alternative $A$ is $v_i(A_i)$. Then `VCG.welfare` of $A$ is exactly $\sum_i v_i(A_i)$.

*Lean.* `CA.allocate_isOptimal` gives the maximizer.

*Worked example.* Bidders value only good $a$, at $3$ and $2$: the optimum is $3$. If they want different goods, $a$ at $3$ and $b$ at $2$, the optimum is $5$ and both are served.

*Boundary model.* A solver that forgets disjointness reports $5$ in the first market by giving $a$ to both bidders. With no bidders, the unique allocation has welfare $0$; with no goods, every bidder gets $\emptyset$ and welfare is $\sum_i v_i(\emptyset)$. *Exercises 6.1–6.3.*

### Week 7. The configuration LP, its dual and a separation test

**Learning objective.** Write the configuration primal and dual, certify feasibility, and test all bundle constraints of a bidder with one demand query and one value lookup.

*Prerequisites:* weeks 2 and 6, LP duality. *Reading:* [A] §11.3.1, equations (11.3)–(11.9), and §11.5.2.

The *configuration LP* has a variable $x_{i,S}\ge 0$ for each bidder and bundle, maximizes $\sum_{i,S}x_{i,S}v_i(S)$, and imposes $\sum_S x_{i,S}\le 1$ for each bidder and $\sum_i\sum_{S\ni j}x_{i,S}\le 1$ for each good. Its dual has a surplus upper bound $u_i\ge 0$ for each bidder and a price $p_j\ge 0$ for each good, minimizes $\sum_i u_i+\sum_j p_j$, and requires $v_i(S)-p(S)\le u_i$ for every $i$ and $S$. A feasible $u_i$ can exceed the surplus the bidder actually obtains at those prices.

The indicator of a feasible allocation, $x_{i,S}=[S=A_i]$, is primal feasible (disjointness gives the item constraints) and its objective is the welfare of $A$. Weak duality is three inequalities: $x\,v\le x(u+p)$ termwise, then the bidder and item constraints with $u,p\ge 0$. Strong duality comes from the general theorem after reindexing: columns by $I\times\mathcal{P}(M)$ and rows by $I\oplus M$.

The dual has one constraint per bidder and bundle, exponentially many. First check $u,p\ge 0$. For each bidder $i$, ask for a demanded bundle $D_i$ at $p$, then ask for its value $v_i(D_i)$ or read that entry in the valuation table. If $v_i(D_i)-p(D_i)>u_i$, the constraint for $(i,D_i)$ is violated. Otherwise every bundle constraint for $i$ holds, because every maximizer has that same surplus. The demand answer alone cannot decide: at price $1$, the normalized one-good bidders of Exercise 2.3(i) both demand the good, but their surpluses $1$ and $2$ fall on opposite sides of $u_i=3/2$. This is the separation step behind the ellipsoid-method discussion in [A] §11.5.2; the course does not formalize the ellipsoid method.

*Lean.* `CA.configurationLP` with `CA.mem_primalFeasible_iff`, `CA.primalObjective_eq_welfare`, `CA.mem_dualFeasible_iff` and `CA.dualObjective_eq`; `CA.dualFeasible_iff_of_mem_demand` (module `CombinatorialAuctionQueries`) gives the equivalence once the returned bundle’s value is known. The general theorem `LP.strong_linear_programming_duality` is stated on `Fin m × Fin n` and needs the reindexing above.

*Worked example.* In the opening market, $u=(1,1,0)$ and $p=(4,4)$ are dual feasible with objective $10$, the welfare of giving $a$ to $A$ and $b$ to $B$. Equal objectives certify that both are optimal.

*Boundary model.* One bidder, no goods, $v(\emptyset)=-1$. The integral allocation must give the bidder $\emptyset$ and has welfare $-1$, but $x=0$ is primal feasible with objective $0$, and the dual sets $u=0$ although the bidder's best surplus is $-1$. At fixed prices, the *smallest* feasible $u_i$ is the larger of zero and the maximum surplus. A larger $u_i$ is still feasible. *Exercises 7.1–7.3.*

### Week 8. The first and second welfare theorems

**Learning objective.** Derive both welfare theorems and identify exactly when an integral optimum supports item prices.

*Prerequisites:* week 7. *Reading:* [A] Theorems 11.13 and 11.15, and Corollary 11.16.

A *Walrasian equilibrium* is a feasible allocation $A$ with nonnegative prices $p$ such that each $A_i$ is demanded at $p$ and every unallocated good has price zero.

*First welfare theorem.* At a Walrasian equilibrium, $A$ maximizes welfare over all feasible allocations. For any feasible $B$, sum the demand inequalities $v_i(B_i)-p(B_i)\le v_i(A_i)-p(A_i)$. Disjointness and zero prices on unallocated goods give $\sum_i p(A_i)=\sum_j p_j\ge\sum_i p(B_i)$. If moreover $v_i(\emptyset)\ge 0$ for all $i$, then $A$ also beats every *fractional* feasible $x$: the equilibrium utilities $u_i=v_i(A_i)-p(A_i)$ are at least $v_i(\emptyset)\ge 0$, so scaling the demand inequality by $x_{i,S}$ and summing stays below $\sum_iu_i+\sum_jp_j$, which equals the welfare of $A$.

*Second welfare theorem.* If the indicator of $A$ is optimal for the full LP, take an optimal dual $(u,p)$ with equal objective. Then $W(A)\le\sum_i(u_i+p(A_i))\le\sum_iu_i+\sum_jp_j=W(A)$, so both inequalities are equalities. The first equality says each $A_i$ attains $u_i$, which is demand. The second says the allocated goods carry all of the price mass, so unallocated goods have price zero. This is complementary slackness, used rather than assumed.

*Characterization.* Under $v_i(\emptyset)\ge 0$, a Walrasian equilibrium exists iff the LP has an optimal solution with all coordinates in $\{0,1\}$. A $0/1$ optimum may leave some bidder's row empty; assign that bidder $\emptyset$, which keeps optimality because $v_i(\emptyset)\ge 0$. Note what is proved: existence of an equilibrium is equivalent to an integral optimum. It is not the weaker statement that a supplied optimal dual happens to give prices.

*Lean.* `CA.IsWalrasian`; `CA.exists_isWalrasian_iff_exists_isIntegral_isPrimalOptimal` (module `CombinatorialAuctionWelfare`) is the characterization. Roadmap pages: [first welfare theorem](../../blueprint/roadmap/GameTheory/mechanism-design/combinatorial-auctions/first-welfare-theorem-for-combinatorial-auctions.md), [second welfare theorem](../../blueprint/roadmap/GameTheory/mechanism-design/combinatorial-auctions/second-welfare-theorem-for-combinatorial-auctions.md), [existence iff integral optimum](../../blueprint/roadmap/GameTheory/mechanism-design/combinatorial-auctions/a-walrasian-equilibrium-exists-iff-the-lp-relaxation-has-an-integral-optimum.md).

*Boundary model.* One bidder, no goods, $v(\emptyset)=-1$: $(\emptyset,\cdot)$ is a Walrasian equilibrium with welfare $-1$, and the fractional $x=0$ has objective $0$. The integral half of the first welfare theorem survives; the fractional half needs $v_i(\emptyset)\ge 0$. *Exercises 8.1–8.3.*

### Week 9. Existence of equilibrium under gross substitutes

**Learning objective.** Maintain a demanded extension during bidding, prove termination for all legal tie choices, and obtain exact prices by compactness.

*Prerequisites:* weeks 3, 4 and 8, compactness. *Reading:* [G] §3; [A] §11.7.1, Definitions 11.28–11.29, Figure 11.3, Theorem 11.30 (approximate equilibrium) and Claim 11.31 (the demand invariant).

**Theorem.** Every finite market of normalized, monotone GS valuations has a Walrasian equilibrium. The proof below does not assume that the LP optimum is integral; that would be assuming the conclusion.

*The ε-auction.* Fix $\varepsilon>0$. Start with all prices $0$ and all bidders holding $\emptyset$. Take bidders in turn. Offer bidder $i$ personalized asks: $p_j$ for goods it holds and $p_j+\varepsilon$ for the rest. If its held bundle is demanded at these asks, move on. Otherwise it takes a demanded bundle that *contains* what it holds; each newly taken good's price rises by $\varepsilon$ and the good is removed from its previous holder. Stop when a full pass changes nothing.

*Why a containing bundle exists.* At every state, each bidder's holdings are contained in some bundle it demands at its own asks. Initially this is true because holdings are empty and demand is nonempty. When a bidder takes a demanded bundle, its own asks do not change: each newly acquired good now costs the public price it was just offered. For any other bidder, start with a previously demanded bundle containing its old holdings. Its asks weakly increase, but every good it still holds keeps the same ask. GS supplies a new demanded bundle containing all those retained goods. This preserves the invariant even before a bidder's first turn or after a partial outbid; an arbitrary demand-oracle answer need not preserve it.

*Termination.* A bidder takes good $j$ at ask $p_j+\varepsilon$ only if its marginal value in the chosen bundle covers that price. By normalization and monotonicity, the marginal value is at most $v_i(M)$. Thus every public price is at most $V=\sum_i v_i(M)$, including when there are no bidders and $V=0$. Every change raises some price by $\varepsilon$, so there are at most $mV/\varepsilon$ changes.

*ε-equilibrium and its welfare error.* At termination each held bundle $H_i$ is demanded at bidder $i$'s asks: $v_i(H_i)-p(H_i)\ge v_i(T)-p(T)-\varepsilon|T\setminus H_i|$ for every $T$. A good with positive price is held by someone. For a feasible comparator $B$, summing gives $W(B)\le W(H)+\varepsilon\sum_i|B_i\setminus H_i|\le W(H)+m\varepsilon$, because the comparator bundles are disjoint. The bound in [A], Theorem 11.30, is printed as $n\varepsilon$ for $n$ bidders. One bidder shows why that cannot hold: with three goods each worth $1$ additively and $\varepsilon=2$, every initial ask is $2$. The bidder demands the empty bundle, so the auction stops at welfare $0$. Giving the bidder all three goods yields $3>n\varepsilon=2$.

*Exact equilibrium.* Run the auction with $\varepsilon_k=1/k$. Prices lie in the compact box $[0,V]^M$ and allocations in a finite set, so a subsequence has one fixed allocation $H$ and convergent prices $p^k\to p$. Pass to the limit in the ε-demand inequalities to get exact demand. Goods unallocated in $H$ have price $0$ along the subsequence, hence in the limit.

*Lean.* `CA.exists_isWalrasian_of_isGrossSubstitutes` (module `CombinatorialAuctionAscendingExistence`). Roadmap page: [Kelso–Crawford ascending auction](../../blueprint/roadmap/GameTheory/mechanism-design/combinatorial-auctions/kelso-crawford-ascending-auction-and-existence-of-walrasian-equilibria-under-gro.md). That page also mentions a route through integrality of the LP; this course does not use integrality as a hypothesis.

*Boundary model.* Two bidders value one good at $1$. The only clearing price is $1$, where each bidder demands both $\emptyset$ and the good. The tie choices (good, good) and $(\emptyset,\emptyset)$ do not clear; only the two choices that give the good to one bidder do. With values $2$ and $1$, every price in $[1,2]$ clears, so clearing prices need not be unique. With no bidders, $p=0$ clears; with no goods there is nothing to price. *Exercises 9.1–9.3.*

### Week 10. Complements break item prices

**Learning objective.** Give an integral upper bound and matching fractional primal/dual certificates, then rule out equilibrium without asserting an instance-wise converse.

*Prerequisites:* weeks 7–8. *Reading:* [A] Example 11.14.

Two goods. Bidder 1 is unit-demand with value $2$ for any nonempty bundle. Bidder 2 values only the pair, at $3$. The integral optimum is $3$ and it is unique: the pair goes to bidder 2. The fractional point giving bidder 1 half of $\{a\}$ and half of $\{b\}$ and bidder 2 half of the pair is feasible with value $7/2$, and the dual point $u=(1/2,0)$, $p=(3/2,3/2)$ certifies that $7/2$ is the LP optimum. By week 8 there is no Walrasian equilibrium. Directly: an equilibrium allocation is welfare-optimal, so bidder 2 holds the pair; bidder 1 then demands $\emptyset$ only if both prices are at least $2$, while bidder 2 demands the pair only if they sum to at most $3$.

All values here are integers and the LP optimum is not. Integer data do not make the configuration polytope integral.

*Roadmap.* The page [existence iff integral optimum](../../blueprint/roadmap/GameTheory/mechanism-design/combinatorial-auctions/a-walrasian-equilibrium-exists-iff-the-lp-relaxation-has-an-integral-optimum.md) states this counterexample. A formal check should work from the definitions, not from the characterization it illustrates.

*Boundary model.* This market fails; that is not a theorem that every non-GS market fails. The opening market (week 14) has the same complement structure, a bidder who wants only the pair, and it has clearing prices. *Exercises 10.1–10.3.*

### Week 11. VCG for bundles

**Learning objective.** Compute pivot externalities by removing a bidder and prove truthfulness and participation for the feasible bundle mechanism.

*Prerequisites:* week 6 and the [VCG roadmap](../../blueprint/roadmap/GameTheory/mechanism-design/vickrey-clarke-groves-mechanisms/README.md). *Reading:* [A] Definitions 9.16–9.20 and Theorem 9.17; [R] Lecture 7 Theorem 2.1.

The general VCG theorem is already in Lean for any finite nonempty set of alternatives and any reports, which are arbitrary functions of the alternative. The bundle version needs three bridges. First, a report about bundles, $w:\mathcal{P}(M)\to\mathbb{R}$, lifts to the outcome report $A\mapsto w(A_i)$, and replacing bidder $i$'s bundle report then replaces its lifted report. This update lemma turns the general dominant-strategy statement into one about every bundle misreport. Second, the maximizer of week 6 is the allocation rule. Third, the Clarke pivot really is "the others without $i$": emptying $i$'s bundle in any allocation keeps it feasible and leaves every other bundle unchanged, so the best welfare of the others over all allocations equals their best welfare over allocations that give $i$ nothing.

Payments are nonnegative. Individual rationality holds whenever $v_i(\emptyset)\ge 0$: compare the chosen allocation with the others' best allocation after emptying $i$'s bundle, and $i$'s utility is at least $v_i(\emptyset)$. That is weaker than the hypothesis of `VCG.clarke_utility_nonneg`, which asks every value to be nonnegative; record which one a statement uses. Under normalization a bidder who receives $\emptyset$ pays $0$: it imposes no externality.

*Lean.* `VCG.isIncentiveCompatible_clarke`, `VCG.clarkePayment_nonneg`, `VCG.clarke_utility_nonneg` and `VCG.othersWelfare_update` for general alternatives; `CA.allocate_truthful`, `CA.clarkePivot_eq_maxWelfare_others` and `CA.vcg_utility_nonneg` for bundles.

*Worked example.* In the week 10 market VCG gives the pair to bidder 2, which pays $2$, bidder 1's best value without it; bidder 1 pays $0$. VCG needs no Walrasian equilibrium.

*Boundary model.* One bidder, no goods, $v(\emptyset)=-1$: the bidder pays $0$ and has utility $-1$. Without a participation hypothesis such as $v_i(\emptyset)\ge 0$, VCG is not individually rational. *Exercises 11.1–11.3.*

### Week 12. Single-minded bidders and maximal-in-range mechanisms

**Learning objective.** Apply the single-minded approximation guarantee and distinguish fixed-range Groves truthfulness from Groves payments on greedy outcomes.

*Prerequisites:* week 11; single-parameter mechanisms ([Myerson roadmap](../../blueprint/roadmap/GameTheory/mechanism-design/myerson-s-lemma-and-revenue-equivalence/README.md)). *Reading:* [A] §11.2.3, 11.8–11.10; [LOS] Theorems 7.2, 9.6 and 10.2.

A *single-minded* bidder wants one nonempty bundle $S_i^*$ and values every superset at $v_i^*$ and everything else at $0$, where $v_i^*\ge0$; such valuations are normalized and monotone. When the requested bundle is public and fixed, the deterministic binary allocation problem is single-parameter. With payments normalized to zero for losing reports (and zero payment for a zero report), truthfulness is equivalent to monotonicity in the reported value and charging each winner its critical value. A bidder at the threshold may win or lose according to the chosen tie rule. A privately reportable bundle requires the additional bundle-monotonicity and payment conditions of [LOS]. The LOS implementation here breaks equal scores by a public priority list fixed before reports, containing each bidder once. It ranks bids by $v_i/\sqrt{|S_i|}$, accepts them in that order when disjoint from those already accepted, and charges critical values. It is truthful. For nonempty requests and nonnegative bids, the welfare guarantee is $\mathrm{OPT}\le\sqrt m\,W_{\mathrm{greedy}}$, where both welfares use the listed bidders. For $m\ge1$ this gives at least $1/\sqrt m$ of the optimum; with no goods and no bidders the undivided inequality reads $0\le0$.

A *maximal-in-range* (MIR) mechanism fixes a range $R$ of allocations before seeing reports, maximizes reported welfare over $R$, and charges Clarke payments computed over $R$. That is VCG with alternatives $R$, so the VCG theorem applies verbatim. A range that depends on the reports is not MIR, and Groves payments applied to an arbitrary approximation algorithm need not be truthful (Exercise 12.3).

*Roadmap.* [Single-minded bidders](../../blueprint/roadmap/GameTheory/mechanism-design/combinatorial-auctions/single-minded-bidders-and-combinatorial-auction-mechanisms.md), [characterization](../../blueprint/roadmap/GameTheory/mechanism-design/combinatorial-auctions/characterization-of-truthful-mechanisms-for-single-minded-bidders.md) and [LOS greedy](../../blueprint/roadmap/GameTheory/mechanism-design/combinatorial-auctions/the-los-greedy-mechanism-is-truthful-and-m-approximate.md). The linked algorithmic modules supply the general theorems; the worked example below instantiates them.

*Worked example.* Bids $(\{a\},5)$, $(\{b\},5)$, $(\{a,b\},8)$. The pair ranks first because $8/\sqrt2\approx 5.66>5$, so greedy accepts only the pair: welfare $8$ against an optimum of $10$, within the guarantee $1/\sqrt2$. The pair bidder's critical value is $5\sqrt2\approx 7.07$.

*Boundary model.* Greedy is not exact: it returns $8$ when $10$ is available. *Exercises 12.1–12.3.*

### Week 13. Unit demand, matching and ascending prices

**Learning objective.** Convert bundle welfare to matching weight and trace a profitable deviation under a fixed ascending-auction rule.

*Prerequisites:* weeks 3, 6 and 9. *Reading:* [A] Definition 11.17 and §11.7.1; [R] Lecture 8 §§1–2.

A unit-demand valuation is $v_i(S)=\max_{j\in S}w_{ij}$ with $v_i(\emptyset)=0$ and $w\ge 0$. Keeping one best good from each nonempty bundle turns any feasible allocation into a matching of bidders to goods with the same welfare, and a matching is an allocation of singletons. So winner determination is maximum-weight bipartite matching. Zero weights and empty demanded bundles are allowed throughout. Unit-demand valuations are GS (Exercise 13.2), so the week 9 auction applies.

*Worked example (trace).* Bidder 1 has weights $a:4$, $b:3$; bidder 2 has $a:4$, $b:1$. Run the week 9 auction with $\varepsilon=1$:

| Turn | Bidder | Holds | Asks $(a,b)$ | Demand | Takes | Prices after |
|---|---|---|---|---|---|---|
| 1 | 1 | $\emptyset$ | $(1,1)$ | $\{a\}$ | $a$ | $(1,0)$ |
| 2 | 2 | $\emptyset$ | $(2,1)$ | $\{a\}$ | $a$, from bidder 1 | $(2,0)$ |
| 3 | 1 | $\emptyset$ | $(3,1)$ | $\{b\}$ | $b$ | $(2,1)$ |
| 4 | 2 | $\{a\}$ | $(2,2)$ | $\{a\}$ | nothing | $(2,1)$ |
| 5 | 1 | $\{b\}$ | $(3,1)$ | $\{b\}$ | nothing | $(2,1)$ |

The auction ends with bidder 1 on $b$ and bidder 2 on $a$, welfare $7$, which is optimal. The final prices $(2,1)$ are also exact clearing prices, but not the smallest: $(1,0)$ clears as well.

*Boundary model.* Two features fail. First, a joint shift of all prices is not a harmless normalization, because the outside option $\emptyset$ has price zero: a bidder with value $1$ for one good demands it at price $0$ and not at price $2$. Second, straightforward bidding in an ascending item auction is not a dominant strategy. Take the values of [A] Example 11.32: bidder 1 is additive with $5$ per good and bidder 2 is unit-demand with value $4$. Run the week 9 auction with $\varepsilon=1/2$ under a fixed schedule: bidder 1 moves whenever its held bundle is not demanded; otherwise bidder 2 moves if its held bundle is not demanded. A mover picks among demanded bundles strictly containing its holding in the order $\{a,b\}$, $\{a\}$, $\{b\}$. Bidding straightforwardly, bidder 1 wins both goods after $13$ bids at prices $(7/2,7/2)$, utility $10-7=3$. Bidding as if it valued only good $a$ (at $5$), it wins $a$ after two bids at price $1/2$, true utility $9/2$. These are the prices of this particular ticked run, not prices printed in [A]. *Lean:* `truthful_not_dominant` (module `CombinatorialAuctionPriceExercises`). *Exercises 13.1–13.3.*

### Week 14. Capstone: one market, two kinds of prices

**Learning objective.** Derive the optimal allocation, the entire supporting-price region and the Clarke transfers for the same market.

*Prerequisites:* all earlier weeks. Work the [capstone lab](#lab-one-market-two-kinds-of-prices) and the [frontier reading](#frontier-reading-dated-4-december-2026).

## Lab: one market, two kinds of prices

Goods $M=\{a,b\}$. For every bundle $S\subseteq M$, let $v_A(S)=5\,\mathbf{1}_{a\in S}$, $v_B(S)=5\,\mathbf{1}_{b\in S}$ and $v_C(S)=8\,\mathbf{1}_{S=M}$. Each indicator is one when its condition holds and zero otherwise. Thus $A$ values $\{b\}$ at zero, not 5, and all three value $\emptyset$ at zero.

1. **Welfare.** Enumerate the sixteen feasible allocations (each good goes to one of three bidders or stays unsold). The unique optimum gives $a$ to $A$ and $b$ to $B$, with welfare $10$; giving the pair to $C$ yields $8$.
2. **Equilibrium.** At $p=(4,4)$ the optimum is Walrasian. $A$'s surpluses are $1$ for $\{a\}$, $0$ for $\emptyset$ and negative otherwise. $C$'s are $0$ for both $\emptyset$ and the pair, so $C$'s demand contains both, and $C$ holding $\emptyset$ is consistent. The Walrasian prices for this allocation are exactly $p_a+p_b\ge 8$ with $p_a,p_b\le 5$. Both $(3,5)$ and $(5,3)$ are minimal, so there is no least price vector.
3. **C is not GS.** From $p=(4,4)$ raise $p_b$ to $5$. The old maximizer is the pair, and $a$ kept its price, but $C$'s only demanded bundle is now $\emptyset$. Equilibrium exists anyway: GS is sufficient, not necessary. LP check: $u=(1,1,0)$, $p=(4,4)$ is dual feasible with objective $10$.
4. **VCG.** Clarke payments are $8-5=3$ for $A$, $8-5=3$ for $B$, and $10-10=0$ for $C$.
5. **The comparison.** VCG revenue is $6$ and equilibrium revenue at $(4,4)$ is $8$. The VCG charges $(3,3)$ are not item prices for this allocation, since $3+3<8$ and $C$ would demand the pair. Externality payments and market-clearing prices measure different things, and the lab report must say which a claim concerns.

*Lean.* The test module `MathlibExtTest/GameTheory/MechanismDesign/CombinatorialAuctionCapstone.lean` proves `welfare_opt`, `isWalrasian_opt`, `not_isGrossSubstitutes_pair` and `vcgPayments`. Compare its statements with your computations; each is proved from the module definitions, not from a general theorem it illustrates.

## Frontier reading (dated 4 December 2026)

**Question.** Does there exist a constant $c>0$ and a polynomial $P$ such that for every $n\ge1$ and $m\ge0$, one deterministic, dominant-strategy truthful bundle mechanism guarantees welfare at least $c\,\mathrm{OPT}$ for every profile of normalized, monotone, subadditive valuations, and admits the bit implementation below?

**A precise model.** Fix the class before arguing about it. In this precision-uniform question, the same direct mechanism is fixed before precision is chosen; DSIC compares true quasi-linear utility against every unilateral misreport on its valuation domain. At every public precision $k\ge0$, every bundle value in the communication test lies in $V_k=\{a/2^k: a=0,\ldots,2^{2k}\}$. For each $k$ there must be a deterministic protocol implementing that mechanism on this restricted input class in at most $P(n,m,k)$ communicated bits; local computation is uncharged. The maps of reports to allocations and transfers must agree across precisions. In the protocol, each leaf names an allocation *and* the payments, so the price is fixed at the same leaf as the outcome. Communication counts every bit, and a demand or value query is not free: answering one costs the bits it takes to send. Sending every bidder’s explicit table costs $O(n2^m(k+1))$ bits and permits exact welfare maximization and pivot payments. That length is not a lower bound: compressed protocols can be far shorter, as an additive valuation needs only $m$ numbers. Lower bounds must be proved for every protocol.

**What is known, as stated in [RTWZ] v1 (the paper’s communication model, not an asserted equivalence of incentive notions).**

- *Two bidders.* Selling all goods as one item by a second-price auction is truthful, needs little communication, and achieves half the optimum. The reason is elementary: $v_1(S_1)+v_2(S_2)\le v_1(M)+v_2(M)\le 2\max_iv_i(M)$ by monotonicity. [RTWZ] cites Ezra, Feldman, Neyman, Talgam-Cohen and Weinberg (FOCS 2019) for $1/2$ being optimal for two subadditive bidders even without truthfulness, so for two bidders there is no gap.
- *Three bidders, a mixed class.* For three bidders whose valuations each belong to $\mathrm{SubAdd}\cup\mathrm{SingleM}$, [RTWZ, Theorem 4.1] proves that a deterministic truthful mechanism guaranteeing a welfare fraction of $(\sqrt{3}-1)/2+12/\log m$ needs $\exp(\Omega(\sqrt{m}/\log m))$ bits. A non-truthful polynomial-communication protocol guarantees $1/2$, whereas selling the grand bundle already guarantees $1/3$ truthfully. This lower bound is not for three purely subadditive bidders. The paper’s truthful protocol implements the rule in ex-post Nash equilibrium; the course does not identify that implementation notion with dominant strategies in the protocol.
- *Two bidders, XOS or single-minded.* For two bidders in $\mathrm{XOS}\cup\mathrm{SingleM}$, a welfare fraction of $(\sqrt{5}-1)/2+3m^{-1/3}$ needs $\exp(\Omega(m^{1/3}))$ bits in the deterministic truthful model ([RTWZ, Theorem 5.1]). The constants near $0.366$ and $0.618$ are limiting thresholds in these two theorems, not exact finite-market bounds. For two XOS bidders, the earlier separation of truthful and non-truthful protocols is discussed in [RTWZ, §1].
- *Upper bounds.* The best deterministic truthful polynomial-communication mechanisms cited by [RTWZ] reach only $\Omega(\sqrt{\ln m/m})$ for subadditive, XOS and submodular valuations. [RTWZ] calls it a major open problem whether deterministic truthful mechanisms with polynomial communication can beat an approximation factor of order $\sqrt m$, up to logarithmic factors.

**Status.** [RTWZ] v1 leaves the pure subadditive question open, and a public literature search on 4 December 2026 found no later result settling it. A search is not a survey: before calling the question open in a lecture or paper, check newer versions of [RTWZ] and work citing it. Randomized truthful mechanisms are a separate question and do not settle the deterministic one.

**Formal artifacts.** The [EconCSLib repository](https://github.com/gametheoryinlean/EconCSLib) contains a formal statement of a deterministic subadditive auction problem and experimental protocol material. A formal problem statement is not a solution, and experimental code is not a proof. Its v0.1.0 release targets Lean 4.30.0, not the Lean version Atlas uses, and no result in this course depends on it.

## Checked declaration index

- **Week 1.** [CombinatorialAuctionEarlyExercises](../../MathlibExtTest/GameTheory/MechanismDesign/CombinatorialAuctionEarlyExercises.lean): `coverage_table`, `coverage_monotone`, `coverage_marginal`; [CombinatorialAuctionGrandBundle](../../MathlibExt/GameTheory/MechanismDesign/CombinatorialAuctionGrandBundle.lean): `nonneg_of_monotone`.
- **Week 2.** [CombinatorialAuctionQueries](../../MathlibExt/GameTheory/MechanismDesign/CombinatorialAuctionQueries.lean): `queryTable_length`, `queryTable_argmax`, `mem_queryTable_iff`; [CombinatorialAuctionEarlyExercises](../../MathlibExtTest/GameTheory/MechanismDesign/CombinatorialAuctionEarlyExercises.lean): `demand_answer_not_objective`, `pair_mem_demand_iff`; [CombinatorialAuctionDemand](../../MathlibExt/GameTheory/MechanismDesign/CombinatorialAuctionDemand.lean): `demand_affine`.
- **Week 3.** [CombinatorialAuctionDemand](../../MathlibExt/GameTheory/MechanismDesign/CombinatorialAuctionDemand.lean): `IsGrossSubstitutes`, `mem_demand_sum_iff`, `isGrossSubstitutes_sum`; [CombinatorialAuctionSeparations](../../MathlibExt/GameTheory/MechanismDesign/CombinatorialAuctionSeparations.lean): `unitDemandPair_isGrossSubstitutes`, `unitDemandPair_not_additive`.
- **Week 4.** [CombinatorialAuctionHierarchy](../../MathlibExt/GameTheory/MechanismDesign/CombinatorialAuctionHierarchy.lean): `IsGrossSubstitutes.diminishing_marginal`; [Submodularity](../../CSLibExt/Algorithms/Lean/Greedy/Submodularity.lean): `isSubmodular_iff_union_inter_le_and_marginal_sum`; [CombinatorialAuctionSubmodularity](../../CSLibExt/Algorithms/Lean/Greedy/CombinatorialAuctionSubmodularity.lean): `isXOS_of_union_inter_le`; [CombinatorialAuctionSeparations](../../MathlibExt/GameTheory/MechanismDesign/CombinatorialAuctionSeparations.lean): `submodularNotGS_submodular`, `submodularNotGS_not_isGrossSubstitutes`.
- **Week 5.** [CombinatorialAuctionHierarchyXOS](../../MathlibExt/GameTheory/MechanismDesign/CombinatorialAuctionHierarchyXOS.lean): `IsXOS`, `isXOS_iff_eq_sup'`, `isXOS_of_diminishing_marginal`, `IsXOS.subadditive`; [CombinatorialAuctionSeparations](../../MathlibExt/GameTheory/MechanismDesign/CombinatorialAuctionSeparations.lean): `xosNotSubmodular_eq_max_clauses`, `xosNotSubmodular_not_submodular`, `subadditiveNotXOS_subadditive`, `subadditiveNotXOS_not_xos`.
- **Week 6.** [CombinatorialAuctionAllocation](../../MathlibExt/GameTheory/MechanismDesign/CombinatorialAuctionAllocation.lean): `Allocation`, `welfare_outcomeValuation`, `allocate_isOptimal`, `exists_isOptimal`, `card_allocation`; [CombinatorialAuctionEarlyExercises](../../MathlibExtTest/GameTheory/MechanismDesign/CombinatorialAuctionEarlyExercises.lean): `maxWelfare_dislike`.
- **Week 7.** [WalrasianWelfare](../../MathlibExt/GameTheory/MechanismDesign/WalrasianWelfare.lean): `primalObjective_allocation`, `primalObjective_le_dualObjective`; [CombinatorialAuctionWelfareLP](../../MathlibExt/GameTheory/MechanismDesign/CombinatorialAuctionWelfareLP.lean): `allocationIndicator_mem_primalFeasible_iff`, `exists_isPrimalOptimal_isDualOptimal`; [CombinatorialAuctionQueries](../../MathlibExt/GameTheory/MechanismDesign/CombinatorialAuctionQueries.lean): `dualFeasible_iff_of_mem_demand`; [LinearProgrammingFiniteIndices](../../MathlibExt/Analysis/Convex/LinearProgrammingFiniteIndices.lean): `strong_linear_programming_duality_of_fintype`; [CombinatorialAuctionNoWalrasianDual](../../MathlibExtTest/GameTheory/MechanismDesign/CombinatorialAuctionNoWalrasianDual.lean): `noWalrasianDual_isDualOptimal`, `noWalrasianFractional_isPrimalOptimal`.
- **Week 8.** [WalrasianWelfare](../../MathlibExt/GameTheory/MechanismDesign/WalrasianWelfare.lean): `IsWalrasian.sum_le`, `IsWalrasian.primalObjective_le`; [CombinatorialAuctionWelfare](../../MathlibExt/GameTheory/MechanismDesign/CombinatorialAuctionWelfare.lean): `exists_isWalrasian_of_isPrimalOptimal_allocationIndicator`, `exists_isWalrasian_iff_exists_isIntegral_isPrimalOptimal`; [CombinatorialAuctionCourseClient](../../MathlibExtTest/GameTheory/MechanismDesign/CombinatorialAuctionCourseClient.lean): `isOptimal_of_isWalrasian`.
- **Week 9.** [CombinatorialAuctionAscending](../../MathlibExt/GameTheory/MechanismDesign/CombinatorialAuctionAscending.lean): `valid_of_step`, `wellFounded_step`, `sum_le_sum_held_add`; [CombinatorialAuctionAscendingExistence](../../MathlibExt/GameTheory/MechanismDesign/CombinatorialAuctionAscendingExistence.lean): `exists_isWalrasian_of_isGrossSubstitutes`.
- **Week 10.** [CombinatorialAuctionSeparationsNoWalrasian](../../MathlibExt/GameTheory/MechanismDesign/CombinatorialAuctionSeparationsNoWalrasian.lean): `noWalrasianValue_not_isWalrasian`, `noWalrasianFractional_feasible`, `noWalrasianFractional_objective`, `noWalrasianValue_integral_lt_fractional`.
- **Week 11.** [CombinatorialAuctionVCG](../../MathlibExt/GameTheory/MechanismDesign/CombinatorialAuctionVCG.lean): `vcgPayment_eq`, `allocate_truthful`, `clarkePivot_eq_maxWelfare_others`, `vcgPayment_nonneg`, `vcg_utility_nonneg`, `vcgPayment_eq_zero_of_bundle_eq_empty`.
- **Week 12.** [SingleMindedGreedyBound](../../CSLibExt/GameTheory/SingleMindedGreedyBound.lean): `optWelfare_le_sqrt_card_mul_greedyWelfare`; [MaximalInRange](../../MathlibExt/GameTheory/MechanismDesign/MaximalInRange.lean): `IsMaximalInRange.isIncentiveCompatible`; [SingleMindedPayment](../../CSLibExt/GameTheory/SingleMindedPayment.lean): `losUtility_le_truthful`, `losPrice_eq_criticalPrice`; [CombinatorialAuctionLOSExercises](../../CSLibExtTest/GameTheory/CombinatorialAuctionLOSExercises.lean): `winners_bids`, `optWelfare_le_sqrt_two_mul`, `criticalPrice_zero`, `criticalPrice_two`, `not_isIncentiveCompatible_greedyRule`, `isIncentiveCompatible_oneWinnerRule`.
- **Week 13.** [CombinatorialAuctionMatching](../../MathlibExt/GameTheory/MechanismDesign/CombinatorialAuctionMatching.lean): `unitDemand`, `exists_isMatching_subset_eq`, `isGreatest_unitDemandWelfare_iff`; [CombinatorialAuctionUnitDemand](../../MathlibExt/GameTheory/MechanismDesign/CombinatorialAuctionUnitDemand.lean): `isGrossSubstitutes_unitDemand`; [CombinatorialAuctionPriceExercises](../../MathlibExtTest/GameTheory/MechanismDesign/CombinatorialAuctionPriceExercises.lean): `truthful_not_dominant`, `demand_not_shift_invariant`; [CombinatorialAuctionCourseClient](../../MathlibExtTest/GameTheory/MechanismDesign/CombinatorialAuctionCourseClient.lean): `isGreatest_matchingWeightValues_maxWelfare`.
- **Week 14.** [CombinatorialAuctionCapstone](../../MathlibExtTest/GameTheory/MechanismDesign/CombinatorialAuctionCapstone.lean): `welfare_opt`, `maxWelfare_val`, `isWalrasian_opt`, `not_isGrossSubstitutes_pair`, `vcgPayments`, `price_charges_ne_vcg`; [CombinatorialAuctionGrandBundle](../../MathlibExt/GameTheory/MechanismDesign/CombinatorialAuctionGrandBundle.lean): `grandBundle_truthful`, `welfare_le_card_mul_grandBundleWelfare`; [CombinatorialAuctionPriceRegion](../../MathlibExtTest/GameTheory/MechanismDesign/CombinatorialAuctionPriceRegion.lean): `isWalrasian_optimum_iff`, `not_exists_least_isWalrasian_optimum`, `not_isWalrasian_optimum_vcgPayment`.

## Assessment

Weekly problem sets from the [companion set](combinatorial-auctions-graduate-exercises.md) (40%); the capstone lab, with every number recomputed from the definitions and each boundary model checked by hand (20%); a frontier report that states the model precisely and separates what is proved from what is open (15%); and a final oral exam (25%). In every proof, name the hypothesis each step uses. Normalization, free disposal, nonnegative prices and disjointness are the usual suspects, and the boundary models show what happens without them.

# Linear Fisher markets

[Course home](README.md) · [Proof index](proofs.md)

## Week 9. Fisher budgets and complementary slackness

**Learning objectives**

1. State the linear Fisher model and its standing assumptions: finitely many buyers and goods, unit supplies, nonnegative linear valuations, positive budgets, every buyer values some good, every good is valued by some buyer.
2. Prove that the "demand" definition of equilibrium and the "three conditions" definition (clearing of priced goods, maximum bang per buck, budget exhaustion) agree.
3. See why equilibrium prices are positive, and why Fisher prices are **not** scale-invariant.

**Prerequisite declarations:** `LinearFisherMarket.IsFeasible`, `IsEquilibrium`, `SatisfiesEquilibriumConditions`. See [proofs and exercise modules](proofs.md).

**Reading:** AGT ch. 5, §5.2; Chakrabarty, Devanur and Vazirani (2010), §2.1, conditions (1)–(3), as cited in the Atlas file.

A Fisher market has fixed money budgets `Bᵢ`, not endowments. `IsEquilibrium p x` requires `p ≥ 0`, feasibility (`∑ᵢ xᵢⱼ ≤ 1`), each `xᵢ` an `Economics.Consumer.IsMarshallianDemand` for `y ↦ uᵢ · y` on `{z | 0 ≤ z}` at budget `Bᵢ`, and `pⱼ > 0 → ∑ᵢ xᵢⱼ = 1`.

*Positive prices.* If `pⱼ = 0`, some buyer `i` has `uᵢⱼ > 0` and could add good `j` for free, so no bundle is optimal for `i` (`IsEquilibrium.price_pos`).

*Three conditions.* With prices positive, buyer `i` maximizes linear utility on a budget iff she spends everything (`p · xᵢ = Bᵢ`) and buys only goods of maximum bang per buck `uᵢⱼ / pⱼ`. Atlas writes MBB without division: `0 < x i j → ∀ k, u i k * p j ≤ u i j * p k`.

*No scale invariance.* Budgets are nominal. Doubling `p` with `B` fixed halves what everyone can buy, which need not preserve an equilibrium allocation. Contrast Week 5, where wealth `p · eᵢ` scales with `p`.

### Problems and worked solutions

**Price a one-good market** with budgets 1 and 3 and unit values. **Generalize** to budgets a,b>0. **Boundary:** double prices without doubling budgets.

At price 4 the buyers take 1/4 and 3/4: the good clears, both exhaust their budgets and there is no alternative good with better bang per buck. In general p=a+b and quantities a/(a+b), b/(a+b) meet the same conditions. With the budgets fixed, doubling the price makes those bundles unaffordable. The one-good exercise and the two-good fixed-budget control check the distinction from exchange.


## Week 10. From an Eisenberg–Gale optimum to supporting prices

**Learning objectives**

1. Write the Eisenberg–Gale program and explain its domain: `log` of a zero utility is `−∞`, and only positive-utility allocations compete.
2. Derive equilibrium prices from an optimum: `pⱼ = maxᵢ Bᵢ uᵢⱼ / (uᵢ · xᵢ)`.
3. Understand why a positive feasible allocation need not maximize the objective, and why its existence alone does not prove attainment.

**Prerequisite declarations:** `LinearFisherMarket.eisenbergGaleObjective`, `IsEisenbergGaleOptimal`. See [proofs and exercise modules](proofs.md).

**Reading:** AGT §5.2, program (5.1), conditions (i)–(iv), Theorem 5.1 and its proof; B&V §§5.5.2–5.5.3 (KKT); Eisenberg and Gale (1959).

*Program.* Maximize `∑ᵢ Bᵢ log(uᵢ · xᵢ)` over feasible `x`. The objective is `−∞` unless every buyer gets positive utility. Lean's `Real.log 0 = 0` is a total-function convention. So `eisenbergGaleObjective` alone is **not** the program: `IsEisenbergGaleOptimal x` requires `x` feasible, every `uᵢ · xᵢ > 0`, and optimality against feasible `y` **with positive utilities**.

*Optimum to prices.* Let `x` be optimal. Moving a small amount of good `j` from `i′` to `i`, or giving unsold `j` to `i`, cannot raise the objective. Differentiating gives `Bᵢ uᵢⱼ / Uᵢ ≤ pⱼ := maxₖ Bₖ uₖⱼ / Uₖ`, with equality where `xᵢⱼ > 0`, and every good sold out (`exists_price_ratio_le`). Then the three conditions follow (`exists_satisfiesEquilibriumConditions`), hence `exists_isEquilibrium`.

*What is not claimed here.* That an optimum exists (Week 11). That every equilibrium is optimal (Week 11). That `exists_isFeasible_forall_pos` gives an optimum: it gives only a point where the objective is finite.

### Problems and worked solutions

**Recover the price** in the one-good market with identical unit values, budgets (1,3) and optimal allocation (1/4,3/4). **Explain** why price recovery is justified. **Boundary:** compare log objectives when a buyer gets nothing.

Both budget-weighted marginal utilities are 4, so the maximum is 4 and both buyers spend exactly their budgets. The optimum-to-price theorem proves the marginal comparisons by feasible transfers; the calculation does not presuppose the price. For one buyer of budget 1 valuing the good at 1/2, the whole unit is optimal. The empty allocation has utility zero and is inadmissible, although Lean assigns it raw objective log(0)=0, greater than log(1/2). Its product objective is zero, so the product proof handles it correctly.


## Week 11. The reverse direction and convex-program guarantees

**Learning objectives**

1. Prove that every Fisher equilibrium allocation is Eisenberg–Gale optimal, **without** assuming that KKT conditions are sufficient for this market. The tools are a price-to-utility certificate and the tangent bound `log t ≤ t − 1`.
2. Prove that the program attains its maximum, and deduce that Fisher equilibria exist.
3. Prove that the optimal allocations form a convex set, and that optimal **utilities** and equilibrium **prices** are unique, while allocations need not be.

**Prerequisite declarations:** `IsEisenbergGaleOptimal.exists_price_ratio_le`, `LinearFisherMarket.exists_isFeasible_forall_pos`. See [proofs and exercise modules](proofs.md).

**Reading:** AGT §5.2, Theorem 5.1 and its proof (not the separate bit-complexity claim); B&V §§3.1.3, 5.5.2–5.5.3.

*Certificate.* Let `(p, x)` be an equilibrium, `Uᵢ = uᵢ · xᵢ > 0` and `αᵢ = Uᵢ / Bᵢ`. MBB plus budget exhaustion give `uᵢⱼ ≤ αᵢ pⱼ` for all `j`, with equality on goods buyer `i` holds. Indeed, buyer `i` spends `Bᵢ` only on goods with the maximal ratio `uᵢⱼ/pⱼ = r`, so `Uᵢ = r Bᵢ` and `r = αᵢ`.

*Optimality.* More generally, the price certificate takes only a feasible `x`, `∑ⱼ pⱼ ≤ ∑ᵢ Bᵢ`, and `Bᵢuᵢⱼ ≤ pⱼUᵢ` for every buyer and good. Feasibility gives `Uᵢ ≥ 0`; applying the bound to a good the buyer values gives `Uᵢ > 0`. Applying it to a buyer who values each particular good gives `pⱼ > 0`. These signs are conclusions, not extra inputs. At equilibrium the price-total bound is an equality.

Take any feasible `y` with every `uᵢ · yᵢ > 0`. Then
`∑ Bᵢ log(uᵢ·yᵢ / Uᵢ) ≤ ∑ Bᵢ (uᵢ·yᵢ/Uᵢ − 1)` (tangent bound)
`≤ ∑ Bᵢ (αᵢ p·yᵢ / Uᵢ − 1) = ∑ (p·yᵢ) − ∑ Bᵢ` (certificate)
`≤ ∑ⱼ pⱼ − ∑ Bᵢ` (`∑ᵢ yᵢⱼ ≤ 1`, `p ≥ 0`)
`= 0`,
because all goods are priced (`price_pos`), so all sell out and `∑ⱼ pⱼ = ∑ᵢ p·xᵢ = ∑ᵢ Bᵢ`. Hence `eisenbergGaleObjective y ≤ eisenbergGaleObjective x`, and `x` is optimal for the given supporting price `p`.

*Attainment.* Maximize `Π (uᵢ·xᵢ)^{Bᵢ}`. It is continuous on the compact feasible set and positive at the equal split (`exists_isFeasible_forall_pos`), so a maximizer `x*` has every `Uᵢ > 0`. Since `log` is monotone, `x*` maximizes the objective among positive-utility allocations: `IsEisenbergGaleOptimal x*`. With Week 10, an equilibrium exists.

*Uniqueness and convexity.* The objective is a strictly concave function of the utility vector `U`, and the feasible utility vectors form a convex set. So the optimal `U` is unique, and the set of optimal allocations `{x feasible : uᵢ·xᵢ = Uᵢ*}` is convex. Prices are unique because, at any equilibrium, `pⱼ = maxᵢ Bᵢuᵢⱼ/Uᵢ*`: `≥` by the certificate, and `=` because good `j` is sold to someone who holds it at MBB.

*Two different "prices".* The reverse direction holds for the **given** equilibrium price `p`. The forward direction (Week 10) produces **some** price at an optimum. With uniqueness these coincide, but each proof must name which price it uses.

### Problems and worked solutions

**Test uniqueness.** In a two-good unit-value market with budgets (1,3), check (2,2) against allocations A=((1/2,0),(1/2,1)) and B=((0,1/2),(1,1/2)). **Prove** every convex mixture between them is an equilibrium allocation. **Refute** the assertion that budget balance alone identifies prices.

Both allocations exhaust supplies, spend (1,3), and give utilities (1/2,3/2). Actual equilibrium prices certify optimality by the log tangent bound. Every mixture is feasible and has the same utility vector, so it is optimal and supported by the same prices. Prices (1,3) have the right sum but are not an equilibrium: every buyer strictly prefers spending on the cheaper good. The separate price-uniqueness theorem rules them out for all allocations.

**Find a feasible allocation that is not optimal, even with both utilities positive.** Try `xBad = ((1/2,0),(1/2,1/2))` in the same market. The column totals are 1 and 1/2; the utilities are 1/2 and 1. Give the unused half of good 2 to the second buyer. Their utility rises to 3/2 while the first utility stays at 1/2, so the weighted log objective strictly increases. The [geometry exercises](proofs.md) check both `isFeasible_xBad` and `not_isEisenbergGaleOptimal_xBad`.

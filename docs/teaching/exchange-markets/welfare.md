# Existence and welfare

[Course home](README.md) · [Proof index](proofs.md)

## Week 6. Existence versus optimality

**Learning objectives**

1. State the Gale–Nikaido–Debreu theorem in demand form, with every hypothesis: finitely many consumers, finitely many and at least one good, demands **continuous on the closed price simplex** and **exhausting endowment value** there.
2. Derive exact clearing at strictly positive prices under the additional **sufficient** condition of strict excess demand for every free good. It is not necessary: zero excess demand everywhere also clears at positive prices.
3. Explain why a theorem about given demand functions is not, by itself, a theorem about preferences, and what bridge is required.

**Prerequisite declarations:** `priceSimplex`, `ExchangeEconomy.excessDemand`, `ExchangeEconomy.toDemandForm`. See [proofs and exercise modules](proofs.md).

**Reading:** Gale (1955), Nikaido (1956), Debreu (1956), as cited in the Atlas file; MWG §§17.B–17.C, used only for contrast with the open-simplex Proposition 17.C.1; O Proposition 10.2.

*Statement 1 (free disposal).* Let `[Nonempty L]`. If every `demand i` is `ContinuousOn` the simplex `Δ = {p ≥ 0, ∑ p = 1}` and `∑ l, p l * demand i p l = ∑ l, p l * endowment i l` for all `p ∈ Δ`, then some `p` is a free-disposal equilibrium: `p ∈ Δ`, `z(p) ≤ 0`, and `z_l(p) < 0 → p_l = 0`.

*Statement 2 (exact clearing).* If moreover `∀ p ∈ Δ, ∀ l, p l = 0 → 0 < z_l(p)`, then some `p ∈ Δ` has every `p_l > 0` and `z(p) = 0`.

**Proof idea (Gale–Nikaido–Debreu).** Apply Brouwer's theorem on the price simplex `Δ`. Define `g(p) = (p + z⁺(p)) / (1 + ∑ₗ z⁺ₗ(p))` with `z⁺ = max(z, 0)`. It is continuous and maps `Δ` into `Δ`, so it has a fixed point `p*`. Write `λ = ∑ z⁺(p*)`. At the fixed point, `λ p* = z⁺(p*)`. Multiply by `z(p*)` and use Walras' law: `0 = λ p* · z(p*) = z⁺(p*) · z(p*) = ∑ (z⁺ₗ)² ≥ 0`, so `z⁺(p*) = 0`, that is, `z(p*) ≤ 0`. Walras' law then gives `∑ p*ₗ zₗ(p*) = 0`, a sum of nonpositive terms, so `p*ₗ > 0 ⇒ zₗ(p*) = 0`.

*What this theorem is and is not.* It is the closed-simplex Gale–Nikaido–Debreu theorem for **given** demand functions. Bundles may be any real vectors. It is **not** MWG Proposition 17.C.1, which works on the open simplex and imposes a boundary condition. It is **not** a theorem about preferences: no utility appears. It says nothing about optimality of the allocation; that is Week 7.

*The preference bridge.* Let `E : MathlibExt.Economics.ExchangeEconomy I L` be in preference form. Assume each utility is locally nonsatiated on the orthant and each `dᵢ` is continuous on `Δ`. For every `p ∈ Δ`, require `dᵢ(p)` to be an `Economics.Consumer.IsMarshallianDemand` on the orthant at endowment wealth `p ⬝ᵥ E.endowment i`. Nonnegativity is part of demand membership; exhaustion follows from local nonsatiation. Then the demand-form economy `⟨E.endowment, d⟩` has a free-disposal equilibrium `p`, and `E.IsWalrasianEquilibrium p (fun i => dᵢ p)`. Each clause follows. `p ≥ 0` and `p ≠ 0` hold because `∑ p = 1`. Feasibility comes from `dᵢ ≥ 0` and `z ≤ 0`. Clearing of positively priced goods comes from complementary slackness. Optimality is the selection property. The hypotheses are about demands; none presupposes an equilibrium.

*A warning the capstone makes concrete.* At either boundary price in the capstone, the consumer with positive wealth has no demand: the free good gives an affordable strict improvement. So no selection is continuous on the closed simplex, and the bridge above does not apply to the capstone. The capstone (Week 14) is solved directly, and Week 12 gives a two-good existence route on a positive price bracket instead. O Proposition 10.2 works on positive relative prices `(q,1)`. A utility-maximizing selection is given; each consumer's demand for the **first good** is continuous in q, and all consumers have strictly positive first-good excess at one common low price and strictly negative excess at one common high price. The chapter's monotone preferences give exhaustion. The bracketed version uses only aggregate endpoint signs.

### Problems and worked solutions

**Construct a closed-simplex selection** for two Leontief consumers with utility min(x₁,x₂) and corner endowments (1,0),(0,1). **Prove its optimality and use the existence result. Boundary:** what fails for utility x₂ at (1,0)?

At normalized p each consumer can afford (w,w), w=p·e. Any affordable y satisfies min(y₁,y₂)≤p₁y₁+p₂y₂≤w. The selection is continuous in p; increasing both coordinates locally raises utility. The preference-form bridge therefore returns a Walrasian equilibrium. In contrast, at (1,0) one can always add more of good 2 for free, so a demand selection for utility x₂ cannot exist on the closed simplex. The demand-form tests give another boundary: a discontinuous selection can exhaust budgets at every price without ever giving a free-disposal equilibrium.


## Week 7. The first welfare theorem

**Learning objectives**

1. Distinguish feasibility from Pareto efficiency.
2. Prove the theorem: under local nonsatiation on the orthant, every Walrasian equilibrium allocation is Pareto efficient.
3. Name exactly which hypotheses are used, and which are not: no convexity, no continuity, no existence.

**Prerequisite declarations:** `ExchangeEconomy.IsParetoEfficient`, `Consumer.LocallyNonsatiated`. See [proofs and exercise modules](proofs.md).

**Reading:** MWG Proposition 16.C.1, Definitions 3.B.3 and 16.B.3; O Proposition 10.4.

`IsParetoEfficient E x`: `x` is feasible, and no feasible `y` makes every agent weakly better off and some agent strictly better off.

*Theorem.* If every `E.utility i` is locally nonsatiated on `{z | 0 ≤ z}` and `E.IsWalrasianEquilibrium p x`, then `E.IsParetoEfficient x`.

*Proof.* Suppose a feasible `y` weakly improves everyone and strictly improves agent `j`.
- For `j`: if `p · yⱼ ≤ p · eⱼ`, then `yⱼ` is affordable and strictly better than `xⱼ`, contradicting optimality. So `p · yⱼ > p · eⱼ`.
- For every other `i`: if `p · yᵢ < p · eᵢ`, local nonsatiation gives a nearby affordable `y′` with `u(y′) > u(yᵢ) ≥ u(xᵢ)`, again a contradiction. So `p · yᵢ ≥ p · eᵢ`.
- Summing: `p · ∑ yᵢ > p · ∑ eᵢ`. But `y` is feasible and `p ≥ 0`, so `p · ∑ yᵢ ≤ p · ∑ eᵢ`. Contradiction.

Only `p ≥ 0`, feasibility, optimality and LNS are used. The theorem is silent about existence (Week 6) and about the converse (Week 8).

### Problems and worked solutions

**Verify** that two consumers who both value x₁+x₂ can keep corner endowments (1,0),(0,1) at (1,1). **Deduce** efficiency. **Refute** the same conclusion after replacing the first utility by a constant.

Each has wealth 1 and achieves utility 1, the largest affordable value. The original utilities are locally nonsatiated, so the first welfare theorem applies. With the first consumer indifferent, no trade is still an equilibrium, but giving both goods to the other consumer raises their utility from 1 to 2 without harming the first.


## Week 8. Separating prices, transfers and cheaper bundles

**Learning objectives**

1. State the second welfare theorem as Atlas proves it, with every hypothesis: exact total allocation, finitely many consumers, finitely many and at least one good, utilities continuous, quasiconcave and locally nonsatiated on `ℝ^L₊`.
2. Distinguish a price **quasi**-equilibrium with transfers (strictly preferred bundles cost at least as much) from a price equilibrium with transfers (budget optimality).
3. Use the cheaper-point condition to upgrade, and know that the supporting price is only **nonzero**: it need not be coordinatewise nonnegative.

**Prerequisite declarations:** `SecondWelfareTheorem.IsParetoOptimal`, `IsQuasiSupportingPrice`, `IsBudgetOptimal`. See [proofs and exercise modules](proofs.md).

**Reading:** MWG Propositions 16.D.1–16.D.2, Definitions 16.B.4 and 16.D.1 (exchange economy, with continuous utilities); Border, pp. 1–2.

*Theorem (quasi-support).* Let `[Nonempty L]`. Suppose every `u i` is `ContinuousOn` the orthant, `QuasiconcaveOn` it, and locally nonsatiated, and `IsParetoOptimal u ω x` (with exact feasibility `∑ x = ω`). Then some `p ≠ 0` satisfies: for every `i` and every nonnegative `z` with `u i (x i) < u i z`, `value p (x i) ≤ value p z`.

*Proof idea.* For a nonempty consumer set, the set of sums of bundles, one strictly preferred by each consumer, is convex (quasiconcavity), has nonempty interior (continuity plus LNS; the Atlas file explains why it assumes continuity, which is stronger than MWG), and misses `ω` (Pareto optimality). Hahn–Banach separates them.

*Transfers.* Consumer `i`'s wealth is `value p (x i)`. Relative to endowments `eᵢ` with `∑ eᵢ = ω`, the lump-sum transfer is `Tᵢ = p · (xᵢ − eᵢ)`, and `∑ Tᵢ = p · (∑ xᵢ − ω) = 0` by exact feasibility. Transfers balance.

*Upgrade (cheaper point).* If every consumer has a nonnegative `zᵢ` with `value p zᵢ < value p (x i)`, quasi-support implies budget optimality (`isBudgetOptimal_of_cheaper`). The proof slides along the segment from a cheaper point to a would-be better affordable point and uses continuity. Without a cheaper point, the upgrade can fail.

The conclusion is a nonzero support functional; it does not assert every coordinate is nonnegative.

### Problems and worked solutions

**Compute transfers.** At (1,1), reallocate the corner endowments (1,0),(0,1) to (1/2,1) and (1/2,0). **Show** they balance. **Distinguish quasi-support** from genuine demand at zero wealth.

The transfers are +1/2 and −1/2. Generally their sum is p·(Σx−Σe)=0 under exact feasibility. For a single consumer who values x₂, let total endowment and allocation be zero and p=(1,0). Zero is the only feasible allocation and is Pareto optimal. Every strictly better nonnegative bundle costs at least zero, so p quasi-supports it. Yet (0,1) costs zero and is strictly preferred; no bundle is strictly cheaper than the assigned bundle. This is exactly the hypothesis needed for the upgrade.

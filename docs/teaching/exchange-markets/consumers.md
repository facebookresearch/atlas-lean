# Consumers and exchange

[Course home](README.md) · [Proof index](proofs.md)

## Week 1. Bundles, endowments, trade

**Learning objectives**

1. write individual constraints (each bundle is nonnegative) and the aggregate resource constraint, and tell them apart;
2. decide whether an allocation is feasible under free disposal and under exact feasibility;
3. explain why feasibility says nothing about affordability at given prices.

**Prerequisite declarations:** `ExchangeEconomy.IsFeasible`, `ExchangeEconomy.IsWalrasianEquilibrium`. See [proofs and exercise modules](proofs.md).

**Reading:** MWG §16.B; O §10.1.

An exchange economy has a finite set `I` of agents and a finite set `L` of goods. Agent `i` holds an endowment `eᵢ ∈ ℝ^L` and ranks bundles with a utility `uᵢ`. An *allocation* is a family `x = (xᵢ)` of bundles. Two families of constraints govern it.

- *Individual*: `xᵢ ≥ 0` for each agent. A consumer cannot consume a negative amount.
- *Aggregate*: `∑ᵢ xᵢ ≤ ∑ᵢ eᵢ` good by good (free disposal), or `∑ᵢ xᵢ = ∑ᵢ eᵢ` (exact).

In Atlas, `ExchangeEconomy.IsFeasible E x` is exactly `(∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ ∑ i, E.endowment i`. The second welfare file uses exact feasibility, `∑ i, x i = ω`. A free-disposal-feasible allocation can throw goods away; an exactly feasible one cannot.

*Affordability* is a separate idea that needs prices: bundle `y` is affordable for agent `i` at prices `p` when `p · y ≤ p · eᵢ`. Feasibility is about the economy's resources, affordability about one agent's budget. A Walrasian equilibrium requires both, plus optimality and clearing; `IsWalrasianEquilibrium E p x` unfolds to `0 ≤ p ∧ p ≠ 0 ∧ E.IsFeasible x ∧ (clearing of positively priced goods) ∧ ∀ i, Economics.Consumer.IsMarshallianDemand (E.utility i) {z | 0 ≤ z} p (p ⬝ᵥ E.endowment i) (x i)`.

### Problems and worked solutions

**Compute.** With endowments (1,0) and (0,1), compare no trade and a complete swap. **Explain.** At (1,2), can the first agent afford the swap? **Boundary.** Give a nonnegative but infeasible assignment.

Both allocations sum to (1,1); neither requires disposal. After the swap the first agent needs a bundle worth 2 at prices (1,2) but owns only 1 in value. At prices (1,1), with utility `x₁+x₂` for both agents, the same swap **is** an equilibrium: each bundle spends its owner's income of 1, no affordable bundle gives utility above 1, and both markets clear. Giving each agent (1,1) yields nonnegative bundles, but aggregate consumption is (2,2) against supply (1,1).


## Week 2. Budgets at interior and boundary prices

**Learning objectives**

1. Compute endowment income `p · eᵢ` and draw the budget set.
2. Apply sufficient conditions for existence of a maximizer: finitely many goods, strictly positive prices, a nonempty budget, and utility continuous on the budget set. These are conditions for the compactness argument, not necessary conditions for a particular consumer to demand a bundle.
3. Exhibit failures of attainment when a price is zero or wealth is negative.

**Prerequisite declarations:** `Consumer.budgetSet`, `Consumer.isCompact_budgetSet_consumptionSet`. See [proofs and exercise modules](proofs.md).

**Reading:** O §§5, 10.1; Levin, *Consumer Theory*, Propositions 1–2.

The budget set is `B(p, w) = {x ∈ X | p · x ≤ w}` (`budgetSet X p w`). On the nonnegative orthant with every `p_l > 0`, each coordinate of an affordable bundle is bounded by `|w| / p_l` (`coord_le_of_mem_budgetSet_consumptionSet`), so `B` is closed and bounded, hence compact (`isCompact_budgetSet_consumptionSet`). A function continuous on a nonempty compact set attains its maximum, which gives `exists_isMarshallianDemand`:

> `(hp : ∀ l, 0 < p l) (hB : (budgetSet (consumptionSet L) p w).Nonempty) (hu : ContinuousOn u (budgetSet (consumptionSet L) p w)) : ∃ x, IsMarshallianDemand u (consumptionSet L) p w x`.

The predicate here is `MathlibExt.Economics.Consumer.IsMarshallianDemand`. At a boundary price the budget can be unbounded. With strictly positive prices and negative wealth it is empty; see [`no_demand_negative_wealth`](../../../DomainsTest/Economics/Consumer/MarshallianDemand.lean) at prices (1,2) and wealth −1.

### Problems and worked solutions

**Compute** the intercepts at prices (2,3) and income 6. **Optimize** the utility x₁+x₂. **Boundary:** repeat the existence argument at (1,0) for utility x₂.

The intercepts are (3,0) and (0,2); (3,1) costs 9 and is excluded. For any affordable nonnegative bundle, 2(x₁+x₂) ≤ 2x₁+3x₂ ≤ 6. Hence (3,0) attains the maximum. At (1,0), increasing x₂ by one changes no cost and strictly improves utility. For nonnegative wealth the budget is unbounded in x₂; a maximizer does not exist.


## Week 3. The Marshallian correspondence and homogeneity

**Learning objectives**

1. Read `IsMarshallianDemand u X p w x` as *membership* in a demand set, not as the value of a demand function.
2. Separate existence of demand (Week 2) from uniqueness (strict quasiconcavity).
3. Prove degree-zero homogeneity: scaling **both** prices and wealth by `t > 0` leaves the demand set unchanged. Show that scaling prices alone does not.

**Prerequisite declarations:** `Consumer.IsMarshallianDemand`, `Economics.Consumer.budgetSet_smul`. See [proofs and exercise modules](proofs.md).

**Reading:** O ch. 5; MWG §3.D; Levin, *Consumer Theory*, Propositions 1, 3, 5.

The demand *correspondence* `x(p, w)` is the set of affordable maximizers. The consumer predicate states membership, not a choice of one demand. Uniqueness is a separate theorem: if `u` is strictly quasiconcave on the budget set, there is at most one maximizer (`eq_of_isMarshallianDemand`).

*Homogeneity.* For `t > 0`, `(t p) · x ≤ t w ⇔ p · x ≤ w`, so `B(tp, tw) = B(p, w)` (`budgetSet_smul`), and the maximizers coincide (`isMarshallianDemand_smul_iff`). Both lemmas live in the root namespace `Economics.Consumer` and are stated for its predicate.

The two orthant demand predicates are definitionally equivalent; `isMarshallianDemand_orthant_iff` makes the conversion explicit.

### Problems and worked solutions

**Find two different demands** for x₁+x₂ at (1,1) and wealth 1. **Generalize** to every split and to a positive rescaling. **Break** the conclusion by keeping income fixed.

Both (1,0) and (0,1) cost 1 and give utility 1. So does (t,1−t) for 0≤t≤1; no affordable bundle gives more. Multiplying both prices and income by two leaves that entire segment affordable. Multiplying only prices sends the cost of (1,0) to 2, above the original income.


## Week 4. Accounting and Walras' law

**Learning objectives**

1. Prove budget exhaustion from local nonsatiation.
2. Derive Walras' law, `p · z(p) = 0`, by summing individual exhaustion identities.
3. Explain that Walras' law needs neither market clearing, nor positive prices, nor continuity.

**Prerequisite declarations:** `Consumer.LocallyNonsatiated`, `Consumer.dotProduct_eq_of_isMarshallianDemand`. See [proofs and exercise modules](proofs.md).

**Reading:** MWG §§3.B, 17.B; O Proposition 10.1; Levin, *Consumer Theory*, Proposition 4; Levin, *General Equilibrium*, Proposition 4(iii).

*Local nonsatiation* (MWG Definition 3.B.3; `LocallyNonsatiated u X`): every `x ∈ X` has, within every sup-distance `ε > 0`, some `y ∈ X` with `u x < u y`.

*Exhaustion.* If `x` is a Marshallian demand on `ℝ^L₊` and `p · x < w`, the set `{z : p · z < w}` is an open neighbourhood of `x`. Local nonsatiation produces a strictly better `y` inside it, still affordable, which contradicts optimality. So `p · x = w` (`dotProduct_eq_of_isMarshallianDemand`; no sign condition on `p`).

*Walras' law* (demand form). With `z(p) = ∑ᵢ (dᵢ(p) − eᵢ)` and `p · dᵢ(p) = p · eᵢ` for every `i`,
`p · z(p) = ∑ᵢ (p · dᵢ(p) − p · eᵢ) = 0`.
This is `dotProduct_excessDemand_eq_zero`, stated for the **demand-form** `ExchangeEconomy`, whose only hypothesis is budget exhaustion at the single price `p`. The selection bridge obtains this per-consumer equation from local nonsatiation.

### Problems and worked solutions

**Compute** aggregate excess at (1,2) when the corner endowments are (1,0), (0,1), and selected demands are (0,1/2), (2,0). **Explain** why its value is zero even though markets do not clear. **Break** exhaustion with a satiated consumer.

The two consumers each exhaust wealth (1 and 2). Aggregate excess is (1,−1/2), so its value is 1−2/2=0, but neither coordinate is zero. At prices (1,1) and wealth 2, a constant-utility consumer can optimally choose zero. Aggregating budget inequalities alone therefore gives no equality.


## Week 5. Clearing, complementarity and normalization

**Learning objectives**

1. Read the clearing clause of `IsWalrasianEquilibrium`: goods with a positive price clear exactly, and goods with price zero may be in excess supply (complementary slackness).
2. Prove that equilibrium allocations are invariant under positive rescaling of prices.
3. Distinguish the zero price vector (excluded) from zero prices of individual goods (allowed).

**Prerequisite declarations:** `ExchangeEconomy.IsWalrasianEquilibrium`, `Economics.Consumer.isMarshallianDemand_smul_iff`. See [proofs and exercise modules](proofs.md).

**Reading:** O §§10.1–10.2; MWG §17.B; Levin, *General Equilibrium*, §2.1, Definition 1, §6.2.

In `IsWalrasianEquilibrium E p x`, free-disposal feasibility, `∑ x ≤ ∑ e`, combines with the clause `0 < p l → (∑ x) l = (∑ e) l`. Together they say: for every good, either it clears or its price is zero. This is complementary slackness between "excess supply" and "price". The demand-form equilibrium has the same shape: `z ≤ 0` and `z_l < 0 → p_l = 0`.

*Normalization.* Wealth is `p · eᵢ`, so scaling `p` by `t > 0` scales every wealth by `t`. Week 3's homogeneity leaves every demand set unchanged, and `t p ≥ 0`, `t p ≠ 0` and the set of positively priced goods are unchanged as well. Hence `E.IsWalrasianEquilibrium (t • p) x ↔ E.IsWalrasianEquilibrium p x` for `t > 0`. One may therefore normalize prices to sum to one, as in Week 6's simplex, or fix a positively priced good as numeraire, as in Week 14. Normalization changes units, not allocations.

### Problems and worked solutions

**Find a disposal equilibrium.** A consumer owns (1,1), values only x₁ and consumes (1,0) at (1,0). **Normalize** a positive multiple of this quote. **Test** the claims that all markets clear and that scaling by zero works.

The chosen bundle maximizes x₁≤1. The valued good clears; the unused unit of good 2 is free. Net excess has value zero but is not the zero vector. Scaling by any t>0 preserves the choice and clearing; dividing by the price sum restores (1,0). Scaling by zero violates the nonzero-price clause.

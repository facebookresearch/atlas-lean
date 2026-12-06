# Week 4: Which good is removed?

**Goal.** Define envy-freeness up to one good (EF1) and up to any good (EFX), see that the two EFX conventions in the literature disagree on zero-valued goods, and prove the chain EF ⇒ EFX ⇒ EF1 together with its sign conditions.

**Prerequisites.** Weeks 2–3. Watch the quantifiers: "some good" versus "every good", and "every good" versus "every good the observer values positively".

## Definitions

For agents `i, j` and the bundle `Aⱼ`:

- **EF1:** if `Aⱼ` is nonempty, *some* `g ∈ Aⱼ` satisfies `vᵢ(Aⱼ \ {g}) ≤ vᵢ(Aᵢ)`.
- **EFX₀** (all goods): *every* `g ∈ Aⱼ` satisfies `vᵢ(Aⱼ \ {g}) ≤ vᵢ(Aᵢ)`.
- **EFX₊** (positive goods): every `g ∈ Aⱼ` with `vᵢ(g) > 0` satisfies the same inequality.

Lean: EF1 is `IsEF1` and EFX₀ is `IsEFX` in [`Indivisible.lean`](../../../MathlibExt/GameTheory/FairDivision/Indivisible.lean); EFX₊ is `IsEFXPositive` in [`PositiveGoods.lean`](../../../MathlibExt/GameTheory/FairDivision/PositiveGoods.lean). All three quantify over all ordered pairs, including `i = j`. The EF1 bound goes back to Lipton, Markakis, Mossel and Saberi (EC 2004), Theorem 2.1; the all-goods convention here follows Plaut and Roughgarden (Definition 2.3) and the zero-tolerant definition of Alkassar, Fouz and Mehlhorn (arXiv:2608.08590v1, Definition 1). Caragiannis et al. (EC 2016, §§2–3) test goods of strictly positive value to the comparing agent.

EF1 asks for a witness only when `Aⱼ` is nonempty; an empty bundle cannot be envied when values are nonnegative. EFX₀ is vacuous on an empty bundle. EFX₊ is vacuous on a bundle the observer values at zero item by item.

## Main results (Lean theorems)

- `isEF_to_isEFX`: with nonnegative weights, EF ⇒ EFX₀. Removing a good of nonnegative value cannot raise a bundle's value.
- `isEFX_to_isEF1`: EFX₀ ⇒ EF1, with no sign condition. A nonempty bundle has some good, and EFX₀ covers it.
- `IsEFX.isEFXPositive`: EFX₀ ⇒ EFX₊. The positive goods are some of the goods.
- `IsEFXPositive.isEF1`: with nonnegative weights, EFX₊ ⇒ EF1.
- `isEFXPositive_iff_isEFX_of_pos`: for strictly positive weights the two EFX conventions coincide.

The first two are in [`Indivisible.lean`](../../../MathlibExt/GameTheory/FairDivision/Indivisible.lean), the last three in [`PositiveGoods.lean`](../../../MathlibExt/GameTheory/FairDivision/PositiveGoods.lean).

**Why the sign matters.** EF ⇒ EFX₀ needs nonnegativity because removing a good the observer dislikes makes the remaining bundle more attractive (exercise 4.3(b)). EFX₊ ⇒ EF1 needs it in the case where the target bundle contains no positively valued good: EFX₊ then says nothing, and the proof must show directly that the bundle minus any good is worth `0`, at most the observer's own nonnegative value.

## Exercises

**4.1 (warm-up).** In separating example (a), agent `0` values goods `0, 1, 2, 3` at `1` each and agent `1` values good `3` at `3` and the others at `1`. Agent `0` receives `{2, 3}` and agent `1` receives `{0, 1}`. Compute all four bundle values, and decide EF, EF1 and EFX₀. Compare with example (b): both agents value good `0` at `3` and good `1` at `2`, and agent `k` receives good `k`.

**4.2 (application).** On the split (`A₀ = {1}`, `A₁ = {0, 2}`):
(a) under heavy `(3, 1, 1)`, which removals from `A₁` remove agent `0`'s envy? Decide EF1 and EFX₀.
(b) under unit `(1, 1, 1)`, show the split is EFX₀ but neither EF nor proportional.
(c) under with-zero `(3, 1, 0)`, show the split is EFX₊ but not EFX₀.

**4.3 (challenge).** (a) Prove EFX₊ ⇒ EF1 for nonnegative additive weights, handling the target bundle whose goods are all worth zero to the observer. (b) Show that EF ⇒ EFX₀ fails without nonnegativity: give two agents, two goods and an allocation that is EF but not EFX₀. (c) Explain why EF1 has a nonemptiness guard and EFX₀ does not need one.

## Worked solutions

**4.1.** Example (a): agent `0` sees `{2, 3}` (own) at `2` and `{0, 1}` at `2`, so no envy. Agent `1` sees `{0, 1}` (own) at `2` and `{2, 3}` at `1 + 3 = 4`: envy. Removing good `3` leaves `1 ≤ 2`, so EF1 holds; removing good `2` leaves `3 > 2`, so EFX₀ fails. Not EF. Example (b): agent `0` has `3` and sees `2`; agent `1` has `2` and sees `3`, so not EF. The only good in agent `0`'s bundle is `0`, and removing it leaves `∅` worth `0 ≤ 2`, so EFX₀ (and hence EF1) holds. Lean examples: the data are `exA_val`, `exA_alloc`, `exB_val`, `exB_alloc` in [`Indivisible.lean`](../../../MathlibExt/GameTheory/FairDivision/Indivisible.lean), and the verdicts are `exA_isEF1`, `exA_not_isEFX`, `exB_isEFX`, `exB_not_isEF` in the [`Indivisible` tests](../../../MathlibExtTest/GameTheory/FairDivision/Indivisible.lean).

**4.2.** Agent `1` never envies (it holds `{0, 2}` and sees `{1}`), and removing the only good from `A₀` leaves `∅`; so everything turns on agent `0` looking at `A₁ = {0, 2}` with own value `1`.
(a) Heavy: removing good `0` leaves `{2}` worth `1 ≤ 1`, so EF1 holds. Removing good `2` leaves `{0}` worth `3 > 1`, so EFX₀ fails. Lean examples: `heavy_removals`, `heavy_isEF1_not_isEFX`.
(b) Unit: removing either good leaves a singleton worth `1 ≤ 1`, so EFX₀ holds. Agent `0` sees `2 > 1`, so not EF, and `v₀(M) = 3 > 2 · 1`, so not proportional. An EFX₀ allocation can therefore fail proportionality. Lean example: `units_isEFX_not_isEF_not_isProportional`.
(c) With-zero: the only good in `A₁` that agent `0` values positively is good `0`; removing it leaves `{2}` worth `0 ≤ 1`, so EFX₊ holds. Removing good `2` (value `0`) leaves `{0}` worth `3 > 1`, so EFX₀ fails. The two conventions disagree on the same allocation. Lean example: `zero_isEFXPositive_not_isEFX`.
All four are in the [`PositiveGoods` tests](../../../MathlibExtTest/GameTheory/FairDivision/PositiveGoods.lean), which also check that an empty target imposes nothing (`empty_isEFXPositive`).

**4.3.** (a) Let `Aⱼ` be nonempty. If some `g ∈ Aⱼ` has `vᵢ(g) > 0`, EFX₊ applied to `g` is the EF1 witness. Otherwise every good in `Aⱼ` has `vᵢ = 0` (nonnegativity), so for any `g ∈ Aⱼ`, `vᵢ(Aⱼ \ {g}) = 0 ≤ vᵢ(Aᵢ)`, the last step again by nonnegativity. This is the proof of `IsEFXPositive.isEF1`. (b) Agent `0` values good `g` at `−1` and good `h` at `1`; agent `1` values both at `0`. Give both goods to agent `1`. EF: agent `0` has `0` and sees `−1 + 1 = 0`; agent `1` has `0` and sees `0`. EFX₀: agent `0` removing `g` from `{g, h}` sees `1 > 0`. Checked by hand. (c) With nonnegative weights an empty bundle is worth `0` and cannot be envied, so EF1 must not demand a good to remove from it; without the guard, EF1 would be false for every allocation with an empty bundle. EFX₀ quantifies over the goods of the bundle, so on an empty bundle it is vacuously true.

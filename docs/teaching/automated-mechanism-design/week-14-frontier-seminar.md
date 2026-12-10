# Week 14 — Research seminar and oral defense: menu-size complexity

[Course overview](../automated-mechanism-design.md) · Previous: [Week 13](week-13-sensitivity-menus.md)

**This week is a research frontier, kept separate from the established core of weeks 1–13.** No theorem or axiom about the problem is assumed or claimed; it is open as of the latest source version read (arXiv v4, submitted 9 April 2021), and no later status is certified here. The problem statement maintained by the library is the [menu-size complexity research note](../../../blueprint/roadmap/GameTheory/mechanism-design/menu-size-complexity-of-revenue-approximation.md). This lesson does not duplicate it. It teaches students to read the problem's quantifiers and to place the course's partial case correctly.

**Prerequisites.** Weeks 11–13.

**Objectives.**

1. State BGN's model, Definitions 1.1–1.2, Theorems 1.1, 1.3 and 1.5, and Open Problem 1.6, with exact quantifiers.
2. Explain why neither Theorem 1.3 nor Theorem 1.5 settles the fixed-`ε` question.
3. State precisely which quantifiers the course capstone does and does not establish.

## Dated status

| | Source | Date | What the source supports |
|---|---|---|---|
| **Original status (version cited by the course)** | BGN, arXiv:1604.06580**v2**, §1, p. 4 | arXiv v2 submitted 1 Nov 2016; PDF dated 1 Nov 2016 (v1 submitted 22 Apr 2016) | Open Problem 1.6 posed as open. |
| **Latest arXiv revision read** | BGN, arXiv:1604.06580**v4**, §1, p. 4, and §1.1, p. 5 | arXiv v4 submitted 9 Apr 2021; the PDF itself is dated 31 Mar 2021 | Open Problem 1.6 restated as open. The authors report that Kothari et al. (2019) answer a *unit-demand, symmetric-menu-size* variant of its second (quasi-polynomial) part and "still explicitly leave open" the additive case. |

Neither row is a present-day status: each records what one dated source version states. Status is certified here only as far as v4 supports it. A journal version of the paper exists, but its status text was not checked for this lesson. Later literature was not surveyed, so a student must check it before citing a present-day status. This table was compiled on 4 Dec 2026 from the two arXiv versions named.

## The model and the results (BGN v2, §1)

There is one risk-neutral **additive** buyer. The item values are independent, `F = F₁ × ⋯ × F_n` with each `F_j ∈ Δ(ℝ₊)`, and the supports may be unbounded. A mechanism is a menu of entries `(x; p)`, each a lottery over items with a price. It must be IC and IR, and its **menu size** is the number of entries.

- **Definition 1.1** (p. 3). `Rev_C(F)` is the supremum of revenue over IC, IR mechanisms with at most `C` entries, and `Rev(F) = Rev_∞(F)`.
- **Definition 1.2** (p. 3). `C(n, ε)` is the least `C` with `Rev_C(F) ≥ (1 − ε) Rev(F)` for **every** product distribution `F` on `n` items.
- **Theorem 1.1** (p. 3). For all `n` and all `ε > 0`, `C(n, ε)` is finite. Quantitatively, `C(n, ε) ≤ (n/ε)^{O(n)}`.
- **Theorem 1.3** (p. 3). For every `ε > 0` there is `d(ε)` such that for every `n` and all `F_1, …, F_n ∈ Δ(ℝ₊)`, with `C = n^{d(ε)}`, `Rev_C(F_1 × ⋯ × F_n) ≥ (1 − ε) SRev(F_1 × ⋯ × F_n)`, where `SRev` is the revenue from selling each item separately at its optimal price. Immediately after the theorem, BGN add that the same bound applies to selling the items after any prepartition into bundles.
- **Theorem 1.5** (p. 4). `C(n, 1/n) ≥ 2^{Ω(n)}`.
- **Open Problem 1.6** (p. 4). Is it true that for every `ε > 0` there is `d(ε)` with `C(n, ε) ≤ O(n^{d(ε)})`? What about `C(n, ε) ≤ O(2^{log^{d(ε)} n})`?

**Quantifier form of Open Problem 1.6** (first part). For every fixed `0 < ε < 1`, there exist constants `d(ε)` and `K(ε)` such that for **all** `n`, `C(n, ε) ≤ K(ε) n^{d(ε)}` (equivalent to BGN's `O(n^{d(ε)})` because each `C(n, ε)` is finite, Theorem 1.1). Since `C(n, ε)` already quantifies over product distributions, this says: for all `n` and every product distribution `F` on `n` items, `Rev_{⌊K(ε) n^{d(ε)}⌋}(F) ≥ (1 − ε) Rev(F)`. Menu sizes are integers, and in BGN's Definition 1.1 "at most `C` menu entries" for real `C` means at most `⌊C⌋` entries, so the floor changes nothing.

## Exercises

**14.1 (warm-up: why Theorem 1.5 is not a counterexample).**

*Answer.* Theorem 1.5 sets `ε = 1/n`, so the accuracy improves as `n` grows. Open Problem 1.6 fixes `ε` first and then lets `n` grow. An exponential lower bound along `ε = 1/n` is consistent with a polynomial bound for each fixed `ε`.

**14.2 (warm-up: why Theorem 1.3 is not a solution).**

*Answer.* Theorem 1.3 approximates `SRev`, a benchmark that can be strictly below `Rev`. Open Problem 1.6 asks to approximate `Rev` itself. Theorem 1.3, with the remark after it that the same bound holds for selling after any prepartition into bundles, together with Babaioff et al. (2014), who show that the better of separate selling and bundled selling earns a constant fraction of `Rev`, gives BGN's own Corollary 1.4 [BGN v2, p. 4], which provides polynomial menus for **a constant fraction** of `Rev`, not for `1 − ε` with `ε` arbitrary.

**14.3 (derivation: what the capstone establishes).** Weeks 11–13 prove the following. For `n = 1`, values in `{1, 3}` with prior `(1 − p, p)`, and lotteries and signed charges allowed, the optimal revenue is `max{1, 3p}`. A menu with two entries, the outside option `(0, 0)` and one posted price, attains it **exactly**. State the quantifier order of this result. Then list each quantifier of Open Problem 1.6 that it does not establish.

*Answer.* The capstone shows: for `n = 1` and for every two-point prior on `{1, 3}`, there is a mechanism with at most 2 entries achieving `Rev` exactly (`ε = 0`). It does **not** establish:

- `∀ n` — it treats only `n = 1`;
- `∀ F` over all product distributions on `ℝ₊`, including continuous and unbounded ones;
- a bound `K(ε) n^{d(ε)}` that is uniform in `F` for each fixed `ε`.

BGN count menu entries other than the zero entry `(0; 0)` [BGN v2, Definition 2.3, p. 8]. In that convention the posted-price optimum has menu size 1; the two entries above include the outside option. When several menus are optimal, as at `p = 1/3` (week 13, Exercise 13.1), some optimal menus have two nonzero entries.

**14.4 (falsification).** A student says: "The LP of week 5 solves any finite instance exactly, so `C(n, ε)` is polynomial." Refute this.

*Answer.* The LP's size is polynomial in `|T|`, which can be exponential in `n` (week 13). The LP solves one instance, while `C(n, ε)` must work uniformly over all product distributions, most of which are not finite tables. Week 13's independent problem explains the swapped quantifiers.

## Independent problem

Write the negation of the first part of Open Problem 1.6. Then say what a counterexample would have to exhibit, and why the `ε = 1/n` family of Theorem 1.5 does not supply one.

*Answer key.* The negation: there is a fixed `ε₀ ∈ (0, 1)` such that for every `d` and `K` there is some `n` with `C(n, ε₀) > K n^d`. Equivalently, `n ↦ C(n, ε₀)` is not bounded above by any polynomial. This is weaker than growing faster than every polynomial: the witnesses `n` may be exceptional values, and the negation does not say that `C(n, ε₀) > K n^d` holds for all large `n`. A counterexample must keep a **single** accuracy `ε₀` while `n` grows, and for every polynomial bound `P` and infinitely many `n` give a product distribution `F` on `n` items with `Rev_{⌊P(n)⌋}(F) < (1 − ε₀) Rev(F)`. "Infinitely many" uses the finiteness of each `C(n, ε₀)` (Theorem 1.1): finitely many `n` cannot exceed every polynomial bound. Theorem 1.5 lets the accuracy `1/n` shrink with `n`. For any fixed `ε₀`, only finitely many of its instances have `1/n ≥ ε₀`, so it bounds `C(n, ε₀)` for no `n` beyond `1/ε₀`.

## Oral defense prompts

1. Write Open Problem 1.6 with all quantifiers, then the negation of its first part.
2. Explain which of Theorems 1.1, 1.3 and 1.5 bound `C(n, ε)` from above and which from below, and for which `ε` as a function of `n`.
3. Give the capstone's exact statement and its certificate (week 12), then the first quantifier of Open Problem 1.6 that it fails to cover.
4. Using the two dated rows above, say what you can and cannot claim about the problem's present status.

## Boundary

This lesson states a research problem and its dated status. It asserts no theorem, conjecture or axiom about it. The finite partial case of weeks 11–13 is ordinary mathematics in this course, and its formal status is given in those weeks.

## Formal statements

- Partial case: [`thresholdMenu_optimal`](../../../Domains/Economics/MechanismDesign/TwoValueBuyerPrior.lean#L75) (Lean theorem), [`postedThree_optimal`](../../../Domains/Economics/MechanismDesign/TwoValueBuyer.lean#L135) (Lean theorem), [`card_menu_price1`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/DeterministicGap.lean#L283) (Lean theorem). Note: card_menu_price1 counts the price-1 posted-price menu: one entry, two with the outside entry.
- The open problem itself has no formal statement, by design.

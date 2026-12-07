# Week 2. Separate allocation, welfare and payment

**Status:** library theorems; exercises checked in [`lean/Welfare.lean`](lean/Welfare.lean) and [`lean/Markets.lean`](lean/Markets.lean).

**Objectives.** State feasibility as pairwise disjointness of awarded requests. Write a maximization guarantee as `OPT ≤ α · ALG` with `α ≥ 1`, which survives the zero instance. Prove that welfare is bidder utilities plus revenue for quasilinear bidders and a zero-cost seller. Keep reported welfare and true welfare apart.

**Prerequisites.** Week 1. Declarations: `MathlibExt.GameTheory.MechanismDesign.VCG.welfare`, `MathlibExt.GameTheory.MechanismDesign.VCG.othersWelfare`, `Finset.sup'_le_iff`.

**Reading.** AGT §9.3, §11.1, §13.4.

## Lesson

A feasible set of winning requests is pairwise disjoint, not merely small in total size: two one-item requests for the same item cannot both be granted even if a second, unwanted item exists. The optimum is a finite maximum over feasible sets and dominates each of them. A rule `α`-approximates the optimum on a profile when `OPT ≤ α · ALG`; the quotient form `OPT / ALG` breaks at `ALG = 0` and hides the failure `ALG = 0 < OPT`. Reports decide the outcome and the payments; true values decide welfare and realized utility.

**Library results.**

- `Cslib.GameTheory.SingleMinded.IsFeasible`, `Cslib.GameTheory.SingleMinded.welfare`, `Cslib.GameTheory.SingleMinded.optWelfare`.
- `Cslib.GameTheory.SingleMinded.welfare_le_optWelfare`: the optimum dominates every feasible set.
- `Cslib.GameTheory.SingleMinded.welfare_eq_sum_utility_add_revenue`: welfare = utilities + revenue, for any payments.

## Exercises

**2.1 (compute).** One unit bid of value `9` is served at price `2`. Compute welfare, the buyer's utility and revenue, and the reported welfare if the buyer reported `4`. Then show that two one-item requests for the same item are infeasible although their sizes add up to the two available goods.

*Solution.* Welfare `9`, utility `7`, revenue `2`; reported welfare `4`, not `9`. The requests `{a}`, `{a}` intersect, so `{0, 1}` is not feasible. Checked: the service example in `Welfare.lean`; `ex2_1_disjointness`.

**2.2 (prove).** Prove the accounting identity and the domination of every feasible set by the optimum; show that the certificate `OPT ≤ α · ALG` is equivalent to one inequality per feasible comparator.

*Solution.* Distribute the sum of `bid − pay` and cancel the payments; for the optimum use the defining property of `sup'`. Checked: `ex2_2_accounting`, `ex2_2_opt_dominates`; the comparator characterization and the identity with report-dependent payments in `Welfare.lean`.

**2.3 (refute).** In the zero market, does the welfare inequality alone rule out a factor of `1/2`? Explain what the definition requires, why factor one works without division, and why a rule serving nobody at a positive-value profile has no finite factor. Check what happens to the certificate if the chosen outcome is removed from the feasible menu.

*Solution.* With all values zero, `OPT = ALG = 0`, so `0 ≤ α · 0` holds for every `α`; the convention `α ≥ 1` rules out `1/2`. Serving nobody gives `ALG = 0 < 9 = OPT`. Checked: the zero-market and no-service examples in `Welfare.lean`; `ex2_3_empty_market`.

Next: [week 3](03-access-models.md).

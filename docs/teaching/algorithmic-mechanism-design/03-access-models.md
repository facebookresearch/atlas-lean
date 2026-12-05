# Week 3. Query a bidder

**Status:** library theorems; all exercises checked in [`lean/Markets.lean`](lean/Markets.lean). The quantitative lower bound is completed in [week 13](13-benchmarks-and-oracle-hardness.md).

**Objectives.** Distinguish a succinct description from an oracle. Compute value and demand queries on a small table. Certify a demand answer by membership in the argmax instead of predicting a tie rule. Explain why an adaptive value-query algorithm cannot distinguish two valuations that agree on its transcript.

**Prerequisites.** Weeks 1–2. Declarations: `Cslib.FreeM`, `Cslib.FreeM.eval`, `Cslib.FreeM.countQueries`, `MathlibExt.GameTheory.MechanismDesign.SingleMinded.value`.

**Reading.** AGT §11.5.1, Lemma 11.23 and Exercise 11.3.

## Lesson

A value query names a bundle and returns its value. A demand query names item prices and returns *some* bundle maximizing value minus price; ties are allowed, so a correct answer is any member of the argmax. A deterministic adaptive algorithm is a program in the free monad over value queries: later questions may depend on earlier answers. If two valuations agree on every bundle asked along the actual run against the first, the two runs ask the same questions and return the same output.

**Library results** (namespace `Cslib.Query.BundleQuery`).

- `Cslib.Query.BundleQuery.ValueQuery`, `Cslib.Query.BundleQuery.valueOracle`, `Cslib.Query.BundleQuery.queries`, `Cslib.Query.BundleQuery.length_queries`.
- `Cslib.Query.BundleQuery.IsDemand`, `Cslib.Query.BundleQuery.demandSet`, `Cslib.Query.BundleQuery.IsDemandOracle`, `Cslib.Query.BundleQuery.IsDemandOracle.mem_demandSet`.
- `Cslib.Query.BundleQuery.eval_eq_of_agree`: indistinguishability along the transcript.
- `Cslib.Query.BundleQuery.isDemand_exhaustive`, `Cslib.Query.BundleQuery.countQueries_exhaustive`: querying all `2^m` bundles answers every demand query, with `2^m` queries.
- `Cslib.Query.BundleQuery.isDemand_singleMindedDemand`: for a nonempty request `T` at nonnegative item prices, return `T` if its total price is at most the reported value and `∅` otherwise. This gives a utility maximizer, not necessarily the only one. This need not hold at signed prices: for request `{a}` worth `1`, prices `0` for `a` and `−1` for `b` give utility `1` for `{a}` but `2` for `{a, b}`.

## Exercises

**3.1 (compute).** For the week 1 bidder (`{a, c}` worth `9`), ask the value of `{a, c}`; at price `2` per item compute the utilities of `{a, c}` and `{a, b, c}` and the full demand set; repeat at zero prices; answer the price-`2` query from the succinct description.

*Solution.* Value `9`. Utilities `9 − 4 = 5` and `9 − 6 = 3`, so the demand set is `{{a, c}}`. At zero prices both `{a, c}` and `{a, b, c}` are demanded. The description answers `{a, c}` since `4 ≤ 9`. Checked: `ex3_1_queries`, `ex3_1_succinct`; `v9_eq_value` identifies the integer table used for evaluation with the library's table.

**3.2 (prove).** Prove that exhaustive search answers correctly with exactly `8` queries on three goods, and that every demand oracle answers the zero-price query with `{a, c}` or `{a, b, c}`, whatever its tie rule.

*Solution.* `isDemand_exhaustive`, `countQueries_exhaustive`; then `IsDemandOracle.mem_demandSet` and the computed demand set. Checked: `ex3_2_exhaustive`, `ex3_2_certify`.

**3.3 (refute).** Raise the value of `{a, b, c}` alone by one. Show that a program asking only `{a, c}` cannot tell the two tables apart and answers wrongly for the raised one at zero prices.

*Solution.* The transcript `[{a, c}]` agrees on both tables, so `eval_eq_of_agree` gives the same output `{a, c}`. For the raised table `{a, b, c}` is the unique demand at zero prices. Checked: `ex3_3_indistinguishable`. Week 13 turns this into a lower bound on the number of queries.

Next: [week 4](04-binary-service.md).

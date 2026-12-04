# Sources, editions and locators

Every locator below is the one the course and the library docstrings cite. Constants are stated with the comparator they belong to.

| Key | Source | Public edition | Locators used | Constants |
|---|---|---|---|---|
| AGT | N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge University Press, 2007 | [author-distributed PDF](https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf) | Ch. 9: §9.3.3 (Def. 9.16, Thm. 9.17), §9.5.3 (Def. 9.30, Prop. 9.31), §9.5.6 (Def. 9.38). Ch. 11: §11.1, §11.2 (Fig. 11.1, Thm. 11.8), §11.5.1 (Lemma 11.23), Exercises 11.2 and 11.3. Ch. 12: §12.3.1. Ch. 13: §13.4 (Defs. 13.32–13.34) | greedy single-minded auction: `√m` against the optimum; exact demand from value queries: exponentially many queries |
| CS364A | T. Roughgarden, *CS364A: Algorithmic Game Theory*, Stanford, Fall 2013 | [course page](https://timroughgarden.org/f13/f13.html) | Lecture 3, Thm. 4.3 (Myerson's lemma); Lecture 4, §§1.1–1.4 (knapsack auctions), §2.2, Thm. 2.1, Exercise 18; Lecture 6 | greedy knapsack: factor 2 against the optimum |
| LOS | D. Lehmann, L. I. O'Callaghan and Y. Shoham, "Truth revelation in approximately efficient combinatorial auctions", *J. ACM* 49(5), 2002, pp. 577–602 | journal | §5 (single-minded bidders), §7 (Thm. 7.2), §9 (Thm. 9.6), §10 (Def. 10.1, stated for the density score) | `√m`, tight for every `m ≥ 1` |
| DPV | S. Dasgupta, C. Papadimitriou and U. Vazirani, *Algorithms*, McGraw-Hill, 2006 | book | §6.4 (knapsack recurrence) | none |
| Dughmi | S. Dughmi, "A truthful randomized mechanism for combinatorial public projects via convex optimization", *Proc. ACM EC* 2011 | [arXiv:1103.0041](https://arxiv.org/abs/1103.0041), extended version | §2.2 (maximal-in-distributional-range rules) | none |
| BB | M.-F. Balcan and A. Blum, "Approximation algorithms and online mechanisms for item pricing", *Theory of Computing* 3 (2007), 179–195 | open access, Theory of Computing | §2 (model), §3, Thm. 3.1 (graph vertex pricing) | expected revenue at least 1/4 of every nonnegative item-price vector |
| CHK | S. Chawla, J. D. Hartline and R. Kleinberg, "Algorithmic pricing via virtual valuations", dated 12 August 2008 | [arXiv:0808.1671v1](https://arxiv.org/abs/0808.1671v1) | §2 (model, Defs.), §3.1, Lemmas 5–13, Thm. 14 | one unit-demand buyer, independent regular values: revenue at least 1/3 of optimal item pricing. Use this edition's constants, not the earlier conference version's |
| Lucier | B. Lucier, "An economic view of prophet inequalities", *ACM SIGecom Exchanges* 16(1), 2017 | journal (open) | §2, Thm. 3.1 | welfare at least 1/2 of the expected maximum value; sharp |
| HK | J. D. Hartline and A. R. Karlin, "Profit maximization in mechanism design", AGT Ch. 13 | AGT | §13.4 | none |
| HJL | J. D. Hartline, A. Johnsen and Y. Li, "Benchmark design and prior-independent optimization" | [arXiv:2001.10157v2](https://arxiv.org/abs/2001.10157v2) | §2, Defs. 2–4, Prop. 1 | none |
| GHKSW | A. V. Goldberg, J. D. Hartline, A. R. Karlin, M. Saks and A. Wright, "Competitive auctions", *Games and Economic Behavior* 55 (2006), 242–269 | journal | random sampling optimal price auction | none |
| AMS | S. Alaei, A. Malekian and A. Srinivasan, "On random sampling auctions for digital goods", *ACM Transactions on Economics and Computation* (2014), [doi:10.1145/2517148](https://doi.org/10.1145/2517148) | [arXiv:1303.4438](https://arxiv.org/abs/1303.4438) | abstract and main bounds | RSOP against `F⁽²⁾`: 4 when at least six bidders win at the optimal price; 4.68 in general |

## External formal comparison

EconCSLib, tag `v0.1.0` (commit `0af044819b5de5047a60f8cccdebe060aeb984eb`), built with Lean 4.30.0 and Mathlib `c5ea00351c28e24afc9f0f84379aa41082b1188f`, is compared in week 10 as an outside reference. It is not a dependency of this repository, and none of its statements is imported here. Its `KnapsackAuction.integralGreedy_halfApprox_dpOptimal` assumes fractional optimality (`hfracOptimal`) and bounds a maximum of two values; its `dynamicProgrammingOptimalAllocation_optimal` is a correctness statement, not a cost bound; its `dpSolveList` branches twice per item without memoization. None of these facts makes its statements wrong; none supplies the unconditional theorems proved here.

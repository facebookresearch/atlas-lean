# Automated mechanism design: a fourteen-week graduate course

Automated mechanism design treats a mechanism as the solution of an optimization problem. The designer writes down a finite instance: agents, types, a prior, outcomes, valuations and an objective. A computer then searches the space of incentive-compatible mechanisms. This course teaches students to build that search themselves: model a finite instance, write every incentive and participation constraint, compile the constraints into a linear program, and certify the answer with an exact rational dual. It also covers where the method stops. Deterministic rules can be strictly worse than lotteries, a tractable special case needs a precise promise, and the menu-size question for many items was still posed as open in the latest version of its source read for this course (arXiv v4, submitted 9 April 2021).

Every week has prerequisites, objectives, graduated exercises with complete worked answers, one independent problem and a **boundary** paragraph that says what the week does not establish. The exercises are hand-checkable mathematics. Each week ends with a list of its formal statements: Lean theorems and kernel-checked tests linked by exact name, and the exercises that have worked solutions only.

## Entry

Students need linear programming duality (weak duality and complementary slackness), finite probability, and first-course mechanism design: quasilinear utility, dominant-strategy incentive compatibility and the Vickrey auction. Reading Lean is useful but not required. A student who has not seen the revelation principle should start with the [revelation principle notes](../../blueprint/roadmap/GameTheory/mechanism-design/revelation-principle/README.md).

## Conventions used in every week

- Finitely many agents `i`, each with a finite nonempty type set `T_i`. A report profile is `r ∈ R = ∏_i T_i`. The report space is the whole product, not the prior's support.
- A finite outcome set `O`. A profile may only permit outcomes in `A(r) ⊆ O`.
- A **joint** prior `π` on `R`: `π(r) ≥ 0` and `∑_r π(r) = 1`. Independence and full support are not assumed.
- A direct mechanism assigns each profile a lottery `q(r)` over `O` and a signed **expected charge** `t_i(r) ∈ ℝ` to each agent. A negative charge is a payment to the agent. Conitzer and Sandholm write payments *to* the agent, `π(θ) = −t(θ)`.
- Agent `i` with true type `θ_i` facing reported profile `r` gets `U_i(θ_i; r) = ∑_o q(r)(o) v_i(θ_i, o) − t_i(r)`. The value is always evaluated at the **true** type, and agents are risk neutral.
- The outside option is worth `0` unless a week says otherwise. **Ex-post participation (IR)** means `U_i(r_i; r) ≥ 0` at every profile `r`, evaluated before the lottery is drawn. It does not mean nonnegative utility in every realized outcome.
- The designer's score is linear: `S = ∑_r π(r) [∑_o q(r)(o) g(r, o) + ∑_i w_i(r) t_i(r)]`. Revenue uses `g = 0, w = 1`. Welfare uses `g(r, o) = ∑_i v_i(r_i, o)` and `w = 0`.
- Three different requirements are kept apart: *no positive transfers* (`t_i ≥ 0`), *pointwise monetary normalization* (a specified type pays zero), and *probability normalization* (`∑_o q(r)(o) = 1`).

## Weekly plan

| Week | Lesson | Design question | Formal coverage |
|---|---|---|---|
| 1 | [Model and evaluate a fixed rule](automated-mechanism-design/week-01-model.md) | What exactly is a finite instance, and what does a rule earn? | 6 of 6 exercises fully formal |
| 2 | [Express all deviations](automated-mechanism-design/week-02-deviations.md) | Which inequalities say "truth is optimal"? | 5 of 5 exercises fully formal |
| 3 | [Bayesian incentives and participation](automated-mechanism-design/week-03-bayesian.md) | What changes when agents only know a prior? | 6 of 6 exercises fully formal |
| 4 | [Representation](automated-mechanism-design/week-04-representation.md) | When is a table of numbers a mechanism? | 5 of 5 exercises fully formal |
| 5 | [Compile to a linear program](automated-mechanism-design/week-05-compile.md) | Which rows and columns does the LP need? | 6 of 6 exercises fully formal |
| 6 | [Soundness and completeness of the LP](automated-mechanism-design/week-06-lp-correctness.md) | Does the LP describe exactly the mechanisms we want? | 5 of 5 exercises fully formal |
| 7 | [Deterministic design](automated-mechanism-design/week-07-deterministic.md) | What do lotteries buy? | 5 of 5 exercises fully formal |
| 8 | [Exact rational certificates](automated-mechanism-design/week-08-certificates.md) | How do we trust an LP answer without trusting the solver? | 5 of 5 exercises fully formal |
| 9 | [A tractable case: generalized welfare with payments](automated-mechanism-design/week-09-tractable.md) | Why is one single-agent case polynomial in a stated bit-cost model? | 5 of 6 exercises fully formal; 1 discussion |
| 10 | [VCG as a benchmark](automated-mechanism-design/week-10-vcg-benchmark.md) | Is the efficient mechanism the right comparison? | 5 of 5 exercises fully formal |
| 11 | [Capstone algebra: two-type screening](automated-mechanism-design/week-11-capstone-algebra.md) | What is the optimal revenue, and why? | 5 of 5 exercises fully formal |
| 12 | [Replay the certificate](automated-mechanism-design/week-12-certificate-replay.md) | Can the general compiler and checker certify week 11? | 8 of 8 exercises fully formal |
| 13 | [Sensitivity and menus](automated-mechanism-design/week-13-sensitivity-menus.md) | How does the answer move, and what is its menu? | 5 of 6 exercises fully formal; 1 discussion |
| 14 | [Research seminar: menu size](automated-mechanism-design/week-14-frontier-seminar.md) | What is known and open for many items? | Frontier: 5 discussion exercises, no theorem claimed; the capstone's partial case is formal |

The coverage column counts the exercises of each week, enumerated from the lesson itself. "Fully formal" means every claim of the worked answer is a linked Lean theorem or kernel-checked test about the exercise's own instance. "Partly formal" means the week's list names exactly which parts are formal. Discussion exercises ask for an explanation of quantifiers or modeling scope; they have no formal statement by design. Each week ends with a "Formal statements" list.

## Assessment

- 35% weekly derivations, graded on every quantifier and sign.
- 20% modeling labs. Each lab hands in a finite instance, a candidate mechanism and an independent check of every constraint in exact rational arithmetic.
- 15% falsification. Each week's boundary exercise asks for a concrete instance on which a plausible but wrong claim fails.
- 30% capstone and oral defense (weeks 11–14). Students derive the two-type optimum, replay its certificate and defend the order of quantifiers in the open menu-size problem.

Feasibility and optimality are graded separately. A feasible mechanism earns no optimality credit without a dual bound.

## What carries proof credit

A solution carries proof credit only through a linked Lean theorem or kernel-checked test. The list below inventories the files linked from the weeks' formal-statement lists; it does not list the files reached only through each week's prerequisite links:

- [`MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis.lean`](../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis.lean): weeks 1, 2, 3, 4, 5.
- [`MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesExact.lean`](../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesExact.lean): weeks 1, 3, 4, 5, 6.
- [`MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesSemantics.lean`](../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesSemantics.lean): weeks 1, 3, 4, 5, 7.
- [`MathlibExt/GameTheory/MechanismDesign/JointTransfers.lean`](../../MathlibExt/GameTheory/MechanismDesign/JointTransfers.lean): weeks 1.
- [`MathlibExt/GameTheory/MechanismDesign/RevelationPrinciple.lean`](../../MathlibExt/GameTheory/MechanismDesign/RevelationPrinciple.lean): weeks 2, 3.
- [`Domains/Economics/MechanismDesign/TwoValueBuyerCertificate.lean`](../../Domains/Economics/MechanismDesign/TwoValueBuyerCertificate.lean): weeks 2, 12.
- [`DomainsTest/Economics/MechanismDesign/CourseExercisesCapstone.lean`](../../DomainsTest/Economics/MechanismDesign/CourseExercisesCapstone.lean): weeks 2, 11, 12.
- [`MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesRandomized.lean`](../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesRandomized.lean): weeks 2.
- [`MathlibExt/GameTheory/MechanismDesign/RandomizedTruthfulness.lean`](../../MathlibExt/GameTheory/MechanismDesign/RandomizedTruthfulness.lean): weeks 2.
- [`MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesCompiler.lean`](../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesCompiler.lean): weeks 2, 10.
- [`MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesLowerHalf.lean`](../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesLowerHalf.lean): weeks 2, 4, 5, 6, 7.
- [`MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean`](../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean): weeks 3, 4, 5, 6, 8, 12.
- [`MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/LPBridge.lean`](../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/LPBridge.lean): weeks 6, 7.
- [`MathlibExtTest/GameTheory/MechanismDesign/FiniteSynthesisLP.lean`](../../MathlibExtTest/GameTheory/MechanismDesign/FiniteSynthesisLP.lean): weeks 6, 12.
- [`MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/Search.lean`](../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/Search.lean): weeks 4, 7.
- [`MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/DeterministicGap.lean`](../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/DeterministicGap.lean): weeks 7, 13, 14.
- [`MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/DeterministicGapOptimum.lean`](../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/DeterministicGapOptimum.lean): weeks 7, 13.
- [`MathlibExt/Analysis/Convex/RationalLPCertificate.lean`](../../MathlibExt/Analysis/Convex/RationalLPCertificate.lean): weeks 8.
- [`MathlibExtTest/Analysis/Convex/CourseExercisesLP.lean`](../../MathlibExtTest/Analysis/Convex/CourseExercisesLP.lean): weeks 8.
- [`CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare.lean`](../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare.lean): weeks 9.
- [`CSLibExtTest/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/CourseExercisesLotteries.lean`](../../CSLibExtTest/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/CourseExercisesLotteries.lean): weeks 9.
- [`CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/SerialRead.lean`](../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/SerialRead.lean): weeks 9.
- [`CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/SerialBits.lean`](../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/SerialBits.lean): weeks 9.
- [`CSLibExtTest/Algorithms/Lean/MechanismDesign/GeneralizedWelfare.lean`](../../CSLibExtTest/Algorithms/Lean/MechanismDesign/GeneralizedWelfare.lean): weeks 9.
- [`CSLibExtTest/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/ObjectiveTable.lean`](../../CSLibExtTest/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/ObjectiveTable.lean): weeks 9.
- [`CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/BitCost.lean`](../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/BitCost.lean): weeks 9.
- [`CSLibExtTest/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/CourseExercisesBits.lean`](../../CSLibExtTest/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/CourseExercisesBits.lean): weeks 9.
- [`MathlibExt/GameTheory/MechanismDesign/VCG.lean`](../../MathlibExt/GameTheory/MechanismDesign/VCG.lean): weeks 10.
- [`MathlibExt/GameTheory/MechanismDesign/VCGTypeDomain.lean`](../../MathlibExt/GameTheory/MechanismDesign/VCGTypeDomain.lean): weeks 10.
- [`DomainsTest/Economics/MechanismDesign/TwoBidderReserve.lean`](../../DomainsTest/Economics/MechanismDesign/TwoBidderReserve.lean): weeks 10.
- [`MathlibExt/GameTheory/MechanismDesign/ClarkePivotTwoOutcomes.lean`](../../MathlibExt/GameTheory/MechanismDesign/ClarkePivotTwoOutcomes.lean): weeks 10.
- [`Domains/Economics/MechanismDesign/TwoBidderReserve.lean`](../../Domains/Economics/MechanismDesign/TwoBidderReserve.lean): weeks 10.
- [`Domains/Economics/MechanismDesign/TwoValueBuyer.lean`](../../Domains/Economics/MechanismDesign/TwoValueBuyer.lean): weeks 11, 14.
- [`Domains/Economics/MechanismDesign/TwoValueBuyerPrior.lean`](../../Domains/Economics/MechanismDesign/TwoValueBuyerPrior.lean): weeks 11, 13, 14.
- [`Domains/Economics/MechanismDesign/TwoValueBuyerDuals.lean`](../../Domains/Economics/MechanismDesign/TwoValueBuyerDuals.lean): weeks 12.
- [`DomainsTest/Economics/MechanismDesign/TwoValueBuyerDuals.lean`](../../DomainsTest/Economics/MechanismDesign/TwoValueBuyerDuals.lean): weeks 12.
- [`MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP/Revenue.lean`](../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP/Revenue.lean): weeks 12.
- [`MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/Menus.lean`](../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/Menus.lean): weeks 13.
- [`DomainsTest/Economics/MechanismDesign/CourseExercisesContinuum.lean`](../../DomainsTest/Economics/MechanismDesign/CourseExercisesContinuum.lean): weeks 13.
- [`MathlibExtTest/GameTheory/MechanismDesign/FiniteSynthesis/CourseExercisesMenus.lean`](../../MathlibExtTest/GameTheory/MechanismDesign/FiniteSynthesis/CourseExercisesMenus.lean): weeks 13.
- [`MathlibExt/Analysis/Convex/LinearProgrammingWeakDuality.lean`](../../MathlibExt/Analysis/Convex/LinearProgrammingWeakDuality.lean): weeks 8.
- [`MathlibExtTest/GameTheory/MechanismDesign/CourseExerciseIntegrality.lean`](../../MathlibExtTest/GameTheory/MechanismDesign/CourseExerciseIntegrality.lean): weeks 7.

Each week names the exact declarations. A link marked "Lean theorem" or "Lean definition" is public and is reached by an ordinary `import`. A link marked "local to its test module" is a checked declaration that a client reaches only with `import all`. A "kernel-checked test" is an anonymous `example`; it certifies its instance but cannot be named by a client. Kernel-checked tests of concrete instances certify those instances only. The complexity results of week 9 are stated for explicit cost models; none is a Turing-machine theorem. Week 14 states an open problem and claims no theorem about it.

## Sources

- **[CS]** V. Conitzer and T. Sandholm, "Automated Mechanism Design: Complexity Results Stemming from the Single-Agent Setting," *Proc. 5th International Conference on Electronic Commerce (ICEC)*, 2003. Definitions 1–5 are in §3 (PDF pp. 2–3), Theorem 1 in §4 (PDF p. 4), Theorems 2–3 in §§5–6 (PDF p. 5), Theorem 4 in §6 (PDF p. 6) and Theorem 5 in §7 (PDF pp. 6–7). [Author PDF](https://www.cs.cmu.edu/~sandholm/www/1-agent%20AMD.icec03.pdf); [record](https://scholars.duke.edu/publication/766210).
- **[AGT]** N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge University Press, 2007. Book page numbers:
  - Nisan, Ch. 9: Definitions 9.15–9.16, p. 218; Theorem 9.17, p. 219; Definitions 9.18–9.19, p. 219; Definition 9.24 and Proposition 9.25, p. 224; Proposition 9.27, p. 226; §9.5.6 and Definition 9.38, pp. 231–232.
  - Blumrosen and Nisan, Ch. 11, §11.3.1, p. 276.
  - Hartline and Karlin, Ch. 13, from p. 331, especially Definitions 13.7–13.8, p. 335.

  [Publisher page](https://www.cambridge.org/core/books/algorithmic-game-theory/0092C07CA8B724E1B1BE2238DDD66B38).
- **[M79]** R. B. Myerson, "Incentive Compatibility and the Bargaining Problem," *Econometrica* 47(1), 1979, §2, equations (5)–(6), p. 63; conditional probabilities as in §1, equation (3). <https://www.jstor.org/stable/1912346>
- **[BGN]** M. Babaioff, Y. A. Gonczarowski and N. Nisan, "The Menu-Size Complexity of Revenue Approximation," [arXiv:1604.06580](https://arxiv.org/abs/1604.06580). Week 14 uses §1: Definitions 1.1–1.2, Theorems 1.1, 1.3 and 1.5, Corollary 1.4 and Open Problem 1.6 (v2, pp. 3–4), and says which version supports which statement.

**Cited background versus results proved here.** The following are cited from the sources and not proved in this course: CS Theorems 1 and 4 (NP-completeness of deterministic design without payments, and with payments for general objectives), CS Theorems 2 and 5 (polynomial-time design by linear programming; their polynomial-time claim rests on polynomial-time solvability of linear programs, which the course does not prove), and the BGN theorems of week 14. CS Theorems 1, 2 and 5 are stated for one agent and without a participation requirement; they are not claims about the course's extended setting with participation constraints or several agents. Survey chapters (AGT Ch. 11 and 13) are background reading. The following are proved, either by existing library theorems or by the formal statements each week links: AGT Theorem 9.17 and Propositions 9.25 and 9.27, LP weak duality and the exact rational certificate theorems, CS Theorem 3 in the cost models stated in week 9, the representation, compilation, soundness and completeness of the design LP (weeks 4–6), the deterministic-versus-lottery results of week 7, and the capstone results of weeks 10–13.

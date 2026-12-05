# Statement refuted

Claimed not to hold (unrefereed): Target: for every N >= 2, d > 0 and every absolutely continuous probability
measure mu on R^d there is a Coulomb-optimal equal-marginal coupling that is a Monge plan
(pushforward of mu by a measurable map whose first coordinate is the identity). The theorem
gives N = 3, d = 3 and a smooth compactly supported density for which the Kantorovich minimum is
finite and attained but every pair of measure-preserving Borel maps has strictly larger cost; a
Monge-type minimizer would give such a pair attaining the minimum, so the target fails. Cost
functions agree (sum of inverse pairwise distances, infinite on collisions). After the adequacy
decision the existing target still fails at N = 3, d = 3 for the OpenAI density (smooth,
compactly supported, hence absolutely continuous and regular in any reading): a Monge-type
minimizer would give measure-preserving maps T2, T3 with graphCost = kantorovichValue,
contradicting the Lean-checked NoMongeOptimizer. Three independent replays accept the solution.
This records only the registered targets as reported, unrefereed. Retained companion definitions
are not promoted to proved or wanted assertions; no external proof was replayed or imported by
this migration. Source: OpenAI, "A counterexample to the Monge ansatz for the three-marginal
Coulomb cost" (preprint, 25 Sep 2026; family 373),
https://github.com/openai/math/blob/main/preprints/A-counterexample-to-the-Monge-ansatz-for-the-three-marginal-Coulomb-cost-September-25-2026/paper.pdf;
cert-machine (GitHub account carlostoledo1891, C. Toledo; third party, no OpenAI affiliation
stated), independent replay of ComparatorChallenges/CoulombCounterexample.json; cert-machine
(Comparator replay, run 38017370880),
https://github.com/carlostoledo1891/cert-machine/blob/3e3937cd5e4a4cacd451447c4ed8033eb0340521/corpus/openai-math/kernel-runs/38017370880/CoulombCounterexample.json;
MathVet (T. Virk; self-described independent, pre-referee statement-fidelity reviewer of AI Lean
formalizations, no lab affiliation or funding), independent replay of
ComparatorChallenges/CoulombCounterexample.json,
https://github.com/mathvet/mathvet/blob/main/reviews/openai-math/evidence/cloud/CoulombCounterexample.comparator.txt;
Corpus replay in GitHub repo nealmcb/openai-math-lean-tooling (third party), independent replay
of CoulombCounterexample,
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/cmp-all/configs.csv;
MathVet statement-fidelity review, https://github.com/mathvet/mathvet; OpenAI Aftermath wiki
page,
https://openai-aftermath.mathnt.net/index.php?title=The_Monge_ansatz_for_the_three-marginal_Coulomb_cost.
Moved from `OpenConjectures/Analysis/MongeMinimizersForMultimarginalCoulombTransport`.

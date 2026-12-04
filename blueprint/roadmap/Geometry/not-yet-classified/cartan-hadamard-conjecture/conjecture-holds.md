# Conjecture holds

Claimed to hold (unrefereed): Target: for every manifold dimension n+1 >= 2, every smooth bounded domain {rho <
0} in a Cartan-Hadamard manifold satisfies (n+1)^(n+1) omega_{n+1} |Omega|^n <= |dOmega|^(n+1)
(sharp Euclidean constant, inequality only). The Lean theorem is the sharp Euclidean filling
inequality for compactly supported integral n-cycles, n >= 2, in proper CAT(0) spaces with
coefficient 1/((n+1) sigma_n^(1/n)) (same constant). Applied to the cycle dOmega in a
Cartan-Hadamard manifold (proper CAT(0)), uniqueness of compactly supported top-dimensional
fillings forces the filling to be Omega, which gives the target for n+1 >= 3; n+1 = 2 is Weil
(1926). The bridge from the hand-built Ambrosio-Kirchheim currents to Riemannian volume and
Hausdorff area is standard but not formalized. The Lean filling theorem has three independent
replays; a named expert (Lytchak) independently re-proved and extended it, in the same
n-th-power form and for n >= 1 (so dimension 2 too). The passage to the smooth-domain target
uses the classical constancy theorem. This mathematical bridge is justified separately and is
not part of the replayed Lean filling theorem. This records only the registered targets as
reported, unrefereed. Retained companion definitions are not promoted to proved or wanted
assertions; no external proof was replayed or imported by this migration. Source: OpenAI, "Sharp
integral fillings in CAT(0) spaces" (preprint, 23 Sep 2026; family 337), Theorem 1.1 and
Corollary 1.2; companion "Generalized Cartan-Hadamard isoperimetry and Euclidean equality
rigidity",
https://github.com/openai/math/blob/main/preprints/Sharp-integral-fillings-in-CAT(0)-spaces-September-23-2026/paper.pdf;
cert-machine (GitHub account carlostoledo1891, C. Toledo; third party, no OpenAI affiliation
stated), independent replay of ComparatorChallenges/SharpCAT0Filling.json; cert-machine
Comparator replay (run 38051470892),
https://github.com/carlostoledo1891/cert-machine/blob/3e3937cd5e4a4cacd451447c4ed8033eb0340521/corpus/openai-math/kernel-runs/38051470892/SharpCAT0Filling.json;
MathVet (T. Virk; self-described independent, pre-referee statement-fidelity reviewer of AI Lean
formalizations, no lab affiliation or funding), independent replay of
ComparatorChallenges/SharpCAT0Filling.json,
https://github.com/mathvet/mathvet/blob/main/reviews/openai-math/evidence/cloud/SharpCAT0Filling.comparator.txt;
Corpus replay in GitHub repo nealmcb/openai-math-lean-tooling (third party), independent replay
of SharpCAT0Filling,
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/cmp-all/configs.csv;
A. Lytchak, Euclidean filling inequalities in CAT(0) spaces, arXiv:2611.13159 (9 Nov 2026),
https://arxiv.org/abs/2611.13159; Agnoletto, Da Silva, Nardulli, Resende, arXiv:2610.37817,
https://arxiv.org/abs/2610.37817; Chen, Ghomi, Wang, arXiv:2609.20517 (independent, unrefereed),
https://arxiv.org/abs/2609.20517. Moved from
`OpenConjectures/Geometry/CartanHadamardConjecture`.

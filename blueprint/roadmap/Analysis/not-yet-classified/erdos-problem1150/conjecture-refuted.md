# Conjecture refuted

Claimed not to hold (unrefereed): Target: exists c>0, eventually every degree-n +-1 polynomial has sup > (1+c)
sqrt n on the circle. Lean gives, for N=n+1 coefficients, a polynomial with natDegree n and sup
<= (1+eta) sqrt(n+1) < (1+c) sqrt n for small eta and large n. Replayed
AsymptoticallyMinimalLittlewood gives, for every c>0 and large n, a degree-n +-1 polynomial with
sup <= (1+eta) sqrt(n+1) < (1+c) sqrt n, negating the target. This records only the registered
targets as reported, unrefereed. Retained companion definitions are not promoted to proved or
wanted assertions; no external proof was replayed or imported by this migration. Source: OpenAI,
"Asymptotically minimal maxima of real Littlewood polynomials" (Sep 23 2026); see also
"Ultraflat real Littlewood polynomials" (Oct 5 2026),
https://github.com/openai/math/blob/main/preprints/Asymptotically-minimal-maxima-of-real-Littlewood-polynomials-September-23-2026/paper.pdf;
Neal McBurnett (nealmcb/openai-math-lean-tooling), comparator as shipped, Lean kernel,
independent replay of ComparatorChallenges/AsymptoticallyMinimalLittlewood.json (solution module
OAI.Analysis.Littlewood.Main),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/cmp-all/configs.csv.
Moved from `OpenConjectures/Analysis/ErdosProblem1150`.

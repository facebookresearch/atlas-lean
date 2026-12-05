# Conjecture refuted

Claimed not to hold (unrefereed): Target: exists A>0 with sum_{k=1..n} c_k^2 > A n^2 for every +-1 sequence of
degree n. Parseval gives 2 sum c_k^2 = ||P||_4^4 - N^2 <= (||P||_inf^2 - N) N <= ((1+eta)^2-1)
N^2 for the Lean polynomials, which is below A n^2 once eta is small and n large. Parseval with
the replayed sup bound gives autocorrelation energy <= ((1+eta)^2-1) N^2/2, below A n^2 for
small eta; the replayed finite-flatness theorem (p=4) gives the same conclusion independently.
This records external mathematics; no external Lean proof was replayed or imported by this
migration. Source: OpenAI, "Asymptotically minimal maxima of real Littlewood polynomials" (Sep
23 2026); see also "Ultraflat real Littlewood polynomials" (Oct 5 2026),
https://github.com/openai/math/blob/main/preprints/Asymptotically-minimal-maxima-of-real-Littlewood-polynomials-September-23-2026/paper.pdf;
Neal McBurnett (nealmcb/openai-math-lean-tooling), comparator as shipped, Lean kernel,
independent replay of ComparatorChallenges/AsymptoticallyMinimalLittlewood.json (solution module
OAI.Analysis.Littlewood.Main),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/cmp-all/configs.csv.
Moved from `OpenConjectures/Analysis/KeoghBinaryAutocorrelationLowerBound`.

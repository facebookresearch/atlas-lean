# Statement holds

Claimed to hold (unrefereed): Target: all 0< n< d, n != d-1, E n-Ahlfors regular for H^n|E with uniformly
L^2-bounded hard truncations => E has big pieces of Lipschitz images. OpenAI Lean covers d>=4,
2<=n<=d-2 for regular measures with the same kernel, truncation and Lipschitz-ball-image
conclusion (mu = H^n|E, support = closure of E, same diameter). The n=1 case is classical by the
Menger-curvature method; Tolsa, arXiv:2509.26547v1, Introduction, explicitly records its
affirmative resolution. The replayed RieszQuantitative statement (d>=4, 2<=n<=d-2, any regular
ADR measure with Riesz L^2 bound, conclusion big Lipschitz ball images at every x in the support
and admissible r) applied to mu = H^n|E gives the target for 2<=n<=d-2 including unbounded E;
n=1 is known. Not in the Zenodo 189-config scope; the cited nealmcb replay covers it. The
higher-codimension conclusion here relies on formal replay rather than an expert certification
of the manuscript. This records only the registered targets as reported, unrefereed. Retained
companion definitions are not promoted to proved or wanted assertions; no external proof was
replayed or imported by this migration. Source: OpenAI, "Riesz transforms and uniform
rectifiability in higher codimension" (Sep 24 2026),
https://github.com/openai/math/blob/main/preprints/Riesz-transforms-and-uniform-rectifiability-in-higher-codimension-September-24-2026/paper.pdf;
Neal McBurnett (nealmcb/openai-math-lean-tooling), comparator as shipped, Lean kernel,
independent replay of ComparatorChallenges/RieszQuantitative.json (solution module
OAI.Analysis.RieszRectifiability.Main),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/cmp-all/configs.csv;
Xavier Tolsa, Riesz transforms and the BAUPP and BWGL criteria for uniform rectifiability
(2025), Introduction, https://arxiv.org/html/2509.26547v1. Moved from
`OpenConjectures/Analysis/HigherDimensionalRieszTransformsAndUniformRectifiability`.

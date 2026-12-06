# Conjectural Endpoint Equality holds

Claimed to hold (unrefereed): Repo: open, IsSimplyConnected (Mathlib: SimplyConnectedSpace, so connected), two
distinct extended-boundary points, phi BijOn onto the disk with deriv nonzero; conclusion
lintegral of |phi'|^p finite for 4/3<p<4. OpenAI Lean assumes open, connected, simply connected,
nontrivial spherical boundary, DifferentiableOn, BijOn, and concludes IntegrableOn, which
implies the finite lintegral. Endpoint equality B_Bre=4 needs failure for p>=4, given by the
Koebe domain (Lean endpoint divergence plus the classical computation for p>4); the remaining
rows are classical. Replayed Lean statement implies conjecture exactly, experts confirm; after
reclassifying the four predicates as data, all nine remaining proposition targets are closed and
hold. This records external mathematics; no external Lean proof was replayed or imported by this
migration. This target is claimed to hold (unrefereed): lower bound from conjecture; B_Bre <= 4 since the Koebe domain
fails for every p>=4 (replayed BrennanSharp endpoint plus classical computation). Source:
OpenAI, "Brennan's conjecture and sharp inverse-square integral means" (Sep 24 2026),
https://github.com/openai/math/blob/main/preprints/Brennans-conjecture-and-sharp-inverse-square-integral-means-September-24-2026/paper.pdf;
Neal McBurnett (nealmcb/openai-math-lean-tooling), comparator as shipped, Lean kernel,
independent replay of ComparatorChallenges/Brennan.json (solution module
OAI.Analysis.IntegralMeans.Main),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/cmp-all/configs.csv;
Binder, Ivrii, Prause, Smirnov, "Brennan's Conjecture and the Universal Integral Means
Spectrum", arXiv:2610.23853 (Oct 16 2026), https://arxiv.org/abs/2610.23853. Moved from
`OpenConjectures/Analysis/BrennanIntegrability`.

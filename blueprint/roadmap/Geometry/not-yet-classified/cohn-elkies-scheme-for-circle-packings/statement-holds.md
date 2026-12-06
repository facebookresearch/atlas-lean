# Statement holds

Claimed to hold (unrefereed): Target: a continuous radial f with decaying f and fhat, f(0)>0, fhat(0)>0, f<=0
for |x|>=1, fhat>=0 real, f(0)/(4fhat(0)) = sqrt3/6, f = 0 on nonzero unit-minimum hexagonal
lattice points and fhat = 0 on nonzero dual points. Lean gives a radial Schwartz f with
fhat(0)=1, f(0)=2/sqrt3 (ratio sqrt3/6), fhat>=0, f<=0 off the unit ball; the lattice and dual
zeros follow from Poisson summation over the unit-minimum lattice (forced equality), not stated
in Lean. Under partial_scope the existing target is claimed to hold: the Comparator-accepted certificate
(radial Schwartz f, fhat(0)=1, f(0)=2/sqrt3, fhat >= 0, f <= 0 off the unit ball) gives every
clause directly except the lattice and dual zeros, which follow from Poisson summation over the
unit-minimum lattice at equality. This records only the registered targets as externally
resolved. Retained companion definitions are not promoted to proved or wanted assertions; no
external proof was replayed or imported by this migration. Source: OpenAI, A sharp Fourier
certificate for planar circle packing (preprint, Sep 23 2026; family 090),
https://raw.githubusercontent.com/openai/math/main/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf;
Neal McBurnett (nealmcb/openai-math-lean-tooling, independent third party), independent replay
of lean/ComparatorChallenges/PlanarPacking.json / PlanarPacking.lean,
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/cmp-all/configs.csv;
J. Reilly, Comparator and nanoda replay of the openai/math Lean corpus (Zenodo, Oct 2026),
https://zenodo.org/records/23505836; Post-Cutoff family tracker (read 31 Oct 2026),
https://postcutoff.com/science/openai-math/. Moved from
`OpenConjectures/Geometry/CohnElkiesSchemeForCirclePackings`.

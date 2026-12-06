# Current Upper Bound Thirteen Fourths holds

Claimed to hold (unrefereed): Machine-checked strict-range Bochner-Riesz in every dimension implies the 3D
conjecture and C77 = 3; the other rows are weaker bounds or the definitional lower bound. This
records external mathematics; no external Lean proof was replayed or imported by this migration.
This target is claimed to hold (unrefereed): Registered target currentUpperBoundThirteenFourths: Target: R^3, all 1 <= p
<= infinity, order > max(0, 3|1/p-1/2|-1/2): the multiplier (1-|xi|^2)_+^order has a bounded CLM
extension on L^p(R^3) agreeing on Schwartz functions; C77 = inf of thresholds = 3. Lean
bochner_riesz (n = 3) gives uniform L^p bounds on Schwartz f for every R > 0 and every p in [1,
infinity] in exactly this strict range; for p < infinity density gives the extension; for p =
infinity the critical order is 1 and order > 1 gives an L^1 kernel (convolution extension).
Fourier convention differs by dilation, covered by the all-R quantifier. Machine-checked
strict-range Bochner-Riesz in every dimension implies the 3D conjecture and C77 = 3; the other
rows are weaker bounds or the definitional lower bound. Replayed Lean uniform Bochner-Riesz
bounds on Schwartz functions for all R > 0, n >= 2, p in [1, infinity] in the strict range imply
the registered CLM-extension form (density for p < infinity; L^1 kernel for p = infinity, where
the critical order is 1). The formalization retains its documented-abstraction classification.

## Sources

- OpenAI, Local smoothing for the Euclidean wave equation (25 Oct 2026), Theorem 10.1; also family 078 Bochner-Riesz multipliers in three dimensions, https://mathcommunity.github.io/oai-math-revised/papers/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf; Published Lean statement and solution interface for BochnerRieszCriticalExponent3D, https://raw.githubusercontent.com/openai/math/main/lean/OAI/Analysis/Fourier/LocalSmoothing/Comparator.lean; Andreas Maier, AI Morning Read, https://akmaier.substack.com/p/openai-claims-local-smoothing-and; Neal McBurnett (nealmcb), independent replay of LocalSmoothing (theorem bochner_riesz), https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/update-7ef5c0c/RUNS.md. Moved from `OpenConjectures/Analysis/BochnerRieszCriticalExponent3D`.

# Goodwin operon model with state-dependent transcription and translation delays

Let `aM, aI > 0` and any real `μ` (no `μ ≥ 0` or separate positivity hypothesis on `vM, vI` is needed), let the concentrations `M`, `I`, `E` be nonnegative at all real times, let `f` be a free-operator fraction (`IsFeedback`), and let the delays `τM`, `τI` be nonnegative for `t ≥ 0` and
meet the transcription and translation thresholds (`HasThresholdDelays`). Then:
* positive lower and upper velocity bounds give the delay bounds
  `aM / vMmax ≤ τM(t) ≤ aM / vMmin` and `aI / vImax ≤ τI(t) ≤ aI / vImin` for every `t ≥ 0`;
* constant positive velocities `cM`, `cI` give the positive constant delays `aM / cM`, `aI / cI`
  and velocity ratios one; with these constant velocities and zero growth `μ = 0`, the operon
  equations (`HasDynamics`) hold exactly when the constant-delay Goodwin equations
  (`HasGoodwinDynamics`) hold;
* the Goodwin equations with zero delays are the instantaneous model with `F = βM f`.

Gedeon et al. (2022) assume $\mu \ge 0$ and positive velocities; the more general statement without those assumptions is derived here.

## Sources

- T. Gedeon, A. R. Humphries, M. C. Mackey, H.-O. Walther and Z. Wang, "Operon dynamics with state dependent transcription and/or translation delays", J. Math. Biol. 84 (2022), article 2, Sections 2.1–2.5, Equations (2.1)–(2.22), Table 1, https://doi.org/10.1007/s00285-021-01693-0.

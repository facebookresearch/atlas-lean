# Drug-window-constrained optimal control of tumor diffusion

The source couples a reaction–diffusion equation for tumor-cell density to a spatially uniform,
one-compartment drug concentration. The supply is chosen to minimize tumor burden and quadratic
supply cost while keeping the concentration below a toxicity ceiling throughout treatment and above
an efficacy floor after a loading period.

Here $M_0 > 0$ is the constant in the one-compartment drug-concentration equation,
$T$ is the treatment horizon, $t_0 > 0$ is the loading time after which the lower
concentration constraint applies, and $s_-$ and $s_+$ are respectively the efficacy floor
and toxicity ceiling for the normalized drug concentration. The source's condition (6) of
Theorem 1 is

$$
\frac{1 - e^{-M_0 T}}{1 - e^{-M_0 t_0}}\,s_- \leq s_+.
$$

## Result pages

The five canonical pages below correspond to Lemma 2 and Theorems 1–4 of
arXiv:2407.08345v1, and every lemma or theorem locator here refers to that version:

- [Well-posedness of the tumor-density state equation](../../exists-unique-is-state.md) — Lemma 2.
- [Existence of a drug-window-constrained optimal control](../../exists-is-optimal.md) — Theorem 1.
- [Existence of a penalized optimal control](../../exists-is-penalty-optimal.md) — Theorem 2.
- [Penalty approximation of the drug-window-constrained optimal control](../../exists-tendsto-is-optimal.md) — Theorem 3.
- [Optimality system of the penalized tumor-control problem](../../exists-is-adjoint-state.md) — Theorem 4.

The penalty-approximation page keeps the compatibility condition above. Although the printed heading
of Theorem 3 lists only conditions (i)–(ii), its proof starts from a solution of the constrained problem
whose existence Theorem 1 establishes under that compatibility condition. Without it, the therapeutic
window can be empty.

## Sources

- Andrey Kovtanyuk, Christina Kuttler, Kristina Koshel and Alexander Chebotarev, "Inverse Extremal
  Problem for an Anti-Tumor Therapy Model", in *2024 Days on Diffraction (DD)* (2024), 90–95,
  <https://doi.org/10.1109/dd62861.2024.10767971>.
- Andrey Kovtanyuk, Christina Kuttler, Kristina Koshel and Alexander Chebotarev, "Inverse extremal
  problem for an anti-tumor therapy model", arXiv (2024), Section 2, Lemma 2 and Theorems 1–4,
  <https://doi.org/10.48550/arXiv.2407.08345>.

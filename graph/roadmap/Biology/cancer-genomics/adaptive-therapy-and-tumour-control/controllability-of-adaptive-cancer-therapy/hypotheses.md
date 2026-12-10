# Hypotheses of the model

The conditions of Thomsen and Dubbeldam (Section 2) on the
model's functions:

* `b₀`, `b₁` and `c` are smooth, `c` is positive, and `k` is `C¹`;
* H1: `k⁻¹(0) = {0}` and `k'(0) > 0` (the trait evolves only while cells are present);
* H2: `b₁(u) > 0` and `b₁'(u) < 0` (log-kill, with an efficacy that decreases with resistance;
  the affine form `b(u, a) = b₀(u) - a b₁(u)` is `Model.growth`);
* H3: `c'(u) / c(u) > b₁'(u) / b₁(u)` for all `u` (fitness maxima shift toward higher resistance
  as the dose increases);
* H4: for every dose `a`, the landscape `h(·, a)` has finitely many critical points (so each is
  isolated), and for every dose `a ≥ 0`, `h(u, a) → -∞` as `|u| → ∞`.

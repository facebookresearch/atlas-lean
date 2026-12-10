# Classical solution of the phenotype-structured model under a constant dose

A function
`n : ℝ → ℝ → ℝ`, with `n x t` the density at phenotype `x` and time `t`, solves the model with
initial datum `n₀ : ℝ → ℝ` when

* `(x, t) ↦ n x t` is `C²` on `ℝ × (0, ∞)`;
* `n x t ≥ 0` and `x ↦ n x t` is integrable for every `t > 0`;
* the total number `ρ(t) = totalNumber (n · t)` is continuous on `(0, ∞)`;
* for every `x` and `t > 0`,
  `∂ₜ n(x, t) = β ∂ₓₓ n(x, t) + R(x, ρ(t), C) n(x, t)` with `R = fitness γ η d C`, the time
  derivative written `deriv (fun s => n x s) t` and the second phenotype derivative
  `iteratedDeriv 2 (fun y => n y t) x`;
* for every `t > 0` and every `q`, `iteratedDeriv q (fun y => n y t)` tends to `0` along
  `cocompact ℝ`;
* `∫ |n(x, t) - n₀(x)| dx → 0` as `t → 0⁺` (Bochner integral).

## Sources

- T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell populations through the mathematical lens of phenotype-structured equations", *Biology Direct* 11 (2016), 43, Methods, Eqs. (1) and (3)–(7). https://doi.org/10.1186/s13062-016-0143-4

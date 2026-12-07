# The Lie product formula

**The Lie product formula** (a.k.a. the **Trotter product formula**; Nielsen & Chuang, *Quantum
Computation and Quantum Information*, Theorem 4.3). In a Banach algebra `𝔸` (here a complete normed
`ℝ`-algebra with `‖1‖ = 1`), for any `x y : 𝔸`, `lim (exp(x/n) exp(y/n))ⁿ = exp(x + y)`, i.e.
`Tendsto (fun n => (exp (n⁻¹ • x) * exp (n⁻¹ • y)) ^ n) atTop (𝓝 (exp (x + y)))`. This holds even
when `x` and `y` do **not** commute.

## Remarks

Nielsen and Chuang state Theorem 4.3 for Hermitian operators `A` and `B`: “Let A and B be Hermitian
operators.”

## Sources

- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge
  University Press (2000), Theorem 4.3 (Trotter formula), p. 207.
- Formalized by Axiomatic AI as `NormedSpace.tendsto_pow_exp_smul_mul_exp_smul` in
  `AxQM/ToMathlib/Analysis/Normed/Algebra/LieTrotter.lean` (Axiomatic-AI/AxQM, branch `independent`,
  commit `2ccf167`).

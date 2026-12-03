/-
# Nielsen and Chuang, Chapter 4: exponential-splitting and rotation statements from AxQM

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4): the statements below are
taken from Axiomatic-AI/AxQM at commit 2ccf167efca86eb5164f1df8cedb72b84626b479 (branch
`independent`), "AxQM, a proof-synthesis benchmark for quantum computing and quantum
information, Copyright (c) 2026 Axiomatic AI", whose source files carry the header "Copyright
(c) 2026 Axiomatic_AI. All rights reserved. Released under Apache 2.0 license as described in
the file LICENSE. Authors: Winston Yin, Frank Koppens." Files:
`AxQM/ToMathlib/Analysis/Normed/Algebra/ExponentialSplitting.lean`,
`AxQM/ToMathlib/Analysis/Normed/Algebra/LieTrotter.lean`. AxQM's NOTICE file states that each
task is a Lean 4 statement of a result or exercise from *Quantum Computation and Quantum
Information* by Michael A. Nielsen and Isaac L. Chuang (Cambridge University Press), cited by
item number, that the book is not reproduced and no passage of it is quoted, and that rights in
the book remain with its rights holders; the attribution notices of that NOTICE file that
pertain to this file are reproduced in `WantedExt/Sources/AxQM.md`. Changes made: each `theorem
… := sorry` became a Batteries `theorem_wanted`, renamed to the unqualified name shown and
placed in namespace `MathlibExt.QuantumInformation.NielsenChuang.Chapter4Wanted` (the source
namespace is opened instead of entered); each statement keeps its source context in its own
section; `import`s are replaced by `public import Mathlib`. Mathematical statements are
unchanged.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib

@[expose] public section

namespace MathlibExt.QuantumInformation.NielsenChuang.Chapter4Wanted

section
open Asymptotics Filter Topology
open NormedSpace
variable {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
/-- **The symmetric (Strang) splitting.** In a Banach algebra, as `t → 0`, `exp(t•(x+y)) -
exp((t/2)•x) exp(t•y) exp((t/2)•x) = O(t³)`.

This is Nielsen & Chuang, *Quantum Computation and Quantum Information*, Exercise 4.49, equation
(4.104).

Source: Nielsen and Chuang, *Quantum Computation and Quantum Information*, Exercise 4.49;
formalized by Axiomatic AI as
`NormedSpace.isBigO_exp_smul_add_sub_exp_half_smul_mul_exp_smul_mul_exp_half_smul` in
`AxQM/ToMathlib/Analysis/Normed/Algebra/ExponentialSplitting.lean` (Axiomatic-AI/AxQM, branch
`independent`, 2ccf167; difficulty band moderate).
-/
public theorem_wanted isBigO_exp_smul_add_sub_exp_half_smul_mul_exp_smul_mul_exp_half_smul
    (x y : 𝔸) :
    (fun t : ℝ => exp (t • (x + y))
        - exp ((t / 2) • x) * exp (t • y) * exp ((t / 2) • x)) =O[𝓝 0] (fun t : ℝ => t ^ 3)
end

section
open Asymptotics Filter Topology
open NormedSpace
variable {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
/-- **First-order error of the Lie–Trotter splitting of two exponentials.** In a Banach algebra, as
`t → 0`,
`exp(t•(x+y)) - exp(t•x) exp(t•y) = O(t²)`,
so replacing `exp(t•(x+y))` by the ordered product `exp(t•x) exp(t•y)` incurs only a second-order
error, even when `x` and `y` do **not** commute.

This is Nielsen & Chuang, *Quantum Computation and Quantum Information*, Exercise 4.49, equation
(4.103): with `x = i·A`, `y = i·B` it reads `e^{i(A+B)Δt} = e^{iAΔt} e^{iBΔt} + O(Δt²)`.

Source: Nielsen and Chuang, *Quantum Computation and Quantum Information*, Exercise 4.49;
formalized by Axiomatic AI as `NormedSpace.isBigO_exp_smul_add_sub_exp_smul_mul_exp_smul` in
`AxQM/ToMathlib/Analysis/Normed/Algebra/ExponentialSplitting.lean` (Axiomatic-AI/AxQM, branch
`independent`, 2ccf167; difficulty band moderate).
-/
public theorem_wanted isBigO_exp_smul_add_sub_exp_smul_mul_exp_smul (x y : 𝔸) :
    (fun t : ℝ => exp (t • (x + y)) - exp (t • x) * exp (t • y)) =O[𝓝 0]
      (fun t : ℝ => t ^ 2)
end

section
open Asymptotics Filter Topology
open NormedSpace
variable {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
/-- **The second-order Baker–Campbell–Hausdorff formula.** In a Banach algebra, as `t → 0`,
`exp(t•(x+y)) - exp(t•x) exp(t•y) exp(-½t²•⁅x, y⁆) = O(t³)`, where `⁅x, y⁆ = xy - yx` is the
commutator. So the symmetric second-order correction that turns the naive splitting `exp(t•x)
exp(t•y)` into an `O(t³)` approximation of `exp(t•(x+y))` is exactly `exp(-½t²•⁅x, y⁆)`.

This is Nielsen & Chuang, *Quantum Computation and Quantum Information*, Exercise 4.49, equation
(4.105): `e^{(A+B)Δt} = e^{AΔt} e^{BΔt} e^{-½[A,B]Δt²} + O(Δt³)`. The exponent `t²•(-½•⁅x, y⁆)`
of the third factor is `-½[x, y]Δt²`.

Source: Nielsen and Chuang, *Quantum Computation and Quantum Information*, Exercise 4.49;
formalized by Axiomatic AI as
`NormedSpace.isBigO_exp_smul_add_sub_exp_smul_mul_exp_smul_mul_exp_lie` in
`AxQM/ToMathlib/Analysis/Normed/Algebra/ExponentialSplitting.lean` (Axiomatic-AI/AxQM, branch
`independent`, 2ccf167; difficulty band moderate).
-/
public theorem_wanted isBigO_exp_smul_add_sub_exp_smul_mul_exp_smul_mul_exp_lie (x y : 𝔸) :
    (fun t : ℝ => exp (t • (x + y))
        - exp (t • x) * exp (t • y) * exp (t ^ 2 • ((-2⁻¹ : ℝ) • ⁅x, y⁆))) =O[𝓝 0]
      (fun t : ℝ => t ^ 3)
end

section
open Filter Topology
variable {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸]
open NormedSpace
variable [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
/-- **The Lie product formula** (a.k.a. the **Trotter product formula**; Nielsen & Chuang, *Quantum
Computation and Quantum Information*, Theorem 4.3). In a Banach algebra `𝔸`, for any `x y : 𝔸`,
`lim (exp(x/n) exp(y/n))ⁿ = exp(x + y)`, i.e. `Tendsto (fun n => (exp (n⁻¹ • x) * exp (n⁻¹ • y))
^ n) atTop (𝓝 (exp (x + y)))`. This holds even when `x` and `y` do **not** commute.

Source: Nielsen and Chuang, *Quantum Computation and Quantum Information*, Theorem 4.3;
formalized by Axiomatic AI as `NormedSpace.tendsto_pow_exp_smul_mul_exp_smul` in
`AxQM/ToMathlib/Analysis/Normed/Algebra/LieTrotter.lean` (Axiomatic-AI/AxQM, branch
`independent`, 2ccf167; difficulty band small).
-/
public theorem_wanted tendsto_pow_exp_smul_mul_exp_smul (x y : 𝔸) :
    Tendsto (fun n : ℕ => (exp ((n : ℝ)⁻¹ • x) * exp ((n : ℝ)⁻¹ • y)) ^ n) atTop
      (𝓝 (exp (x + y)))
end

end MathlibExt.QuantumInformation.NielsenChuang.Chapter4Wanted

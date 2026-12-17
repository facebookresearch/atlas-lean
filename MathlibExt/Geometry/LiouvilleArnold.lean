/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The standard Poisson bracket on ℝ²ⁿ and Liouville integrability

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Geometry.LiouvilleArnold` —
liouville_arnold (manifest `manifests/problems/liouville_arnold.toml`, rev 1,
submitter Kim Morrison, status archived) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.Geometry.LiouvilleArnoldWanted` namespace.
Mathematical statements are unchanged. Later change (ATLAS, 2026): the docstrings were
restated to match the Lean statements, and the definitions `E`, `idxP`, `idxQ`,
`poissonBracket`, `IsLiouvilleIntegrable` and `levelSet` moved from
`WantedExt/Geometry/LiouvilleArnoldWanted.lean` to this MathlibExt module, keeping their names
and definitions; the theorem `liouville_arnold` stays in that wanted module.
-/
module

public import Mathlib

/-!
# The standard Poisson bracket on ℝ²ⁿ and Liouville integrability

The model space `E n := EuclideanSpace ℝ (Fin (2n))` with coordinates `pᵢ = xᵢ` and `qᵢ = x_{n+i}`,
the Poisson bracket of the standard symplectic form `ω₀ = ∑ᵢ dpᵢ ∧ dqᵢ`, Liouville integrable
systems of `n` functions on a subset of `ℝ²ⁿ`, and their joint level sets.

Source: O. Knill, *Some Fundamental Theorems in Mathematics*, §45 (the Liouville–Arnold theorem).
-/

@[expose] public section

-- The declarations keep their names from the wanted module, whose namespace repeats `Geometry`.
set_option linter.dupNamespace false

namespace MathlibExt.Geometry.LiouvilleArnoldWanted.Geometry.LiouvilleArnold

open Set
open scoped ContDiff

/-- **The model space $\mathbb{R}^{2n}$ of the Liouville–Arnold theorem.** For a natural number
$n$, $E_n$ is the Euclidean space $\mathbb{R}^{2n}$, with coordinates indexed by
$0, \dots, 2n-1$ and the standard inner product. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (2 * n))

/-- **Liouville–Arnold coordinates: index of $p_i$.** For $i \in \{0, \dots, n-1\}$, the
coordinate $p_i$ of $\mathbb{R}^{2n}$ is coordinate number $i$: this map sends $i$ to the same
number $i$, regarded as an index in $\{0, \dots, 2n-1\}$. -/
def idxP {n : ℕ} (i : Fin n) : Fin (2 * n) :=
  ⟨i.val, by have := i.isLt; omega⟩

/-- **Liouville–Arnold coordinates: index of $q_i$.** For $i \in \{0, \dots, n-1\}$, the
coordinate $q_i$ of $\mathbb{R}^{2n}$ is coordinate number $n + i$: this map sends $i$ to
$n + i \in \{0, \dots, 2n-1\}$. -/
def idxQ {n : ℕ} (i : Fin n) : Fin (2 * n) :=
  ⟨i.val + n, by have := i.isLt; omega⟩

/-- **Standard Poisson bracket on $\mathbb{R}^{2n}$.** Write the coordinates of a point
$x \in \mathbb{R}^{2n}$ as $p_i = x_i$ and $q_i = x_{n+i}$ for $i = 0, \dots, n-1$. For functions
$F, G \colon \mathbb{R}^{2n} \to \mathbb{R}$, the Poisson bracket for the symplectic form
$\omega_0 = \sum_i dp_i \wedge dq_i$ is the function
$$
\{F, G\}(x) = \sum_{i=0}^{n-1} \left( \frac{\partial F}{\partial p_i}(x)
\frac{\partial G}{\partial q_i}(x) - \frac{\partial F}{\partial q_i}(x)
\frac{\partial G}{\partial p_i}(x) \right).
$$

Partial derivatives are read off the Fréchet derivative, which is taken to be zero at points
where the function is not differentiable. -/
noncomputable def poissonBracket {n : ℕ} (F G : E n → ℝ) (x : E n) : ℝ :=
  ∑ i : Fin n,
    (fderiv ℝ F x (EuclideanSpace.single (idxP i) (1 : ℝ)) *
        fderiv ℝ G x (EuclideanSpace.single (idxQ i) (1 : ℝ))
      - fderiv ℝ F x (EuclideanSpace.single (idxQ i) (1 : ℝ)) *
        fderiv ℝ G x (EuclideanSpace.single (idxP i) (1 : ℝ)))

/-- **Liouville integrable system on a subset of $\mathbb{R}^{2n}$.** Functions
$F_0, \dots, F_{n-1} \colon \mathbb{R}^{2n} \to \mathbb{R}$ are Liouville integrable on a set
$U \subseteq \mathbb{R}^{2n}$ if each $F_i$ is $C^\infty$ on $U$, the Poisson brackets
$\{F_i, F_j\}$ vanish at every point of $U$ for all $i, j$, and at every $x \in U$ the
Fréchet derivatives $dF_0(x), \dots, dF_{n-1}(x)$ are linearly independent over $\mathbb{R}$.

The set $U$ is not required to be open; the Liouville–Arnold theorem assumes this separately. -/
def IsLiouvilleIntegrable {n : ℕ} (F : Fin n → E n → ℝ) (U : Set (E n)) : Prop :=
  (∀ i, ContDiffOn ℝ ∞ (F i) U) ∧
  (∀ i j, ∀ x ∈ U, poissonBracket (F i) (F j) x = 0) ∧
  (∀ x ∈ U, LinearIndependent ℝ (fun i => fderiv ℝ (F i) x))

/-- **Common level set of $n$ functions on $\mathbb{R}^{2n}$.** For functions
$F_0, \dots, F_{n-1} \colon \mathbb{R}^{2n} \to \mathbb{R}$ and values
$c_0, \dots, c_{n-1} \in \mathbb{R}$, the common level set is
$\{x \in \mathbb{R}^{2n} : F_i(x) = c_i \text{ for all } i\}$. -/
def levelSet {n : ℕ} (F : Fin n → E n → ℝ) (c : Fin n → ℝ) : Set (E n) :=
  {x | ∀ i, F i x = c i}

end MathlibExt.Geometry.LiouvilleArnoldWanted.Geometry.LiouvilleArnold

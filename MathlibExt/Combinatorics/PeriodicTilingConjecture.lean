/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Combinatorics.PeriodicTilingConjecture`,
problem `annals_periodic_tiling_conjecture` (submitter David Ledvinka), whose statement is taken
from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14),
`AnnalsChallenge/AnnalsOfMathematics/2024-200-1-PeriodicTilingConjecture.lean`.
Licensed under the Apache License, Version 2.0 (the "License"); you may not use these
portions except in compliance with the License. You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the
License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND,
either express or implied. See the License for the specific language governing permissions
and limitations under the License. lean-eval ships no `NOTICE` file.

Modification notice (Apache License 2.0, Section 4). ATLAS placed the theorem statements in
the present namespace and converted them to Batteries wanted declarations. They moved here from
`WantedExt` with unchanged names, statements and docstrings when they were proved. The proofs
are original to ATLAS.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Continuous
public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Encoding
public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Lattice
public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Systems

/-!
# A counterexample to the periodic tiling conjecture

The main results of R. Greenfeld and T. Tao, *A counterexample to the periodic tiling
conjecture*, Ann. of Math. 200 (2024), 301–363: an aperiodic translational tile in `ℤ² × G₀` for
a finite abelian group `G₀` (Theorem 1.4), in `ℤ^d` for all large `d` (Corollary 1.6), and in
`ℝ^d` for all large `d` (Corollary 1.7).

The proof follows the paper: an aperiodic "Sudoku puzzle" (Theorem 7.8) is encoded as an
aperiodic weakly expressible property (Theorem 4.16), hence as an aperiodic system of tiling
equations (Theorem 4.1) and a single aperiodic tiling equation (Theorem 3.1); the reduction of
Meyerovitch, Sanadhya and Solomon lifts it to `ℤ^d`, and a rigid cube lifts that to `ℝ^d`
(Theorem 2.1).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTilingConjectureWanted

set_option autoImplicit false

namespace PeriodicTilingConjecture

open Filter Bornology MeasureTheory
open MathlibExt.Combinatorics.PeriodicTiling

/--
**Greenfeld–Tao counterexample to the periodic tiling conjecture.** There exist a finite abelian
group $G_0$ and a finite non-empty set $F \subseteq \mathbb{Z}^2 \times G_0$ that forms an
aperiodic tiling equation in the group $\mathbb{Z}^2 \times G_0$.

Source: R. Greenfeld and T. Tao, `A counterexample to the periodic tiling conjecture`, Annals of Math, 200 (1) 2024. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2024-200-1-PeriodicTilingConjecture.lean Via leanprover/lean-eval@38361be, problem `annals_periodic_tiling_conjecture`.
-/
theorem theorem_1_4 : ∃ (G₀ : Type) (_ : AddCommGroup G₀) (_ : Finite G₀),
    ∃ F : Set (ℤ × ℤ × G₀), F.Finite ∧ F.Nonempty ∧ IsAperiodicTilingEquation F := by
  obtain ⟨W, _, M, P, hP, hap⟩ := exists_weaklyExpressible_aperiodic
  obtain ⟨K, _, _, m, F, hm, hfin, hne, hsys⟩ :=
    exists_aperiodicTilingSystem_of_weaklyExpressible hP hap
  obtain ⟨r, F', hF'fin, hF'ne, hF'⟩ :=
    exists_aperiodicTilingEquation_of_system F hm hfin hne hsys
  let e : (BGroup × K) × ZMod (2 ^ r) ≃+
      ℤ × ℤ × ((ZMod 2 × ZMod 2 × ZMod 2) × K × ZMod (2 ^ r)) :=
    { toFun := fun p => (p.1.1.1, p.1.1.2.1, (p.1.1.2.2, p.1.2, p.2))
      invFun := fun q => (((q.1, q.2.1, q.2.2.1), q.2.2.2.1), q.2.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  exact ⟨_, inferInstance, inferInstance, e '' F', hF'fin.image _, hF'ne.image _,
    MathlibExt.Combinatorics.PeriodicTiling.IsAperiodicTilingEquation.image_addEquiv e hF'⟩

/--
**Aperiodic tiling equations in high-dimensional integer lattices.** There is a natural number
$d_0$ such that for every natural number $d \ge d_0$ there exists a finite non-empty set
$F \subseteq \mathbb{Z}^d$ that forms an aperiodic tiling equation in $\mathbb{Z}^d$.

Source: R. Greenfeld and T. Tao, `A counterexample to the periodic tiling conjecture`, Annals of Math, 200 (1) 2024. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2024-200-1-PeriodicTilingConjecture.lean Via leanprover/lean-eval@38361be, problem `annals_periodic_tiling_conjecture`.
-/
theorem corollary_1_6 : ∀ᶠ d in atTop, ∃ (F : Set (Fin d → ℤ)),
    F.Finite ∧ F.Nonempty ∧ IsAperiodicTilingEquation F :=
  eventually_aperiodic_lattice_of_aperiodic theorem_1_4

/--
**Aperiodic continuous tiling equations in high-dimensional Euclidean space.** There is a natural
number $d_0$ such that for every natural number $d \ge d_0$ there exists a bounded measurable set
$\sigma \subseteq \mathbb{R}^d$ of positive Lebesgue measure that forms an aperiodic continuous
tiling equation.

Source: R. Greenfeld and T. Tao, `A counterexample to the periodic tiling conjecture`, Annals of Math, 200 (1) 2024. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2024-200-1-PeriodicTilingConjecture.lean Via leanprover/lean-eval@38361be, problem `annals_periodic_tiling_conjecture`.
-/
theorem corollary_1_7 : ∀ᶠ d in atTop, ∃ σ : Set (Fin d → ℝ), IsBounded σ ∧ MeasurableSet σ ∧
    0 < volume σ ∧ IsAperiodicContinuousTilingEquation σ :=
  (corollary_1_6.and (eventually_ge_atTop 1)).mono fun _ ⟨⟨_, hfin, hne, h⟩, hd⟩ =>
    exists_aperiodicContinuous_of_aperiodic hd hfin hne h

end PeriodicTilingConjecture

end MathlibExt.Combinatorics.PeriodicTilingConjectureWanted

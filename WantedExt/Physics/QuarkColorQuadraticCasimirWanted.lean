/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Physlib.Mathematics.Groups.SpecialUnitary.LieAlgebra.GellMann.SpecialCases

/-! # Quadratic Casimir of the quark color representation -/

namespace WantedExt.Physics

/-- Let `T a = λᵃ / 2` be the generators of the fundamental representation of `SU(3)` on `ℂ³`,
where `λᵃ` are the eight standard Gell-Mann matrices, indexed by `Fin 8` in the order
`λ₁, …, λ₈` using `SULieAlgebra.GellMannIndex.equivThree`. With the normalization
`Matrix.trace (T a * T b) = δₐᵦ / 2`, their quadratic Casimir is
`∑ a, T a * T a = (4 / 3) • I₃`. Products are products of the underlying complex matrices.

Sources: Particle Data Group, *Quantum Chromodynamics* (2024), §9.1, pp. 1–2,
https://pdg.lbl.gov/2024/reviews/rpp2024-rev-qcd.pdf; D. Tong, *The Standard Model*,
ch. 3, Eqs. (3.4)–(3.6), and §3.1.4, Eqs. (3.27) and (3.31),
https://www.damtp.cam.ac.uk/user/tong/sm/standardmodel.pdf. -/
public theorem_wanted quarkColor_quadraticCasimir
    (T : Fin 8 → Matrix (Fin 3) (Fin 3) ℂ)
    (hGenerators : ∀ a : Fin 8, T a = (1 / 2 : ℂ) •
      (SULieAlgebra.gellMannMatrices (SULieAlgebra.GellMannIndex.equivThree.symm a)).1)
    (hNormalization : ∀ a b : Fin 8,
      Matrix.trace (T a * T b) = if a = b then (1 / 2 : ℂ) else 0) :
    ∑ a : Fin 8, T a * T a = (4 / 3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)

end WantedExt.Physics

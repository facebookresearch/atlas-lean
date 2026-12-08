/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Breit–Rabi energies for electronic spin one-half -/

open Matrix Filter Topology
open scoped Kronecker

namespace WantedExt.Physics

/-- The Breit–Rabi formula in units `ℏ = 1`, with nuclear spin `I = n / 2`, `n > 0`,
electronic spin `J = 1/2`, positive hyperfine constant `A` and Bohr magneton `μ`, and arbitrary
real `gJ`, `gI` and magnetic field `B`. The product basis is `|m_I, m_J⟩`, with
`m_I = -I + i` and electronic indices `0, 1` denoting `+1/2, -1/2`. The nuclear raising
matrix has the normalized spin coefficients `sqrt ((n - i) * (i + 1))`; its transpose is
the lowering matrix. Thus `dot` is `I_z J_z + (I₊ J₋ + I₋ J₊)/2 = I · J`, and
`H B = A I · J + μ B (gJ J_z - gI I_z)`. The negative nuclear Zeeman convention gives
`x B = (gJ + gI) μ B / Δ`, with `Δ = A (I + 1/2)`.

The eigenspaces of `F_z = I_z + J_z` form a direct sum of invariant blocks. For `s ∈ {+1, −1}`, the
stretched block `m = s*(I + 1/2)` is one-dimensional, with energy
`I*Δ/(2*I+1) + s*μ*B*(gJ/2 − I*gI)`. For `m = −I + 1/2, …, I − 1/2`, the ordered product basis is
`|m − 1/2, +1/2⟩`, `|m + 1/2, −1/2⟩`. Write `r_m(t) = sqrt(1 + 4*m*t/(2*I+1) + t^2)`. The two
energies are `E_s(B) = −Δ/(2*(2*I+1)) − gI*μ*m*B + s*Δ*r_m(x B)/2`, with `E_−(B) < E_+(B)`; together
with the stretched energies these exhaust the spectrum. The signs label the upper and lower energy
branches, not a total-spin measurement at nonzero field. At zero field `r_m(0) = 1`, so
`E_s(0) = −Δ/(2*(2*I+1)) + s*Δ/2`; the derivative with respect to `B` there is
`(−gI + s*(gJ+gI)/(2*I+1))*μ*m`. As `|t| → ∞`, `r_m(t) − |t| − 2*m*sign(t)/(2*I+1) → 0`. In the
normalized traceless block, the first diagonal entry minus `sign(t)` and the off-diagonal entry both
tend to zero. These limits use the dimensionless parameter `t` itself and do not require
`gJ + gI ≠ 0`.

Source: the supplied Breit–Rabi statement, citing G. Breit and I. I. Rabi,
“Measurement of Nuclear Spin”, Physical Review 38 (1931), 2082–2083,
https://doi.org/10.1103/PhysRev.38.2082.2; C. J. Foot, *Atomic Physics*, Oxford University
Press (2005), §6.3, Eq. (6.30), pp. 113–116; G. K. Woodgate, *Elementary Atomic Structure*,
2nd ed., Oxford University Press (1980), Chapter 9. These works are cited for attribution;
the source statement was supplied, and the works were not independently consulted. -/
public theorem_wanted breit_rabi_formula (n : ℕ) (hn : 0 < n)
    (A μ gJ gI : ℝ) (hA : 0 < A) (hμ : 0 < μ) :
    let I : ℝ := (n : ℝ) / 2
    let Δ : ℝ := A * (I + 1 / 2)
    let s : Fin 2 → ℝ := ![1, -1]
    let Z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      diagonal (fun i => ((-I + (i.val : ℝ) : ℝ) : ℂ))
    let R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := of fun i j =>
      if i.val = j.val + 1 then
        (Real.sqrt (((n : ℝ) - (j.val : ℝ)) * ((j.val : ℝ) + 1)) : ℂ) else 0
    let Jz : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, 0; 0, -1 / 2]
    let Jp : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
    let Iz := Z ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let JZ := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ⊗ₖ Jz
    let dot := Z ⊗ₖ Jz + (1 / 2 : ℂ) • (R ⊗ₖ Jp.transpose + R.transpose ⊗ₖ Jp)
    let Fz := Iz + JZ
    let H : ℝ → Matrix (Fin (n + 1) × Fin 2) (Fin (n + 1) × Fin 2) ℂ := fun B =>
      (A : ℂ) • dot + ((μ * B : ℝ) : ℂ) • ((gJ : ℂ) • JZ - (gI : ℂ) • Iz)
    let M : Fin (n + 2) → ℝ := fun l => -(I + 1 / 2) + (l.val : ℝ)
    let m : Fin n → ℝ := fun k => -I + 1 / 2 + (k.val : ℝ)
    let space : ℝ → Submodule ℂ (Fin (n + 1) × Fin 2 → ℂ) := fun a =>
      Module.End.eigenspace (toLin' Fz) (a : ℂ)
    let stretched : Fin 2 → Fin (n + 1) × Fin 2 := ![(Fin.last n, 0), (0, 1)]
    let basis : Fin n → Fin 2 → Fin (n + 1) × Fin 2 := fun k =>
      ![(k.castSucc, 0), (k.succ, 1)]
    let K : Fin n → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun k B =>
      (H B).submatrix (basis k) (basis k)
    let x : ℝ → ℝ := fun B => (gJ + gI) * μ * B / Δ
    let rad : Fin n → ℝ → ℝ := fun k t =>
      Real.sqrt (1 + 4 * m k / (2 * I + 1) * t + t ^ 2)
    let E : Fin n → Fin 2 → ℝ → ℝ := fun k a B =>
      -Δ / (2 * (2 * I + 1)) - gI * μ * m k * B + s a * Δ / 2 * rad k (x B)
    let ES : Fin 2 → ℝ → ℝ := fun a B =>
      I / (2 * I + 1) * Δ + s a * μ * B * (gJ / 2 - I * gI)
    let c : Fin n → ℝ → ℝ := fun k B => -A / 4 - gI * μ * B * m k
    let z : Fin n → ℝ → ℝ := fun k B => (A * m k + (gJ + gI) * μ * B) / 2
    let q : Fin n → ℝ := fun k => A / 2 * Real.sqrt ((I + 1 / 2) ^ 2 - m k ^ 2)
    0 < I ∧ 0 < Δ ∧
    Module.finrank ℂ (Fin (n + 1) × Fin 2 → ℂ) = 2 * (n + 1) ∧
    (∀ B : ℝ, Commute Fz (H B)) ∧
    (∀ ε : ℂ, Module.End.HasEigenvalue (toLin' Fz) ε ↔
      ∃ l : Fin (n + 2), ε = (M l : ℂ)) ∧
    (∀ l : Fin (n + 2), Module.finrank ℂ (space (M l)) =
      if l.val = 0 ∨ l.val = n + 1 then 1 else 2) ∧
    (∀ v : Fin (n + 1) × Fin 2 → ℂ,
      ∃! w : Fin (n + 2) → (Fin (n + 1) × Fin 2 → ℂ),
        (∀ l, w l ∈ space (M l)) ∧ v = ∑ l, w l) ∧
    (∀ (B : ℝ) (l : Fin (n + 2)) (v : Fin (n + 1) × Fin 2 → ℂ),
      v ∈ space (M l) → (H B) *ᵥ v ∈ space (M l)) ∧
    (∀ a : Fin 2,
      space (s a * (I + 1 / 2)) = Submodule.span ℂ {Pi.single (stretched a) 1} ∧
      Module.finrank ℂ (space (s a * (I + 1 / 2))) = 1 ∧
      ∀ B : ℝ, (H B) *ᵥ Pi.single (stretched a) 1 =
        (ES a B : ℂ) • Pi.single (stretched a) 1) ∧
    (∀ k : Fin n, |m k| ≤ I - 1 / 2 ∧
      space (m k) = Submodule.span ℂ {Pi.single (basis k 0) 1, Pi.single (basis k 1) 1} ∧
      Module.finrank ℂ (space (m k)) = 2 ∧
      ∀ B : ℝ,
        K k B = !![((c k B + z k B : ℝ) : ℂ), (q k : ℂ);
          (q k : ℂ), ((c k B - z k B : ℝ) : ℂ)] ∧
        E k 1 B < E k 0 B ∧
        ∀ ε : ℂ, Module.End.HasEigenvalue (toLin' (K k B)) ε ↔
          ∃ a : Fin 2, ε = (E k a B : ℂ)) ∧
    (∀ (B : ℝ) (ε : ℂ), Module.End.HasEigenvalue (toLin' (H B)) ε ↔
      (∃ a : Fin 2, ε = (ES a B : ℂ)) ∨
        ∃ (k : Fin n) (a : Fin 2), ε = (E k a B : ℂ)) ∧
    (∀ k : Fin n, rad k 0 = 1 ∧ HasDerivAt (rad k) (2 * m k / (2 * I + 1)) 0) ∧
    (∀ (k : Fin n) (a : Fin 2),
      E k a 0 = -Δ / (2 * (2 * I + 1)) + s a * Δ / 2 ∧
      HasDerivAt (E k a) ((-gI + s a * (gJ + gI) / (2 * I + 1)) * μ * m k) 0) ∧
    (∀ k : Fin n,
      Tendsto (fun t : ℝ => rad k t - |t| - 2 * m k / (2 * I + 1) * Real.sign t)
        (Filter.comap (fun t : ℝ => |t|) atTop) (𝓝 0) ∧
      Tendsto (fun t : ℝ => (t + 2 * m k / (2 * I + 1)) / rad k t - Real.sign t)
        (Filter.comap (fun t : ℝ => |t|) atTop) (𝓝 0) ∧
      Tendsto (fun t : ℝ => (2 * q k / Δ) / rad k t)
        (Filter.comap (fun t : ℝ => |t|) atTop) (𝓝 0))

end WantedExt.Physics

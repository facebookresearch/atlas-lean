/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.Data.ZMod.Units
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Residue-unit powers detected by complex characters

This is a specialization, not a new duality theorem. Mathlib already provides character
separation and the subgroup annihilator criterion in `GroupTheory/FiniteAbelian/Duality`.
Apply them to a residue-unit power and to the subgroup of residue-unit powers, respectively.
-/

namespace MathlibExt.NumberTheory

/-- **Characters detect signed powers and torsion in the residue-unit group.**
Let $N$ be any natural number (for $N=0$, $\mathbb Z/0\mathbb Z$ is $\mathbb Z$, whose unit
group $\{\pm1\}$ is still finite), $u\in(\mathbb Z/N\mathbb Z)^\times$ and $m\in\mathbb Z$.
Then $u^m=1$ exactly when
$\chi^m(u)=1$ for every complex character $\chi$, and $u$ is an $m$-th power exactly when
$\chi(u)=1$ for every character with $\chi^m=1$. Both tests include $m=0$ and negative $m$.

Source: Keith Conrad, *Characters of finite abelian groups*, Theorem 3.15(a,b), p. 10,
<https://kconrad.math.uconn.edu/blurbs/grouptheory/charthy.pdf>.
This is the specialization to $(\mathbb Z/N\mathbb Z)^\times$ of the printed theorem for finite
abelian groups. -/
public theorem unit_powers_and_torsion_detected_by_characters (N : ℕ)
    (u : (ZMod N)ˣ) (m : ℤ) :
    (u^m = 1 ↔ ∀ ψ : (ZMod N)ˣ →* ℂˣ, (ψ^m) u = 1) ∧
      ((∃ v : (ZMod N)ˣ, v^m = u) ↔ ∀ ψ : (ZMod N)ˣ →* ℂˣ, ψ^m = 1 → ψ u = 1) := by
  let G := (ZMod N)ˣ
  have sep := CommGroup.forall_apply_eq_apply_iff G (M := ℂ) (g := u^m) (g' := 1)
  refine ⟨?_,?_,?_⟩
  · simpa only [map_zpow,map_one,MonoidHom.zpow_apply] using sep.symm
  · rintro ⟨v,rfl⟩ ψ h
    simpa [map_zpow] using congrArg (fun φ : G →* ℂˣ ↦ φ v) h
  · intro h
    let H := (zpowGroupHom (α := G) m).range
    apply (CommGroup.forall_monoidHom_apply_eq_one_iff (M := ℂ) H u).mp
    intro ψ hψ; apply h ψ; apply MonoidHom.ext; intro v
    simpa [map_zpow] using hψ (v^m) ⟨v,rfl⟩

end MathlibExt.NumberTheory

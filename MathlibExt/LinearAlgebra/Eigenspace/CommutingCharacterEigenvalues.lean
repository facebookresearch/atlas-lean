/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import MathlibExt.LinearAlgebra.Eigenspace.CommonEigenvector

/-!
# Characters from a vector on which two commuting actions have eigenvalue sums

Let `L` and `R` be two actions of a commutative group `G` on a finite-dimensional complex
vector space, each commuting with the other. Suppose a nonzero vector `w` satisfies
`L g (R g w) = ε g • w` for a character `ε`, and `L (s i) w + c i • R (s i) w = a i • w` for a
family of elements `s i` and scalars `c i`. Then there are characters `ψ` and `χ` of `G` with
`ψ χ = ε` and `a i = ψ (s i) + c i χ (s i)` for every `i` (`exists_chars_of_eigen`); for
`G = (ZMod N)ˣ` they are Dirichlet characters modulo `N` (`exists_dirichletCharacters_of_eigen`).
The proof takes a common eigenvector (`Module.End.exists_common_eigenvector_of_commute`) of all
`L g` and `R g` on the subspace cut out by the two hypotheses.

This is the linear-algebra step of the computation of the Hecke eigenvalues of an eigenform
that is not a cusp form, which the Eisenstein case of the Deligne–Serre theorem on modular forms
of weight one (Théorème 4.1) uses: there `L` and `R` act on functions of the bottom row of a
matrix at the cusps, and the eigenvalue of `T_p` is `ψ (p) + p ^ (k - 1) χ (p)`.
-/

@[expose] public section

open Module

namespace MetaMathlibExt.JointEigenvectors

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- **Characters from eigenvalue sums of two commuting actions.** Let `L` and `R` be actions of
a commutative group `G` on a finite-dimensional complex vector space with `L g` and `R h`
commuting for all `g` and `h`, and let `ε` be a character of `G`. If a nonzero vector `w`
satisfies `L g (R g w) = ε g • w` for every `g`, and `L (s i) w + c i • R (s i) w = a i • w` for
every `i`, then there are characters `ψ` and `χ` of `G` with `ψ * χ = ε` and
`a i = ψ (s i) + c i * χ (s i)` for every `i`. -/
theorem exists_chars_of_eigen {G : Type*} [CommGroup G]
    (L R : G →* End ℂ V) (hLR : ∀ g h, Commute (L g) (R h)) (ε : G →* ℂˣ)
    {ι : Type*} (s : ι → G) (c a : ι → ℂ) {w : V} (hw : w ≠ 0)
    (hε : ∀ g, L g (R g w) = (ε g : ℂ) • w)
    (ha : ∀ i, L (s i) w + c i • R (s i) w = a i • w) :
    ∃ ψ χ : G →* ℂˣ, ψ * χ = ε ∧ ∀ i, a i = ψ (s i) + c i * χ (s i) := by
  -- The vectors satisfying the two hypotheses form a subspace stable under `L` and `R`.
  let p : Submodule ℂ V :=
    { carrier := {v | (∀ i, L (s i) v + c i • R (s i) v = a i • v) ∧
        ∀ g, L g (R g v) = (ε g : ℂ) • v}
      add_mem' := fun {x y} hx hy => ⟨fun i => by
          rw [map_add, map_add, smul_add, smul_add, ← hx.1 i, ← hy.1 i]; abel,
        fun g => by rw [map_add, map_add, smul_add, hx.2 g, hy.2 g]⟩
      zero_mem' := ⟨fun i => by simp, fun g => by simp⟩
      smul_mem' := fun r x hx => ⟨fun i => by
          rw [map_smul, map_smul, smul_comm (c i) r, ← smul_add, hx.1 i, smul_comm],
        fun g => by rw [map_smul, map_smul, hx.2 g, smul_comm]⟩ }
  have inv : ∀ f : End ℂ V, (∀ h, Commute f (L h)) → (∀ h, Commute f (R h)) →
      ∀ x ∈ p, f x ∈ p := by
    intro f hfL hfR x hx
    have eL : ∀ h y, L h (f y) = f (L h y) := fun h y => (congrArg (· y) (hfL h).eq).symm
    have eR : ∀ h y, R h (f y) = f (R h y) := fun h y => (congrArg (· y) (hfR h).eq).symm
    refine ⟨fun i => ?_, fun g => ?_⟩
    · rw [eL, eR, ← map_smul, ← map_add, hx.1 i, map_smul]
    · rw [eR, eL, hx.2 g, map_smul]
  have hLp : ∀ g, ∀ x ∈ p, L g x ∈ p := fun g =>
    inv (L g) (fun h => (Commute.all g h).map L) (fun h => hLR g h)
  have hRp : ∀ g, ∀ x ∈ p, R g x ∈ p := fun g =>
    inv (R g) (fun h => (hLR h g).symm) (fun h => (Commute.all g h).map R)
  have hres : ∀ (f f' : End ℂ V) (hf : ∀ x ∈ p, f x ∈ p) (hf' : ∀ x ∈ p, f' x ∈ p),
      Commute f f' → Commute (f.restrict hf) (f'.restrict hf') := by
    intro f f' hf hf' h
    refine LinearMap.ext fun x => Subtype.ext ?_
    simp only [mul_apply_eq_comp, LinearMap.coe_restrict_apply]
    exact congrArg (· (x : V)) h.eq
  -- A common eigenvector `v` of all `L g` and `R g` on that subspace gives the characters.
  let T : G ⊕ G → End ℂ p :=
    Sum.elim (fun g => (L g).restrict (hLp g)) (fun g => (R g).restrict (hRp g))
  have hT : ∀ i j, Commute (T i) (T j) := by
    rintro (g | g) (h | h)
    · exact hres _ _ (hLp g) (hLp h) ((Commute.all g h).map L)
    · exact hres _ _ (hLp g) (hRp h) (hLR g h)
    · exact hres _ _ (hRp g) (hLp h) (hLR h g).symm
    · exact hres _ _ (hRp g) (hRp h) ((Commute.all g h).map R)
  have : Nontrivial p := Submodule.nontrivial_iff_ne_bot.mpr fun h => hw (by
    have hwp : w ∈ p := ⟨ha, hε⟩
    rwa [h, Submodule.mem_bot] at hwp)
  obtain ⟨μ, v, hv, hvT⟩ := Module.End.exists_common_eigenvector_of_commute T hT
  have hv' : (v : V) ≠ 0 := fun h => hv (Subtype.ext h)
  have inj : ∀ x y : ℂ, x • (v : V) = y • (v : V) → x = y :=
    fun x y h => smul_left_injective ℂ hv' h
  have hψ₀ : ∀ g, L g v = μ (Sum.inl g) • (v : V) := fun g => by
    simpa [T] using congrArg Subtype.val (hvT (Sum.inl g))
  have hχ₀ : ∀ g, R g v = μ (Sum.inr g) • (v : V) := fun g => by
    simpa [T] using congrArg Subtype.val (hvT (Sum.inr g))
  let ψ' : G →* ℂ :=
    { toFun := fun g => μ (Sum.inl g)
      map_one' := inj _ _ (by rw [← hψ₀, map_one, one_apply_eq_self, one_smul])
      map_mul' := fun g h => inj _ _ (by
        rw [← hψ₀, map_mul, mul_apply_eq_comp, hψ₀ h, map_smul, hψ₀ g, smul_smul,
          mul_comm]) }
  let χ' : G →* ℂ :=
    { toFun := fun g => μ (Sum.inr g)
      map_one' := inj _ _ (by rw [← hχ₀, map_one, one_apply_eq_self, one_smul])
      map_mul' := fun g h => inj _ _ (by
        rw [← hχ₀, map_mul, mul_apply_eq_comp, hχ₀ h, map_smul, hχ₀ g, smul_smul,
          mul_comm]) }
  refine ⟨ψ'.toHomUnits, χ'.toHomUnits, ?_, fun i => ?_⟩
  · refine MonoidHom.ext fun g => Units.ext ?_
    rw [MonoidHom.mul_apply, Units.val_mul, MonoidHom.coe_toHomUnits,
      MonoidHom.coe_toHomUnits]
    refine inj _ _ ?_
    rw [← v.2.2 g, hχ₀ g, map_smul, hψ₀ g, smul_smul, mul_comm]
    rfl
  · rw [MonoidHom.coe_toHomUnits, MonoidHom.coe_toHomUnits]
    refine inj _ _ ?_
    rw [← v.2.1 i, add_smul, mul_smul, hψ₀, hχ₀]
    rfl

/-- **Dirichlet characters from eigenvalue sums of two commuting actions.** The case
`G = (ZMod N)ˣ` of `exists_chars_of_eigen`, with `ε`, `ψ` and `χ` Dirichlet characters modulo
`N`: if `L u (R u w) = ε u • w` for every unit `u` and `L (s i) w + c i • R (s i) w = a i • w`
for every `i`, with `w ≠ 0`, then `ψ * χ = ε` and `a i = ψ (s i) + c i * χ (s i)`. -/
theorem exists_dirichletCharacters_of_eigen {N : ℕ} (L R : (ZMod N)ˣ →* End ℂ V)
    (hLR : ∀ g h, Commute (L g) (R h)) (ε : DirichletCharacter ℂ N)
    {ι : Type*} (s : ι → (ZMod N)ˣ) (c a : ι → ℂ) {w : V} (hw : w ≠ 0)
    (hε : ∀ u, L u (R u w) = ε u • w)
    (ha : ∀ i, L (s i) w + c i • R (s i) w = a i • w) :
    ∃ ψ χ : DirichletCharacter ℂ N, ψ * χ = ε ∧ ∀ i, a i = ψ (s i) + c i * χ (s i) := by
  obtain ⟨ψ, χ, hψχ, hai⟩ := exists_chars_of_eigen L R hLR ε.toUnitHom s c a hw
    (fun u => by rw [hε u, MulChar.coe_toUnitHom]) ha
  refine ⟨MulChar.ofUnitHom ψ, MulChar.ofUnitHom χ, ?_, fun i => ?_⟩
  · refine MulChar.ext fun u => ?_
    rw [MulChar.coeToFun_mul, Pi.mul_apply, MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe,
      ← Units.val_mul, ← MonoidHom.mul_apply, hψχ, MulChar.coe_toUnitHom]
  · rw [MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe]
    exact hai i

end MetaMathlibExt.JointEigenvectors

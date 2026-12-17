/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The four characters of modulus twelve

The units five and seven generate the unit group. To compute the conductor, one tests
whether the character is trivial on the kernel of reduction to each divisor of twelve.

## References

* A. Sutherland, MIT 18.785, Fall 2021, Lecture 18, Example 18.18, p. 5,
  <https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_lec18.pdf>.
-/

namespace DirichletCharacter

private abbrev F := ZMod 12
private abbrev D := DirichletCharacter ℂ 12
private def v (j : Fin 4) (x : F) : ℤ :=
  if x = 1 then 1 else if x = 5 then (if j.val%2=1 then -1 else 1)
  else if x = 7 then (if 2 ≤ j.val then -1 else 1)
  else if x = 11 then (if j=1 ∨ j=2 then -1 else 1) else 0
private def cond (j : Fin 4) : ℕ := ![1,3,4,12] j
private noncomputable def row (j : Fin 4) : D where
  toFun x := (v j x : ℂ)
  map_one' := by simp [v]
  map_mul' x y := by exact_mod_cast (by decide +kernel : ∀ j x y, v j (x*y) = v j x*v j y) j x y
  map_nonunit' x hx := by
    have h : ¬ x.val.Coprime 12 := fun hc ↦ hx (by simpa using (ZMod.isUnit_iff_coprime _ _).mpr hc)
    exact_mod_cast (by decide +kernel : ∀ j x, ¬x.val.Coprime 12 → v j x = 0) j x h

private lemma same {χ ψ : D} (h5 : χ 5 = ψ 5) (h7 : χ 7 = ψ 7) : χ = ψ := by
  apply DFunLike.ext; intro x
  by_cases hu : IsUnit x
  · have hc : x.val.Coprime 12 := (ZMod.isUnit_iff_coprime _ _).mp (by simpa using hu)
    rcases (by decide +kernel : ∀ x : F, x.val.Coprime 12 → x=1 ∨ x=5 ∨ x=7 ∨ x=5*7) x hc with
      h|h|h|h <;> rw [h] <;> simp [h5,h7]
  · rw [χ.map_nonunit hu,ψ.map_nonunit hu]
private lemma covered (χ : D) : ∃ j, χ = row j := by
  have H (x : F) (h : x^2 = 1) : χ x = 1 ∨ χ x = -1 :=
    sq_eq_one_iff.mp (by rw [← map_pow,h,map_one])
  rcases H 5 (by decide) with a|a <;> rcases H 7 (by decide) with b|b
  · exact ⟨0,same (by simpa +decide [row,v] using a) (by simpa +decide [row,v] using b)⟩
  · exact ⟨2,same (by simpa +decide [row,v] using a) (by simpa +decide [row,v] using b)⟩
  · exact ⟨1,same (by simpa +decide [row,v] using a) (by simpa +decide [row,v] using b)⟩
  · exact ⟨3,same (by simpa +decide [row,v] using a) (by simpa +decide [row,v] using b)⟩

private def works (j : Fin 4) (d : ℕ) :=
  ∀ x : F, x.val.Coprime 12 → x.val % d = 1 % d → v j x = 1
private instance dtcInst1 (j : Fin 4) (d : ℕ) : Decidable (works j d) :=
  by unfold works; infer_instance
private lemma fac (j : Fin 4) {d : ℕ} (hd : d ∣ 12) : (row j).FactorsThrough d ↔ works j d := by
  rw [factorsThrough_iff_ker_unitsMap hd]
  have he (u : Fˣ) : u ∈ (ZMod.unitsMap hd).ker ↔ (u.val.val % d) = 1 % d := by
    rw [MonoidHom.mem_ker,Units.ext_iff,ZMod.unitsMap_val,Units.val_one]
    rw [← ZMod.natCast_zmod_val u.val,ZMod.cast_natCast hd,← Nat.cast_one (R := ZMod d),
      ZMod.natCast_eq_natCast_iff]; simp [Nat.ModEq]
  have hf (u : Fˣ) : u ∈ (row j).toUnitHom.ker ↔ v j u.val = 1 := by
    rw [MonoidHom.mem_ker,Units.ext_iff,MulChar.coe_toUnitHom,Units.val_one]
    change ((v j u.val : ℤ) : ℂ) = 1 ↔ _; norm_cast
  constructor
  · intro H x hx hm; let u := ZMod.unitOfCoprime x.val hx
    have eu : u.val = x := by simp [u]
    exact eu ▸ (hf u).mp (H ((he u).mpr (by rwa [eu])))
  · intro H u hu; exact (hf u).mpr (H _ (ZMod.val_coe_unit_coprime u) ((he u).mp hu))
private lemma conductor_row (j : Fin 4) : (row j).conductor = cond j := by
  have hd := (by decide +kernel : ∀ j, cond j ∣ 12) j
  have h := (fac j hd).mpr ((by decide +kernel : ∀ j, works j (cond j)) j)
  apply le_antisymm (Nat.sInf_le h)
  let d := (row j).conductor
  have dv : d ∣ 12 := conductor_dvd_level _
  have hl := Nat.le_of_dvd (by decide : 0 < 12) dv
  have H := (fac j dv).mp (factorsThrough_conductor _)
  exact (by decide +kernel : ∀ j (k : Fin 13), k.val ∣ 12 → works j k.val → cond j ≤ k.val)
    j ⟨d,by omega⟩ dv H

/-- **Character values and conductors at modulus twelve.** For a complex Dirichlet character $\chi$
modulo twelve, its values at five, seven and eleven, together with its conductor, give exactly the
four tuples $(1,1,1;1)$, $(-1,1,-1;3)$, $(1,-1,-1;4)$ and $(-1,-1,1;12)$, listing
$(\chi(5),\chi(7),\chi(11);\text{conductor})$. Every character has value one at one, vanishes at
nonunits, and is determined by its values at five and seven.

Source: A. Sutherland, MIT 18.785, Fall 2021, Lecture 18, Example 18.18, p. 5,
<https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_lec18.pdf>.
Only the four characters of modulus twelve are tabulated here. -/
public theorem modulus_twelve_conductor_table :
    Set.range (fun χ : DirichletCharacter ℂ 12 ↦ (χ 5,χ 7,χ 11,χ.conductor)) =
      { (1,1,1,1),(-1,1,-1,3),(1,-1,-1,4),(-1,-1,1,12) } ∧
    (∀ χ : DirichletCharacter ℂ 12, χ 1 = 1 ∧ ∀ x, ¬IsUnit x → χ x = 0) ∧
    ∀ χ ψ : DirichletCharacter ℂ 12, χ 5 = ψ 5 → χ 7 = ψ 7 → χ = ψ := by
  refine ⟨?_,fun χ ↦ ⟨map_one χ,fun _ ↦ χ.map_nonunit⟩,fun _ _ ↦ same⟩
  let vals (j : Fin 4) := ((row j) 5,(row j) 7,(row j) 11,(row j).conductor)
  have V : ∀ j, vals j = ![(1,1,1,1),(-1,1,-1,3),(1,-1,-1,4),(-1,-1,1,12)] j := by
    intro j; dsimp only [vals]; rw [conductor_row]
    fin_cases j <;> norm_num +decide [row,v,cond]
  ext x; constructor
  · rintro ⟨χ,rfl⟩; obtain ⟨j,rfl⟩ := covered χ
    change vals j ∈ _; rw [V]; fin_cases j <;> simp
  · intro h; rcases h with h|h|h|h
    · exact ⟨row 0,(V 0).trans h.symm⟩
    · exact ⟨row 1,(V 1).trans h.symm⟩
    · exact ⟨row 2,(V 2).trans h.symm⟩
    · exact ⟨row 3,(V 3).trans (Set.mem_singleton_iff.mp h).symm⟩

end DirichletCharacter

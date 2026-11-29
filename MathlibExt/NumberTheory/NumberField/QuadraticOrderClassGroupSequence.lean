/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.OrderClassNumberFormula
public import MathlibExt.NumberTheory.NumberField.OrderOfConductor

/-!
# The class group of the order of conductor `n` in a quadratic field

`NumberField.classGroup_orderOfConductor_exact`: let `K` be a quadratic field whose ring of
integers `𝒪_K` has unit group `{±1}`, and `O = ℤ + n𝒪_K` the order of conductor `n ≥ 1`. Then the
map `Cl(O) → Cl(𝒪_K)` is surjective, and there is a homomorphism `(𝒪_K/n𝒪_K)ˣ → Cl(O)` whose
kernel is the image of `(ℤ/nℤ)ˣ` and whose image is the kernel of `Cl(O) → Cl(𝒪_K)`: the
sequence

$$1 \to (\mathcal{O}_K/n\mathcal{O}_K)^\times / (\mathbb{Z}/n\mathbb{Z})^\times \to
\mathrm{Cl}(O) \to \mathrm{Cl}(\mathcal{O}_K) \to 1$$

is exact.

This is the case `𝔠 = n𝒪_K` (`NumberField.conductorIdeal_orderOfConductor`) of Conrad's exact
sequence for an order (`NumberField.IsOrder.ker_residueClassHom`,
`NumberField.IsOrder.range_residueClassHom`, `NumberField.IsOrder.classGroup_map_surjective`): the
residues of `𝒪_Kˣ = {±1}` lie in the image of `(O/𝔠)ˣ`, and `O/𝔠 ≅ ℤ/nℤ`
(`NumberField.quotientLift_intCastRingHom_bijective_orderOfConductor`).

## References

* H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference Series in
  Mathematics 101, AMS, 2004, author's version, Chapter 3, Exercise 1, p. 42 (cited as stated).
* B. H. Gross, *Kolyvagin's work on modular elliptic curves*, in *L-functions and arithmetic*
  (Durham, 1989), London Math. Soc. Lecture Note Ser. 153, Cambridge Univ. Press, 1991, 235–256,
  §3, p. 238, the field diagram (cited as stated).
-/

@[expose] public section

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The ring map `ℤ/nℤ → 𝒪_K/n𝒪_K` induced by `ℤ → 𝒪_K`. -/
noncomputable def intQuotientMapSpanNat (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    ℤ ⧸ Ideal.span {(n : ℤ)} →+* integralClosure ℤ K ⧸ Ideal.span {(n : integralClosure ℤ K)} :=
  Ideal.quotientMap _ (Int.castRingHom _) (by
    rw [Ideal.span_le]
    rintro _ rfl
    simp)

/-- **The class group of the order of conductor `n`.** Let `K` be a quadratic field
(`[K : ℚ] = 2`) whose ring of integers `𝒪_K` has only the units `±1`, let `n ≥ 1` and let
`O = ℤ + n𝒪_K` be the order of conductor `n`. Then the map `Cl(O) → Cl(𝒪_K)`, `[𝔟] ↦ [𝔟𝒪_K]`,
is surjective, and there is a homomorphism `ψ : (𝒪_K/n𝒪_K)ˣ → Cl(O)` whose kernel is the image
of `(ℤ/nℤ)ˣ` (under `NumberField.intQuotientMapSpanNat`) and whose image is the kernel of
`Cl(O) → Cl(𝒪_K)`. -/
theorem classGroup_orderOfConductor_exact (hK : Module.finrank ℚ K = 2) (n : ℕ) (hn : 0 < n)
    (hunits : ∀ u : (integralClosure ℤ K)ˣ, u = 1 ∨ u = -1) :
    Function.Surjective (ClassGroup.map
        (Subalgebra.inclusion
          (isOrder_orderOfConductor (K := K) n hn).le_integralClosure).toRingHom
        (Subalgebra.inclusion_injective
          (isOrder_orderOfConductor (K := K) n hn).le_integralClosure)) ∧
      ∃ ψ : (integralClosure ℤ K ⧸ Ideal.span {(n : integralClosure ℤ K)})ˣ →*
          ClassGroup (orderOfConductor K n),
        ψ.ker = (Units.map (intQuotientMapSpanNat K n).toMonoidHom).range ∧
        ψ.range = (ClassGroup.map
          (Subalgebra.inclusion
            (isOrder_orderOfConductor (K := K) n hn).le_integralClosure).toRingHom
          (Subalgebra.inclusion_injective
            (isOrder_orderOfConductor (K := K) n hn).le_integralClosure)).ker := by
  set hO := isOrder_orderOfConductor (K := K) n hn
  have := hO.isFractionRing
  refine ⟨hO.classGroup_map_surjective, ?_⟩
  have hU : (IsOrder.unitsMkMap (orderOfConductor K n)).range ≤ hO.residueUnitsMap.range := by
    rintro _ ⟨u, rfl⟩
    rcases hunits u with rfl | rfl
    · exact ⟨1, by simp⟩
    · refine ⟨-1, Units.ext ?_⟩
      simp [IsOrder.residueUnitsMap, IsOrder.unitsMkMap]
  have hker : hO.residueClassHom.ker = hO.residueUnitsMap.range := by
    rw [hO.ker_residueClassHom, sup_eq_left.mpr hU]
  have hK2 : 2 ≤ Module.finrank ℚ K := hK.ge
  let e := Ideal.quotEquivOfEq (conductorIdeal_orderOfConductor (K := K) n hK2)
  let eU := Units.mapEquiv e.toMulEquiv
  let gE := RingEquiv.ofBijective _
    (quotientLift_intCastRingHom_bijective_orderOfConductor (K := K) n hn hK2)
  let rq := Ideal.quotientMap (I := Ideal.comap (Subalgebra.inclusion hO.le_integralClosure)
    ((orderOfConductor K n).comap (integralClosure ℤ K).val).conductorIdeal)
    ((orderOfConductor K n).comap (integralClosure ℤ K).val).conductorIdeal
    (Subalgebra.inclusion hO.le_integralClosure).toRingHom (fun _ hx => hx)
  have hcomp : e.toRingHom.comp (rq.comp gE.toRingHom) = intQuotientMapSpanNat K n := by
    apply Ideal.Quotient.ringHom_ext
    exact RingHom.ext_int _ _
  have hmap : Units.map (intQuotientMapSpanNat K n).toMonoidHom =
      eU.toMonoidHom.comp (hO.residueUnitsMap.comp (Units.map gE.toRingHom.toMonoidHom)) := by
    rw [← hcomp]
    rfl
  have hsurj : Function.Surjective (Units.map gE.toRingHom.toMonoidHom) := fun u =>
    ⟨Units.map gE.symm.toRingHom.toMonoidHom u, Units.ext (by simp)⟩
  refine ⟨hO.residueClassHom.comp eU.symm.toMonoidHom, ?_, ?_⟩
  · rw [← MonoidHom.comap_ker, hker, hmap, MonoidHom.range_comp, MonoidHom.range_comp,
      MonoidHom.range_eq_top.mpr hsurj, ← MonoidHom.range_eq_map]
    ext x
    simp only [Subgroup.mem_comap, Subgroup.mem_map]
    exact ⟨fun h => ⟨_, h, eU.apply_symm_apply x⟩, fun ⟨y, hy, hyx⟩ => by
      rw [← hyx]
      simpa using hy⟩
  · rw [MonoidHom.range_comp, (MonoidHom.range_eq_top (f := eU.symm.toMonoidHom)).mpr
      eU.symm.surjective, ← MonoidHom.range_eq_map, hO.range_residueClassHom]

end NumberField

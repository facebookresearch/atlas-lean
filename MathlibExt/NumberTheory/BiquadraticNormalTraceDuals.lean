/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Tactic

/-!
# The trace dual of a biquadratic normal basis

## References

* J. S. Milne, *Fields and Galois Theory*, Chapter 5.
-/
namespace QuadraticAlgebra
open Module IntermediateField
private abbrev A :=
  QuadraticAlgebra ℚ 2 0

private abbrev B :=
  QuadraticAlgebra A 3 0

private abbrev s : A :=
  omega

private abbrev S : B :=
  QuadraticAlgebra.C s

private abbrev t : B :=
  omega

private def ev {R W : Type*} [CommRing R] [CommRing W] {d : R} (f : R →+* W) (u : W)
    (h : u ^ 2 = f d) : QuadraticAlgebra R d 0 →+* W
    where
  toFun v := f v.re + f v.im * u
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by simp; ring
  map_mul' a b := by simp [re_mul, im_mul]; linear_combination -(f a.im * f b.im) * h

private def ea : A →+* A :=
  ev (algebraMap ℚ A) (-s) (by decide +kernel)

private def sb : B →+* B :=
  ev ((algebraMap A B).comp ea) t (by decide +kernel)

private def tb : B →+* B :=
  ev (algebraMap A B) (-t) (by decide +kernel)

private instance normalDualTwoNonsquareRational : Fact (∀ x : ℚ, x ^ 2 ≠ 2 + 0 * x) :=
  ⟨fun x h => by
    have H : IsSquare (2 : ℚ) := ⟨x, by linear_combination -h⟩
    norm_num at H⟩

private instance normalDualThreeNonsquareSqrtTwo : Fact (∀ x : A, x ^ 2 ≠ 3 + 0 * x) :=
  ⟨by
    intro x h; obtain ⟨a, b⟩ := x; rw [zero_mul, add_zero, pow_two] at h
    have ha := congrArg re h; have hb := congrArg im h
    change a * a + 2 * b * b = 3 at ha; change a * b + b * a + 0 * b * b = 0 at hb
    have eq : a * b = 0 := by linarith
    rcases mul_eq_zero.mp eq with e | e
    · subst a; have H : IsSquare (3 / 2 : ℚ) := ⟨b, by linear_combination -ha / 2⟩
      norm_num at H
    · subst b; have H : IsSquare (3 : ℚ) := ⟨a, by linear_combination -ha⟩; norm_num at H⟩

private abbrev vec (a b c d : ℚ) : B :=
  ⟨⟨a, b⟩, ⟨c, d⟩⟩

private abbrev rows (a b c d : ℚ) : Fin 4 → B :=
  ![vec a b c d, vec a (-b) c (-d), vec a b (-c) (-d), vec a (-b) (-c) d]

private def acts : Fin 4 → B →+* B :=
  ![RingHom.id _, sb, tb, sb.comp tb]

private lemma actsVec (i : Fin 4) (a b c d : ℚ) : acts i (vec a b c d) = rows a b c d i := by
  fin_cases i <;> ext <;>
    simp [acts, rows, vec, sb, tb, ea, ev, s, t, omega, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul]

private lemma actsInv (i : Fin 4) (v : B) : acts i (acts i v) = v := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := v
  fin_cases i <;> rw [show acts _ (vec a b c d) = _ from actsVec _ _ _ _ _] <;>
    first
    | rfl
    | (rw [actsVec]; simp [rows])

private def auto (i : Fin 4) : B ≃ₐ[ℚ] B :=
  (RingEquiv.ofRingHom (acts i) (acts i) (RingHom.ext (actsInv i))
      (RingHom.ext (actsInv i))).toRatAlgEquiv

private lemma dim : finrank ℚ B = 4 := by
  rw [← Module.finrank_mul_finrank ℚ A B, finrank_eq_two, finrank_eq_two]

private lemma perm :
    ∃ e : Fin 4 ≃ Gal(B/ℚ), ∀ i a b c d, e i (vec a b c d) = rows a b c d i := by
  have fd := FiniteDimensional.of_finrank_pos (K := ℚ) (V := B) (by rw [dim]; decide)
  have inj : Function.Injective auto := by
    intro i j eq; have a := congrArg (fun g : B ≃ₐ[ℚ] B => g (vec 1 1 1 1)) eq
    change acts i _ = acts j _ at a; rw [actsVec, actsVec] at a
    exact (show Function.Injective (rows 1 1 1 1) by decide +kernel) a
  have le := Fintype.card_le_of_injective _ inj
  have up := AlgEquiv.card_le (F := ℚ) (K := B); rw [dim] at up
  rw [Fintype.card_fin] at le
  exact
    ⟨Equiv.ofBijective auto
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨inj, by rw [Fintype.card_fin]; omega⟩),
      actsVec⟩

private lemma sumRows (a b c d : ℚ) (f : Fin 4 → ℚ) :
    (∑ i, f i • rows a b c d i) = 0 ↔
      (f 0 + f 1 + f 2 + f 3) * a = 0 ∧
        (f 0 - f 1 + f 2 - f 3) * b = 0 ∧
          (f 0 + f 1 - f 2 - f 3) * c = 0 ∧ (f 0 - f 1 - f 2 + f 3) * d = 0 := by
  rw [Fin.sum_univ_four]; simp only [QuadraticAlgebra.ext_iff]; dsimp [rows, vec]
  ring_nf; tauto

private lemma criterion (a b c d : ℚ) :
    LinearIndependent ℚ (rows a b c d) ↔ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 := by
  rw [Fintype.linearIndependent_iff]; simp_rw [sumRows]; constructor
  · intro h; refine ⟨?_, ?_, ?_, ?_⟩ <;> intro z
    · have e := h ![1, 1, 1, 1] (by simp [z]) 0; norm_num at e
    · have e := h ![1, -1, 1, -1] (by simp [z]) 0; norm_num at e
    · have e := h ![1, 1, -1, -1] (by simp [z]) 0; norm_num at e
    · have e := h ![1, -1, -1, 1] (by simp [z]) 0; norm_num at e
  · rintro ⟨a, b, c, d⟩ f ⟨h1, h2, h3, h4⟩ i
    simp only [mul_eq_zero, a, b, c, d, or_false] at h1 h2 h3 h4
    have e0 : f 0 = 0 := by linarith
    have e1 : f 1 = 0 := by linarith
    have e2 : f 2 = 0 := by linarith
    have e3 : f 3 = 0 := by linarith
    fin_cases i <;> assumption

private lemma trQ {R : Type*} [Field R] (k : R) (z : QuadraticAlgebra R k 0) :
    Algebra.trace R _ z = 2 * z.re := by
  rw [Algebra.trace_eq_matrix_trace (basis k 0), Matrix.trace_fin_two,
    Algebra.leftMulMatrix_apply]
  simp [LinearMap.toMatrix_apply, basis_repr_apply, re_mul, im_mul, omega]; ring

private lemma trB (z : B) : Algebra.trace ℚ B z = 4 * z.re.re := by
  rw [← Algebra.trace_trace (S := A), trQ, trQ]; simp [re_mul]; ring

private lemma pair (i j : Fin 4) (a b c d : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) :
    Algebra.trace ℚ B
        (rows a b c d i *
          rows (1 / (16 * a)) (1 / (32 * b)) (1 / (48 * c)) (1 / (96 * d)) j) =
      if i = j then 1 else 0 := by
  rw [trB]
  fin_cases i <;> fin_cases j <;> norm_num [rows, vec, re_mul, im_mul] <;> field_simp <;>
    norm_num

private lemma noSelf (a b c d : ℚ)
    (H :
      ∀ i j,
        Algebra.trace ℚ B (rows a b c d i * rows a b c d j) = if i = j then 1 else 0) :
    False := by
  have w := H 0 0; have x := H 0 1; have y := H 0 2; have z := H 0 3
  norm_num [trB, rows, vec, re_mul, im_mul] at w x y z
  have bad : IsSquare (2 : ℚ) :=
    ⟨8 * b, by linear_combination -2 * w + 8 * x - 8 * y + 8 * z⟩
  norm_num at bad

private noncomputable abbrev sr :=
  Real.sqrt 2

private noncomputable abbrev tr :=
  Real.sqrt 3

private noncomputable def aReal : A →+* ℝ :=
  ev (Rat.castHom ℝ) sr (by exact Real.sq_sqrt (by norm_num))

private noncomputable def bReal : B →+* ℝ :=
  ev aReal tr (by rw [map_ofNat]; exact Real.sq_sqrt (by norm_num))

private lemma embS : bReal S = sr := by
  change aReal s + aReal 0 * tr = sr; rw [map_zero, zero_mul, add_zero]
  change (Rat.castHom ℝ) 0 + (Rat.castHom ℝ) 1 * sr = sr
  rw [map_zero, map_one, one_mul, zero_add]

private lemma embT : bReal t = tr := by simp [bReal, t, ev, omega]

private noncomputable abbrev M :=
  adjoin ℚ ({ sr, tr } : Set ℝ)

private lemma realModel :
    ∃ e : B ≃ₐ[ℚ] M,
      ∀ a b c d, (e (vec a b c d) : ℝ) = (a : ℝ) + b * sr + c * tr + d * (sr * tr) := by
  let φ := bReal.toRatAlgHom
  have hm : M ≤ φ.fieldRange := by
    apply adjoin_le_iff.mpr; intro x h
    rcases h with h | h
    · exact ⟨S, embS.trans h.symm⟩
    · exact ⟨t, embT.trans (Set.mem_singleton_iff.mp h).symm⟩
  have h1 : sr ∈ M := subset_adjoin ℚ _ (by simp)
  have h2 : tr ∈ M := subset_adjoin ℚ _ (by simp)
  have ha (a : A) : aReal a ∈ M :=
    M.add_mem (M.algebraMap_mem _) (M.mul_mem (M.algebraMap_mem _) h1)
  let ψ := φ.codRestrict M.toSubalgebra (fun x => M.add_mem (ha _) (M.mul_mem (ha _) h2))
  refine ⟨AlgEquiv.ofBijective ψ ⟨ψ.injective, ?_⟩, ?_⟩
  · intro z; obtain ⟨b, h⟩ := hm z.prop; exact ⟨b, Subtype.ext h⟩
  · intro a b c d; change (a : ℝ) + b * sr + ((c : ℝ) + d * sr) * tr = _; ring

/-- **Normal generators and their trace duals in a real biquadratic field.**
The conjugates of $a+b\sqrt{2}+c\sqrt{3}+d\sqrt{6}$ form a normal basis exactly when all four
rational coordinates are nonzero. The trace-dual conjugates have respective coordinates
$1/(16a),1/(32b),1/(48c),1/(96d)$. No conjugate basis is its own trace dual.

Source: J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10, pp. 61 and 68–69, gives the sign changes in this field and the normal basis determinant argument. The coordinate criterion, trace-dual formula and obstruction are derived here.
-/
public theorem biquadratic_normal_generators_and_trace_duals :
    let s := Real.sqrt 2
    let t := Real.sqrt 3
    let K := adjoin ℚ ({ s, t } : Set ℝ)
    letI _biquadraticAutDecidableEq : DecidableEq Gal(K/ℚ) := Classical.decEq _
    ∃ v : ℚ → ℚ → ℚ → ℚ → K,
      (∀ a b c d, (v a b c d : ℝ) = (a : ℝ) + b * s + c * t + d * (s * t)) ∧
        (∀ x : K, ∃ a b c d, x = v a b c d) ∧
          ∀ a b c d : ℚ,
            let x := v a b c d
            let y := v (1 / (16 * a)) (1 / (32 * b)) (1 / (48 * c)) (1 / (96 * d))
            ((∃ b : Basis Gal(K/ℚ) ℚ K, ∀ g, b g = g x) ↔ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0) ∧
              ((a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0) →
                  ∀ g h : Gal(K/ℚ),
                    Algebra.trace ℚ K (g x * h y) = if g = h then 1 else 0) ∧
                ¬(∀ g h : Gal(K/ℚ),
                    Algebra.trace ℚ K (g x * h x) = if g = h then 1 else 0) := by
  classical
  intro s t K; obtain ⟨φ, val⟩ := realModel; obtain ⟨e, he⟩ := perm
  let k := e.trans φ.autCongr.toEquiv
  let _biquadraticRealAutFintype : Fintype Gal(K/ℚ) := Fintype.ofEquiv _ k
  let v := fun a b c d => φ (vec a b c d); refine ⟨v, val, ?_, ?_⟩
  · intro x; obtain ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, rfl⟩ := φ.surjective x; exact ⟨a, b, c, d, rfl⟩
  · intro a b c d x y
    have action (a b c d : ℚ) (i : Fin 4) : k i (v a b c d) = φ (rows a b c d i) := by
      change φ (e i (φ.symm (φ _))) = _; rw [φ.symm_apply_apply, he]
    have eq : (fun g : Gal(K/ℚ) => g x) ∘ k = φ.toLinearEquiv ∘ rows a b c d :=
      funext (action a b c d)
    have eqInd :
      LinearIndependent ℚ (fun g : Gal(K/ℚ) => g x) ↔
        LinearIndependent ℚ (rows a b c d) := by
      rw [← linearIndependent_equiv k, eq]
      exact
        ⟨LinearIndependent.of_comp φ.toLinearMap, fun h =>
          h.map' φ.toLinearMap (LinearMap.ker_eq_bot.mpr φ.injective)⟩
    have tr (i j : Fin 4) (A B C D : ℚ) :
      Algebra.trace ℚ K (k i x * k j (v A B C D)) =
        Algebra.trace ℚ _ (rows a b c d i * rows A B C D j) := by
      rw [show k i x = _ from action a b c d i, action, ← map_mul,
        Algebra.trace_eq_of_algEquiv]
    constructor
    · constructor
      · rintro ⟨w, h⟩; apply (criterion ..).mp; apply eqInd.mp
        simpa only [← funext h] using w.linearIndependent
      · intro h; have li := eqInd.mpr ((criterion ..).mpr h)
        have card : Fintype.card Gal(K/ℚ) = finrank ℚ K := by
          rw [← Fintype.card_congr k, ← φ.toLinearEquiv.finrank_eq, dim, Fintype.card_fin]
        exact
          ⟨Basis.mk li (li.span_eq_top_of_card_eq_finrank card).ge, fun i =>
            Basis.mk_apply ..⟩
    · constructor
      · rintro ⟨ha, hb, hc, hd⟩ g h; obtain ⟨i, rfl⟩ := k.surjective g
        obtain ⟨j, rfl⟩ := k.surjective h
        rw [show Algebra.trace ℚ K (k i x * k j y) = _ from tr i j _ _ _ _,
          pair i j a b c d ha hb hc hd]
        simp
      · intro h; apply noSelf a b c d; intro i j; rw [← tr i j a b c d]
        simpa only [k.injective.eq_iff] using h (k i) (k j)


end QuadraticAlgebra

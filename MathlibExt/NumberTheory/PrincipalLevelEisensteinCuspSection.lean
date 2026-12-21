/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.ValueAtCuspsGammaN
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-!
# Interpolation of principal-level cusp values by restricted Eisenstein series

## References

* J. S. Milne, *Modular Functions and Modular Forms*, Lemma 4.35 and Definition 4.36.
-/
namespace EisensteinSeries
open UpperHalfPlane CongruenceSubgroup ModularForm Matrix Filter Complex
open scoped MatrixGroups Topology ModularForm
variable {N : ℕ} [NeZero N]
private abbrev R :=
  Fin 2 → ZMod N

private abbrev W :=
  Fin 2 → ℤ

private def vert (n : ℕ) : ℍ :=
  ⟨⟨0, (n : ℝ) + 1⟩, by positivity⟩

private lemma grow : Tendsto vert atTop atImInfty := by
  rw [atImInfty, tendsto_comap_iff]
  exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

private def axis (N : ℕ) : Fin 2 → ZMod N :=
  ![0, 1]

omit [NeZero N] in
private lemma oneNeg (hN : 3 ≤ N) : (1 : ZMod N) ≠ -1 := by
  intro e; have h : ((2 : ℤ) : ZMod N) = 0 := by push_cast; linear_combination e
  have d := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h
  have n : (N : ℤ) ≤ 2 := Int.le_of_dvd (by decide) d; omega

omit [NeZero N] in
private lemma axisSign (_hN : 3 ≤ N) {a : R (N := N)} (v : gammaSet N 1 a)
    (hz : v.val 0 = 0) :
    (v.val = ![0, 1] ∧ a = axis N) ∨ (v.val = ![0, -1] ∧ a = -(axis N)) := by
  have cv := v.2.2; rw [hz, Int.gcd_zero_left] at cv
  have s : v.val 1 = 1 ∨ v.val 1 = -1 := by omega
  have vv (u : ℤ) (h : v.val 1 = u) : v.val = ![0, u] := by
    funext i
    fin_cases i <;> assumption
  obtain h | h := s
  · exact Or.inl ⟨vv _ h, by rw [← v.2.1, vv _ h]; funext i; fin_cases i <;> simp [axis]⟩
  · exact Or.inr ⟨vv _ h, by rw [← v.2.1, vv _ h]; funext i; fin_cases i <;> simp [axis]⟩

omit [NeZero N] in
private lemma limAxis (hN : 3 ≤ N) (a : R (N := N)) (w : ℕ) (hw : 4 ≤ w) (even : Even w) :
    Tendsto (fun n => eisensteinSeries a (w : ℤ) (vert n)) atTop
      (𝓝 (if a = axis N ∨ a = -axis N then (1 : ℂ) else 0)) := by
  classical
  let b (v : gammaSet N 1 a) : ℝ := ‖eisSummand w v.val UpperHalfPlane.I‖
  let f (n) (v : gammaSet N 1 a) := eisSummand (w : ℤ) v.val (vert n)
  let g (v : gammaSet N 1 a) : ℂ := if v.val 0 = 0 then 1 else 0
  have den (n : ℕ) (v : W) :
    ‖(v 0 : ℂ) * (vert n : ℂ) + v 1‖ ^ 2 =
      (v 1 : ℝ) ^ 2 + (v 0 : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [vert, Complex.mul_re, Complex.mul_im]; ring
  have ln (v : gammaSet N 1 a) : Tendsto (fun n => f n v) atTop (𝓝 (g v)) := by
    by_cases hz : v.val 0 = 0
    · have e : ∀ n, f n v = 1 := by
        intro n
        rcases axisSign hN v hz with ⟨h, _⟩ | ⟨h, _⟩ <;>
          simp [f, eisSummand, h, even.neg_one_pow]
      simp only [e, g, hz, ite_true]; exact tendsto_const_nhds
    · simp only [g, hz, ite_false]; rw [tendsto_zero_iff_norm_tendsto_zero]
      have base :
        Tendsto (fun n => ‖(v.val 0 : ℂ) * (vert n : ℂ) + v.val 1‖) atTop atTop := by
        have big : (1 : ℝ) ≤ (v.val 0 : ℝ) ^ 2 := by
          exact_mod_cast (show (1 : ℤ) ≤ v.val 0 ^ 2 by nlinarith [sq_pos_of_ne_zero hz])
        apply
          tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ) + 1) _
            (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
        intro n; have h := den n v
        nlinarith [norm_nonneg ((v.val 0 : ℂ) * (vert n : ℂ) + v.val 1),
          mul_nonneg (sub_nonneg.mpr big) (sq_nonneg ((n : ℝ) + 1)),
          sq_nonneg (v.val 1 : ℝ)]
      have lim := (tendsto_inv_atTop_zero.comp base).pow w
      simpa only [f, eisSummand, _root_.zpow_neg, zpow_natCast, norm_inv, norm_pow,
        inv_pow, zero_pow (by omega : w ≠ 0), Function.comp_def] using lim
  have bound (n : ℕ) (v : gammaSet N 1 a) : ‖f n v‖ ≤ b v := by
    have h := den n v; have h0 := den 0 v
    have e : vert 0 = UpperHalfPlane.I := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> norm_num [vert, UpperHalfPlane.I]
    rw [e] at h0; norm_num at h0
    have non := norm_nonneg ((v.val 0 : ℂ) * (vert n : ℂ) + v.val 1)
    have low :
      ‖(v.val 0 : ℂ) * UpperHalfPlane.I + v.val 1‖ ≤
        ‖(v.val 0 : ℂ) * (vert n : ℂ) + v.val 1‖ := by
      change ‖(v.val 0 : ℂ) * Complex.I + v.val 1‖ ≤ _
      nlinarith [mul_nonneg (sq_nonneg (v.val 0 : ℝ))
          (show 0 ≤ ((n : ℝ) + 1) ^ 2 - 1 by
            nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n), sq_nonneg (n : ℝ)])]
    have ne : (v.val 0 : ℂ) * (UpperHalfPlane.I : ℂ) + v.val 1 ≠ 0 := by
      intro hh
      have a := congrArg Complex.re hh; have b := congrArg Complex.im hh
      simp [Complex.mul_re, Complex.mul_im] at a b; have vv := v.2.2; simp [a, b] at vv
    simpa only [f, b, eisSummand, _root_.zpow_neg, zpow_natCast, norm_inv, norm_pow] using
      (inv_anti₀ (pow_pos (norm_pos_iff.mpr ne) w)
        (pow_le_pow_left₀ (norm_nonneg _) low w))
  have L :=
    tendsto_tsum_of_dominated_convergence (f := f) (g := g)
      ((summable_norm_eisSummand (k := (w : ℤ)) (by omega) UpperHalfPlane.I).subtype
        (fun x => x ∈ gammaSet N 1 a))
      ln (Eventually.of_forall bound)
  change Tendsto (fun n => ∑' v, f n v) _ _; convert L using 2; symm
  have di : axis N ≠ -axis N := fun h => oneNeg hN (congrFun h 1)
  by_cases ok : a = axis N ∨ a = -axis N
  · obtain ⟨v, hv⟩ : ∃ v : gammaSet N 1 a, v.val 0 = 0 := by
      rcases ok with rfl | rfl
      · refine ⟨⟨![0, 1], ?_, by decide⟩, rfl⟩; funext i; fin_cases i <;> simp [axis]
      · refine ⟨⟨![0, -1], ?_, by decide⟩, rfl⟩; funext i; fin_cases i <;> simp [axis]
    rw [tsum_eq_single v]
    · simp [ok, g, hv]
    · intro u hu; dsimp only [g]
      have hn : u.val 0 ≠ 0 := by
        intro h; apply hu; apply Subtype.ext
        rcases axisSign hN v hv with ⟨av, ev⟩ | ⟨av, ev⟩ <;>
            rcases axisSign hN u h with ⟨au, eu⟩ | ⟨au, eu⟩ <;>
          simp_all
      simp [hn]
  · simp only [ok, ite_false]
    have gg (v : gammaSet N 1 a) : g v = 0 := by
      dsimp only [g]; by_cases h : v.val 0 = 0
      · exact False.elim (ok ((axisSign hN v h).imp And.right And.right))
      · simp [h]
    simp [gg]

private noncomputable abbrev red (N : ℕ) :=
  SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod N))

private noncomputable def row (γ : SL(2, ℤ)) : R (N := N) :=
  axis N ᵥ* (red N (γ⁻¹)).val

omit [NeZero N] in
private lemma rowEntries (γ : SL(2, ℤ)) :
    row (N := N) γ = ![-(γ 1 0 : ZMod N), (γ 0 0 : ZMod N)] := by
  change axis N ᵥ* ((SpecialLinearGroup.map (Int.castRingHom (ZMod N))) (γ⁻¹)).val = _
  have e : (γ⁻¹).val = !![γ 1 1, -γ 0 1; -γ 1 0, γ 0 0] :=
    (Matrix.SpecialLinearGroup.coe_inv γ).trans (adjugate_fin_two γ.val)
  rw [SpecialLinearGroup.map_apply_coe]; change axis N ᵥ* (γ⁻¹).val.map _ = _; rw [e]
  funext i; fin_cases i <;> simp [axis, vecMul, dotProduct, Fin.sum_univ_two]

private noncomputable def label (γ : SL(2, ℤ)) : Finset (R (N := N)) := by
  classical exact {row γ, -row γ}

private noncomputable abbrev CuspLabel (N) :=
  Set.range (label (N := N))

omit [NeZero N] in
private lemma eqLabel (σ γ : SL(2, ℤ)) :
    label (N := N) σ = label γ ↔ row (N := N) σ = row γ ∨ row (N := N) σ = -row γ := by
  classical
  constructor
  · intro h; have t : row (N := N) σ ∈ label σ := by simp [label]
    rw [h] at t; simpa [label] using t
  · rintro (h | h) <;> simp [label, h, Finset.pair_comm]

omit [NeZero N] in
private lemma actBack (a : R (N := N)) (γ : SL(2, ℤ)) :
    (a ᵥ* (red N γ).val) ᵥ* (red N (γ⁻¹)).val = a := by
  have e :=
    congrArg (fun g : SL(2, ZMod N) => g.val)
      (show red N γ * red N γ⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one])
  change (red N γ).val * (red N γ⁻¹).val = 1 at e; rw [vecMul_vecMul, e, vecMul_one]

omit [NeZero N] in
private lemma actC (a : R (N := N)) (γ : SL(2, ℤ)) :
    (a ᵥ* (red N γ).val = axis N ∨ a ᵥ* (red N γ).val = -axis N) ↔
      a = row γ ∨ a = -row γ := by
  constructor
  · rintro (h | h)
    · left; rw [← actBack a γ, h]; rfl
    · right; rw [← actBack a γ, h, neg_vecMul]; rfl
  · rintro (rfl | rfl)
    · left; simpa only [row, inv_inv] using actBack (axis N) γ⁻¹
    · right; rw [neg_vecMul]; congr 1
      simpa only [row, inv_inv] using actBack (axis N) γ⁻¹

private noncomputable abbrev ct {w : ℕ} (F : ModularForm Γ(N) (w : ℤ)) (γ : SL(2, ℤ)) :=
  valueAtInfty (⇑F ∣[(w : ℤ)] γ)

private lemma delta {w : ℕ} (hN : 3 ≤ N) (hw : 4 ≤ w) (he : Even w) (σ γ : SL(2, ℤ)) :
    ct (eisensteinSeriesMF (N := N) (k := (w : ℤ)) (by omega) (row σ)) γ =
      if label (N := N) σ = label γ then 1 else 0 := by
  classical
  have T :=
    (tendsto_slash_atImInfty
          (eisensteinSeriesMF (N := N) (k := (w : ℤ)) (by omega) (row σ)) γ).comp
      grow
  change
    Tendsto (fun n => ((eisensteinSeries (row (N := N) σ) (w : ℤ)) ∣[(w : ℤ)] γ) (vert n))
      atTop _ at T
  rw [eisensteinSeries_slash_apply] at T
  have e := tendsto_nhds_unique T (limAxis hN _ w hw he)
  simpa only [actC, eqLabel] using e

private lemma ctEq {w : ℕ} (he : Even w) (F : ModularForm Γ(N) (w : ℤ)) {γ σ : SL(2, ℤ)}
    (h : label (N := N) γ = label σ) : ct F γ = ct F σ := by
  rcases (eqLabel ..).mp h with a | a
  · rw [rowEntries, rowEntries] at a
    exact valueAtInfty_slash_eq_of_col F (congrFun a 1) (neg_injective (congrFun a 0))
  · rw [rowEntries, rowEntries] at a; unfold ct
    rw [← valueAtInfty_slash_neg (⇑F) (by exact_mod_cast he : Even (w : ℤ)) σ]
    apply valueAtInfty_slash_eq_of_col
    · simpa using congrFun a 1
    · have e := congrFun a 0; simpa using congrArg Neg.neg e

private noncomputable def ev {w : ℕ} (γ : SL(2, ℤ)) : ModularForm Γ(N) (w : ℤ) →ₗ[ℂ] ℂ
    where
  toFun F := ct F γ
  map_add' F
    G := by
    apply Tendsto.limUnder_eq; rw [FunLike.coe_add, SlashAction.add_slash]
    exact (tendsto_slash_atImInfty F γ).add (tendsto_slash_atImInfty G γ)
  map_smul' c
    F := by
    apply Tendsto.limUnder_eq; rw [FunLike.coe_smul, SL_smul_slash]
    exact (tendsto_slash_atImInfty F γ).const_mul c

private noncomputable abbrev rep (c : CuspLabel N) :=
  c.property.choose

private noncomputable def evals (N w : ℕ) [NeZero N] :
    ModularForm Γ(N) (w : ℤ) →ₗ[ℂ] (CuspLabel N → ℂ) :=
  LinearMap.pi fun c => ev (rep c)

private noncomputable def sect (N w : ℕ) [NeZero N] (hw : 4 ≤ w) :
    (CuspLabel N → ℂ) →ₗ[ℂ] ModularForm Γ(N) (w : ℤ) := by
  classical
    exact
    ∑ c : CuspLabel N,
      (LinearMap.proj c).smulRight
        (eisensteinSeriesMF (k := (w : ℤ)) (by omega) (row (rep c)))

private lemma sectionVal {w : ℕ} (hN : 3 ≤ N) (hw : 4 ≤ w) (he : Even w)
    (v : CuspLabel N → ℂ) (γ : SL(2, ℤ)) : ct (sect N w hw v) γ = v ⟨label γ, γ, rfl⟩ := by
  classical
  let d : CuspLabel N := ⟨label γ, γ, rfl⟩
  change
    ev γ
        ((∑ c : CuspLabel N,
            (LinearMap.proj c).smulRight
              (eisensteinSeriesMF (k := (w : ℤ)) (by omega) (row (rep c))))
          v) =
      v d
  rw [LinearMap.sum_apply, map_sum, Finset.sum_eq_single d]
  · change ev γ (v d • eisensteinSeriesMF _ (row (rep d))) = v d; rw [map_smul]
    change v d * ct _ γ = _
    rw [delta hN hw he, show label (rep d) = label γ from d.property.choose_spec]; simp
  · intro c _ h; change ev γ (v c • eisensteinSeriesMF _ (row (rep c))) = 0
    rw [map_smul]; change v c * ct _ γ = _
    have hn : label (rep c) ≠ label (N := N) γ := fun e =>
      h (Subtype.ext (c.property.choose_spec.symm.trans e))
    rw [delta hN hw he]; simp [hn]
  · simp

/-- **Restricted Eisenstein series interpolate all principal-level cusp values.**
In even weight at least four and level at least three, the Eisenstein series for $\Gamma(N)$ indexed
by the classes $\pm(-c,a)$ modulo $N$, where $\gamma=\begin{pmatrix}a&b\\c&d\end{pmatrix}$ runs over
$SL(2,\mathbb Z)$, give coordinate vectors under cusp evaluation. The resulting linear section
prescribes all cusp values, and the kernel is exactly the cusp forms.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), v1.31, the opening paragraph of the subsection *Eisenstein series for $\Gamma(N)$*, p. 64,
and Lemma 4.35 and Definition 4.36, pp. 65–66, sets out the prescription of all cusp values,
gives the cusp values and deduces independence.
-/
public theorem principal_level_eisenstein_section_of_cusp_evaluation (N w : ℕ) [NeZero N]
    (hN : 3 ≤ N) (hw : 4 ≤ w) (he : Even w) :
    let row (γ : SL(2, ℤ)) : Fin 2 → ZMod N := ![-(γ 1 0 : ZMod N), (γ 0 0 : ZMod N)]
    ∃ label : SL(2, ℤ) → Finset (Fin 2 → ZMod N),
      (∀ γ, label γ = {row γ, -row γ}) ∧
        ∃ (ev : ModularForm Γ(N) (w : ℤ) →ₗ[ℂ] (Set.range label → ℂ)) (s :
          (Set.range label → ℂ) →ₗ[ℂ] ModularForm Γ(N) (w : ℤ)),
          (∀ f γ, ev f ⟨label γ, γ, rfl⟩ = valueAtInfty (⇑f ∣[(w : ℤ)] γ)) ∧
            (∀ σ γ,
                valueAtInfty
                    (⇑(eisensteinSeriesMF (k := (w : ℤ)) (by omega) (row σ)) ∣[(w : ℤ)]
                      γ) =
                  if label σ = label γ then 1 else 0) ∧
              (∀ v, ev (s v) = v) ∧
                (∀ f, ev f = 0 ↔ f.IsCuspForm) ∧
                  ∀ σ,
                    s (Pi.single (⟨label σ, σ, rfl⟩ : Set.range label) 1) =
                      eisensteinSeriesMF (k := (w : ℤ)) (by omega)
                        (row ((show label σ ∈ Set.range label from ⟨σ, rfl⟩).choose)) := by
  classical
  intro r
  refine
    ⟨label, fun γ => by simp only [label, rowEntries, r], evals N w, sect N w hw, ?_, ?_,
      ?_, ?_, ?_⟩
  · intro f γ
    exact
      ctEq he f
        (show label (rep (⟨label γ, γ, rfl⟩ : CuspLabel N)) = label γ from
          (show label γ ∈ Set.range (label (N := N)) from ⟨γ, rfl⟩).choose_spec)
  · intro σ γ; simpa only [rowEntries] using delta hN hw he σ γ
  · intro v; funext c; change ct _ (rep c) = _; rw [sectionVal hN hw he]; congr 1
    exact Subtype.ext c.property.choose_spec
  · intro f; rw [isCuspForm_iff_forall_valueAtInfty_slash_eq_zero]; constructor
    · intro eq γ; let c : CuspLabel N := ⟨label γ, γ, rfl⟩
      exact (ctEq he f (γ := rep c) c.property.choose_spec).symm.trans (congrFun eq c)
    · intro h; funext c; exact h (rep c)
  · intro σ; let c : CuspLabel N := ⟨label σ, σ, rfl⟩
    change sect N w hw (Pi.single c 1) = _
    simp only [sect, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply]
    rw [Finset.sum_eq_single c]
    · simp [rowEntries, r, rep, c]
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp


end EisensteinSeries

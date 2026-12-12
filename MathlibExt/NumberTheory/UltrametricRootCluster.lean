/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Field.Approximation
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Counting all roots in a cluster under coefficient perturbation

Enumerate the roots of each perturbed polynomial, with repetitions. On a subsequence each
root approaches one of the finitely many old roots. Passing to the limit in the product of
linear factors then identifies the limiting multiset, not just its underlying set.

## References

* Brian Conrad, Math 248A, *Completion of algebraic closure*, Theorem 3.2, p. 3,
  <https://math.stanford.edu/~conrad/248APage/handouts/algclosurecomp.pdf>.
-/

namespace MathlibExt.NumberTheory

open Filter Polynomial Finset
open scoped Topology

private lemma enumerate {E : Type*} (s : Multiset E) {n : ℕ} (h : s.card = n) :
    ∃ a : Fin n → E, Finset.univ.val.map a = s := by
  subst n; induction s using Quot.inductionOn with | _ l =>
    refine ⟨l.get,?_⟩
    change Finset.univ.val.map (l.get) = (l : Multiset E)
    exact (Fin.univ_val_map l.get).trans (congrArg _ (List.ofFn_get l))

private lemma cluster {E : Type*} [NormedField E] [Infinite E] (f : E[X]) (fm : f.Monic)
    (fs : f.Splits) (r : E) (hr : r ∈ f.roots) (ε : ℝ) (he : 0 < ε)
    (sep : ∀ z ∈ f.roots, z ≠ r → ε < dist z r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : E[X], g.Monic → g.Splits → g.natDegree = f.natDegree →
      (∀ i, ‖g.coeff i - f.coeff i‖ < δ) →
      (g.roots.filter (fun z ↦ dist z r < ε)).card = rootMultiplicity r f := by
  classical
  let N := f.natDegree
  have Np : 0<N := by
    change 0<f.natDegree; rw [fs.natDegree_eq_card_roots]
    exact Multiset.card_pos.mpr (fun h ↦ by simp [h] at hr)
  let η (n : ℕ) : ℝ := 1/(n+1 : ℝ)
  have ep (n) : 0<η n := by dsimp [η]; positivity
  have ez : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let d (n : ℕ) := (η n)^N / (N+1:ℝ)
  by_contra! no
  choose g gm gs gd close wrong using fun n : ℕ ↦ no (min (η n) (d n))
    (lt_min (ep n) (div_pos (pow_pos (ep n) _) (by positivity)))
  choose a ha using fun n ↦ enumerate (g n).roots ((gs n).natDegree_eq_card_roots.symm.trans (gd n))
  have near (n : ℕ) (i : Fin N) : ∃ b ∈ f.roots, ‖a n i-b‖ < η n * max ‖a n i‖ 1 := by
    have mem : a n i ∈ (g n).roots := by rw [← ha]; exact Multiset.mem_map.mpr ⟨i,by simp,rfl⟩
    have e := exists_roots_norm_sub_lt_of_norm_coeff_sub_lt (f := g n) (g := f)
      (div_pos (pow_pos (ep n) _) (by positivity) : 0<d n) ((mem_roots (gm n).ne_zero).mp mem)
      (gm n) fm (gd n).symm (fun j ↦ by
        rw [norm_sub_rev]; exact (close n j).trans_le (min_le_right ..)) fs
    have cancel : (N+1:ℝ)*d n=(η n)^N := by dsimp [d]; field_simp
    obtain ⟨b,hb,le⟩ := e; refine ⟨b,hb,?_⟩
    rw [gd n] at le; change _ < (((N:ℝ)+1)*d n)^((N:ℝ)⁻¹)*_ at le
    rwa [cancel,Real.pow_rpow_inv_natCast (ep n).le Np.ne'] at le
  let S := f.roots.toFinset
  have chooseB (n : ℕ) : ∃ b : Fin N → S, ∀ i, ‖a n i-b i‖ < η n*max ‖a n i‖ 1 := by
    choose b hb ht using near n; exact ⟨fun i ↦ ⟨b i,Multiset.mem_toFinset.mpr (hb i)⟩,ht⟩
  obtain ⟨b,hb⟩ := frequently_exists.mp (Frequently.of_forall chooseB :
    ∃ᶠ n in atTop, ∃ b : Fin N → S, ∀ i, ‖a n i-b i‖ < η n*max ‖a n i‖ 1)
  let l := atTop ⊓ 𝓟 {n | ∀ i, ‖a n i-b i‖ < η n*max ‖a n i‖ 1}
  have : NeBot l := frequently_iff_neBot.mp hb
  have el := ez.mono_left (show l≤atTop from inf_le_left)
  have lim (i : Fin N) : Tendsto (fun n ↦ a n i) l (𝓝 (b i : E)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
      _ (by simpa using el.mul_const (2*(‖(b i:E)‖+1)))
    filter_upwards [el.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
      (show ∀ᶠ n in l, ∀ i, ‖a n i-b i‖ < η n*max ‖a n i‖ 1 from
        mem_inf_of_right (by simp))] with n hn h
    have tri := norm_sub_norm_le (a n i) (b i : E)
    rw [dist_eq_norm]; apply (h i).le.trans; apply mul_le_mul_of_nonneg_left _ (ep n).le
    rcases le_total ‖a n i‖ 1 with H|H
    · rw [max_eq_right H]; linarith [norm_nonneg (b i:E)]
    · have z := h i; rw [max_eq_left H] at z ⊢
      nlinarith [mul_nonneg (norm_nonneg (a n i)) (sub_nonneg.mpr hn.le)]
  have cf (j : ℕ) : Tendsto (fun n ↦ (g n).coeff j) l (𝓝 (f.coeff j)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
      (Eventually.of_forall fun n ↦ by
        rw [dist_eq_norm]; exact (close n j).le.trans (min_le_left ..)) el
  let B := Finset.univ.val.map (fun i ↦ (b i:E))
  have eq : f = (B.map (fun z ↦ X-C z)).prod := by
    apply Polynomial.funext; intro x
    have left : Tendsto (fun n ↦ (g n).eval x) l (𝓝 (f.eval x)) := by
      simp_rw [eval_eq_sum_range,gd]; apply tendsto_finsetSum; intro j _; exact (cf j).mul_const _
    have right := tendsto_finsetProd (Finset.univ : Finset (Fin N))
      (fun i _ ↦ (tendsto_const_nhds (x := x)).sub (lim i))
    apply tendsto_nhds_unique left
    convert right using 1
    · ext n; rw [(gs n).eval_eq_prod_roots_of_monic (gm n),← ha]
      simp only [Multiset.map_map,Function.comp_def]; rfl
    · change 𝓝 ((Polynomial.eval x) ((B.map (fun z ↦ X-C z)).prod)) = _
      rw [eval_multiset_prod]
      simp only [B,Multiset.map_map,Function.comp_def,eval_sub,eval_X,eval_C]; rfl
  have roots : f.roots=B := by conv_lhs => rw [eq,roots_multiset_prod_X_sub_C]
  have stage : ∀ᶠ n in l, ∀ i, (dist (a n i) r<ε ↔ (b i:E)=r) := eventually_all.mpr fun i ↦ by
    by_cases h : (b i:E)=r
    · have t := (lim i).dist (tendsto_const_nhds (x := r)); rw [h,dist_self] at t
      filter_upwards [t.eventually_lt_const he] with n hn; simp [h,hn]
    · have far := sep (b i) (Multiset.mem_toFinset.mp (b i).prop) h
      filter_upwards [((lim i).dist (tendsto_const_nhds (x := r))).eventually_const_lt far]
        with n hn
      simp [h,hn.not_gt]
  obtain ⟨n,hn⟩ := stage.exists; apply wrong n
  rw [← ha,← count_roots,roots,Multiset.count_eq_card_filter_eq,
    Multiset.filter_map,Multiset.card_map,
    Multiset.filter_map,Multiset.card_map]
  congr 1; apply Multiset.filter_congr; intro i _; exact (hn i).trans eq_comm

/-- **An isolated root disc retains its total multiplicity under small monic perturbations.**
Over a complete nonarchimedean field, fix an open disc about a root with radius strictly
smaller than every distance to a different root in an algebraic closure. For nearby monic
polynomials of the same degree, the number of roots in the disc counted with multiplicity
is unchanged. The proof works for split polynomials over an infinite normed field.

Source: Brian Conrad, Math 248A, *Completion of algebraic closure*, Theorem 3.2, p. 3,
<https://math.stanford.edu/~conrad/248APage/handouts/algclosurecomp.pdf>. The split-field
generality of the proof is derived here. -/
public theorem ultrametric_root_cluster {K E : Type*} [NormedField K] [NormedField E]
    [NormedAlgebra K E] [IsAlgClosure K E] [Infinite E] (f : K[X]) (fm : f.Monic)
    (r : E) (hr : r ∈ f.aroots E) {ε : ℝ} (he : 0 < ε)
    (sep : ∀ z ∈ f.aroots E, z ≠ r → ε < dist z r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : K[X], g.Monic → g.natDegree = f.natDegree →
      (∀ i, ‖g.coeff i - f.coeff i‖ < δ) →
      ((g.aroots E).filter (fun z ↦ dist z r < ε)).card =
        (f.map (algebraMap K E)).rootMultiplicity r := by
  classical
  let : IsAlgClosed E := IsAlgClosure.isAlgClosed K
  obtain ⟨δ,hd,h⟩ :=
    cluster (f.map (algebraMap K E)) (fm.map _) (IsAlgClosed.splits _) r hr ε he sep
  refine ⟨δ,hd,fun g gm deg close ↦ h (g.map _) (gm.map _) (IsAlgClosed.splits _)
    (by simpa using deg) ?_⟩
  intro i; simpa only [coeff_map,← map_sub,norm_algebraMap,norm_one,mul_one] using close i

end MathlibExt.NumberTheory

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Finset.Max
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.NormNum

/-!
# The spectral short of a positive semidefinite matrix

The spectral short is the greatest positive semidefinite matrix below a given matrix in Olson's
spectral order with range in a prescribed subspace. Its upper spectral subspaces are obtained by
intersecting with that subspace at strictly positive thresholds. This is not the ordinary short
in the Löwner order.

Source: J. Antezana, G. Corach and D. Stojanoff, *Spectral Shorted Operators*, Integral Equations
and Operator Theory 55 (2006), 169–188, https://doi.org/10.1007/s00020-005-1382-4, read in
arXiv:math/0410573v1, Theorem 3.5, p. 9 and Theorem 4.1, p. 11. The results here concern finite
dimensional complex matrices, not all positive operators on a separable Hilbert space.
-/

@[expose] public section

noncomputable section
open scoped ComplexOrder InnerProductSpace
open Module.End Submodule
namespace Matrix.SpectralShort
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
private def cut (T : Module.End ℂ E) (t : ℝ) : Submodule ℂ E :=
  ⨆ r : ℝ, ⨆ (_ : t ≤ r), eigenspace T (r : ℂ)
private lemma cut_anti (T : Module.End ℂ E) : Antitone (cut T) := by
  intro t r h; apply iSup_le; intro a; apply iSup_le; intro ha
  exact le_iSup_of_le a (le_iSup_of_le (h.trans ha) le_rfl)
private lemma cut_le_range (T : Module.End ℂ E) {t : ℝ} (ht : 0 < t) : cut T t ≤ T.range := by
  apply iSup_le; intro r; apply iSup_le; intro hr x hx
  rw [mem_eigenspace_iff] at hx
  have hn : (r : ℂ) ≠ 0 := by exact_mod_cast (ht.trans_le hr).ne'
  exact ⟨(r : ℂ)⁻¹ • x, by rw [map_smul, hx, inv_smul_smul₀ hn]⟩

variable {I : Type*} [LinearOrder I]

-- Separate a nested family into mutually orthogonal layers.
private def above (V : I → Submodule ℂ E) (i : I) : Submodule ℂ E := ⨆ j, ⨆ (_ : i < j), V j
private def layer (V : I → Submodule ℂ E) (i : I) : Submodule ℂ E := (above V i)ᗮ ⊓ V i
private lemma layer_le (V : I → Submodule ℂ E) (i : I) : layer V i ≤ V i := inf_le_right
private lemma layer_orth (V : I → Submodule ℂ E) {i j : I} (hne : i ≠ j) :
    layer V i ≤ (layer V j)ᗮ := by
  have up {a b : I} (h : a < b) : layer V a ≤ (layer V b)ᗮ := by
    apply inf_le_left.trans; apply Submodule.orthogonal_le
    exact (layer_le V b).trans (le_iSup_of_le b (le_iSup_of_le h le_rfl))
  rcases lt_or_gt_of_ne hne with h|h
  · exact up h
  · exact (Submodule.IsOrtho.symm (up h : (layer V j).IsOrtho (layer V i)))
variable [FiniteDimensional ℂ E]

private lemma flag_split [Finite I] (V : I → Submodule ℂ E) (hV : Antitone V) (i : I) :
    V i = ⨆ j, ⨆ (_ : i ≤ j), layer V j := by
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    have ha : above V i ≤ V i := iSup_le fun j ↦ iSup_le fun h ↦ hV (le_of_lt h)
    apply le_antisymm _ (iSup_le fun j ↦ iSup_le fun h ↦ (layer_le V j).trans (hV h))
    rw [← Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection ha]
    apply sup_le _ (le_iSup_of_le i (le_iSup (fun _ : i ≤ i ↦ layer V i) le_rfl))
    apply iSup_le; intro j; apply iSup_le; intro h
    rw [ih j h]
    exact iSup_le fun k ↦ iSup_le fun hk ↦ le_iSup_of_le k (le_iSup_of_le (h.le.trans hk) le_rfl)

variable [Fintype I]

private abbrev proj (U : Submodule ℂ E) : Module.End ℂ E := U.starProjection.toLinearMap
private def synth (V : I → Submodule ℂ E) (c : I → ℝ) : Module.End ℂ E :=
  ∑ i, ((c i : ℂ) • proj (layer V i))
private lemma synth_pos (V : I → Submodule ℂ E) {c : I → ℝ} (hc : ∀ i, 0 ≤ c i) :
    (synth V c).IsPositive := by
  apply LinearMap.isPositive_sum; intro i _
  exact (Submodule.isSymmetricProjection_starProjection (U := layer V i)).isPositive.smul_of_nonneg
    (by exact_mod_cast hc i)
omit [Fintype I] in
private lemma proj_on (V : I → Submodule ℂ E) {i : I} {x : E} (hx : x ∈ layer V i) (j : I) :
    proj (layer V j) x = if i = j then x else 0 := by
  split_ifs with h
  · subst j; exact (Submodule.starProjection_eq_self_iff).2 hx
  · exact (Submodule.starProjection_apply_eq_zero_iff (K := layer V j)).2 (layer_orth V h hx)
private lemma layer_eig (V : I → Submodule ℂ E) (c : I → ℝ) (i : I) :
    layer V i ≤ eigenspace (synth V c) (c i : ℂ) := by
  intro x hx; rw [mem_eigenspace_iff]; simp [synth, LinearMap.sum_apply, proj_on V hx, smul_ite]
private lemma sum_proj (V : I → Submodule ℂ E) (h : (⨆ i, layer V i) = ⊤) (x : E) :
    (∑ i, proj (layer V i) x) = x := by
  let T := (∑ i, proj (layer V i)) - (LinearMap.id : Module.End ℂ E)
  have hker : (⨆ i, layer V i) ≤ T.ker := by
    apply iSup_le; intro i y hy
    change (∑ i, proj (layer V i)) y - y = 0
    simp [LinearMap.sum_apply, proj_on V hy]
  rw [h] at hker
  have he := hker (show x ∈ (⊤ : Submodule ℂ E) from trivial)
  change (∑ i, proj (layer V i)) x - x = 0 at he
  simpa [LinearMap.sum_apply, sub_eq_zero] using he


-- Each layer is an eigenspace summand, so the operator realizes the prescribed cuts.
private lemma synth_cut (V : I → Submodule ℂ E) {c : I → ℝ} (hc : ∀ i, 0 ≤ c i)
    (h : (⨆ i, layer V i) = ⊤) (t : ℝ) :
    cut (synth V c) t = ⨆ j, ⨆ (_ : t ≤ c j), layer V j := by
  apply le_antisymm
  · apply iSup_le; intro r; apply iSup_le; intro hr x hx
    rw [← sum_proj V h x]; apply Submodule.sum_mem; intro i _
    by_cases hi : t ≤ c i
    · apply (le_iSup_of_le i (le_iSup (fun _ : t ≤ c i ↦ layer V i) hi) :
        layer V i ≤ ⨆ j, ⨆ (_ : t ≤ c j), layer V j)
      exact (layer V i).starProjection_apply_mem x
    · have hn : (c i : ℂ) ≠ (r : ℂ) := by exact_mod_cast (lt_of_not_ge hi |>.trans_le hr).ne
      have ho := (synth_pos V hc).isSymmetric.orthogonalFamily_eigenspaces.pairwise hn
      have hm : x ∈ (layer V i)ᗮ := Submodule.orthogonal_le (layer_eig V c i) (ho.ge hx)
      rw [show proj (layer V i) x = 0 from
        (Submodule.starProjection_apply_eq_zero_iff (K := _)).2 hm]
      exact Submodule.zero_mem _
  · apply iSup_le; intro i; apply iSup_le; intro hi
    exact (layer_eig V c i).trans (le_iSup_of_le (c i) (le_iSup_of_le hi le_rfl))

private lemma cut_top (T : Module.End ℂ E) (h : T.IsPositive) {t : ℝ} (ht : t ≤ 0) :
    cut T t = ⊤ := by
  let q := h.isSymmetric
  apply top_unique
  rw [← Submodule.orthogonal_eq_bot_iff.mp q.orthogonalComplement_iSup_eigenspaces_eq_bot]
  apply iSup_le; intro μ
  by_cases hm : eigenspace T μ = ⊥
  · rw [hm]; exact bot_le
  obtain ⟨i, hi⟩ := q.exists_eigenvalues_eq rfl (show HasEigenvalue T μ from hm)
  rw [← hi]
  exact le_iSup_of_le _ (le_iSup_of_le (ht.trans (h.nonneg_eigenvalues rfl i)) le_rfl)

private lemma realize (T : Module.End ℂ E) (h : T.IsPositive) (S : Submodule ℂ E) :
    ∃ R : Module.End ℂ E, R.IsPositive ∧ R.range ≤ S ∧
      ∀ t > 0, cut R t = S ⊓ cut T t := by
  classical
  let ev := h.isSymmetric.eigenvalues rfl
  let F : Finset ℝ := insert 0 (Finset.univ.image ev)
  have hf {r : ℝ} (hr : HasEigenvalue T (r : ℂ)) : r ∈ F := by
    obtain ⟨i, hi⟩ := h.isSymmetric.exists_eigenvalues_eq rfl hr
    exact Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Complex.ofReal_injective hi⟩)
  have hp (i : F) : 0 ≤ i.val := by
    rcases Finset.mem_insert.mp i.prop with hi|hi
    · exact hi.ge
    · obtain ⟨k, _, he⟩ := Finset.mem_image.mp hi
      rw [← he]; exact h.nonneg_eigenvalues rfl k
  let V (i : F) : Submodule ℂ E := if i.val = 0 then ⊤ else S ⊓ cut T i.val
  have hV : Antitone V := by
    intro a b hab; by_cases ha : a.val = 0
    · simp [V, ha]
    have hb : b.val ≠ 0 := fun hb ↦
      ha (le_antisymm ((show a.val ≤ b.val from hab).trans hb.le) (hp a))
    simpa only [V, ite_eq_right ha, ite_eq_right hb] using
      inf_le_inf_left S (cut_anti T (show a.val ≤ b.val from hab))
  let z : F := ⟨0, Finset.mem_insert_self ..⟩
  have full : (⨆ i, layer V i) = ⊤ := by
    apply top_unique
    have hz : V z = ⊤ := ite_eq_left rfl
    rw [← hz, flag_split V hV z]
    exact iSup_le fun i ↦ iSup_le fun _ ↦ le_iSup (layer V) i
  let R := synth V (fun i : F ↦ i.val)
  refine ⟨R, synth_pos V hp, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩; change (∑ i : F, (i.val : ℂ) • proj (layer V i)) x ∈ S
    rw [LinearMap.sum_apply]; apply Submodule.sum_mem; intro i _
    rw [LinearMap.smul_apply]; by_cases hi : i.val = 0
    · simp [hi]
    · apply S.smul_mem
      have hx := layer_le V i ((layer V i).starProjection_apply_mem x)
      exact (show (layer V i).starProjection x ∈ S ⊓ cut T i.val by
        simpa only [V, ite_eq_right hi] using hx).1
  · intro t ht; rw [show R = _ from rfl, synth_cut V hp full]
    apply le_antisymm
    · apply iSup_le; intro i; apply iSup_le; intro hi
      have hpos : i.val ≠ 0 := (ht.trans_le hi).ne'
      apply (layer_le V i).trans
      simpa only [V, ite_eq_right hpos] using inf_le_inf_left S (cut_anti T hi)
    · -- Round the cutoff up to the next eigenvalue; an empty tail contributes nothing.
      let G := F.filter fun x ↦ t ≤ x
      by_cases hg : G.Nonempty
      · let m := G.min' hg
        have hm := Finset.mem_filter.mp (G.min'_mem hg)
        let i : F := ⟨m, hm.1⟩
        have hcut : cut T t ≤ cut T m := by
          apply iSup_le; intro r; apply iSup_le; intro hr
          by_cases he : eigenspace T (r : ℂ) = ⊥
          · rw [he]; exact bot_le
          have hrm : m ≤ r := G.min'_le _ (Finset.mem_filter.mpr ⟨hf he, hr⟩)
          exact le_iSup_of_le r (le_iSup_of_le hrm le_rfl)
        have hvi : S ⊓ cut T t ≤ V i := by
          change _ ≤ if m = 0 then ⊤ else _
          rw [ite_eq_right (ht.trans_le hm.2).ne']; exact inf_le_inf_left _ hcut
        apply hvi.trans; rw [flag_split V hV i]; apply iSup_le; intro j; apply iSup_le; intro hij
        exact le_iSup_of_le j (le_iSup (fun _ : t ≤ j.val ↦ layer V j) (hm.2.trans hij))
      · suffices hh : cut T t ≤ ⊥ by exact (inf_le_right.trans hh).trans bot_le
        apply iSup_le; intro r; apply iSup_le; intro hr
        by_cases he : eigenspace T (r : ℂ) = ⊥
        · exact he.le
        · exact (hg ⟨r, Finset.mem_filter.mpr ⟨hf he, hr⟩⟩).elim

variable {n : Type*} [Fintype n] [DecidableEq n]
/-- **Upper spectral subspace at an inclusive threshold.** For a Hermitian matrix $A$ and a
real threshold $t$, this is the range of the orthogonal spectral projection for $[t,\infty)$:
the span of the eigenspaces with eigenvalue at least $t$. The span itself is defined for any
square complex matrix using its real eigenvalues.

Source: J. Antezana, G. Corach and D. Stojanoff, *Spectral Shorted Operators*, Integral Equations
and Operator Theory 55 (2006), 169–188, https://doi.org/10.1007/s00020-005-1382-4, read in
[arXiv:math/0410573v1, Theorem 2.7(2), p. 6](https://arxiv.org/pdf/math/0410573v1#page=6).
The eigenspace span is the finite-dimensional form of the projection range. -/
noncomputable def upperSpectralSubspace (A : Matrix n n ℂ) (t : ℝ) :
    Submodule ℂ (EuclideanSpace ℂ n) :=
  ⨆ r : ℝ, ⨆ (_ : t ≤ r), eigenspace A.toEuclideanLin (r : ℂ)

/-- **Olson spectral comparison.** For positive semidefinite matrices $A,B$, write $A\preceq B$
if at every real cutoff $t$ the orthogonal projection of $A$ for $[t,\infty)$ is below that of
$B$, equivalently if its range is contained in the other's. At nonpositive cutoffs both ranges
are the whole space.

Source: J. Antezana, G. Corach and D. Stojanoff, *Spectral Shorted Operators*, Integral Equations
and Operator Theory 55 (2006), 169–188, https://doi.org/10.1007/s00020-005-1382-4, read in
[arXiv:math/0410573v1, Def. 2.5, Thm. 2.7, p. 6](https://arxiv.org/pdf/math/0410573v1#page=6).
The source defines the order on positive operators by comparing all natural powers and attributes
the equivalent spectral-projection criterion used here to Olson [11], not consulted here. -/
def OlsonLE (A B : Matrix n n ℂ) : Prop :=
  ∀ t : ℝ, upperSpectralSubspace A t ≤ upperSpectralSubspace B t

/-- **The spectral short and its upper spectral subspaces.** Let $A$ be a positive semidefinite
complex matrix and $S$ a subspace of its underlying Euclidean space. There is a greatest matrix
$B$, in Olson's spectral order, among the positive semidefinite matrices below $A$ in that order
whose range lies in $S$. For every $t>0$, the upper spectral subspace of $B$ for $[t,\infty)$ is
the intersection of $S$ with the corresponding spectral subspace of $A$.

Source: J. Antezana, G. Corach and D. Stojanoff, *Spectral Shorted Operators*, Integral Equations
and Operator Theory 55 (2006), 169–188, https://doi.org/10.1007/s00020-005-1382-4, read in
[arXiv:math/0410573v1, Theorem 3.5, p. 9](https://arxiv.org/pdf/math/0410573v1#page=9) for the
maximum and [Theorem 4.1, p. 11](https://arxiv.org/pdf/math/0410573v1#page=11) for the projection
formula. This is the finite-dimensional specialization of the spectral-order maximum; the source
also gives a Löwner maximum for the same feasible set. The limit in Definition 3.2 is not asserted
here. -/
theorem exists_spectral_short (A : Matrix n n ℂ) (hA : A.PosSemidef)
    (S : Submodule ℂ (EuclideanSpace ℂ n)) :
    ∃ B : Matrix n n ℂ, @IsGreatest _ ⟨OlsonLE⟩
        {C : Matrix n n ℂ | C.PosSemidef ∧ OlsonLE C A ∧ C.toEuclideanLin.range ≤ S} B ∧
      ∀ t > 0, upperSpectralSubspace B t = S ⊓ upperSpectralSubspace A t := by
  have hp := Matrix.isPositive_toEuclideanLin_iff.mpr hA
  obtain ⟨R, hR, hr, hc⟩ := realize A.toEuclideanLin hp S
  let B := Matrix.toEuclideanLin.symm R
  have hb : B.toEuclideanLin = R := Matrix.toEuclideanLin.apply_symm_apply _
  have pe : B.PosSemidef := Matrix.isPositive_toEuclideanLin_iff.mp (hb ▸ hR)
  have eqcut (t : ℝ) (ht : 0 < t) : upperSpectralSubspace B t = S ⊓ upperSpectralSubspace A t := by
    change cut B.toEuclideanLin t = _; rw [hb]; exact hc t ht
  refine ⟨B, ⟨⟨pe, ?_, hb ▸ hr⟩, ?_⟩, eqcut⟩
  · intro t; by_cases ht : 0 < t
    · rw [eqcut t ht]; exact inf_le_right
    · change _ ≤ cut A.toEuclideanLin t; rw [cut_top _ hp (le_of_not_gt ht)]; exact le_top
  · rintro C ⟨_, hca, hcs⟩ t; by_cases ht : 0 < t
    · rw [eqcut t ht]; exact le_inf ((cut_le_range _ ht).trans hcs) (hca t)
    · change _ ≤ cut B.toEuclideanLin t; rw [hb, cut_top _ hR (le_of_not_gt ht)]; exact le_top
end Matrix.SpectralShort

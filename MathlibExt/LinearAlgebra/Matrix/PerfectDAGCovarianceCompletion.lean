/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive definite covariance completion for ordered DAGs

A parent list in topological order represents the DAG. The specified entries are those of its
undirected skeleton and its diagonal. Parent regressions construct completions in a perfect
DAG. In the converse, an unshielded collider admits locally positive definite data for which
the regression equations force a principal minor to be negative.
-/

open Finset

namespace Matrix.PerfectDAGCompletion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private abbrev Sq (ι : Type*) := Matrix ι ι ℝ
private def mask (P : ι → Finset ι) (i j : ι) := i = j ∨ i ∈ P j ∨ j ∈ P i
private def clique (P : ι → Finset ι) (C : Finset ι) := ∀ i ∈ C, ∀ j ∈ C, mask P i j
private def pp (P : ι → Finset ι) (A : Sq ι) := ∀ C : Finset ι, clique P C →
  (A.submatrix (fun i : C ↦ (i : ι)) (fun i : C ↦ (i : ι))).PosDef
private abbrev sub (S : Sq ι) (p : Finset ι) : Sq p := S.submatrix (↑) (↑)
private noncomputable def cf (S : Sq ι) (p : Finset ι) (v : ι) : p → ℝ :=
  (sub S p)⁻¹ *ᵥ fun j ↦ S j v
private noncomputable def reg (S : Sq ι) (p : Finset ι) (v i : ι) : ℝ := ∑ j : p, S i j * cf S p v j
private def perfect (P : ι → Finset ι) := ∀ v, clique P (P v)
omit [Fintype ι] [DecidableEq ι] in
private theorem mask_comm (P : ι → Finset ι) (i j : ι) : mask P i j ↔ mask P j i := by
  simp only [mask, eq_comm]; tauto

private theorem dot_ext (f : ι → ℝ) (p : Finset ι) (b : p → ℝ) :
    f ⬝ᵥ (fun i ↦ if h : i ∈ p then b ⟨i, h⟩ else 0) = ∑ j : p, f j * b j := by
  classical
  let F := fun i ↦ f i * (if h : i ∈ p then b ⟨i, h⟩ else 0)
  change ∑ i, F i = _
  rw [← Finset.sum_subset (s₁ := p) (s₂ := univ) (by simp) (fun i _ hi ↦ by simp [F, hi]),
    ← Finset.sum_attach]
  apply Finset.sum_congr rfl; intro j _; simp [F, j.property]

private theorem inv_normal {M : Sq ι} (hm : M.PosDef) (b : ι → ℝ) : M *ᵥ (M⁻¹ *ᵥ b) = b := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hm.isUnit
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]

private def bordering (M : Sq ι) (b : ι → ℝ) (g : ℝ) : Sq (Unit ⊕ ι) :=
  fromBlocks (fun _ _ ↦ g) (fun _ j ↦ b j) (fun i _ ↦ b i) M
omit [DecidableEq ι] in
private theorem pivot {M : Sq ι} {b z : ι → ℝ} {g : ℝ} (h : (bordering M b g).PosDef)
    (hn : M *ᵥ z = b) : 0 < g - b ⬝ᵥ z := by
  let w : Unit ⊕ ι → ℝ := Sum.elim (fun _ ↦ 1) (-z)
  have hw : w ≠ 0 := fun he ↦ one_ne_zero (congrFun he (.inl ()) : (1 : ℝ) = 0)
  have hmul : bordering M b g *ᵥ w = Sum.elim (fun _ ↦ g - b ⬝ᵥ z) 0 := by
    ext (u | i)
    · simp [bordering, Matrix.fromBlocks, Matrix.mulVec, dotProduct, w, Fintype.sum_sum_type,
        sub_eq_add_neg]
    · have e := congrFun hn i
      change ∑ j, M i j * z j = b i at e
      simp [bordering, Matrix.fromBlocks, Matrix.mulVec, dotProduct, w, Fintype.sum_sum_type,
        Finset.sum_neg_distrib, e]
  have hh := h.dotProduct_mulVec_pos hw
  rw [hmul] at hh
  simpa [w, dotProduct, Fintype.sum_sum_type] using hh

-- Replace one coordinate by a parent regression and add positive residual variance there.
omit [DecidableEq ι] in
private theorem modify {S : Sq ι} (hs : S.PosDef) (v : ι) (z : ι → ℝ) (g : ℝ)
    (hd : 0 < g - z ⬝ᵥ (S *ᵥ z)) : ∃ H : Sq ι, H.PosDef ∧ H v v = g ∧
    (∀ i, i ≠ v → H i v = (S *ᵥ z) i) ∧ (∀ i j, i ≠ v → j ≠ v → H i j = S i j) := by
  classical
  let d := g - z ⬝ᵥ (S *ᵥ z)
  let B := (1 : Sq ι).updateRow v z
  let M := B * S * Bᴴ
  have hm : M.PosSemidef := hs.posSemidef.mul_mul_conjTranspose_same B
  let D : Sq ι := diagonal (fun i ↦ if i = v then d else 0)
  have hD : D.PosSemidef :=
    PosSemidef.diagonal (fun i ↦ by by_cases hi : i = v <;> simp [hi, hd.le, d])
  have hvcol (i : ι) : (B * S * Bᴴ) i v = (B *ᵥ (S *ᵥ z)) i := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_apply]
    apply sum_congr rfl; intro j _; simp [B]
  have holds {i : ι} (hi : i ≠ v) : B i = (1 : Sq ι) i := updateRow_ne hi
  refine ⟨M + D, ?_, ?_, ?_, ?_⟩
  · apply PosDef.of_dotProduct_mulVec_pos (hm.add hD).isHermitian
    intro x hx
    have ht : star x ⬝ᵥ (D *ᵥ x) = d * x v ^ 2 := by
      simp [D, dotProduct, Matrix.mulVec_diagonal, ite_mul, mul_ite, sq, mul_left_comm]
    rw [Matrix.add_mulVec, dotProduct_add, ht]
    by_cases h : x v = 0
    · have hb : Bᴴ *ᵥ x = x := by
        ext i
        change (∑ j, Bᴴ i j * x j) = x i
        calc
          _ = ∑ j, (1 : Sq ι) j i * x j := by
            apply sum_congr rfl; intro j _
            by_cases hj : j = v
            · subst j; simp [h]
            · simp only [conjTranspose_apply, star_trivial, holds hj]
          _ = _ := by simp [Matrix.one_apply, ite_mul]
      have he : star x ⬝ᵥ (M *ᵥ x) = star x ⬝ᵥ (S *ᵥ x) := by
        change _ ⬝ᵥ ((B * S * Bᴴ) *ᵥ x) = _
        rw [← Matrix.mulVec_mulVec, hb, ← Matrix.mulVec_mulVec, dotProduct_mulVec]
        have hb' := congrArg star hb
        simpa only [Matrix.star_mulVec, conjTranspose_conjTranspose] using
          congrArg (fun w ↦ w ⬝ᵥ (S *ᵥ x)) hb'
      rw [he, h, zero_pow (by omega), mul_zero, add_zero]
      exact hs.dotProduct_mulVec_pos hx
    · exact add_pos_of_nonneg_of_pos (hm.dotProduct_mulVec_nonneg x)
        (mul_pos hd (sq_pos_of_ne_zero h))
  · change (B * S * Bᴴ) v v + D v v = g
    rw [hvcol, show (B *ᵥ (S *ᵥ z)) v = z ⬝ᵥ (S *ᵥ z) by simp [B, Matrix.mulVec]]
    simp [D, d]
  · intro i hi
    change (B * S * Bᴴ) i v + D i v = _
    rw [hvcol, show (B *ᵥ (S *ᵥ z)) i = (S *ᵥ z) i by
      change B i ⬝ᵥ _ = _; rw [holds hi]; exact congrFun (Matrix.one_mulVec _) i]
    simp [D, hi]
  · intro i j hi hj
    change (B * S * Bᴴ) i j + D i j = _
    have hij : (B * S * Bᴴ) i j = S i j := by
      rw [Matrix.mul_apply]
      simp [B, Matrix.updateRow_mul, Matrix.conjTranspose_apply, updateRow_apply, hi, hj,
        Matrix.one_apply, mul_ite]
    rw [hij]; simp [D, Matrix.diagonal_apply, hi]

omit [Fintype ι] in
private theorem reg_congr {S H : Sq ι} (p : Finset ι) (v i : ι)
    (hC : ∀ a b : p, H a b = S a b) (hb : ∀ a : p, H a v = S a v)
    (hy : ∀ a : p, H i a = S i a) : reg H p v i = reg S p v i := by
  have he : sub H p = sub S p := Matrix.ext hC
  simp only [reg, cf, he, funext hb, hy]

-- The pivot computed from the fully specified family survives the extension.
omit [Fintype ι] in
private theorem add_vertex [Finite ι] {S G : Sq ι} (hs : S.PosDef) (hg : G.IsSymm)
    (p : Finset ι) (v : ι)
    (hv : v ∉ p) (ha : ∀ a b : p, S a b = G a b)
    (hf : (sub G (insert v p)).PosDef) :
    ∃ H : Sq ι, H.PosDef ∧ H v v = G v v ∧ (∀ a : p, H a v = G a v) ∧
      (∀ i, i ≠ v → H i v = reg H p v i) ∧ (∀ i j, i ≠ v → j ≠ v → H i j = S i j) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let C := sub S p
  let b := fun a : p ↦ G a v
  let β := C⁻¹ *ᵥ b
  have hn : C *ᵥ β = b := inv_normal (hs.submatrix Subtype.val_injective) b
  let z := fun i ↦ if h : i ∈ p then β ⟨i, h⟩ else 0
  have hy (i : ι) : (S *ᵥ z) i = ∑ a : p, S i a * β a := dot_ext (S i) p β
  have hyP (a : p) : (S *ᵥ z) a = b a := (hy a).trans (congrFun hn a)
  have hd : z ⬝ᵥ (S *ᵥ z) = b ⬝ᵥ β := by
    rw [dotProduct_comm, dot_ext (S *ᵥ z) p β]; simp only [hyP, dotProduct]
  let f : Unit ⊕ p → (insert v p : Finset ι) := Sum.elim (fun _ ↦ ⟨v, mem_insert_self ..⟩)
    (fun a ↦ ⟨a.val, mem_insert_of_mem a.property⟩)
  have hinj : Function.Injective f := by
    rintro (a | a) (b | b) he
    · congr
    · have e : v = b.val := congrArg Subtype.val he
      exact (hv (e.symm ▸ b.property)).elim
    · have e : a.val = v := congrArg Subtype.val he
      exact (hv (e ▸ a.property)).elim
    · have e := congrArg (fun w : (insert v p : Finset ι) ↦ (w : ι)) he
      exact congrArg Sum.inr (Subtype.ext (show a.val = b.val from e))
  have hmat : (sub G (insert v p)).submatrix f f = bordering C b (G v v) := by
    ext (i | i) (j | j)
    · rfl
    · exact hg.apply j v
    · rfl
    · exact (ha i j).symm
  have hpos := hf.submatrix hinj
  rw [hmat] at hpos
  have hδ := pivot hpos hn
  obtain ⟨H, hH, hdiag, hcross, hold⟩ := modify hs v z (G v v) (hd ▸ hδ)
  have hpne (a : p) : (a : ι) ≠ v := fun e ↦ hv (e ▸ a.property)
  have hbp (a : p) : H a v = b a := (hcross a (hpne a)).trans (hyP a)
  refine ⟨H, hH, hdiag, hbp, ?_, hold⟩
  intro i hi
  have he : sub H p = C := Matrix.ext fun a b ↦ hold a b (hpne a) (hpne b)
  rw [hcross i hi, hy]; unfold reg cf; rw [he, funext hbp]
  exact sum_congr rfl fun j _ ↦ by rw [hold _ _ hi (hpne j)]

variable {n : ℕ}
private def prefixOK (P : Fin n → Finset (Fin n)) (G S : Sq (Fin n)) (t : ℕ) :=
  S.PosDef ∧ (∀ i j : Fin n, i.val < t → j.val < t → mask P i j → S i j = G i j) ∧
    ∀ i v : Fin n, v.val < t → i < v → i ∉ P v → S i v = reg S (P v) v i

private theorem build (P : Fin n → Finset (Fin n)) (ord : ∀ v, ∀ i ∈ P v, i < v)
    (hP : perfect P) (G : Sq (Fin n)) (hg : G.IsSymm) (hp : pp P G) (t : ℕ) (ht : t ≤ n) :
    ∃ S, prefixOK P G S t := by
  induction t with
  | zero => exact ⟨1, PosDef.one, by intros; omega, by intros; omega⟩
  | succ t ih =>
    let v : Fin n := ⟨t, by omega⟩
    have hv : v.val = t := rfl
    obtain ⟨S, hs, hold, hreg⟩ := ih (by omega)
    have hlt (a : P v) : a.val < v := ord v a a.property
    have hstay (a b : P v) : S a b = G a b :=
      hold a b (hlt a) (hlt b) (hP v _ a.property _ b.property)
    have hf : clique P (insert v (P v)) := by
      intro a ha b hb
      rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hb)
      · exact Or.inr (Or.inl ha)
      · exact hP v a ha b hb
    obtain ⟨H, hH, hdiag, hedge, hnew, hkeep⟩ := add_vertex hs hg (P v) v
      (fun h ↦ lt_irrefl v (ord v v h)) hstay (hp _ hf)
    have hsym := isHermitian_iff_isSymm.mp hH.isHermitian
    have agree (i : Fin n) (hle : i ≤ v) (hm : mask P i v) : H i v = G i v := by
      rcases hm with rfl | hi | hi
      · exact hdiag
      · exact hedge ⟨_, hi⟩
      · by_cases he : i = v
        · subst i; exact hdiag
        · exact False.elim (by have hh := ord i v hi; omega)
    refine ⟨H, hH, ?_, ?_⟩
    · intro i j hi hj hm
      by_cases ej : j = v
      · subst j; exact agree i (by omega) hm
      by_cases ei : i = v
      · subst i; rw [hsym.apply j v, hg.apply j v]; exact agree j (by omega) ((mask_comm ..).mp hm)
      · exact (hkeep _ _ ei ej).trans (hold _ _ (by omega) (by omega) hm)
    · intro i j hj hij hn
      by_cases ej : j = v
      · subst j; exact hnew i hij.ne
      · have keep {a b : Fin n} (ha : a < v) (hb : b < v) : H a b = S a b := hkeep _ _ ha.ne hb.ne
        have hjv : j < v := by omega
        have hparent (a : P j) : a.val < v := (ord j _ a.property).trans hjv
        rw [keep (hij.trans hjv) hjv, hreg i j hjv hij hn]
        exact (reg_congr (P j) j i (fun a b ↦ keep (hparent a) (hparent b))
          (fun a ↦ keep (hparent a) hjv) (fun a ↦ keep (hij.trans hjv) (hparent a))).symm

private def completes (P : Fin n → Finset (Fin n)) (G S : Sq (Fin n)) :=
  S.PosDef ∧ (∀ i j, mask P i j → S i j = G i j) ∧
    ∀ i v, i < v → i ∉ P v → S i v = reg S (P v) v i

-- Give the collider and its two parents pairwise correlation 3/4. The entry between
-- the parents is unspecified, so this positive definite representative is permitted.
private theorem collider_bad (P : Fin n → Finset (Fin n)) (ord : ∀ v, ∀ i ∈ P v, i < v)
    {a b c : Fin n} (hab : a < b) (ha : a ∈ P c) (hb : b ∈ P c) (hno : ¬mask P a b) :
    ∃ G : Sq (Fin n), G.IsSymm ∧ pp P G ∧ ¬∃ S, completes P G S := by
  let u := fun i : Fin n ↦ if i = a ∨ i = b ∨ i = c then (1 : ℝ) else 0
  let d := fun i : Fin n ↦ if i = a ∨ i = b ∨ i = c then (1 / 4 : ℝ) else 1
  let G : Sq (Fin n) := diagonal d + (3 / 4 : ℝ) • vecMulVec u u
  have hpos : G.PosDef := by
    apply PosDef.add_posSemidef (PosDef.diagonal (d := d) _)
    swap
    · intro i; dsimp [d]; split <;> norm_num
    have h : (vecMulVec u u).PosSemidef := by simpa using posSemidef_vecMulVec_self_star u
    exact h.smul (by norm_num : 0 ≤ (3 / 4 : ℝ))
  refine ⟨G, isHermitian_iff_isSymm.mp hpos.isHermitian,
    fun C _ ↦ hpos.submatrix Subtype.val_injective, ?_⟩
  rintro ⟨S, hs, agree, hr⟩
  have hparent (j : P b) : S j b = 0 := by
    rw [agree _ _ (Or.inr (Or.inl j.property))]
    have hjb := ord b _ j.property
    have hbc := ord c _ hb
    have hja : (j : Fin n) ≠ a := fun e ↦ hno (Or.inr (Or.inl (e ▸ j.property)))
    simp [G, u, hjb.ne, hja, (hjb.trans hbc).ne, vecMulVec]
  have eab : S a b = 0 := by
    rw [hr a b hab (fun h ↦ hno (Or.inr (Or.inl h)))]
    have he : (fun j : P b ↦ S j b) = 0 := funext hparent
    simp [reg,cf,he]
  let f : Fin 3 → Fin n := ![a, b, c]
  have hac := ord c _ ha
  have hbc := ord c _ hb
  have hf : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f, hab.ne, hac.ne, hbc.ne, Ne.symm hab.ne, Ne.symm hac.ne, Ne.symm hbc.ne]
  have hdiag (i : Fin n) (h : i = a ∨ i = b ∨ i = c) : S i i = 1 := by
    rw [agree _ _ (Or.inl rfl)]; norm_num [G,d,u,h,vecMulVec]
  have eac : S a c = 3 / 4 := by rw [agree _ _ (Or.inr (Or.inl ha))]; simp [G,u,hac.ne,vecMulVec]
  have ebc : S b c = 3 / 4 := by rw [agree _ _ (Or.inr (Or.inl hb))]; simp [G,u,hbc.ne,vecMulVec]
  have sym := isHermitian_iff_isSymm.mp hs.isHermitian
  have hmat : S.submatrix f f = !![1, 0, 3/4; 0, 1, 3/4; 3/4, 3/4, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [f,submatrix,eab,eac,ebc,hdiag,
      sym.apply a b,sym.apply a c,sym.apply b c]
  have hdet := (hs.submatrix hf).det_pos
  rw [hmat, det_fin_three] at hdet
  norm_num at hdet

private theorem characterization (P : Fin n → Finset (Fin n)) (ord : ∀ v, ∀ i ∈ P v, i < v) :
    (∀ G : Sq (Fin n), G.IsSymm → pp P G → ∃ S, completes P G S) ↔ perfect P := by
  refine ⟨?_, ?_⟩
  · intro all v a ha b hb
    by_contra h
    have ne : a ≠ b := fun e ↦ h (Or.inl e)
    rcases lt_or_gt_of_ne ne with hab | hba
    · obtain ⟨G, hg, hp, hno⟩ := collider_bad P ord hab ha hb h
      exact hno (all G hg hp)
    · obtain ⟨G, hg, hp, hno⟩ := collider_bad P ord hba hb ha (fun e ↦ h ((mask_comm ..).mp e))
      exact hno (all G hg hp)
  · intro hp G hg hG
    obtain ⟨S, hs, ha, he⟩ := build P ord hp G hg hG n le_rfl
    exact ⟨S, hs, fun i j ↦ ha i j i.isLt j.isLt, fun i v ↦ he i v v.isLt⟩


/-- **Perfect DAGs are exactly the ordered DAGs with universal covariance completion.**

Fix a DAG with parent sets $P_v$. The diagonal and the undirected skeleton edges are specified,
not the extra edges of the moral graph. A symmetric table $G$ represents the partial data:
its other entries are ignored. Partial positive definiteness means positive definiteness on every
complete subset of the skeleton, equivalently on its maximal cliques. A completion is a positive
definite covariance $S$ agreeing on the specified entries and satisfying, for every earlier
nonparent $i$ of $v$,
$$S_{iv}=S_{i,P_v}(S_{P_v,P_v})^{-1}S_{P_v,v}.$$
Every partially positive definite table admits such a completion if and only if the distinct
parents of each vertex are pairwise adjacent. Parents precede the child here, reversing the
source's order.

Source: E. Ben-David and B. Rajaratnam, *Positive definite completion problems for Bayesian
networks*, SIAM J. Matrix Anal. Appl. 33 (2012), no. 2, 617–638,
[DOI](https://doi.org/10.1137/110861051), read in *Positive definite completion problems for
directed acyclic graphs*, [arXiv:1201.0310v2](https://arxiv.org/pdf/1201.0310v2#page=17),
Definition 2.1, p. 4, ordered covariance equation (2.5), p. 6, partial matrices and Definition
3.1, pp. 7–8, and Theorem 4.1, pp. 17–18. The empty-vertex case is proved here. -/
public theorem universal_completion_iff {n : ℕ} (P : Fin n → Finset (Fin n))
    (ord : ∀ v, ∀ i ∈ P v, i < v) :
    let specified := fun i j ↦ i = j ∨ i ∈ P j ∨ j ∈ P i
    let isClique := fun C : Finset (Fin n) ↦ ∀ i ∈ C, ∀ j ∈ C, specified i j
    (∀ G : Matrix (Fin n) (Fin n) ℝ, G.IsSymm →
      (∀ C : Finset (Fin n), isClique C → (G.submatrix (fun i : C ↦ i.val) (↑)).PosDef) →
      ∃ S : Matrix (Fin n) (Fin n) ℝ, S.PosDef ∧ (∀ i j, specified i j → S i j = G i j) ∧
        ∀ i v, i < v → i ∉ P v →
          let T := S.submatrix (fun j : P v ↦ j.val) (↑)
          let β := T⁻¹ *ᵥ (fun j : P v ↦ S j v)
          S i v = ∑ j : P v, S i j * β j) ↔ ∀ v, isClique (P v) := by
  exact characterization P ord

end Matrix.PerfectDAGCompletion

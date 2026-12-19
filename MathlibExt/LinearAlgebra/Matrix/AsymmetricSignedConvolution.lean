/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
import MathlibExt.LinearAlgebra.Matrix.Compound
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! # Asymmetric additive convolution of diagonal matrices

A signed permutation places a diagonal entry on one edge of a bipartite matching. A minor
can choose edges from either of two matchings. Independent signs remove pairs of different
choices in its square. Disjointness at each of the two ends supplies one factorial factor.
-/

public noncomputable section
namespace Matrix.SignedConvolution
open Matrix Finset Equiv
open scoped Matrix BigOperators Finset Polynomial

private abbrev KSet (α : Type*) (k : ℕ) := Set.powersetCard α k

private def sgn (b : Bool) : ℝ := if b then - 1 else 1

private lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> norm_num [sgn]

private lemma sgn_flip (b : Bool) : sgn (!b) = -sgn b := by cases b <;> norm_num [sgn]

private abbrev avg {α : Type*} [Fintype α] (f : α → ℝ) := 𝔼 x, f x

private lemma avg_sum {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    avg (fun a ↦ ∑ b, f a b) = ∑ b, avg (fun a ↦ f a b) := expect_sum_comm ..

private lemma avg_left {α : Type*} [Fintype α] (r : ℝ) (f : α → ℝ) :
    avg (fun a ↦ r * f a) = r * avg f := (mul_expect ..).symm

private lemma avg_right {α : Type*} [Fintype α] (r : ℝ) (f : α → ℝ) :
    avg (fun a ↦ f a * r) = avg f * r := (expect_mul ..).symm

private def walsh {α : Type*} (S : Finset α) (v : α → Bool) := ∏ i ∈ S, sgn (v i)

private lemma walsh_sq {α} (S : Finset α) (v : α → Bool) : walsh S v ^ 2 = 1 := by
  simp [walsh, ← prod_pow, sgn_sq]

private def flip {α} [DecidableEq α] (i : α) : Equiv.Perm (α → Bool) where
  toFun v j := if j = i then !(v j) else v j
  invFun v j := if j = i then !(v j) else v j
  left_inv v := by ext j; by_cases h : j = i <;> simp [h]
  right_inv v := by ext j; by_cases h : j = i <;> simp [h]

private lemma flip_hit {α} [DecidableEq α] (S : Finset α) (i : α) (v : α → Bool) :
    walsh S (flip i v) = if i ∈ S then - walsh S v else walsh S v := by
  by_cases h : i ∈ S
  · rw [ite_eq_left h]; unfold walsh
    rw [← prod_erase_mul _ _ h, ← prod_erase_mul _ (fun j ↦ sgn (v j)) h]
    have e : ∏ j ∈ S.erase i, sgn (flip i v j) = ∏ j ∈ S.erase i, sgn (v j) :=
      prod_congr rfl (fun j hj ↦ by simp [flip, (mem_erase.mp hj).1])
    rw [e]; simp [flip, sgn_flip]
  · rw [ite_eq_right h]; apply prod_congr rfl; intro j hj
    simp [flip, show j ≠ i from fun e ↦ h (e ▸ hj)]

private lemma walsh_orth {α} [Fintype α] [DecidableEq α] {k} (S T : KSet α k) :
    avg (fun v ↦ walsh S.val v * walsh T.val v) = if S = T then 1 else 0 := by
  classical
  by_cases eq : S = T
  · subst T; simp only [ite_true, ← sq, walsh_sq]; exact Fintype.expect_const _
  · rw [ite_eq_right eq]; obtain ⟨i, hi,
      hn⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne S T).mp eq
    let f (v : α → Bool) := walsh S.val v * walsh T.val v
    have neg (v) : f (flip i v) = -f v := by
      simp [f, flip_hit, show i ∈ S.val from hi, show i∉T.val from hn]
    have e := Fintype.expect_equiv (flip i) (fun v ↦ f (flip i v)) f (fun _ ↦ rfl)
    change avg (fun v ↦ f (flip i v)) = avg f at e
    simp_rw [neg] at e; rw [show avg (fun v ↦ -f v) = -avg f by simp [avg, Finset.expect]] at e
    change avg f = 0; linarith
-- Squaring a finite Walsh expansion and averaging leaves only the squared coefficients.

private lemma walsh_energy {α} [Fintype α] [DecidableEq α] {k} (w : KSet α k → ℝ) :
    avg (fun v ↦ (∑ S, w S * walsh S.val v) ^ 2) = ∑ S, (w S) ^ 2 := by
  classical
  simp only [sq, sum_mul, mul_sum]; rw [avg_sum]; apply sum_congr rfl; intro S _; rw [avg_sum]
  have pull (T : KSet α k) : avg (fun v ↦ w T * walsh T.val v * (w S * walsh S.val v)) =
      w T * w S * (if T = S then 1 else 0) := by
    rw [← walsh_orth, ← avg_left]; congr 1; funext v; ring
  simp [pull, mul_ite]

private lemma ksum {α} [Fintype α] (k : ℕ) (f : Finset α → ℝ) :
    ∑ S ∈ univ.powersetCard k, f S = ∑ S : KSet α k, f S.val := by
  exact sum_subtype _ (by intro S; simp) _

private lemma compound_trans {α β} [LinearOrder α] [LinearOrder β] (k : ℕ) (M : Matrix α β ℝ) :
    compound k Mᵀ = (compound k M)ᵀ := by ext i j; exact det_transpose _

private lemma comp_diag_mul {α β} [LinearOrder α] [LinearOrder β] [Fintype α]
    (k : ℕ) (w : α → ℝ) (M : Matrix α β ℝ) (S : KSet α k) (T : KSet β k) :
    compound k (diagonal w * M) S T = (∏ i ∈ S.val, w i) * compound k M S T := by
  let a := Set.powersetCard.ofFinEmbEquiv.symm S; let b := Set.powersetCard.ofFinEmbEquiv.symm T
  have eq : (diagonal w * M).submatrix a b = diagonal (fun i ↦ w (a i)) * M.submatrix a b := by
    ext; simp [diagonal_mul, submatrix_apply]
  rw [compound_apply, eq, det_mul, det_diagonal, compound_apply]
  congr 1
  exact ((Set.powersetCard.orderIsoOfFin S).toEquiv.prod_comp (fun i : S.val ↦ w i)).trans
    (Finset.prod_coe_sort ..)

private lemma coeff_trace {α} [LinearOrder α] [Fintype α] (N : Matrix α α ℝ) (k : ℕ)
    (hk : k ≤ Fintype.card α) : N.charpoly.coeff (Fintype.card α - k) = (-1) ^ k *
      (compound k N).trace := by
  rw [charpoly_coeff_eq_sum_minors _ _ hk, ksum]; congr 1; apply sum_congr rfl; intro s _
  exact (det_submatrix_equiv_self (Set.powersetCard.orderIsoOfFin s).toEquiv _).symm

private def selectM {α β : Type*} [DecidableEq α] (u : β → α) : Matrix α β ℝ :=
  of fun i t ↦ if i = u t then 1 else 0
open scoped Classical in
private lemma select_gram {α β} [LinearOrder α] [LinearOrder β] [Fintype α] [Finite β]
    (u : β → α) {k} (T : KSet β k) :
    (∑ R : KSet α k, compound k (selectM u) R T ^ 2) = if Set.InjOn u T then 1 else 0 := by
  classical
  let e := Set.powersetCard.ofFinEmbEquiv.symm T
  have gram : ((selectM u)ᵀ * selectM u).submatrix e e = of fun i j ↦ if u (e i) = u
    (e j) then 1 else 0 := by
    ext i j; change ((selectM u)ᵀ * selectM u) (e i) (e j) = _
    rw [Matrix.mul_apply]; simp [selectM, mul_ite, eq_comm]
  have sqs : ∑ R : KSet α k, compound k (selectM u) R T ^ 2 = compound k
    ((selectM u)ᵀ * selectM u) T T := by
    rw [compound_mul, compound_trans, Matrix.mul_apply]; simp [sq]
  rw [sqs, compound_apply, gram]
  have mem (i : Fin k) : e i ∈ T := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T _).mp
    ⟨i, rfl⟩
  split_ifs with inj
  · have id : (of fun i j ↦ if u (e i) = u (e j) then (1: ℝ) else 0) = (1 : Matrix (Fin k)
      (Fin k) ℝ) := by
      ext i j; simp [Matrix.one_apply, show u (e i) = u (e j) ↔ i = j from ⟨fun h ↦ e.injective
        (inj (mem i) (mem j) h), fun h ↦ congrArg (fun t ↦ u (e t)) h⟩]
    rw [id, det_one]
  · unfold Set.InjOn at inj; push Not at inj
    obtain ⟨i, hi, j, hj, h, ne⟩ := inj
    obtain ⟨a, rfl⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T i).mpr hi
    obtain ⟨b, rfl⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T j).mpr hj
    apply det_zero_of_row_eq (i := a) (j := b) (fun eq ↦ ne (congrArg _ eq)); funext c
    change u (e a) = u (e b) at h; simp [h]

-- Cauchy–Binet twice: the intermediate k-subset records the chosen edges, one color per
-- endpoint label. A repeated row or column gives a zero contribution via `select_gram`.

private def edgeMatrix {α γ : Type*} [DecidableEq α] [Fintype γ] [DecidableEq γ]
    (u v : γ → α) (w : γ → ℝ) (ε : γ → Bool) : Matrix α α ℝ :=
  selectM u * (diagonal (fun t ↦ w t * sgn (ε t)) * (selectM v)ᵀ)

open scoped Classical in
private lemma edge_coeff {α γ : Type*} [LinearOrder α] [LinearOrder γ] [Fintype α] [Fintype γ]
    (u v : γ → α) (w : γ → ℝ) {k : ℕ} (hk : k ≤ Fintype.card α) :
    avg (fun ε ↦ ((edgeMatrix u v w ε) * (edgeMatrix u v w ε)ᵀ).charpoly.coeff
      (Fintype.card α - k)) =
      (-1) ^ k * ∑ T : KSet γ k, (∏ t ∈ T.val, w t ^ 2) *
        (if Set.InjOn u T then 1 else 0) * (if Set.InjOn v T then 1 else 0) := by
  let U := compound k (selectM u); let V := compound k (selectM v)
  let f (R C : KSet α k) (T : KSet γ k) := (∏ t ∈ T.val, w t) * U R T * V C T
  have minor (ε) (R C : KSet α k) : compound k (edgeMatrix u v w ε) R C =
      ∑ T : KSet γ k, f R C T * walsh T.val ε := by
    rw [edgeMatrix, compound_mul, Matrix.mul_apply]; apply sum_congr rfl; intro T _
    rw [comp_diag_mul, compound_trans, transpose_apply, prod_mul_distrib]; dsimp [f, U, V, walsh]
    ring
  have tr (ε) : ((edgeMatrix u v w ε) * (edgeMatrix u v w ε)ᵀ).charpoly.coeff (Fintype.card α - k) =
      (-1) ^ k * ∑ R : KSet α k, ∑ C : KSet α k, (∑ T : KSet γ k, f R C T * walsh T.val ε) ^ 2 := by
    rw [coeff_trace _ k hk, compound_mul, compound_trans, trace]; congr 1; apply sum_congr rfl
    intro R _
    rw [Matrix.diag_apply, Matrix.mul_apply]; simp only [transpose_apply, minor, sq]
  simp_rw [tr]; rw [avg_left, avg_sum]; congr 1
  simp_rw [avg_sum, walsh_energy]
  have switch (g : KSet α k → KSet α k → KSet γ k → ℝ) :
      ∑ r, ∑ c, ∑ t, g r c t = ∑ t, ∑ r, ∑ c, g r c t := by
    simp_rw [show ∀ r, ∑ c, ∑ t, g r c t = ∑ t, ∑ c, g r c t from fun _ ↦ sum_comm]; rw [sum_comm]
  refine (switch (fun r c t ↦ (f r c t) ^ 2)).trans ?_; apply sum_congr rfl; intro T _
  rw [← select_gram u T, ← select_gram v T]
  simp only [f, mul_pow, ← prod_pow, ← mul_sum, ← sum_mul, U, V]

-- Permutations carry a fixed subset uniformly over all subsets of the same size.

private lemma expect_image {α} [Fintype α] [DecidableEq α] {k : ℕ} (T : KSet α k)
    (f : KSet α k → ℝ) :
    avg (fun p : Perm α ↦ f (Set.powersetCard.map k p.toEmbedding T)) = avg f := by
  classical
  let move (p : Perm α) (S : KSet α k) := Set.powersetCard.map k p.toEmbedding S
  have act (p q : Perm α) (S) : move p (move q S) = move (q.trans p) S := by
    apply Subtype.ext; simp [move, Set.powersetCard.map, Finset.map_map]
  have bij (p : Perm α) : Function.Bijective (move p) := by
    have inv (p : Perm α) (S) : move p.symm (move p S) = S := by
      apply Subtype.ext; simp [move, Set.powersetCard.map, Finset.map_map]
    exact ⟨Function.LeftInverse.injective (inv p), fun S ↦ ⟨move p.symm S, inv p.symm S⟩⟩
  have same (S : KSet α k) : avg (fun p ↦ f (move p T)) = avg (fun p ↦ f (move p S)) := by
    let e : T.val ≃ S.val := Fintype.equivOfCardEq (by simp)
    let q := e.extendSubtype
    have qs : move q T = S := by
      apply Subtype.ext; apply eq_of_subset_of_card_le
      · intro i hi; obtain ⟨j, hj, rfl⟩ := mem_map.mp hi; exact e.extendSubtype_mem j hj
      · simp [move, Set.powersetCard.map]
    rw [← qs]; simp_rw [act]; exact (Fintype.expect_equiv (Equiv.mulRight q) _ _ (fun _ ↦ rfl)).symm
  have : Nonempty (KSet α k) := ⟨T⟩
  change avg (fun p ↦ f (move p T)) = avg f
  calc
    _ = avg (fun S : KSet α k ↦ avg (fun p ↦ f (move p S))) := by
      simp_rw [← same]; exact (Fintype.expect_const _).symm
    _ = avg (fun p ↦ avg (fun S ↦ f (move p S))) := expect_comm ..
    _ = _ := by
      have each (p : Perm α) : avg (fun S ↦ f (move p S)) = avg f :=
        Fintype.expect_bijective _ (bij p) _ _ (fun _ ↦ rfl)
      simp only [each]; exact Fintype.expect_const _

private def weight (d i j : ℕ) : ℝ :=
  (Nat.factorial (d - i) : ℝ) * Nat.factorial (d - j) / (Nat.factorial d * Nat.factorial (d -
    (i + j)))

-- The admissible target subsets lie in the complement of A. Dividing the two binomial
-- coefficients gives the single factorial ratio, once per side of the minor.

private lemma avoid {d : ℕ} (A B : Finset (Fin d)) (cap : A.card + B.card ≤ d) :
    avg (fun p : Perm (Fin d) ↦ if Disjoint A (B.map p.toEmbedding) then (1: ℝ) else 0) =
      weight d A.card B.card := by
  classical
  let T : KSet (Fin d) B.card := ⟨B, rfl⟩
  have unif := expect_image T (fun H ↦ if Disjoint A H.val then (1: ℝ) else 0)
  refine unif.trans ?_
  rw [avg, Fintype.expect_eq_sum_div_card,
    ← ksum B.card (fun s ↦ if Disjoint A s then (1: ℝ) else 0)]
  have filter : ((univ : Finset (Fin d)).powersetCard B.card).filter (fun s ↦ Disjoint A s) =
      Aᶜ.powersetCard B.card := by
    ext s; simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨c, h⟩; exact ⟨fun i hi ↦ mem_compl.mpr (fun ha ↦ disjoint_left.mp h ha hi), c⟩
    · rintro ⟨hs, c⟩; exact ⟨c, disjoint_left.mpr (fun i ha hi ↦ mem_compl.mp (hs hi) ha)⟩
  have all : Fintype.card (KSet (Fin d) B.card) = d.choose B.card := by
    have e := ksum (α := Fin d) B.card (fun _ ↦ (1: ℝ))
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, card_powersetCard,
      Fintype.card_fin] at e
    exact_mod_cast e.symm
  rw [← sum_filter, filter, sum_const, card_powersetCard, card_compl, Fintype.card_fin, all]
  simp only [nsmul_eq_mul, mul_one]; unfold weight
  have hb : B.card ≤ d := by simpa only [Fintype.card_fin] using B.card_le_univ
  have fit : B.card ≤ d - A.card := by omega
  have t1 := Nat.choose_mul_factorial_mul_factorial fit
  have t2 := Nat.choose_mul_factorial_mul_factorial hb
  have e1 : ((d - A.card).choose B.card : ℝ) * Nat.factorial B.card * Nat.factorial (d -
    (A.card + B.card)) = Nat.factorial (d - A.card) := by
    rw [← Nat.sub_sub]; exact_mod_cast t1
  have e2 : (d.choose B.card : ℝ) * Nat.factorial B.card * Nat.factorial (d - B.card) =
    Nat.factorial d := by exact_mod_cast t2
  field_simp [show (d.choose B.card : ℝ) ≠ 0 by exact_mod_cast (Nat.choose_pos hb).ne']
  rw [← e1, ← e2]; ring

private abbrev D (d : ℕ) := Fin d
private noncomputable instance {d : ℕ} : LinearOrder (D d ⊕ D d) :=
  LinearOrder.lift' finSumFinEquiv finSumFinEquiv.injective

private lemma inject_left {d k} (p : Perm (D d)) (T : KSet (D d ⊕ D d) k) :
    Set.InjOn (Sum.elim id p) T ↔ Disjoint T.val.toLeft (T.val.toRight.map p.toEmbedding) := by
  rw [disjoint_left]; constructor
  · intro inj a ha hb; obtain ⟨j, hj, rfl⟩ := mem_map.mp hb
    have bad := inj ((mem_toLeft.mp ha) : Sum.inl (p j) ∈ T) ((mem_toRight.mp hj) : Sum.inr j ∈ T)
      (show Sum.elim id p (.inl (p j)) = Sum.elim id p (.inr j) from rfl)
    cases bad
  · intro dis a ha b hb eq; cases a with
    | inl i => cases b with
      | inl j => exact congrArg Sum.inl eq
      | inr j => exact (dis (mem_toLeft.mpr ha) (mem_map.mpr ⟨j, mem_toRight.mpr hb, eq.symm⟩)).elim
    | inr i => cases b with
      | inl j => exact (dis (mem_toLeft.mpr hb) (mem_map.mpr ⟨i, mem_toRight.mpr ha, eq⟩)).elim
      | inr j => exact congrArg Sum.inr (p.injective eq)

private lemma inject_right {d k} (p : Perm (D d)) (T : KSet (D d ⊕ D d) k) :
    Set.InjOn (Sum.elim p id) T ↔ Disjoint T.val.toRight (T.val.toLeft.map p.toEmbedding) := by
  rw [disjoint_left]; constructor
  · intro inj a ha hb; obtain ⟨j, hj, rfl⟩ := mem_map.mp hb
    have bad := inj ((mem_toRight.mp ha) : Sum.inr (p j) ∈ T) ((mem_toLeft.mp hj) : Sum.inl j ∈ T)
      (show Sum.elim p id (.inr (p j)) = Sum.elim p id (.inl j) from rfl)
    cases bad
  · intro dis a ha b hb eq; cases a with
    | inl i => cases b with
      | inl j => exact congrArg Sum.inl (p.injective eq)
      | inr j => exact (dis (mem_toRight.mpr hb) (mem_map.mpr ⟨i, mem_toLeft.mpr ha, eq⟩)).elim
    | inr i => cases b with
      | inl j => exact (dis (mem_toRight.mpr ha) (mem_map.mpr ⟨j, mem_toLeft.mpr hb, eq.symm⟩)).elim
      | inr j => exact congrArg Sum.inr eq

private abbrev splitType (d k : ℕ) :=
  (ij : ↥(antidiagonal k)) × (KSet (D d) ij.val.1 × KSet (D d) ij.val.2)

private def pack {d k} (x : splitType d k) : KSet (D d ⊕ D d) k :=
  ⟨x.2.1.val.disjSum x.2.2.val, by
    rw [Set.powersetCard.mem_iff, card_disjSum, x.2.1.prop, x.2.2.prop]
    exact mem_antidiagonal.mp x.1.prop⟩

private def unpack {d k} (T : KSet (D d ⊕ D d) k) : splitType d k :=
  ⟨⟨(T.val.toLeft.card, T.val.toRight.card),
    mem_antidiagonal.mpr (T.val.card_toLeft_add_card_toRight.trans T.prop)⟩,
    ⟨T.val.toLeft, rfl⟩, ⟨T.val.toRight, rfl⟩⟩

private lemma pair_heq {d} (I J K L : Finset (D d)) (h : I = K) (h' : J = L) :
    HEq ((⟨I, rfl⟩ : KSet _ I.card), (⟨J, rfl⟩ : KSet _ J.card))
      ((⟨K, rfl⟩ : KSet _ K.card), (⟨L, rfl⟩ : KSet _ L.card)) := by subst K; subst L; rfl

private def splitting (d k : ℕ) : splitType d k ≃ KSet (D d ⊕ D d) k where
  toFun := pack
  invFun := unpack
  right_inv T := Subtype.ext T.val.toLeft_disjSum_toRight
  left_inv := by
    rintro ⟨⟨⟨i, j⟩, cap⟩, ⟨I, hi⟩, ⟨J, hj⟩⟩; change I.card = i at hi; change J.card = j at hj
    subst i; subst j; apply Sigma.ext
    · apply Subtype.ext; simp [unpack, pack]
    · exact pair_heq _ _ I J toLeft_disjSum toRight_disjSum

private def elem {α} [Fintype α] (i : ℕ) (a : α → ℝ) :=
  ∑ I : KSet α i, ∏ t ∈ I.val, a t ^ 2

private lemma split_sum {d k} (a b : D d → ℝ) :
    ∑ T : KSet (D d ⊕ D d) k, (∏ t ∈ T.val,
      (Sum.elim a b t) ^ 2) * weight d T.val.toLeft.card T.val.toRight.card ^ 2 =
    ∑ ij ∈ antidiagonal k, weight d ij.1 ij.2 ^ 2 * elem ij.1 a * elem ij.2 b := by
  rw [← (splitting d k).sum_comp, Fintype.sum_sigma]
  rw [← sum_attach (antidiagonal k)]; apply sum_congr rfl; intro ij _
  change (∑ p : KSet (D d) ij.val.1 × KSet (D d) ij.val.2, _) = _
  rw [Fintype.sum_prod_type]; simp only [splitting, pack, Equiv.coe_fn_mk, toLeft_disjSum,
    toRight_disjSum,
    Set.powersetCard.card_eq, prod_disjSum, Sum.elim_inl, Sum.elim_inr, elem]
  simp only [mul_sum, sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro I _; apply sum_congr rfl
  intro J _; ring

private abbrev xx {d} (p s : Perm (D d)) (a b : D d → ℝ) :=
  edgeMatrix (Sum.elim id p) (Sum.elim s id) (Sum.elim a b)
open scoped Classical in
private lemma averaged {d} (a b : D d → ℝ) {k : ℕ} (hk : k ≤ d) :
    avg (fun p : Perm (D d) ↦ avg (fun s : Perm (D d) ↦ avg (fun ε ↦
      ((xx p s a b ε) * (xx p s a b ε)ᵀ).charpoly.coeff (d - k)))) =
    (-1) ^ k * ∑ ij ∈ antidiagonal k, weight d ij.1 ij.2 ^ 2 * elem ij.1 a * elem ij.2 b := by
  let val (T : KSet (D d ⊕ D d) k) := ∏ t ∈ T.val, (Sum.elim a b t) ^ 2
  let ph (p : Perm (D d)) (T : KSet (D d ⊕ D d) k) : ℝ := if Set.InjOn
    (Sum.elim id p) T then 1 else 0
  let sh (s : Perm (D d)) (T : KSet (D d ⊕ D d) k) : ℝ := if Set.InjOn
    (Sum.elim s id) T then 1 else 0
  have coeff (p s : Perm (D d)) : avg (fun ε ↦ ((xx p s a b ε) * (xx p s a b ε)ᵀ).charpoly.coeff
    (d - k)) =
      (-1) ^ k * ∑ T, val T * ph p T * sh s T := by
    simp only [xx, val, ph, sh]; convert! edge_coeff (Sum.elim id p) (Sum.elim s id) (Sum.elim a b)
      (k := k) (by simpa using hk) using 2
    simp only [Fintype.card_fin]
    funext ε; congr!
  simp_rw [coeff, avg_left, avg_sum]; rw [← split_sum]; congr 1; apply sum_congr rfl; intro T _
  let A := T.val.toLeft; let B := T.val.toRight
  have ab : A.card + B.card = k := T.val.card_toLeft_add_card_toRight.trans T.prop
  have h1 := avoid A B (ab.trans_le hk)
  have h2 := avoid B A ((Nat.add_comm ..).trans_le (ab.trans_le hk))
  have same : weight d B.card A.card = weight d A.card B.card := by
    simp [weight, Nat.add_comm, mul_comm]
  have pm : avg (fun p ↦ ph p T) = weight d A.card B.card := by
    simpa only [ph, inject_left] using h1
  have sm : avg (fun s ↦ sh s T) = weight d B.card A.card := by
    simpa only [sh, inject_right] using h2
  have inner (p : Perm (D d)) : avg (fun s ↦ val T * ph p T * sh s T) =
    val T * ph p T * weight d A.card B.card := by
    rw [avg_left (val T * ph p T) (fun s ↦ sh s T), sm, same]
  simp_rw [inner]; rw [avg_right _ (fun p ↦ val T * ph p T), avg_left _ (fun p ↦ ph p T), pm]
  change val T * _ * _ = val T * _ ^ 2; ring

/-- **Signed permutation matrix.** The entry in row $i$, column $p(i)$ is the sign selected
by $e_i$; all other entries vanish. A uniform permutation and independent uniform Boolean
signs enumerate the signed permutation matrices uniformly.

Source: A. W. Marcus, D. A. Spielman and N. Srivastava, *Finite free convolutions of polynomials*,
Probability Theory and Related Fields 182 (2022), nos. 3–4, 807–848,
[DOI](https://doi.org/10.1007/s00440-021-01105-w), read in
[arXiv:1504.00350v1](https://arxiv.org/pdf/1504.00350v1), §2.3, p. 9. -/
@[expose] def signedPermutation {d : ℕ} (p : Equiv.Perm (Fin d)) (e : Fin d → Bool) :
    Matrix (Fin d) (Fin d) ℝ := of fun i j ↦ if p i = j then (if e i then - 1 else 1) else 0

private lemma ortho {d} (p : Perm (D d)) (e : D d → Bool) :
    (signedPermutation p e)ᵀ * signedPermutation p e = 1 := by
  ext i j; rw [Matrix.mul_apply]; rw [Fintype.sum_eq_single (p.symm i)]
  · by_cases h : i = j
    · subst j; simp [signedPermutation, ← sq, show ∀ v : Bool,
        (if v then (-1: ℝ) else 1) ^ 2 = 1 from sgn_sq]
    · simp [signedPermutation, h]
  · intro t ne; have h : p t ≠ i := fun eq ↦ ne (p.injective (eq.trans (p.apply_symm_apply i).symm))
    simp [signedPermutation, h]

private lemma edge_form {d} (p s : Perm (D d)) (a b : D d → ℝ) (ε : D d ⊕ D d → Bool) :
    xx p s a b ε = diagonal a * signedPermutation s (ε ∘ Sum.inl) +
      (signedPermutation p (ε ∘ Sum.inr))ᵀ * diagonal b := by
  ext i j; unfold xx edgeMatrix; rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [diagonal_mul, selectM, of_apply, Sum.elim_inl, Sum.elim_inr, transpose_apply, id_eq]
  rw [Fintype.sum_eq_single i, Fintype.sum_eq_single j]
  · rw [Matrix.add_apply, diagonal_mul, mul_diagonal, transpose_apply]
    by_cases l : s i = j <;> by_cases r : p j = i <;> simp [signedPermutation, sgn, l, r,
      eq_comm (a := j) (b := s i), eq_comm (a := i) (b := p j), mul_comm]
  · intro t ne; simp [Ne.symm ne]
  · intro t ne; simp [Ne.symm ne]

private abbrev Sample (d : ℕ) := Perm (D d) × (D d → Bool)

private abbrev matrixOf {d : ℕ} (r : Sample d) := signedPermutation r.1 r.2

private def turn {d : ℕ} (P : Sample d) : Sample d := (P.1.symm, P.2 ∘ P.1.symm)

private def invertSample (d : ℕ) : Equiv.Perm (Sample d) where
  toFun := turn
  invFun := turn
  left_inv p := by rcases p with ⟨p, e⟩; simp [turn, Function.comp_def]
  right_inv p := by rcases p with ⟨p, e⟩; simp [turn, Function.comp_def]

private lemma matrix_turn {d} (r : Sample d) : matrixOf (turn r) = (matrixOf r)ᵀ := by
  obtain ⟨p, e⟩ := r; ext i j; by_cases h : p.symm i = j
  · subst j; simp [turn, matrixOf, signedPermutation, Function.comp_def]; rfl
  · have ne : p j ≠ i := fun eq ↦ h (by rw [← eq, p.symm_apply_apply])
    simp [turn, matrixOf, signedPermutation, h, ne]
-- Right multiplication by the second signed permutation preserves the Gram matrix.
-- In the resulting sum AS + PᵀB the two families of signed entries have independent signs.

private lemma gram_turn {d} (a b : D d → ℝ) (P S : Sample d) :
    let M := diagonal a + matrixOf (turn P) * diagonal b * (matrixOf S)ᵀ
    let N := xx P.1 S.1 a b (Sum.elim S.2 P.2)
    M * Mᵀ = N * Nᵀ := by
  intro M N; have os := ortho S.1 S.2
  have inv : matrixOf S * (matrixOf S)ᵀ = 1 := by
    have h := ortho (turn S).1 (turn S).2; change (matrixOf (turn S))ᵀ * matrixOf (turn S) = 1 at h
    rwa [matrix_turn, transpose_transpose] at h
  have h : M * matrixOf S = N := by
    dsimp only [M, N]; rw [matrix_turn, edge_form, add_mul, Matrix.mul_assoc _ (matrixOf S)ᵀ _, os,
      mul_one]; rfl
  rw [← h, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (matrixOf S), inv, one_mul]

private lemma avg_pair {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    avg f = avg (fun a ↦ avg (fun b ↦ f (a, b))) := by
  simpa only [univ_product_univ] using Finset.expect_product univ univ f

private lemma avg_signs {α} [Fintype α] [DecidableEq α] (f : (α ⊕ α → Bool) → ℝ) :
    avg (fun p : α → Bool ↦ avg (fun s : α → Bool ↦ f (Sum.elim s p))) = avg f := by
  refine (expect_comm univ univ (fun p s ↦ f (Sum.elim s p))).trans ?_
  refine (avg_pair (fun z : (α → Bool) × (α → Bool) ↦ f (Sum.elim z.1 z.2))).symm.trans ?_
  exact Fintype.expect_equiv (Equiv.sumArrowEquivProdArrow α α Bool).symm _ f (fun z ↦ rfl)

private lemma avg_ext {α} [Fintype α] {f g : α → ℝ} (h : ∀ t,
  f t = g t) : avg f = avg g := congrArg avg (funext h)

private lemma shuffle {α β : Type*} [Fintype α] [Fintype β] (f : α → α → β → β → ℝ) :
    avg (fun P : α × β ↦ avg (fun S : α × β ↦ f P.1 S.1 P.2 S.2)) =
    avg (fun p ↦ avg (fun s ↦ avg (fun e ↦ avg (fun t ↦ f p s e t)))) := by
  rw [avg_pair]; apply avg_ext; intro p
  calc
    _ = avg (fun e ↦ avg (fun s ↦ avg (fun t ↦ f p s e t))) :=
      avg_ext (fun e ↦ avg_pair (fun S : α × β ↦ f p S.1 e S.2))
    _ = _ := expect_comm ..

private def gramCoeff {d} (a b : D d → ℝ) (k : ℕ) (P S : Sample d) : ℝ :=
  let M := diagonal a + matrixOf P * diagonal b * (matrixOf S)ᵀ
  (M * Mᵀ).charpoly.coeff (d - k)

private def edgeCoeff {d} (a b : D d → ℝ) (k : ℕ) (p s : Perm (D d)) (e : D d ⊕ D d → Bool) : ℝ :=
  let M := xx p s a b e
  (M * Mᵀ).charpoly.coeff (d - k)

private lemma sample_change {d k} (a b : D d → ℝ) (P S : Sample d) :
    gramCoeff a b k (turn P) S = edgeCoeff a b k P.1 S.1 (Sum.elim S.2 P.2) := by
  exact congrArg (fun m : Matrix (D d) (D d) ℝ ↦ m.charpoly.coeff (d - k)) (gram_turn a b P S)

private lemma expected {d k} (a b : D d → ℝ) (hk : k ≤ d) :
    avg (fun P : Sample d ↦ avg (gramCoeff a b k P)) =
    (-1) ^ k * ∑ ij ∈ antidiagonal k, weight d ij.1 ij.2 ^ 2 * elem ij.1 a * elem ij.2 b := by
  let H := edgeCoeff a b k
  calc
    _ = avg (fun P : Sample d ↦ avg (fun S : Sample d ↦ gramCoeff a b k (turn P) S)) :=
      Fintype.expect_equiv (invertSample d).symm _ _ (fun p ↦ congrArg (fun t ↦ avg
        (gramCoeff a b k t)) ((invertSample d).apply_symm_apply p).symm)
    _ = avg (fun P : Sample d ↦ avg (fun S : Sample d ↦ H P.1 S.1 (Sum.elim S.2 P.2))) :=
      avg_ext (fun P ↦ avg_ext (fun S ↦ sample_change a b P S))
    _ = avg (fun p : Perm (D d) ↦ avg (fun s : Perm (D d) ↦ avg (H p s))) := by
      refine (shuffle (fun (p s : Perm (D d)) (e t : D d → Bool) ↦ H p s (Sum.elim t e))).trans ?_
      exact avg_ext (fun p ↦ avg_ext (fun s ↦ avg_signs (H p s)))
    _ = _ := averaged a b hk

private lemma diag_coeff {d} (a : D d → ℝ) (i : ℕ) (hi : i ≤ d) :
    ((diagonal a) * (diagonal a)ᵀ).charpoly.coeff (d - i) = (-1) ^ i * elem i a := by
  have eq : diagonal a * (diagonal a)ᵀ = diagonal (fun j ↦ a j ^ 2) := by
    simp [diagonal_mul_diagonal, sq]
  rw [eq]; have h := charpoly_coeff_eq_sum_minors (diagonal (fun j ↦ a j ^ 2)) i (by simpa using hi)
  rw [Fintype.card_fin] at h; rw [h, ksum]; congr 1
  apply sum_congr rfl; intro S _
  have sm : (diagonal (fun j ↦ a j ^ 2)).submatrix (Subtype.val : S.val → D d) Subtype.val =
      diagonal (fun j : S.val ↦ a j.val ^ 2) := by
    ext x y; by_cases eq : x = y
    · subst y; simp [submatrix_apply]
    · simp [submatrix_apply, eq, show x.val ≠ y.val from fun h ↦ eq (Subtype.ext h)]
  rw [sm, det_diagonal]; exact prod_coe_sort S.val (fun t ↦ a t ^ 2)

/-- **Mean squared-singular-value characteristic polynomial under signed permutations.**
For real diagonal matrices $A=\operatorname{diag}(a)$ and $B=\operatorname{diag}(b)$, average the
characteristic polynomial of $MM^{\mathsf T}$ for $M=A+PBS^{\mathsf T}$. The two signed permutation
matrices $P,S$ are independent and uniform; this is a finite average, not a Haar integral.

Source: A. W. Marcus, D. A. Spielman and N. Srivastava, *Finite free convolutions of polynomials*,
Probability Theory and Related Fields 182 (2022), nos. 3–4, 807–848,
[DOI](https://doi.org/10.1007/s00440-021-01105-w), read in
[arXiv:1504.00350v1](https://arxiv.org/pdf/1504.00350v1), §2.3, p. 9, definition of $f[A,B]$. -/
@[expose] def meanGramCharpoly {d : ℕ} (a b : Fin d → ℝ) : ℝ[X] :=
  𝔼 P : Equiv.Perm (Fin d) × (Fin d → Bool), 𝔼 S : Equiv.Perm (Fin d) × (Fin d → Bool),
    let M := diagonal a + signedPermutation P.1 P.2 * diagonal b * (signedPermutation S.1 S.2)ᵀ
    (M * Mᵀ).charpoly

private lemma coeff_avg {α} [Fintype α] (i : ℕ) (g : α → ℝ[X]) :
    (𝔼 t, g t).coeff i = avg (fun t ↦ (g t).coeff i) :=
  map_expect ((Polynomial.lcoeff ℝ i).restrictScalars ℚ≥0) g univ

/-- **Asymmetric additive convolution for real diagonal matrices.** Let $A,B$ be real diagonal
matrices of size $d$, let $P,S$ be independent uniform signed permutation matrices, and put
$M=A+PBS^{\mathsf T}$. Write $p,q$ for the characteristic polynomials of $AA^{\mathsf T}$ and
$BB^{\mathsf T}$. For $0\le k\le d$, the coefficient of $X^{d-k}$ in the mean characteristic
polynomial of $MM^{\mathsf T}$ is the sum over $i+j=k$ of the ordinary descending coefficients
$p_{d-i}q_{d-j}$ multiplied by $((d-i)!(d-j)!/(d!(d-k)!))^2$.
There is no nonsingularity assumption on either diagonal.

Source: A. W. Marcus, D. A. Spielman and N. Srivastava, *Finite free convolutions of polynomials*,
Probability Theory and Related Fields 182 (2022), nos. 3–4, 807–848,
[DOI](https://doi.org/10.1007/s00440-021-01105-w), read in
[arXiv:1504.00350v1](https://arxiv.org/pdf/1504.00350v1), Theorem 2.5, p. 10, with the
notation and (6) on p. 9 and the proof in §2.3.2, pp. 13–14. -/
theorem meanGramCharpoly_coeff {d : ℕ} (a b : Fin d → ℝ) {k : ℕ} (hk : k ≤ d) :
    (meanGramCharpoly a b).coeff (d - k) = ∑ ij ∈ antidiagonal k,
      (((d - ij.1).factorial : ℝ) * (d - ij.2).factorial / (d.factorial * (d - k).factorial)) ^ 2 *
        ((diagonal a) * (diagonal a)ᵀ).charpoly.coeff (d - ij.1) *
        ((diagonal b) * (diagonal b)ᵀ).charpoly.coeff (d - ij.2) := by
  rw [meanGramCharpoly, coeff_avg]; simp_rw [coeff_avg]; refine (expected a b hk).trans ?_
  rw [mul_sum]; apply sum_congr rfl; rintro ⟨i, j⟩ h; have ij := mem_antidiagonal.mp h
  rw [diag_coeff a i (by omega), diag_coeff b j (by omega)]
  dsimp only [Prod.fst, Prod.snd] at ij ⊢; subst k; rw [pow_add]; unfold weight; ring

end Matrix.SignedConvolution

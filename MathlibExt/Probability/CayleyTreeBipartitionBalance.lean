/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Bipartition sizes in a uniform labeled tree

Fix a label as root in a uniform Cayley tree on $n\ge2$ vertices. Write $A_n$ for the
number of vertices at even distance from it, including the root. A prescribed subset
$S$ containing the root is its entire even-distance class if and only if the tree is
a spanning tree of the complete bipartite graph across $S$ and its complement. When
$a=|S|$ and $b=n-a$ are positive, the base matrix-tree theorem gives $a^{b-1}b^{a-1}$
such trees. Thus the size atom has the additional factor $\binom{n-1}{a-1}$, divided
by Cayley's $n^{n-2}$.

Choosing a side by an independent fair coin gives a different size $B_n$, with a law
symmetric about $n/2$. The root-size mass is $2a/n$ times the fair-side mass. At
$(a-n/2)/\sqrt n\to x$, both local masses multiplied by $\sqrt n$ tend to
$\sqrt{8/\pi}\exp(-8x^2)$. Stirling's formula identifies the density; an integrable
Gaussian bound on the *weighted* cell heights also controls the second moments.
Consequently $\operatorname{Var}(B_n)/n\to1/16$. The exact size-bias identity then gives
$\mathbb E A_n-n/2\to1/8$, despite the two local limits agreeing. For two different
fixed labels the probability of even distance is $1/2-3/(8n)+o(1/n)$.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*, Cambridge University Press,
2015, [DOI](https://doi.org/10.1017/CBO9781316339831), [§20.1, printed p.
445](https://www.math.cmu.edu/~af1p/Book.pdf#page=455) (not read; unverified), for the uniform
labeled-tree model and Prüfer encoding only; the section and page are not verified against this
edition. The finite laws and asymptotic constants here are derived from the base matrix-tree and
Cayley formulas.
-/

noncomputable section
open scoped NNReal
open Finset Function Filter Topology Matrix SimpleGraph MeasureTheory
open MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted
namespace MathlibExt.Probability.CayleyTreeBipartitionBalance

/-- **Labeled Cayley trees.** The vertices are fixed labels and the distribution is uniform.

Source: Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University Press, 2015,
[§20.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=455) (not read; unverified). -/
public abbrev Tree (n : ℕ) := {G : SimpleGraph (Fin n) // G.IsTree}

private abbrev V := Fin

private lemma total {n} (hn : 2 ≤ n) : Nat.card (Tree n) = n ^ (n - 2) := by
  classical
  rw [← cayley_formula hn, numSpanningTrees_eq_card_trees]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ ↦ by simp))

/-- **The root's color class.** Membership means even graph distance from the root,
not a fair coin choice between the two sides.

Source: derived for Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University Press,
2015, [§20.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=455) (not read; unverified). -/
public def side {n} (T : Tree n) (r : Fin n) := univ.filter (fun x ↦ Even (T.val.dist r x))

private lemma root_mem {n} (T : Tree n) (r : V n) : r ∈ side T r := by
  simp [side]

private lemma alt {n} (T : Tree n) (r : V n) {x y} (h : T.val.Adj x y) :
    x ∈ side T r ↔ y ∉ side T r := by
  obtain a | a := T.2.dist_eq_dist_add_one_of_adj r h <;> simp [side, Nat.even_iff, a] <;> omega

private def cross {n} (s : Finset (V n)) : SimpleGraph (V n) where
  Adj x y := (x ∈ s ↔ y ∉ s)
  symm := ⟨by intro x y h; tauto⟩
  loopless := ⟨by intro x h; tauto⟩

private lemma propagate {n} (T : Tree n) {s t : Finset (V n)} (a : T.val ≤ cross s) (b : T.val ≤
    cross t) (u v : V n) : (u ∈ s ↔ u ∈ t) → (v ∈ s ↔ v ∈ t) := by
  obtain ⟨p⟩ := T.2.connected.preconnected u v
  induction p with
  | nil =>
    exact id
  | cons e _ ih =>
    intro h
    apply ih
    have l : _ ∈ s ↔ _ ∉ s := a e
    have z : _ ∈ t ↔ _ ∉ t := b e
    classical tauto

private lemma colors {n} (T : Tree n) (r : V n) {s : Finset (V n)} (hr : r ∈ s) :
    side T r = s ↔ T.val ≤ cross s := by
  constructor
  · rintro rfl x y h
    exact alt T r h
  · intro h
    ext x
    exact propagate T (fun _ _ e ↦ alt T r e) h r x (iff_of_true (root_mem ..) hr)

private def J (A B : Type*) (c : ℚ) : Matrix A B ℚ := of (fun _ _ ↦ c)
-- Divide rows by the degree on their side. The resulting Schur complement is the identity
-- plus a rank-one matrix, including when removing the root leaves an empty diagonal block.

private lemma determinant {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {a b : ℕ} (ca : Fintype.card A = a - 1) (cb : Fintype.card B = b) (ha : 0 < a) (hb : 0 < b) :
    (fromBlocks (diagonal (fun _ : A ↦ (b : ℚ))) (J A B (-1)) (J B A (-1)) (diagonal (fun _ : B ↦
    (a : ℚ)))).det = (a : ℚ) ^ (b - 1) * b ^ (a - 1) := by
  let l : Matrix A B ℚ := J A B (-(b : ℚ)⁻¹)
  let k : Matrix B A ℚ := J B A (-(a : ℚ)⁻¹)
  let D : Matrix (A ⊕ B) (A ⊕ B) ℚ := diagonal (Sum.elim (fun _ ↦ b) (fun _ ↦ a))
  have ap : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have bp : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have block : fromBlocks (diagonal (fun _ : A ↦ (b : ℚ))) (J A B (-1)) (J B A (-1)) (diagonal
      (fun _ : B ↦ (a : ℚ))) = D * fromBlocks 1 l k 1 := by
    ext x y
    rw [diagonal_mul]
    cases x <;> cases y <;> simp [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, l, k, J, diagonal_apply, ap, bp] <;> simp only [Matrix.one_apply,
        mul_ite, mul_one, mul_zero]
  have schur : (1 : Matrix B B ℚ) - k * l = 1 + replicateCol Unit (fun _ : B ↦
      -(Fintype.card A : ℚ) / ((a : ℚ) * b)) * replicateRow Unit (fun _ : B ↦ (1 : ℚ)) := by
    ext x y
    simp [Matrix.mul_apply, J, k, l, sub_eq_add_neg]
    ring
  rw [block, det_mul, det_fromBlocks_one₁₁, schur, det_one_add_replicateCol_mul_replicateRow]
  simp only [D, det_diagonal, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, prod_const,
    card_univ, ca, cb, dotProduct, one_mul, sum_const, nsmul_eq_mul]
  rw [Nat.cast_sub ha, Nat.cast_one]
  obtain ⟨j, e⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have powe : (a : ℚ) ^ b = a ^ (b - 1) * (a : ℚ) := by
    rw [e, pow_succ, Nat.succ_sub_one]
  rw [powe]
  field_simp
  ring

private def indexes {n} (s : Finset (V n)) (r : V n) (hr : r ∈ s) :
    (↥(s.erase r) ⊕ ↥(sᶜ)) ≃ {v : V n // v ≠ r} where
  toFun := Sum.elim (fun x ↦ ⟨x.val, (mem_erase.mp x.2).1⟩) (fun x ↦ ⟨x.val, fun e ↦
      (mem_compl.mp x.2) (e ▸ hr)⟩)
  invFun x := if h : x.val ∈ s then .inl ⟨x.val, mem_erase.mpr ⟨x.2, h⟩⟩ else .inr ⟨x.val,
      mem_compl.mpr h⟩
  left_inv x := by
    cases x with | inl x => simp [(mem_erase.mp x.2).2] | inr x => simp [mem_compl.mp x.2]
  right_inv x := by
    dsimp only
    split_ifs <;> rfl

private lemma cross_degree {n} (s : Finset (V n)) (x : V n) [DecidableRel (cross s).Adj] :
    (cross s).degree x = if x ∈ s then sᶜ.card else s.card := by
  rw [← card_neighborFinset_eq_degree]
  have e : (cross s).neighborFinset x = (if x ∈ s then sᶜ else s) := by
    ext y
    rw [mem_neighborFinset]
    change (x ∈ s ↔ y ∉ s) ↔ _
    by_cases h : x ∈ s <;> simp [h]
  rw [e]
  split_ifs <;> rfl

private lemma count_host {n} (s : Finset (V n)) (r : V n) (hr : r ∈ s) (ne : sᶜ.Nonempty) :
    Nat.card {G : SimpleGraph (V n) // G ≤ cross s ∧ G.IsTree} = s.card ^ (sᶜ.card - 1) *
    sᶜ.card ^ (s.card - 1) := by
  classical
  let A := ↥(s.erase r)
  let B := ↥(sᶜ)
  let a := s.card
  let b := sᶜ.card
  let e := indexes s r hr
  let F := reducedLaplacian (cross s) r
  let M : Matrix {v : V n // v ≠ r} {v : V n // v ≠ r} ℚ := F.map (Int.castRingHom ℚ)
  have ht := kirchhoff_matrix_tree_of_root (cross s) r
  rw [numSpanningTrees_eq_card_trees] at ht
  have cast : M.det = (Nat.card {G : SimpleGraph (V n) // G ≤ cross s ∧ G.IsTree} : ℚ) := by
    rw [show M.det = (Int.castRingHom ℚ) F.det from (RingHom.map_det _ _).symm]
    change ((reducedLaplacian (cross s) r).det : ℚ) = _
    rw [ht]
    norm_cast
  have block : M.submatrix e e = fromBlocks (diagonal (fun _ : A ↦
      (b : ℚ))) (J A B (-1)) (J B A (-1)) (diagonal (fun _ : B ↦ (a : ℚ))) := by
    ext x y
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        simp only [M, F, e, indexes, Matrix.submatrix_apply, Equiv.coe_fn_mk, Sum.elim_inl,
          Matrix.map_apply, reducedLaplacian, laplacianInt, Matrix.of_apply, fromBlocks_apply₁₁]
        have hx := (mem_erase.mp x.2).2
        have hy := (mem_erase.mp y.2).2
        have no : ¬(cross s).Adj x.val y.val := fun h ↦ h.mp hx hy
        simp only [cross_degree, ite_eq_left hx, diagonal_apply]
        by_cases eq : x = y
        · subst y
          simp [b]
        · simp [eq, show x.val ≠ y.val from fun h ↦ eq (Subtype.ext h), no]
      | inr y =>
        have hx := (mem_erase.mp x.2).2
        have hy := mem_compl.mp y.2
        have ne : x.val ≠ y.val := fun h ↦ hy (h ▸ hx)
        simp [M, F, e, indexes, reducedLaplacian, laplacianInt, J, ne, cross, hx, hy]
    | inr x =>
      cases y with
      | inl y =>
        have hx := mem_compl.mp x.2
        have hy := (mem_erase.mp y.2).2
        have ne : x.val ≠ y.val := fun h ↦ hx (h.symm ▸ hy)
        simp [M, F, e, indexes, reducedLaplacian, laplacianInt, J, ne, cross, hx, hy]
      | inr y =>
        simp only [M, F, e, indexes, Matrix.submatrix_apply, Equiv.coe_fn_mk, Sum.elim_inr,
          Matrix.map_apply, reducedLaplacian, laplacianInt, Matrix.of_apply, fromBlocks_apply₂₂]
        have hx := mem_compl.mp x.2
        have hy := mem_compl.mp y.2
        have no : ¬(cross s).Adj x.val y.val := fun h ↦ hx (h.mpr hy)
        simp only [cross_degree, ite_eq_right hx, diagonal_apply]
        by_cases eq : x = y
        · subst y
          simp [a]
        · simp [eq, show x.val ≠ y.val from fun h ↦ eq (Subtype.ext h), no]
  have result := determinant (A := A) (B := B) (a := a) (b := b) (by rw [Fintype.card_coe,
      card_erase_of_mem hr]) (Fintype.card_coe _) (card_pos.mpr ⟨r, hr⟩) (card_pos.mpr ne)
  rw [← block, det_submatrix_equiv_self] at result
  rw [cast] at result
  exact_mod_cast result

private def N {n} (P : Tree n → Prop) := Nat.card {T // P T}

private lemma enc {n} {P Q : Tree n → Prop} (h : ∀ T, P T ↔ Q T) : N P = N Q :=
    Nat.card_congr (Equiv.subtypeEquivRight h)

private lemma num {n} (P : Tree n → Prop) [DecidablePred P] [Fintype (Tree n)] :
    N P = (univ.filter P).card := by
  rw [N, Nat.card_eq_fintype_card, Fintype.card_subtype]

private def weight (n a : ℕ) := a ^ (n - a - 1) * (n - a) ^ (a - 1)

private lemma symW {n a} (l : a ≤ n) : weight n (n - a) = weight n a := by
  unfold weight
  rw [Nat.sub_sub_self l, mul_comm]

private lemma proper {n} (hn : 2 ≤ n) (T : Tree n) (r : V n) : (side T r)ᶜ.Nonempty := by
  classical
  have y : ∃ y : V n, y ≠ r := by
    let x : Fin n := ⟨0, by omega⟩
    by_cases e : x = r
    · refine ⟨⟨1, by omega⟩, ?_⟩
      rw [← e]
      exact Fin.ne_of_val_ne (by decide : 1 ≠ 0)
    · exact ⟨x, e⟩
  obtain ⟨y, yr⟩ := y
  obtain ⟨p⟩ := T.2.connected.preconnected r y
  cases p with | nil => contradiction | cons h _ => exact ⟨_,
      mem_compl.mpr ((alt T r h).mp (root_mem ..))⟩

private lemma root_set {n} (hn : 2 ≤ n) (r : V n) (s : Finset (V n)) :
    N (fun T ↦ side T r = s) = if r ∈ s then weight n s.card else 0 := by
  classical
  by_cases hr : r ∈ s
  · rw [ite_eq_left hr]
    by_cases ne : sᶜ.Nonempty
    · have e : {T : Tree n // side T r = s} ≃ {G : SimpleGraph (V n) // G ≤ cross s ∧ G.IsTree} :=
          ⟨fun t ↦ ⟨t.1.1, (colors t.1 r hr).mp t.2, t.1.2⟩, fun g ↦ ⟨⟨g.1, g.2.2⟩,
          (colors _ r hr).mpr g.2.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [N, Nat.card_congr e, count_host s r hr ne, card_compl, Fintype.card_fin]
      rfl
    · have all : s = univ := by
        apply eq_univ_of_forall
        intro x
        by_contra no
        exact ne ⟨x, mem_compl.mpr no⟩
      rw [num, filter_false_of_mem (p := fun T ↦ side T r = s) (fun t _ h ↦ ne (h ▸ proper hn t r)),
        card_empty, weight, all, card_univ, Fintype.card_fin, Nat.sub_self,
        zero_pow (by omega : n - 1 ≠ 0), mul_zero]
  · rw [ite_eq_right hr, num, filter_false_of_mem (p := fun T ↦ side T r = s) (fun t _ h ↦
        hr (h ▸ root_mem t r)), card_empty]

private lemma sumN {n} (r : V n) (P : Finset (V n) → Prop) [DecidablePred P] :
    N (fun T ↦ P (side T r)) = ∑ s ∈ univ.filter P, N (fun T ↦ side T r = s) := by
  classical
  simp_rw [num]
  rw [sum_card_fiberwise_eq_card_filter]
  congr 1
  apply filter_congr
  intro T _
  simp

private lemma rooted_subsets {n a} (r : V n) (pos : 0 < a) :
    ((univ : Finset (Finset (V n))).filter (fun s ↦ s.card = a ∧ r ∈ s)).card = (n - 1).choose
    (a - 1) := by
  let U := (univ.erase r).powersetCard (a - 1)
  have e : ((univ : Finset (Finset (V n))).filter (fun s ↦ s.card = a ∧ r ∈ s)) =
      U.image (insert r) := by
    ext s
    constructor
    · intro h
      obtain ⟨sz, hr⟩ := (mem_filter.mp h).2
      refine mem_image.mpr ⟨s.erase r, mem_powersetCard.mpr ⟨fun x hx ↦
          mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ _⟩, by rw [card_erase_of_mem hr, sz]⟩,
          insert_erase hr⟩
    · intro h
      obtain ⟨z, hz, rfl⟩ := mem_image.mp h
      have out : r ∉ z := fun hr ↦ notMem_erase _ _ ((mem_powersetCard.mp hz).1 hr)
      refine mem_filter.mpr ⟨mem_univ _, ?_, mem_insert_self ..⟩
      rw [card_insert_of_notMem out, (mem_powersetCard.mp hz).2]; omega
  rw [e, card_image_of_injOn, card_powersetCard, card_erase_of_mem (mem_univ r), card_univ,
    Fintype.card_fin]
  intro x hx y hy eq
  have out {s} (hs : s ∈ U) : r ∉ s := fun h ↦ notMem_erase _ _ ((mem_powersetCard.mp hs).1 h)
  simpa only [erase_insert (out hx), erase_insert (out hy)] using congrArg (fun s : Finset (V n) ↦
      s.erase r) eq

private lemma root_size {n} (hn : 2 ≤ n) (r : V n) {a} (pos : 0 < a) :
    N (fun T ↦ (side T r).card = a) = (n - 1).choose (a - 1) * weight n a := by
  rw [sumN r (fun s ↦ s.card = a)]
  simp_rw [root_set hn]
  rw [← sum_filter]
  have e : (univ.filter (fun s : Finset (V n) ↦ s.card = a)).filter (fun s ↦ r ∈ s) =
      univ.filter (fun s ↦ s.card = a ∧ r ∈ s) := by
    ext
    simp
  rw [e, sum_congr rfl (g := fun _ ↦ weight n a) (fun s hs ↦ congrArg _ (mem_filter.mp hs).2.1),
    sum_const, nsmul_eq_mul, rooted_subsets r pos]
  rfl

private def prob {n} (P : Tree n → Prop) : ℝ := (N P : ℝ) / Nat.card (Tree n)

private def fairM (n a : ℕ) : ℝ := (n.choose a : ℝ) * weight n a / (2 * (n : ℝ) ^ (n - 2))

private lemma fair_sym {n a} (le : a ≤ n) : fairM n (n - a) = fairM n a := by
  rw [fairM, fairM, Nat.choose_symm le, symW le]

private lemma zeroM {n} (hn : 2 ≤ n) : fairM n 0 = 0 := by
  simp [fairM, weight, zero_pow (by omega : n - 1 ≠ 0)]

private lemma rooted_mass {n} (hn : 2 ≤ n) (r : V n) {a} (le : a ≤ n) :
    prob (fun T ↦ (side T r).card = a) = 2 * (a : ℝ) / n * fairM n a := by
  classical
  by_cases z : a = 0
  · subst a
    have no (T : Tree n) : (side T r).card ≠ 0 := (card_pos.mpr ⟨r, root_mem T r⟩).ne'
    simp [prob, num, no]
  · have pos : 0 < a := by
      omega
    have h := Nat.add_one_mul_choose_eq (n - 1) (a - 1)
    rw [show n - 1 + 1 = n by omega, show a - 1 + 1 = a by omega] at h
    rw [prob, root_size hn r pos, total hn, fairM]
    have eq := congrArg (Nat.cast (R := ℝ)) h
    push_cast at eq
    have ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp
    linear_combination (weight n a : ℝ) * eq

private def fairP {n} (r : V n) (a : ℕ) :=
    (prob (fun T ↦ (side T r).card = a) + prob (fun T ↦ n - (side T r).card = a)) / 2

private lemma fair_law {n} (hn : 2 ≤ n) (r : V n) {a} (le : a ≤ n) : fairP r a = fairM n a := by
  have eq (T : Tree n) : n - (side T r).card = a ↔ (side T r).card = n - a := by
    have z := (card_le_univ (side T r)).trans_eq (Fintype.card_fin n)
    omega
  unfold fairP
  rw [show prob (fun T ↦ n - (side T r).card = a) = prob (fun T ↦ (side T r).card = n - a) from
    congrArg (fun k : ℕ ↦ (k : ℝ) / Nat.card (Tree n)) (enc eq), rooted_mass hn r le,
    rooted_mass hn r (Nat.sub_le ..), fair_sym le, Nat.cast_sub le]
  have h : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

private def coord (n a : ℕ) : ℝ := ((a : ℝ) - n / 2) / Real.sqrt n

private def part (n a : ℕ) : ℝ := (a : ℝ) / n

private def tilt (n a : ℕ) : ℝ := (((n - a : ℕ) : ℝ) - a) * Real.log ((a : ℝ) / (n - a : ℕ))

private def shape (A B : ℝ) := 1 / (2 * Real.sqrt 2 * A * B * Real.sqrt A * Real.sqrt B)

private def S := Stirling.stirlingSeq

private def height (n a : ℕ) := Real.sqrt n * fairM n a

private lemma fact (k : ℕ) (pos : 0 < k) :
    (k.factorial : ℝ) = S k * (Real.sqrt (2 * k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) := by
  unfold S Stirling.stirlingSeq
  symm
  apply div_mul_cancel₀
  positivity

private lemma height_id {n a} (ha : 0 < a) (hb : a < n) :
    height n a = (S n / (S a * S (n - a))) * shape (part n a) (part n (n - a)) *
    Real.exp (tilt n a) := by
  let b := n - a
  have bp : 0 < b := by
    dsimp [b]
    omega
  have sum : a + b = n := by
    dsimp [b]
    omega
  have ap' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have bp' : (0 : ℝ) < b := Nat.cast_pos.mpr bp
  have np' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have factorial := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_factorial_mul_factorial hb.le)
  push_cast at factorial
  change _ * (b.factorial : ℝ) = (n.factorial : ℝ) at factorial
  have bin : (n.choose a : ℝ) = (n.factorial : ℝ) / ((a.factorial : ℝ) * b.factorial) :=
      (eq_div_iff (by positivity)).mpr (by linear_combination factorial)
  have expid : Real.exp (tilt n a) = ((a : ℝ) / b) ^ b / ((a : ℝ) / b) ^ a := by
    unfold tilt
    change Real.exp (((b : ℝ) - a) * Real.log ((a : ℝ) / b)) = _
    rw [sub_mul, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (div_pos ap' bp')]
  have pow1 (x : ℝ) (k : ℕ) (l : 0 < k) : x ^ k = x ^ (k - 1) * x := by
    rw [← pow_succ, show k - 1 + 1 = k by omega]
  have one (x : ℝ) (k : ℕ) (l : 0 < k) (p : x ≠ 0) : x ^ (k - 1) = x ^ k / x := by
    rw [eq_div_iff p, ← pow_succ, show k - 1 + 1 = k by omega]
  have two : (n : ℝ) ^ (n - 2) = (n : ℝ) ^ n / (n : ℝ) ^ 2 := by
    rw [eq_div_iff (by positivity), ← pow_add, show n - 2 + 2 = n by omega]
  have sn := Real.sq_sqrt np'.le
  have s2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have sa : S a ≠ 0 := by
    unfold S Stirling.stirlingSeq
    positivity
  have sb : S b ≠ 0 := by
    unfold S Stirling.stirlingSeq
    positivity
  unfold height fairM
  rw [bin]
  unfold weight
  change Real.sqrt n * ((n.factorial : ℝ) / ((a.factorial : ℝ) * b.factorial) * ((a ^ (b - 1) *
      b ^ (a - 1) : ℕ) : ℝ) / (2 * (n : ℝ) ^ (n - 2))) = _
  push_cast
  rw [fact n (by omega), fact a ha, fact b bp, expid]
  change _ = S n / (S a * S b) * shape ((a : ℝ) / n) ((b : ℝ) / n) * (((a : ℝ) / b) ^ b / ((a : ℝ) /
      b) ^ a)
  rw [one _ _ bp ap'.ne', one _ _ ha bp'.ne', two]
  simp only [shape, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div ap'.le,
    Real.sqrt_div bp'.le, div_pow]
  rw [show (Real.exp 1) ^ n = (Real.exp 1) ^ a * (Real.exp 1) ^ b by rw [← pow_add, sum]]
  field_simp
-- The two elementary log bounds squeeze the signed exponent even when the sides switch order.

private lemma tilt_bounds {n a : ℕ} (ha : 0 < a) (hb : a < n) : let A : ℝ := a
let B : ℝ := (n - a : ℕ)
let D := (A - B) ^ 2
min (-D / A) (-D / B) ≤ tilt n a ∧ tilt n a ≤ max (-D / A) (-D / B) := by
  let A : ℝ := a
  let B : ℝ := (n - a : ℕ)
  have ap : 0 < A := Nat.cast_pos.mpr ha
  have bp : 0 < B := Nat.cast_pos.mpr (by omega)
  have low := Real.one_sub_inv_le_log_of_pos (div_pos ap bp)
  have hi := Real.log_le_sub_one_of_pos (div_pos ap bp)
  rw [inv_div, one_sub_div ap.ne'] at low
  rw [div_sub_one bp.ne'] at hi
  change min (-((A - B) ^ 2) / A) (-((A - B) ^ 2) / B) ≤ (B - A) * Real.log (A / B) ∧ (B - A) *
      Real.log (A / B) ≤ max (-((A - B) ^ 2) / A) (-((A - B) ^ 2) / B)
  rcases le_total A B with l | l
  · constructor
    · apply (min_le_left ..).trans
      convert mul_le_mul_of_nonneg_left low (sub_nonneg.mpr l) using 1
      ring
    · apply le_trans _ (le_max_right ..)
      convert mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr l) using 1
      ring
  · constructor
    · apply (min_le_right ..).trans
      convert mul_le_mul_of_nonpos_left hi (sub_nonpos.mpr l) using 1
      ring
    · apply le_trans _ (le_max_left ..)
      convert mul_le_mul_of_nonpos_left low (sub_nonpos.mpr l) using 1
      ring

private lemma div_sqrt_limit : Tendsto (fun n : ℕ ↦ Real.sqrt n / n) atTop (𝓝 0) := by
  have z := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  apply z.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have np : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have sp := Real.sqrt_pos.mpr np
  have sq := Real.sq_sqrt np.le
  change (Real.sqrt n)⁻¹ = _
  field_simp
  linarith

private lemma parts {a : ℕ → ℕ} {x : ℝ} (h : Tendsto (fun n ↦ coord n (a n)) atTop (𝓝 x)) :
    Tendsto (fun n ↦ part n (a n)) atTop (𝓝 (1 / 2 : ℝ)) ∧ Tendsto (fun n ↦ part n (n - a n)) atTop
    (𝓝 (1 / 2 : ℝ)) := by
  have z := (h.mul div_sqrt_limit).add_const (1 / 2 : ℝ)
  rw [mul_zero, zero_add] at z
  have hA : Tendsto (fun n ↦ part n (a n)) atTop (𝓝 (1 / 2 : ℝ)) := by
    apply z.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have np : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have sp := Real.sqrt_pos.mpr np
    unfold coord part
    change (_ / Real.sqrt n) * (Real.sqrt n / n) + 1 / 2 = _
    field_simp
    ring
  refine ⟨hA, ?_⟩
  have q := (tendsto_const_nhds (x := (1 : ℝ))).sub hA
  norm_num at q
  apply q.congr'
  filter_upwards [(tendsto_order.mp hA).2 1 (by norm_num), eventually_ge_atTop 1] with n b hn
  have np : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold part at b ⊢
  rw [div_lt_one np] at b
  have le : a n ≤ n := by
    exact_mod_cast b.le
  rw [Nat.cast_sub le]
  change 1 - (a n : ℝ) / n = _
  field_simp

private lemma interior {a : ℕ → ℕ} {x : ℝ} (h : Tendsto (fun n ↦ coord n (a n)) atTop (𝓝 x)) :
    ∀ᶠ n in atTop, 0 < a n ∧ a n < n := by
  have v := (parts h).1
  filter_upwards [(tendsto_order.mp v).1 0 (by norm_num), (tendsto_order.mp v).2 1 (by norm_num),
      eventually_ge_atTop 1] with n l u hn
  have np : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold part at l u
  rw [div_lt_one np] at u
  exact ⟨Nat.cast_pos.mp ((div_pos_iff_of_pos_right np).mp l), by exact_mod_cast u⟩

private lemma tilt_limit {a : ℕ → ℕ} {x : ℝ} (h : Tendsto (fun n ↦ coord n (a n)) atTop (𝓝 x)) :
    Tendsto (fun n ↦ tilt n (a n)) atTop (𝓝 (-8 * x ^ 2)) := by
  obtain ⟨A, B⟩ := parts h
  have z := (h.pow 2).const_mul (-4)
  have lim (f : ℕ → ℕ) (hf : Tendsto (fun n ↦ part n (f n)) atTop (𝓝 (1 / 2 : ℝ))) :
      Tendsto (fun n : ℕ ↦ -(((a n : ℝ) - (n - a n : ℕ)) ^ 2) / (f n : ℝ)) atTop (𝓝 (-8 *
      x ^ 2)) := by
    have q := z.div hf (by norm_num)
    rw [show - 4 * x ^ 2 / (1 / 2) = -8 * x ^ 2 by ring] at q
    apply q.congr'
    filter_upwards [interior h, eventually_ge_atTop 1] with n l hn
    have np : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have sq := Real.sq_sqrt np.le
    unfold coord part
    change (-4 * ((_) / Real.sqrt n) ^ 2) / ((f n : ℝ) / n) = _
    rw [Nat.cast_sub l.2.le, div_pow, sq]
    simp only [div_eq_mul_inv, _root_.mul_inv_rev, inv_inv]
    field_simp
    ring
  have a' := lim a A
  have b' := lim (fun n ↦ n - a n) B
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [min_self] using a'.min b') (by simpa only [max_self] using a'.max b') _ _
  · filter_upwards [interior h] with n l
    exact (tilt_bounds l.1 l.2).1
  · filter_upwards [interior h] with n l
    exact (tilt_bounds l.1 l.2).2

private def amp := Real.sqrt (8 / Real.pi)

private lemma shape_half : shape (1 / 2) (1 / 2) = Real.sqrt 8 := by
  unfold shape
  have s := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have p := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)
  have sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  rw [show Real.sqrt 4 = 2 by norm_num]
  field_simp
  nlinarith only [s, sq, congrArg (fun z : ℝ ↦ z * (Real.sqrt 2) ^ 2) s]

private lemma height_lim {a : ℕ → ℕ} {x : ℝ} (h : Tendsto (fun n ↦ coord n (a n)) atTop (𝓝 x)) :
    Tendsto (fun n ↦ height n (a n)) atTop (𝓝 (amp * Real.exp (-8 * x ^ 2))) := by
  obtain ⟨left, right⟩ := parts h
  have grows (f : ℕ → ℕ) (hf : Tendsto (fun n ↦ part n (f n)) atTop (𝓝 (1 / 2 : ℝ))) :
      Tendsto f atTop atTop := by
    have q := hf.pos_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
    have z : Tendsto (fun n ↦ (f n : ℝ)) atTop atTop := by
      apply q.congr'
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [z.eventually_ge_atTop (b : ℝ)] with n hn
    exact_mod_cast hn
  have ss : Tendsto S atTop (𝓝 (Real.sqrt Real.pi)) := Stirling.tendsto_stirlingSeq_sqrt_pi
  have pref := ss.div ((ss.comp (grows a left)).mul (ss.comp (grows _ right))) (by positivity)
  have cmp := ((tendsto_const_nhds (x := (2 * Real.sqrt 2 : ℝ))).mul left).mul right
  have shapeL := (tendsto_const_nhds (x := (1 : ℝ))).div ((cmp.mul left.sqrt).mul right.sqrt)
      (by positivity)
  change Tendsto (fun n ↦ shape (part n (a n)) (part n (n - a n))) _ (𝓝 (shape (1 / 2) (1 /
      2))) at shapeL
  have z := (pref.mul shapeL).mul (Real.continuous_exp.continuousAt.tendsto.comp (tilt_limit h))
  rw [shape_half, show Real.sqrt Real.pi / (Real.sqrt Real.pi * Real.sqrt Real.pi) * Real.sqrt 8 =
    amp by unfold amp; rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 8)]; field_simp] at z
  apply z.congr'
  filter_upwards [interior h] with n l
  exact (height_id l.1 l.2).symm

private lemma tilt_bd {n a : ℕ} (ha : 0 < a) (hb : a < n) : tilt n a ≤ -4 * coord n a ^ 2 := by
  have q := (tilt_bounds ha hb).2
  have np : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have sq := Real.sq_sqrt np.le
  let b := n - a
  have bp : (0 : ℝ) < b := Nat.cast_pos.mpr (by dsimp [b]; omega)
  have ap : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have bcast : (b : ℝ) = n - a := Nat.cast_sub hb.le
  have eq : -4 * coord n a ^ 2 = -((a : ℝ) - b) ^ 2 / n := by
    rw [coord, div_pow, sq, bcast]
    ring
  rw [eq]
  apply q.trans
  apply max_le <;> apply (div_le_div_iff₀ (by positivity) np).mpr
  · change - ((a : ℝ) - b) ^ 2 * n ≤ -((a : ℝ) - b) ^ 2 * a
    exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hb.le) (neg_nonpos.mpr (sq_nonneg _))
  · change - ((a : ℝ) - b) ^ 2 * n ≤ -((a : ℝ) - b) ^ 2 * b
    exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (Nat.sub_le ..)) (neg_nonpos.mpr (sq_nonneg _))

private lemma S_le {k : ℕ} (pos : 0 < k) : S k ≤ S 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  exact Stirling.stirlingSeq'_antitone (show 0 ≤ j from Nat.zero_le _)

private def K := S 1 / (Real.sqrt Real.pi) ^ 2 * 32 ^ 4
-- Control the square-weighted mass uniformly, including near the two singular endpoints.

private lemma height_bd {n a : ℕ} (hn : 2 ≤ n) (le : a ≤ n) :
    0 ≤ height n a ∧ coord n a ^ 2 * height n a ≤ K * Real.exp (-(coord n a) ^ 2) := by
  have non : 0 ≤ height n a := by
    unfold height fairM
    positivity
  refine ⟨non, ?_⟩
  have S1 : 0 < S 1 := Stirling.stirlingSeq'_pos 0
  have K0 : 0 ≤ K := by
    unfold K
    positivity
  by_cases e : a = 0 ∨ a = n
  · have zero : fairM n a = 0 := by
      rcases e with e | e
      · rw [e, zeroM hn]
      · rw [e]
        simpa only [Nat.sub_zero, zeroM hn] using fair_sym (Nat.zero_le n)
    rw [height, zero, mul_zero, mul_zero]
    positivity
  · have ha : 0 < a := by
      omega
    have hb : a < n := by
      omega
    let b := n - a
    have bp : 0 < b := by
      dsimp [b]
      omega
    let z := coord n a ^ 2
    have zz : 0 ≤ z := sq_nonneg _
    have np : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have ap : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    have bp' : (0 : ℝ) < b := Nat.cast_pos.mpr bp
    have sq := Real.sq_sqrt np.le
    have bz : (b : ℝ) = n - a := Nat.cast_sub le
    have eq : z * (n : ℝ) = ((a : ℝ) - n / 2) ^ 2 := by
      dsimp [z, coord]
      rw [div_pow, sq]
      field_simp
    have bound (y : ℕ) (yp : 0 < y) (yl : y ≤ n) (sqy : ((y : ℝ) - n / 2) ^ 2 = ((a : ℝ) - n /
        2) ^ 2) : (part n y)⁻¹ ≤ 4 + 16 * z := by
      unfold part
      rw [inv_div]
      have yp' : (1 : ℝ) ≤ y := by
        exact_mod_cast yp
      by_cases h : (n : ℝ) ≤ 4 * y
      · rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg zz (Nat.cast_nonneg (α := ℝ) y)]
      · have l : (n : ℝ) ≤ 16 * z := by
          apply ((mul_le_mul_iff_left₀ np).mp ?_)
          nlinarith only [eq, sqy, mul_nonneg (show 0 ≤ (n : ℝ) / 2 - y - n /
              4 by linarith) (show 0 ≤ (n : ℝ) / 2 - y + n / 4 by linarith)]
        exact (div_le_self np.le yp').trans (by linarith)
    have A := bound a ha le rfl
    have B := bound b bp (Nat.sub_le ..) (by rw [bz]; ring)
    let t := 4 + 16 * z
    have tx : 0 ≤ t := by
      dsimp [t]
      positivity
    have invs (y : ℕ) (yp : 0 < y) (yl : y ≤ n) : (Real.sqrt (part n y))⁻¹ ≤ (part n y)⁻¹ := by
      have h : 0 < part n y := div_pos (Nat.cast_pos.mpr yp) np
      have l : part n y ≤ 1 := (div_le_one np).mpr (Nat.cast_le.mpr yl)
      apply inv_anti₀ h
      calc
        part n y = Real.sqrt ((part n y) ^ 2) := (Real.sqrt_sq h.le).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [mul_nonneg h.le (sub_nonneg.mpr l)])
    have sh : shape (part n a) (part n b) ≤ t ^ 4 := by
      unfold shape
      rw [one_div]
      simp only [_root_.mul_inv_rev]
      have p0 {y : ℕ} : 0 ≤ part n y := by
        unfold part
        positivity
      have pa := p0 (y := a)
      have pb := p0 (y := b)
      have sq2 : 1 ≤ Real.sqrt 2 := by
        norm_num
      calc
        _ ≤ t * (t * (t * (t * 1))) := by
          gcongr
          · exact (invs b bp (Nat.sub_le ..)).trans B
          · exact (invs a ha le).trans A
          · norm_num; linarith [inv_le_one_of_one_le₀ sq2]
        _ = _ := by
          ring
    have c := Stirling.sqrt_pi_le_stirlingSeq ha.ne'
    have d := Stirling.sqrt_pi_le_stirlingSeq bp.ne'
    change Real.sqrt Real.pi ≤ S a at c
    change Real.sqrt Real.pi ≤ S b at d
    have pi0 := Real.sqrt_pos.mpr Real.pi_pos
    have pre : S n / (S a * S b) ≤ S 1 / (Real.sqrt Real.pi) ^ 2 := by
      rw [pow_two]
      apply div_le_div₀ S1.le (S_le (by omega)) (mul_pos pi0 pi0) (mul_le_mul c d pi0.le
          (pi0.le.trans c))
    have tbd : t ^ 4 ≤ 32 ^ 4 * Real.exp (2 * z) := by
      rw [show 2 * z = 4 * (z / 2) by ring, show Real.exp (4 * (z / 2)) = (Real.exp (z /
        2)) ^ 4 from Real.exp_nat_mul (z / 2) 4]
      rw [← mul_pow]
      apply pow_le_pow_left₀ tx
      unfold t
      linarith [Real.add_one_le_exp (z / 2)]
    have ga := Real.exp_le_exp.mpr (tilt_bd ha hb)
    have ez := Real.add_one_le_exp z
    have zn : z ≤ Real.exp z := by
      linarith
    rw [height_id ha hb]
    change z * (S n / (S a * S b) * shape (part n a) (part n b) * Real.exp (tilt n a)) ≤ _
    calc
      _ ≤ Real.exp z * (S 1 / (Real.sqrt Real.pi) ^ 2 * (32 ^ 4 * Real.exp (2 * z)) * Real.exp (-4 *
          z)) := by
        gcongr <;> first
          | exact sh.trans tbd
          | (dsimp [shape, part, S, Stirling.stirlingSeq]; positivity)
      _ = _ := by
        unfold K; rw [show -z = z + 2*z + (-4*z) by ring, Real.exp_add, Real.exp_add]; ring

private def axis (n : ℕ) (x : ℝ) := (n : ℝ) / 2 + x * Real.sqrt n

private def grid (n : ℕ) (x : ℝ) := ⌊axis n x⌋₊

private def cell (n a : ℕ) := Set.Ico (coord n a) (coord n (a + 1))

private def step (n : ℕ) (x : ℝ) := ∑ a ∈ range (n + 1), (cell n a).indicator (fun _ : ℝ ↦
    coord n a ^ 2 * height n a) x

private def vscaled (n : ℕ) := ∑ a ∈ range (n + 1), coord n a ^ 2 * fairM n a

private lemma cell_iff {n} (hn : 0 < n) (a) (x : ℝ) :
    x ∈ cell n a ↔ (a : ℝ) ≤ axis n x ∧ axis n x < a + 1 := by
  have sp := Real.sqrt_pos.mpr (show (0 : ℝ) < n from Nat.cast_pos.mpr hn)
  unfold cell coord axis
  rw [Set.mem_Ico, div_le_iff₀ sp, lt_div_iff₀' sp]
  push_cast
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

private lemma located {n} (hn : 0 < n) {x} (lo : 0 ≤ axis n x) (hi : axis n x < n + 1) :
    step n x = coord n (grid n x) ^ 2 * height n (grid n x) := by
  let a := grid n x
  have hit : x ∈ cell n a := (cell_iff hn a x).mpr ⟨Nat.floor_le lo, Nat.lt_floor_add_one _⟩
  have bnd := (Nat.floor_le lo).trans_lt hi
  have small : a < n + 1 := by
    exact_mod_cast bnd
  unfold step
  rw [sum_eq_single_of_mem a (mem_range.mpr small), Set.indicator_of_mem hit]
  intro b _ ne
  apply Set.indicator_of_notMem
  intro h
  have e := (Nat.floor_eq_iff lo).mpr ((cell_iff hn b x).mp h)
  exact ne e.symm

private lemma grid_limit (x : ℝ) : (∀ᶠ n in atTop, 0 ≤ axis n x ∧ axis n x < n + 1) ∧
    Tendsto (fun n ↦ coord n (grid n x)) atTop (𝓝 x) := by
  have y := ((div_sqrt_limit.const_mul x).const_add (1 / 2 : ℝ))
  rw [mul_zero, add_zero] at y
  have rel : Tendsto (fun n : ℕ ↦ axis n x / n) atTop (𝓝 (1 / 2 : ℝ)) := by
    apply y.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    unfold axis
    have np : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have avail : ∀ᶠ n in atTop, 0 ≤ axis n x ∧ axis n x < n + 1 := by
    filter_upwards [(tendsto_order.mp rel).1 0 (by norm_num), (tendsto_order.mp rel).2 1
        (by norm_num), eventually_ge_atTop 1] with n lo hi hn
    have np : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [div_lt_one np] at hi
    exact ⟨((div_pos_iff_of_pos_right np).mp lo).le, by linarith⟩
  have inv := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have low := (tendsto_const_nhds (x := x)).sub inv
  rw [sub_zero] at low
  refine ⟨avail, tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_⟩ <;>
      filter_upwards [avail, eventually_ge_atTop 1] with n h hn <;> have sp :=
      Real.sqrt_pos.mpr (show (0 : ℝ) < n from Nat.cast_pos.mpr hn)
  · change x - (Real.sqrt n)⁻¹ ≤ _
    rw [coord, le_div_iff₀ sp, sub_mul, inv_mul_cancel₀ sp.ne']
    have e := Nat.lt_floor_add_one (axis n x)
    change (n : ℝ) / 2 + x * Real.sqrt n < (grid n x : ℝ) + 1 at e
    linarith
  · rw [coord, div_le_iff₀ sp]
    exact sub_le_iff_le_add.mpr (by simpa [grid, axis, add_comm] using Nat.floor_le h.1)

private lemma area {n} (hn : 0 < n) : (∫ x : ℝ, step n x) = vscaled n := by
  have sp := Real.sqrt_pos.mpr (show (0 : ℝ) < n from Nat.cast_pos.mpr hn)
  let F (a : ℕ) := (cell n a).indicator (fun _ : ℝ ↦ coord n a ^ 2 * height n a)
  have int (a : ℕ) : Integrable (F a) :=
      (integrableOn_const measure_Ico_lt_top.ne).integrable_indicator measurableSet_Ico
  change (∫ x : ℝ, ∑ a ∈ range (n + 1), F a x) = _
  rw [integral_finsetSum _ (fun i _ ↦ int i)]
  apply sum_congr rfl
  intro a _
  unfold F cell
  rw [integral_indicator_const _ measurableSet_Ico, measureReal_def, Real.volume_Ico]
  have w : coord n (a + 1) - coord n a = (Real.sqrt n)⁻¹ := by
    unfold coord
    push_cast
    ring
  rw [w, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, height]
  field_simp

private lemma steplim (x : ℝ) : Tendsto (fun n ↦ step n x) atTop (𝓝 (x ^ 2 * (amp * Real.exp (-8 *
    x ^ 2)))) := by
  obtain ⟨avail, h⟩ := grid_limit x
  have z := (h.pow 2).mul (height_lim h)
  apply z.congr'
  filter_upwards [avail, eventually_ge_atTop 1] with n a hn
  exact (located hn a.1 a.2).symm

private lemma step_bd {n} (hn : 2 ≤ n) (x : ℝ) :
    ‖step n x‖≤(K * Real.exp 1) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
  have S1 := Stirling.stirlingSeq'_pos 0
  change 0 < S 1 at S1
  have K0 : 0 ≤ K := by
    unfold K
    positivity
  have pos : 0 < n := by
    omega
  have sp := Real.sqrt_pos.mpr (show (0 : ℝ) < n from Nat.cast_pos.mpr pos)
  by_cases avail : 0 ≤ axis n x ∧ axis n x < n + 1
  · let a := grid n x
    have l : a ≤ n := by
      have z := (Nat.floor_le avail.1).trans_lt avail.2
      have zz : a < n + 1 := by
        exact_mod_cast z
      omega
    rw [located pos avail.1 avail.2, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
      (height_bd hn l).1)]
    apply (height_bd hn l).2.trans
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ K0
    apply Real.exp_monotone
    have c := (cell_iff pos a x).mpr ⟨Nat.floor_le avail.1, Nat.lt_floor_add_one _⟩
    obtain ⟨left, right⟩ := c
    have w : coord n (a + 1) = coord n a + (Real.sqrt n)⁻¹ := by
      unfold coord
      push_cast
      ring
    rw [w] at right
    have one : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n by omega))
    have inv := inv_le_one_of_one_le₀ one
    have d1 : 0 ≤ x - coord n a := sub_nonneg.mpr left
    have d2 : x - coord n a ≤ 1 := by
      linarith
    have e := mul_nonneg (sub_nonneg.mpr d2) (show 0 ≤ 1 + (x - coord n a) by linarith)
    nlinarith only [e, sq_nonneg (2 * coord n a - x)]
  · have zero : step n x = 0 := by
      apply sum_eq_zero
      intro a ha
      apply Set.indicator_of_notMem
      intro h
      obtain ⟨lo, hi⟩ := (cell_iff pos a x).mp h
      apply avail
      have u := mem_range.mp ha
      exact ⟨(Nat.cast_nonneg _).trans lo, hi.trans_le (by exact_mod_cast (Nat.succ_le_succ
          (Nat.le_of_lt_succ u)))⟩
    rw [zero, norm_zero]
    positivity
-- Evaluate the integral by the centered Gaussian with variance 1/16.

private lemma gaussian_second : (∫ x : ℝ, x ^ 2 * (amp * Real.exp (-8 * x ^ 2))) = 1 / 16 := by
  let v : ℝ≥0 := 1 / 16
  have hv : v ≠ 0 := by
    norm_num [v]
  have h := ProbabilityTheory.variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable,
    ProbabilityTheory.integral_id_gaussianReal] at h
  simp only [sub_zero] at h
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv] at h
  change _ = (v : ℝ)
  rw [← h]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  rw [ProbabilityTheory.gaussianPDFReal_def]
  dsimp [v, amp]
  norm_num
  rw [show - x ^ 2 / (1 / 8 : ℝ) = -(8 * x ^ 2) by ring]
  have e : Real.sqrt 8 * Real.sqrt 2 = 4 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
    norm_num
  field_simp
  linear_combination x ^ 2 * e

private lemma scaled_limit : Tendsto vscaled atTop (𝓝 (1 / 16)) := by
  let g (x : ℝ) := (K * Real.exp 1) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)
  have integrable : Integrable g := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 /
      2)).const_mul _
  have meas (n : ℕ) : AEStronglyMeasurable (step n) volume :=
    (Finset.measurable_sum _ (fun a _ ↦
        measurable_const.indicator measurableSet_Ico)).aestronglyMeasurable
  have bd : ∀ᶠ n in atTop, ∀ᵐ x ∂volume, ‖step n x‖≤g x := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact Eventually.of_forall (step_bd hn)
  have h := tendsto_integral_filter_of_dominated_convergence (bound := g)
    (Eventually.of_forall meas) bd integrable (Eventually.of_forall steplim)
  rw [gaussian_second] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact area hn

open scoped Classical in
private instance instFintypeTree (n : ℕ) : Fintype (Tree n) := Subtype.fintype _

private def avg {n} (f : Tree n → ℝ) := (∑ T, f T) / Fintype.card (Tree n)

private def avgFair {n} (r : V n) (f : ℕ → ℝ) :=
    (avg (fun T ↦ f (side T r).card) + avg (fun T ↦ f (n - (side T r).card))) / 2

private lemma hist {n} (Y : Tree n → ℕ) (bd : ∀ T, Y T ≤ n) (f : ℕ → ℝ) :
    avg (fun T ↦ f (Y T)) = ∑ a ∈ range (n + 1), f a * prob (fun T ↦ Y T = a) := by
  classical
  unfold avg
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := range (n + 1)) (g := Y) (fun T _ ↦
    mem_range.mpr (Nat.lt_succ_of_le (bd T))) (fun T ↦ f (Y T)), sum_div]
  apply sum_congr rfl
  intro a _
  rw [sum_congr rfl (g := fun _ ↦ f a) (fun T h ↦ congrArg f (mem_filter.mp h).2), sum_const,
    nsmul_eq_mul, prob, num, Nat.card_eq_fintype_card]
  ring

private lemma root_hist {n} (hn : 2 ≤ n) (r : V n) (f : ℕ → ℝ) :
    avg (fun T ↦ f (side T r).card) = ∑ a ∈ range (n + 1), f a * (2 * (a : ℝ) / n * fairM n a) := by
  rw [hist (fun T ↦ (side T r).card) (fun T ↦ (card_le_univ _).trans_eq (Fintype.card_fin n))]
  apply sum_congr rfl
  intro a ha
  rw [rooted_mass hn r (Nat.le_of_lt_succ (mem_range.mp ha))]

private lemma fair_hist {n} (hn : 2 ≤ n) (r : V n) (f : ℕ → ℝ) :
    avgFair r f = ∑ a ∈ range (n + 1), f a * fairM n a := by
  unfold avgFair
  rw [hist (fun T ↦ (side T r).card) (fun T ↦ (card_le_univ _).trans_eq (Fintype.card_fin n)),
    hist (fun T ↦ n - (side T r).card) (fun _ ↦ Nat.sub_le ..), ← sum_add_distrib, sum_div]
  apply sum_congr rfl
  intro a ha
  rw [← fair_law hn r (Nat.le_of_lt_succ (mem_range.mp ha))]
  unfold fairP
  ring

private lemma avg_const {n} (hn : 2 ≤ n) (a : ℝ) : avg (fun _ : Tree n ↦ a) = a := by
  have eq : Fintype.card (Tree n) = n ^ (n - 2) := (Nat.card_eq_fintype_card.symm.trans (total hn))
  have pos : 0 < n := by
    omega
  unfold avg
  simp only [sum_const, card_univ, nsmul_eq_mul, eq]
  push_cast
  field_simp

private lemma avg_sub {n} (f g : Tree n → ℝ) : avg (fun T ↦ f T - g T) = avg f - avg g := by
  simp [avg, sum_sub_distrib, sub_div]

private def mean {n} (r : V n) := avg (fun T ↦ ((side T r).card : ℝ))

private lemma fair_zero {n} (r : V n) : avgFair r (fun a ↦ (a : ℝ) - n / 2) = 0 := by
  unfold avgFair avg
  rw [← add_div, ← sum_add_distrib]
  have row (T : Tree n) : ((side T r).card : ℝ) - n / 2 + ((n - (side T r).card : ℕ) : ℝ) - n / 2 =
      0 := by
    rw [Nat.cast_sub ((card_le_univ _).trans_eq (Fintype.card_fin n))]
    ring
  have z (T : Tree n) : ((side T r).card : ℝ) - n / 2 + (((n - (side T r).card : ℕ) : ℝ) - n / 2) =
      0 := by
    linarith only [row T]
  simp_rw [z]
  simp

private lemma excess {n} (hn : 2 ≤ n) (r : V n) : mean r - (n : ℝ) / 2 = 2 * vscaled n := by
  have eq := root_hist hn r (fun a ↦ (a : ℝ) - n / 2)
  rw [avg_sub, avg_const hn] at eq
  change mean r - (n : ℝ) / 2 = _ at eq
  have fair := fair_hist hn r (fun a ↦ (a : ℝ) - n / 2)
  rw [fair_zero] at fair
  rw [eq, ← sub_zero (∑ a ∈ range (n + 1), ((a : ℝ) - n / 2) * (2 * (a : ℝ) / n * fairM n a)), fair,
    ← sum_sub_distrib, vscaled, mul_sum]
  apply sum_congr rfl
  intro a _
  unfold coord
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have np : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

private lemma count_label {n} (hn : 2 ≤ n) (r x : V n) : N (fun T ↦ x ∈ side T r) = ∑ s :
    Finset (V n), if x ∈ s ∧ r ∈ s then weight n s.card else 0 := by
  rw [sumN r (fun s ↦ x ∈ s)]
  simp_rw [root_set hn]
  rw [sum_filter]
  apply sum_congr rfl
  intro s _
  split_ifs <;> tauto

private lemma swap_count {n} (hn : 2 ≤ n) (r x y : V n) (xr : x ≠ r) (yr : y ≠ r) :
    N (fun T ↦ x ∈ side T r) = N (fun T ↦ y ∈ side T r) := by
  classical
  rw [count_label hn, count_label hn]
  let e := (Equiv.swap x y).finsetCongr
  rw [← e.sum_comp (fun s ↦ if y ∈ s ∧ r ∈ s then weight n s.card else 0)]
  apply sum_congr rfl
  intro s _
  change _ = if y ∈ s.map (Equiv.swap x y).toEmbedding ∧
      r ∈ s.map (Equiv.swap x y).toEmbedding then _ else _
  simp only [Finset.mem_map_equiv, show (Equiv.swap x y).symm = Equiv.swap x y from rfl,
    Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (Ne.symm xr) (Ne.symm yr), e,
    Equiv.finsetCongr_apply, card_map]

private lemma label_factor {n} (hn : 2 ≤ n) (r x : V n) (ne : x ≠ r) :
    ((n : ℝ) - 1) * prob (fun T ↦ x ∈ side T r) = mean r - 1 := by
  classical
  have same (z : V n) (hz : z ∈ univ.erase r) :
      prob (fun T ↦ z ∈ side T r) = prob (fun T ↦ x ∈ side T r) := by
    unfold prob
    rw [swap_count hn r z x (mem_erase.mp hz).1 ne]
  have eq : (∑ z ∈ univ.erase r, prob (fun T ↦ z ∈ side T r)) = mean r - 1 := by
    simp_rw [prob, num, card_filter, Nat.cast_sum]
    rw [← sum_div, sum_comm, Nat.card_eq_fintype_card]
    have row (T : Tree n) (_ : T ∈ univ) :
        (∑ z ∈ univ.erase r, ((if z ∈ side T r then 1 else 0 : ℕ) : ℝ)) =
        ((side T r).card : ℝ) - 1 := by
      have seteq : (univ.erase r).filter (fun z ↦ z ∈ side T r) = (side T r).erase r := by
        ext
        simp [and_comm]
      rw [← Nat.cast_sum, ← card_filter, seteq, card_erase_of_mem (root_mem T r),
        Nat.cast_sub (card_pos.mpr ⟨r, root_mem T r⟩), Nat.cast_one]
    rw [sum_congr rfl row]
    change avg (fun T : Tree n ↦ ((side T r).card : ℝ) - 1) = _
    rw [avg_sub, avg_const hn]
    rfl
  rw [sum_congr rfl same, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ r), card_univ,
    Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at eq
  exact eq

/-- **Uniform tree probability.** Labels and the root are fixed; the graph itself is random.

Source: Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University Press, 2015, [§20.1,
p. 445](https://www.math.cmu.edu/~af1p/Book.pdf#page=455) (not read; unverified). -/
public def probability {n} (P : Tree n → Prop) : ℝ := (Nat.card {T // P T} : ℝ) / Nat.card (Tree n)

/-- **Spanning-tree criterion for a specified side.** A subset containing the root is its
entire parity class precisely when every tree edge crosses the indicated cut.

Source: derived for Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University Press,
2015, [§20.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=455) (not read; unverified). -/
public theorem side_iff {n} (T : Tree n) (r : Fin n) {s : Finset (Fin n)} (hr : r ∈ s) :
    side T r = s ↔ ∀ x y, T.val.Adj x y → (x ∈ s ↔ y ∉ s) := by
  rw [colors T r hr]
  rfl

/-- **Labeled atom.** In a uniform tree on $n\ge2$ labels, fix a root and a proper subset
of size $a$ containing it. With $b=n-a$, the chance this subset is the even-distance class
is $a^{b-1}b^{a-1}/n^{n-2}$. A subset missing the root or containing every label has mass zero.

Source: derived here for Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University
Press, 2015, [§20.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=455) (not read; unverified).
-/
public theorem specified_side {n} (hn : 2 ≤ n) (r : Fin n) (s : Finset (Fin n)) :
    probability (fun T ↦ side T r = s) = if r ∈ s then (s.card ^ (n - s.card - 1) *
    (n - s.card) ^ (s.card - 1) : ℕ) / (n : ℝ) ^ (n - 2) else 0 := by
  change (N _ : ℝ) / _ = _
  rw [root_set hn, total hn]
  split_ifs <;> simp [weight]

/-- **Root size law.** Choosing the other labels in the root's side contributes
$\binom{n-1}{a-1}$; counting both sides equally would instead give half of $\binom na$.

Source: derived here for Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University
Press, 2015, [§20.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=455) (not read; unverified).
-/
public theorem class_size {n} (hn : 2 ≤ n) (r : Fin n) {a} (ha : 0 < a) :
    probability (fun T ↦ (side T r).card = a) = ((n - 1).choose (a - 1) : ℝ) * (a ^ (n - a - 1) *
    (n - a) ^ (a - 1) : ℕ) / (n : ℝ) ^ (n - 2) := by
  change (N _ : ℝ) / _ = _
  rw [root_size hn r ha, total hn]
  push_cast
  unfold weight
  push_cast
  rfl

/-- **Fair-side probability.** Toss an independent fair coin to choose either the
root side or its complement. Both coin outcomes count even when their sizes coincide.

Source: sampling comparison derived for Frieze–Karoński, *Introduction to Random Graphs*, Cambridge
University Press, 2015, [§20.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=455) (not read;
unverified). -/
public def fairSideMass {n} (r : Fin n) (a : ℕ) :=
    (probability (fun T ↦ (side T r).card = a) + probability (fun T ↦ n - (side T r).card = a)) / 2

/-- **Fair-side size law.** Counting the choice of either side with probability one half
makes the binomial factor symmetric. In particular, equal-sized sides are not undercounted.

Source: derived for the uniform tree of Frieze–Karoński, *Introduction to Random Graphs*, Cambridge
University Press, 2015, [§20.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=455) (not read;
unverified). -/
public theorem fair_size {n} (hn : 2 ≤ n) (r : Fin n) {a : ℕ} (le : a ≤ n) :
    fairSideMass r a = (n.choose a : ℝ) * (a ^ (n - a - 1) * (n - a) ^ (a - 1) : ℕ) /
      (2 * (n : ℝ) ^ (n - 2)) := fair_law hn r le

/-- **Size bias.** Relative to fair sampling, the root multiplies the size-$a$ mass by
$2a/n$. The fair law is invariant under $a\leftrightarrow n-a$.

Source: derived for Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University Press,
2015, [§20.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=455) (not read; unverified). -/
public theorem size_bias {n} (hn : 2 ≤ n) (r : Fin n) {a} (le : a ≤ n) :
    probability (fun T ↦ (side T r).card = a) = (2 * (a : ℝ) / n) * fairSideMass r a ∧
    fairSideMass r (n - a) = fairSideMass r a := by
  change prob _ = _ * fairP r a ∧ fairP r _ = fairP r _
  rw [fair_law hn r le, rooted_mass hn r le, fair_law hn r (Nat.sub_le ..), fair_sym le]
  exact ⟨rfl, rfl⟩

/-- **Root-class mass as a sequence in $n$.** Use label zero as the root for $n\ge2$;
the unused small populations are assigned zero.

Source: defined here for Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University
Press, 2015, [§20.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=455) (not read; unverified). -/
public def rootMass (n a : ℕ) :=
  if h : 2 ≤ n then probability (fun T ↦ (side T (⟨0, by omega⟩ : Fin n)).card = a) else 0

/-- **Central local limit.** Along every admissible lattice sequence centered at $n/2$
and scaled by $\sqrt n$, the root-class atom times $\sqrt n$ tends to the density of a
centered normal with variance $1/16$.

Source: derived by Stirling's formula for Frieze–Karoński, *Introduction to Random Graphs*,
Cambridge University Press, 2015, [§20.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=455)
(not read; unverified). -/
public theorem local_limit (a : ℕ → ℕ) {x : ℝ}
    (h : Tendsto (fun n : ℕ ↦ ((a n : ℝ) - n / 2) / Real.sqrt n) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ ↦ Real.sqrt n * rootMass n (a n)) atTop
      (𝓝 (Real.sqrt (8 / Real.pi) * Real.exp (-8 * x ^ 2))) := by
  have p := ((parts h).1.const_mul 2).mul (height_lim h)
  norm_num only [show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul] at p
  apply p.congr'
  filter_upwards [interior h, eventually_ge_atTop 2] with n l hn
  rw [rootMass, dite_eq_left hn]
  change (2 * part n (a n)) * height n (a n) = Real.sqrt n * prob _
  rw [rooted_mass hn _ l.2.le]
  unfold part height
  ring

/-- **Fair-side variance.** The fair-side mean is $n/2$ for each tree. Average the squared
deviation of each side from that midpoint, assigning both sides probability one half.

Source: derived here for the uniform tree of Frieze–Karoński, *Introduction to Random Graphs*,
Cambridge University Press, 2015, [§20.1 tree](https://www.math.cmu.edu/~af1p/Book.pdf#page=455)
(not read; unverified). -/
public def fairVariance (n : ℕ) :=
  if h : 2 ≤ n then avgFair (⟨0, by omega⟩ : Fin n) (fun a ↦ ((a : ℝ) - n / 2) ^ 2) else 0

/-- **Mean root-side size.** For $n\ge2$, average the count of vertices at even distance
from the fixed root, including the root. For $n<2$ the sequence is set to zero by convention,
not to the mean size of the singleton tree's root side.

Source: defined for Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University Press,
2015, [§20.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=455) (not read; unverified). -/
public def rootMean (n : ℕ) := if h : 2 ≤ n then mean (⟨0, by omega⟩ : Fin n) else 0

/-- **Even distance for two fixed labels.** Use labels zero and one; no sampling
with replacement and hence no diagonal term.

Source: derived here for Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University
Press, 2015, [§20.1 tree model](https://www.math.cmu.edu/~af1p/Book.pdf#page=455) (not read;
unverified). -/
public def evenDistance (n : ℕ) :=
  if h : 2 ≤ n then probability (fun T : Tree n ↦ Even (T.val.dist ⟨0, by omega⟩ ⟨1, by omega⟩))
  else 0

private lemma scaled_eq (n : ℕ) (hn : 2 ≤ n) : fairVariance n / n = vscaled n := by
  rw [fairVariance, dite_eq_left hn, fair_hist hn, sum_div, vscaled]
  apply sum_congr rfl
  intro a _
  rw [coord, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

private lemma mx (n : ℕ) (hn : 2 ≤ n) : rootMean n - (n : ℝ) / 2 = 2 * vscaled n := by
  rw [rootMean, dite_eq_left hn, excess hn]

private lemma dist_eq (n : ℕ) (hn : 2 ≤ n) : ((n : ℝ) - 1) * evenDistance n = rootMean n - 1 := by
  let r : Fin n := ⟨0, by omega⟩
  let x : Fin n := ⟨1, by omega⟩
  rw [evenDistance, rootMean, dite_eq_left hn, dite_eq_left hn]
  have eq : prob (fun T ↦ x ∈ side T r) = prob (fun T ↦ Even (T.val.dist r x)) := by
    unfold prob
    rw [enc (P := fun T ↦ x ∈ side T r) (Q := fun T ↦ Even (T.val.dist r x)) (by simp [side])]
  change ((n : ℝ) - 1) * prob _ = mean r - 1
  rw [← eq]
  apply label_factor hn r x
  intro h; exact (by decide : (1 : ℕ) ≠ 0) (congrArg Fin.val h)

/-- **Finite root excess and parity identity.** The mean excess of the root's side is
twice the fair-side variance divided by $n$. Removing the root from its side leaves
$n-1$ exchangeable indicators for even distance.

Source: derived here for Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University
Press, 2015, [§20.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=455) (not read; unverified). -/
public theorem finite_bias {n : ℕ} (hn : 2 ≤ n) :
    rootMean n - (n : ℝ) / 2 = 2 * (fairVariance n / n) ∧ ((n : ℝ) - 1) * evenDistance n =
    rootMean n - 1 := by
  rw [scaled_eq n hn]
  exact ⟨mx n hn, dist_eq n hn⟩

/-- **Fluctuation and bias constants.** The fair-side variance per label tends to $1/16$,
the root's expected excess tends to $1/8$, and the first correction to even-distance
probability for two different fixed labels is $-3/(8n)$.

Source: derived here for Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University
Press, 2015, [§20.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=455) (not read; unverified). -/
public theorem balance_limits :
    Tendsto (fun n : ℕ ↦ fairVariance n / n) atTop (𝓝 (1 / 16)) ∧
    Tendsto (fun n : ℕ ↦ rootMean n - n / 2) atTop (𝓝 (1 / 8)) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (evenDistance n - 1 / 2)) atTop (𝓝 (-3 / 8)) := by
  have v := scaled_limit
  have V : Tendsto (fun n : ℕ ↦ fairVariance n / n) atTop (𝓝 (1 / 16)) :=
      v.congr' (by filter_upwards [eventually_ge_atTop 2] with n hn; exact (scaled_eq n hn).symm)
  have m := v.const_mul 2
  norm_num at m
  have M : Tendsto (fun n : ℕ ↦ rootMean n - n / 2) atTop (𝓝 (1 / 8)) :=
      m.congr' (by filter_upwards [eventually_ge_atTop 2] with n hn; exact (mx n hn).symm)
  refine ⟨V, M, ?_⟩
  have den := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have q := (M.sub_const (1 / 2 : ℝ)).div den (by norm_num)
  norm_num at q
  rw [show (-3 / 8 : ℝ) = -(3 / 8) by ring]
  apply q.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have e := dist_eq n hn
  have le : (2 : ℝ) ≤ n := by
    exact_mod_cast hn
  have np : (n : ℝ) ≠ 0 := by
    linarith
  have nm : (n : ℝ) - 1 ≠ 0 := by
    linarith
  change (rootMean n - (n : ℝ) / 2 - 1 / 2) / (1 - (n : ℝ)⁻¹) = _
  rw [show 1 - (n : ℝ)⁻¹ = (n - 1) / n by field_simp]
  field_simp
  linear_combination - 2 * e

/-- **Both sampling procedures as finite sums.** Choosing a side fairly gives mean
$n/2$. The fixed-root mean and the fair-side variance are moments of the actual
class-size events for any designated root.

Source: derived here for Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University
Press, 2015, [§20.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=455) (not read; unverified).
-/
public theorem moments {n} (hn : 2 ≤ n) (r : Fin n) :
    rootMean n = ∑ a ∈ range (n + 1), (a : ℝ) * probability (fun T ↦ (side T r).card = a) ∧
    (∑ a ∈ range (n + 1), (a : ℝ) * fairSideMass r a) = (n : ℝ) / 2 ∧
    fairVariance n = ∑ a ∈ range (n + 1), ((a : ℝ) - n / 2) ^ 2 * fairSideMass r a := by
  classical
  let r0 : Fin n := ⟨0, by omega⟩
  have prob_hist (f : ℕ → ℝ) : (∑ a ∈ range (n + 1), f a * fairSideMass r a) = avgFair r0 f := by
    rw [fair_hist hn]
    apply sum_congr rfl
    intro a ha
    rw [show fairSideMass r a = fairM n a from fair_law hn r (Nat.le_of_lt_succ (mem_range.mp ha))]
  refine ⟨?_, ?_, ?_⟩
  · rw [rootMean, dite_eq_left hn]
    change mean r0 = _
    have e : mean r0 = mean r := by
      have a := excess hn r0
      have b := excess hn r
      linarith
    rw [e]
    exact hist _ (fun T ↦ (card_le_univ (side T r)).trans_eq (Fintype.card_fin n)) (fun a ↦ (a : ℝ))
  · rw [prob_hist]
    unfold avgFair
    have eq (T : Tree n) : ((n - (side T r0).card : ℕ) : ℝ) = (n : ℝ) - (side T r0).card :=
        Nat.cast_sub ((card_le_univ _).trans_eq (Fintype.card_fin n))
    simp_rw [eq]
    rw [avg_sub, avg_const hn]
    ring
  · rw [prob_hist, fairVariance, dite_eq_left hn]

/-- **Exchangeable nonroot labels.** The even-distance probability is the same for
any two distinct fixed labels in a uniform tree on $n\ge2$ vertices. For a fixed root, the
sum of the nonroot indicators is the realized root-side size minus one; its expectation,
not the sum itself, is the root-side mean minus one.

Source: derived here for Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University
Press, 2015, [§20.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=455) (not read; unverified). -/
public theorem two_labels {n} (hn : 2 ≤ n) (r x : Fin n) (ne : x ≠ r) :
    probability (fun T : Tree n ↦ Even (T.val.dist r x)) = evenDistance n := by
  have e := label_factor hn r x ne
  have m := mx n hn
  have a := excess hn r
  have d := dist_eq n hn
  have eq : prob (fun T : Tree n ↦ x ∈ side T r) = prob (fun T : Tree n ↦
      Even (T.val.dist r x)) := by
    unfold prob
    rw [enc (P := fun T ↦ x ∈ side T r) (Q := fun T ↦ Even (T.val.dist r x)) (by simp [side])]
  rw [eq] at e
  change prob _ = _
  apply mul_left_cancel₀ (show (n : ℝ) - 1 ≠ 0 by
    have q : (2 : ℝ) ≤ n := by
      exact_mod_cast hn
    linarith); linarith

end MathlibExt.Probability.CayleyTreeBipartitionBalance

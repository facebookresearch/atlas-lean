/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.FieldTheory.Finiteness

/-!
# Linear derangements over finite fields

An automorphism is a linear derangement if it fixes no nonzero vector. The general linear group
acts transitively on the independent ordered frames of each length up to the dimension. The average
number of fixed frames is therefore one. Weighting the frame counts by length cancels all positive
dimensions of the fixed subspace and leaves precisely the proportion of linear derangements.
-/

open Module LinearMap Finset
namespace LinearDerangements
private abbrev Frame (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (k : ℕ) :=
  {x : Fin k → V // LinearIndependent K x}
private abbrev Aut (K V : Type*) [Field K] [AddCommGroup V] [Module K V] := V ≃ₗ[K] V
private abbrev Fix {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (g : Aut K V) :=
  ker (g.toLinearMap - (1 : End K V))
private abbrev FixedFrame {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (g : Aut K V) (k : ℕ) :=
  {x : Frame K V k // ∀ i, g (x.val i) = x.val i}
private noncomputable def weight (q k : ℕ) : ℚ :=
  (-1 : ℚ) ^ k / ∏ j ∈ range k, ((q : ℚ) ^ (j + 1) - 1)
end LinearDerangements

namespace LinearDerangements

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {k : ℕ}

/-- An automorphism carries any ordered independent frame to any other of the same length. -/
private theorem exists_aut_map_frame (x y : Frame K V k) :
    ∃ g : Aut K V, ∀ i, g (x.val i) = y.val i := by
  classical
  let X := Submodule.span K (Set.range x.val)
  let Y := Submodule.span K (Set.range y.val)
  let bX : Basis (Fin k) K X := Basis.span x.property
  let bY : Basis (Fin k) K Y := Basis.span y.property
  let e := bX.equiv bY (Equiv.refl _)
  obtain ⟨P, hP⟩ := Submodule.exists_isCompl X
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl Y
  let s := X.prodEquivOfIsCompl P hP
  let t := Y.prodEquivOfIsCompl Q hQ
  have hdim : finrank K P = finrank K Q := by
    have hs := s.finrank_eq
    have ht := t.finrank_eq
    rw [finrank_prod] at hs ht
    rw [e.finrank_eq] at hs
    exact Nat.add_left_cancel (hs.trans ht.symm)
  let c : P ≃ₗ[K] Q := LinearEquiv.ofFinrankEq _ _ hdim
  refine ⟨s.symm ≪≫ₗ e.prodCongr c ≪≫ₗ t, fun i ↦ ?_⟩
  rw [← Basis.coe_span_apply x.property i]
  change t ((e.prodCongr c) (s.symm (bX i : V))) = y.val i
  rw [Submodule.prodEquivOfIsCompl_symm_apply_left]
  simp only [LinearEquiv.prodCongr_apply, e, Basis.equiv_apply, Equiv.refl_apply, map_zero,
    t, Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, add_zero]
  exact Basis.coe_span_apply y.property i

/-- The first `k` elements of a finite basis give a `k`-frame. -/
private theorem nonempty_frame (hk : k ≤ finrank K V) : Nonempty (Frame K V k) := by
  let b := Module.finBasis K V
  exact ⟨⟨b ∘ Fin.castLE hk, b.linearIndependent.comp _ (Fin.castLEEmb hk).injective⟩⟩

end LinearDerangements

namespace LinearDerangements

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem mem_fix_iff (g : Aut K V) (v : V) : v ∈ Fix g ↔ g v = v :=
  sub_eq_zero

/-- Pointwise fixed frames are exactly frames in the fixed subspace. -/
private def fixedFrameEquiv (g : Aut K V) (k : ℕ) : FixedFrame g k ≃ Frame K (Fix g) k where
  toFun x :=
    let h i := (mem_fix_iff g _).2 (x.2 i)
    ⟨fun i ↦ ⟨x.1.1 i, h i⟩, x.1.2.codRestrict (Fix g) h⟩
  invFun y := ⟨⟨fun i ↦ (y.1 i : V), y.2.map' (Fix g).subtype (Submodule.ker_subtype _)⟩,
    fun i ↦ (mem_fix_iff g _).1 (y.1 i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Count fixed ordered independent frames, including lengths larger than the fixed dimension. -/
private theorem card_fixedFrame [Fintype K] [FiniteDimensional K V] (g : Aut K V) (k : ℕ) :
    (Nat.card (FixedFrame g k) : ℚ) = ∏ i ∈ range k,
      ((Fintype.card K : ℚ) ^ finrank K (Fix g) - (Fintype.card K : ℚ) ^ i) := by
  rw [Nat.card_congr (fixedFrameEquiv g k)]
  by_cases hk : k ≤ finrank K (Fix g)
  · have : _root_.Finite (Fix g) := Module.finite_of_finite K
    rw [card_linearIndependent hk, Nat.cast_prod, ← Fin.prod_univ_eq_prod_range]
    refine prod_congr rfl fun i _ ↦ ?_
    have hpow : Fintype.card K ^ i.val ≤ Fintype.card K ^ finrank K (Fix g) :=
      Nat.pow_le_pow_right Fintype.card_pos (i.isLt.le.trans hk)
    simp only [Nat.cast_sub hpow, Nat.cast_pow]
  · have : IsEmpty (Frame K (Fix g) k) := ⟨fun x ↦ hk (by
      simpa only [Fintype.card_fin] using x.2.fintype_card_le_finrank)⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
    exact (prod_eq_zero (mem_range.mpr (lt_of_not_ge hk)) (sub_self _)).symm

/-- The fixed subspace has dimension zero precisely when every fixed vector is zero. -/
private theorem finrank_fix_eq_zero_iff [FiniteDimensional K V] (g : Aut K V) :
    finrank K (Fix g) = 0 ↔ ∀ v : V, g v = v → v = 0 := by
  rw [Submodule.finrank_eq_zero, eq_bot_iff]
  constructor
  · intro h v hv
    exact h ((mem_fix_iff g v).2 hv)
  · intro h v hv
    exact h v ((mem_fix_iff g v).1 hv)

end LinearDerangements

namespace LinearDerangements

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {k : ℕ}

/-- Automorphisms act on an independent frame by acting on each coordinate. -/
local instance frameMulAction : MulAction (Aut K V) (Frame K V k) where
  smul g x := ⟨g ∘ x.val, x.property.map' g.toLinearMap (LinearMap.ker_eq_bot.mpr g.injective)⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private theorem mem_fixedBy_frame_iff (g : Aut K V) (x : Frame K V k) :
    x ∈ MulAction.fixedBy (Frame K V k) g ↔ ∀ i, g (x.val i) = x.val i := by
  rw [MulAction.mem_fixedBy]
  exact ⟨fun h i ↦ congrArg (fun y : Frame K V k ↦ y.val i) h,
    fun h ↦ Subtype.ext (funext h)⟩

/-- The action's fixed points are precisely the coordinatewise fixed frames. -/
private def fixedByEquivFixedFrame (g : Aut K V) (k : ℕ) :
    MulAction.fixedBy (Frame K V k) g ≃ FixedFrame g k :=
  Equiv.subtypeEquivRight (mem_fixedBy_frame_iff g)

private theorem card_frame_orbitQuotient (hne : Nonempty (Frame K V k))
    (htrans : ∀ x y : Frame K V k, ∃ g : Aut K V, ∀ i, g (x.val i) = y.val i) :
    Nat.card (MulAction.orbitRel.Quotient (Aut K V) (Frame K V k)) = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨(MulAction.pretransitive_iff_subsingleton_quotient _ _).mp ⟨?_⟩,
    hne.map (Quotient.mk _)⟩
  intro x y
  obtain ⟨g, hg⟩ := htrans x y
  exact ⟨g, Subtype.ext (funext hg)⟩

/-- For a nonempty transitive frame space, the average number of fixed frames is one. -/
private theorem sum_card_fixedFrame [Finite K] [FiniteDimensional K V] [Fintype (Aut K V)]
    (hne : Nonempty (Frame K V k))
    (htrans : ∀ x y : Frame K V k, ∃ g : Aut K V, ∀ i, g (x.val i) = y.val i) :
    ∑ g : Aut K V, Nat.card (FixedFrame g k) = Nat.card (Aut K V) := by
  classical
  let : Finite V := Finite.of_equiv _ (Module.finBasis K V).equivFun.toEquiv.symm
  calc
    _ = Nat.card (Σ g : Aut K V, FixedFrame g k) := Nat.card_sigma.symm
    _ = Nat.card (Σ g : Aut K V, MulAction.fixedBy (Frame K V k) g) :=
      Nat.card_congr (Equiv.sigmaCongrRight fun g ↦ (fixedByEquivFixedFrame g k).symm)
    _ = Nat.card (MulAction.orbitRel.Quotient (Aut K V) (Frame K V k) × Aut K V) :=
      Nat.card_congr (MulAction.sigmaFixedByEquivOrbitsProdGroup (Aut K V) (Frame K V k))
    _ = _ := by rw [Nat.card_prod, card_frame_orbitQuotient hne htrans, one_mul]

end LinearDerangements

namespace LinearDerangements

/-- The weighted sum of frame counts detects exactly dimension zero. -/
private theorem sum_weight_prod_eq_ite {q d n : ℕ} (hq : 2 ≤ q) (hdn : d ≤ n) :
    ∑ k ∈ range (n + 1), weight q k * (∏ i ∈ range k, ((q : ℚ) ^ d - (q : ℚ) ^ i)) =
      if d = 0 then 1 else 0 := by
  let t (k : ℕ) : ℚ := weight q k * ∏ i ∈ range k, ((q : ℚ) ^ d - (q : ℚ) ^ i)
  change ∑ k ∈ range (n + 1), t k = _
  have ht0 : t 0 = 1 := by simp [t, weight]
  have ht_zero {k : ℕ} (h : d < k) : t k = 0 := by
    have hp : (∏ i ∈ range k, ((q : ℚ) ^ d - (q : ℚ) ^ i)) = 0 :=
      prod_eq_zero (mem_range.mpr h) (sub_self _)
    simp [t, hp]
  by_cases hd : d = 0
  · rw [ite_eq_left hd, sum_eq_single 0]
    · exact ht0
    · intro k _ hk
      exact ht_zero (by omega)
    · simp
  rw [ite_eq_right hd]
  have hq' : (1 : ℚ) < q := by exact_mod_cast (show 1 < q by omega)
  have hpow {k : ℕ} (hk : 0 < k) : (q : ℚ) ^ k - 1 ≠ 0 :=
    sub_ne_zero.mpr (one_lt_pow₀ hq' (Nat.ne_of_gt hk)).ne'
  have hw (k : ℕ) : weight q (k + 1) * ((q : ℚ) ^ (k + 1) - 1) = -weight q k := by
    rw [weight, weight, prod_range_succ, pow_succ (-1 : ℚ), ← div_div,
      div_mul_cancel₀ _ (hpow (Nat.succ_pos k)), mul_neg_one, neg_div]
  have hrec (k : ℕ) : t (k + 1) * ((q : ℚ) ^ (k + 1) - 1) =
      -(t k * ((q : ℚ) ^ d - (q : ℚ) ^ k)) := by
    simp only [t, prod_range_succ]
    rw [mul_right_comm (weight q (k + 1)), hw]
    ring
  -- Keep the partial sum identity free of division until the endpoint.
  have hsum (k : ℕ) : (∑ j ∈ range (k + 1), t j) * ((q : ℚ) ^ d - 1) =
      t k * ((q : ℚ) ^ d - (q : ℚ) ^ k) := by
    induction k with
    | zero => simp [ht0]
    | succ k ih =>
      rw [sum_range_succ, add_mul, ih]
      have h := congrArg Neg.neg (hrec k)
      rw [neg_neg] at h
      rw [← h]
      ring
  have hend : t n * ((q : ℚ) ^ d - (q : ℚ) ^ n) = 0 := by
    rcases lt_or_eq_of_le hdn with h | rfl
    · rw [ht_zero h, zero_mul]
    · simp
  exact (mul_eq_zero.mp ((hsum n).trans hend)).resolve_right (hpow (Nat.pos_of_ne_zero hd))

end LinearDerangements

namespace LinearDerangements

section MatrixBridge

variable (K : Type*) [Field K] (n : ℕ)

/-- An invertible matrix acts on column vectors as a linear automorphism. -/
private def matrixAutEquiv : Matrix.GeneralLinearGroup (Fin n) K ≃* Aut K (Fin n → K) :=
  Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin n → K))

/-- A matrix minus the identity is a unit exactly when its only fixed column vector is zero. -/
private theorem isUnit_sub_one_iff_fixedFree (g : Matrix.GeneralLinearGroup (Fin n) K) :
    IsUnit ((g : Matrix (Fin n) (Fin n) K) - 1) ↔
      ∀ v, matrixAutEquiv K n g v = v → v = 0 := by
  let e := Matrix.toLinAlgEquiv' (n := Fin n) (R := K)
  rw [← isUnit_map_iff e _, map_sub, map_one, LinearMap.isUnit_iff_ker_eq_bot,
    LinearMap.ker_eq_bot']
  simp only [LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]
  rfl

/-- The matrix/automorphism correspondence restricted to elements with no nonzero fixed vector. -/
private def matrixFixedFreeEquiv :
    {g : Matrix.GeneralLinearGroup (Fin n) K // IsUnit ((g : Matrix (Fin n) (Fin n) K) - 1)} ≃
      {g : Aut K (Fin n → K) // ∀ v, g v = v → v = 0} :=
  (matrixAutEquiv K n).toEquiv.subtypeEquiv (isUnit_sub_one_iff_fixedFree K n)

/-- The rational fixed-free proportion is unchanged on passing from matrices to automorphisms. -/
private theorem matrixFixedFree_proportion_eq_autFixedFree :
    (Nat.card {g : Matrix.GeneralLinearGroup (Fin n) K //
      IsUnit ((g : Matrix (Fin n) (Fin n) K) - 1)} : ℚ) /
        Nat.card (Matrix.GeneralLinearGroup (Fin n) K) =
      (Nat.card {g : Aut K (Fin n → K) // ∀ v, g v = v → v = 0} : ℚ) /
        Nat.card (Aut K (Fin n → K)) := by
  rw [Nat.card_congr (matrixFixedFreeEquiv K n), Nat.card_congr (matrixAutEquiv K n).toEquiv]

end MatrixBridge

end LinearDerangements

namespace LinearEquiv
open LinearDerangements

/-- **Proportion of linear automorphisms with no nonzero fixed vector.** For an $n$-dimensional
space over a field of $q$ elements, the fraction of automorphisms whose only fixed vector is
zero is $\sum_{k=0}^n(-1)^k/\prod_{j=1}^k(q^j-1)$. The denominator of the fraction counts
all automorphisms, not all endomorphisms. In dimension zero the proportion is one.

Source: K. E. Morrison, *Integer Sequences and Matrices Over Finite Fields*, J. Integer Seq.
9 (2006), Article 06.2.1, §2.2, the finite sum in the proof of Corollary 2.1,
[p. 19](https://cs.uwaterloo.ca/journals/JIS/VOL9/Morrison/morrison37.pdf#page=19).
The count and the convention in dimension zero are given in §1.8, p. 7. -/
public theorem proportion_fixedFree (K V : Type*) [Field K] [Fintype K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] :
    (Nat.card {g : V ≃ₗ[K] V // ∀ v, g v = v → v = 0} : ℚ) / Nat.card (V ≃ₗ[K] V) =
      ∑ k ∈ range (finrank K V + 1),
        (-1 : ℚ) ^ k / ∏ j ∈ range k, ((Fintype.card K : ℚ) ^ (j + 1) - 1) := by
  classical
  let n := finrank K V
  let q := Fintype.card K
  let G := Aut K V
  have : _root_.Finite V := Module.finite_of_finite K
  have : _root_.Finite G := Finite.of_injective (fun g : G => (g : V → V)) DFunLike.coe_injective
  let _ := Fintype.ofFinite G
  let free (g : G) := ∀ v, g v = v → v = 0
  have hfixed (g : G) : (if free g then (1 : ℚ) else 0) =
      ∑ k ∈ range (n + 1), weight q k * Nat.card (FixedFrame g k) := by
    simp_rw [card_fixedFrame]
    rw [sum_weight_prod_eq_ite (q := Fintype.card K) Fintype.one_lt_card (Fix g).finrank_le]
    simp only [finrank_fix_eq_zero_iff, free]
  have hcount (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      ∑ g : G, (Nat.card (FixedFrame g k) : ℚ) = Nat.card G := by
    have h := sum_card_fixedFrame (K := K) (V := V) (nonempty_frame (k := k)
      (Nat.le_of_lt_succ (mem_range.mp hk)))
      (fun x y => exists_aut_map_frame x y)
    exact_mod_cast h
  change (Nat.card {g : G // free g} : ℚ) / Nat.card G = ∑ k ∈ range (n + 1), weight q k
  apply (div_eq_iff (by exact_mod_cast (Nat.card_pos (α := G)).ne')).mpr
  calc
    (Nat.card {g : G // free g} : ℚ) = ∑ g : G, if free g then 1 else 0 := by
      simp only [sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ = ∑ g : G, ∑ k ∈ range (n + 1), weight q k * Nat.card (FixedFrame g k) := by
      simp_rw [hfixed]
    _ = ∑ k ∈ range (n + 1), weight q k * (Nat.card G : ℚ) := by
      rw [sum_comm]; refine sum_congr rfl fun k hk => ?_
      rw [← mul_sum, hcount k hk]
    _ = _ := (sum_mul ..).symm

end LinearEquiv

namespace Matrix.GeneralLinearGroup

/-- **Proportion of invertible matrices avoiding the eigenvalue one.** Among the invertible
$n$ by $n$ matrices $A$ over a finite field of order $q$, the fraction for which $A-I$ is also
invertible is $\sum_{k=0}^n(-1)^k/\prod_{j=1}^k(q^j-1)$. This excludes only the eigenvalue
one, not all eigenvalues over the base field. At $n=0$ the empty matrix is counted.

Source: K. E. Morrison, *Integer Sequences and Matrices Over Finite Fields*, J. Integer Seq.
9 (2006), Article 06.2.1, §1.8, p. 7 and §2.2, proof of Corollary 2.1,
[p. 19](https://cs.uwaterloo.ca/journals/JIS/VOL9/Morrison/morrison37.pdf#page=19). -/
public theorem proportion_isUnit_sub_one (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    (Nat.card {g : GeneralLinearGroup (Fin n) K //
      IsUnit ((g : Matrix (Fin n) (Fin n) K) - 1)} : ℚ) /
      Nat.card (GeneralLinearGroup (Fin n) K) = ∑ k ∈ range (n + 1),
        (-1 : ℚ) ^ k / ∏ j ∈ range k, ((Fintype.card K : ℚ) ^ (j + 1) - 1) := by
  rw [LinearDerangements.matrixFixedFree_proportion_eq_autFixedFree,
    LinearEquiv.proportion_fixedFree,
    Module.finrank_fin_fun]

end Matrix.GeneralLinearGroup

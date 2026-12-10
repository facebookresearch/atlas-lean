/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.PauliGroup
public import CSLibExt.TheoryOfComputation.StabilizerGroup
public import Mathlib.LinearAlgebra.Matrix.Rank

import MathlibExt.LinearAlgebra.Matrix.ReducedRowEchelon
import Mathlib.LinearAlgebra.Matrix.Echelon.Pivot
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Module.ZMod

/-!
# Standard form of a stabilizer code

The binary generator matrix `(A ∣ B)` of a stabilizer group with `n - k`
independent generators can be brought, by replacing generators with products of generators
(row operations) and permuting the qubits (the same column permutation of `A` and of `B`), to
the block form with identity blocks `I_r` and `I_{n-k-r}` below.

Sources: R. Cleve and D. Gottesman, *Efficient computations of encodings for quantum error
correction*, Phys. Rev. A 56 (1997), 76–82, arXiv:quant-ph/9607030, Section III; D. Gottesman,
*Stabilizer codes and quantum error correction*, PhD thesis, California Institute of
Technology (1997), arXiv:quant-ph/9705052, Section 4.1, equations (4.1)–(4.4).
-/

@[expose] public section

namespace CSLibExt.QuantumInformation.StabilizerCodeStandardForm

open Cslib.CodingTheory
open Cslib.StabilizerGroupWanted
open MathlibExt.LinearAlgebra.Matrix.ReducedRowEchelonWanted
open scoped BigOperators Matrix

private def binaryHom (n : ℕ) :
    PauliGroup n →* Multiplicative ((Fin n → ZMod 2) × (Fin n → ZMod 2)) where
  toFun P := Multiplicative.ofAdd P.vec
  map_one' := rfl
  map_mul' _ _ := rfl

private def rowProduct {n m : ℕ} (M : Fin m → PauliGroup n) (c : Fin m → ZMod 2) :
    PauliGroup n := (List.ofFn fun j => M j ^ (c j).val).prod

private theorem rowProduct_mem {n m : ℕ} (S : Subgroup (PauliGroup n))
    (M : Fin m → PauliGroup n) (hmem : ∀ j, M j ∈ S) (c : Fin m → ZMod 2) :
    rowProduct M c ∈ S := by
  apply S.list_prod_mem
  intro P hP
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hP
  exact S.pow_mem (hmem j) _

private theorem rowProduct_vec {n m : ℕ} (M : Fin m → PauliGroup n)
    (c : Fin m → ZMod 2) : (rowProduct M c).vec = ∑ j, c j • (M j).vec := by
  have h := (binaryHom n).map_list_prod (List.ofFn fun j => M j ^ (c j).val)
  rw [List.map_ofFn] at h
  change (rowProduct M c).vec = (List.ofFn fun j => (M j ^ (c j).val).vec).sum at h
  rw [h, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro j _
  generalize hc : c j = a
  fin_cases a
  · change (M j ^ 0).vec = (0 : ZMod 2) • (M j).vec
    rw [pow_zero, zero_smul]
    rfl
  · change (M j ^ 1).vec = (1 : ZMod 2) • (M j).vec
    rw [pow_one, one_smul]

private theorem rowProduct_x {n m : ℕ} (M : Fin m → PauliGroup n)
    (c : Fin m → ZMod 2) (i : Fin n) :
    (rowProduct M c).x i = ∑ j, c j * (M j).x i := by
  have h := congrArg (fun v : (Fin n → ZMod 2) × (Fin n → ZMod 2) => v.1 i)
    (rowProduct_vec M c)
  simpa only [PauliGroup.vec, Prod.fst, Prod.snd, Prod.fst_sum, Prod.snd_sum,
    Prod.smul_fst, Prod.smul_snd,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h

private theorem rowProduct_z {n m : ℕ} (M : Fin m → PauliGroup n)
    (c : Fin m → ZMod 2) (i : Fin n) :
    (rowProduct M c).z i = ∑ j, c j * (M j).z i := by
  have h := congrArg (fun v : (Fin n → ZMod 2) × (Fin n → ZMod 2) => v.2 i)
    (rowProduct_vec M c)
  simpa only [PauliGroup.vec, Prod.fst, Prod.snd, Prod.fst_sum, Prod.snd_sum,
    Prod.smul_fst, Prod.smul_snd,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h

private theorem rowProduct_commute {n m : ℕ} (S : Subgroup (PauliGroup n))
    (hS : IsStabilizerGroup S) (M : Fin m → PauliGroup n) (hmem : ∀ j, M j ∈ S)
    (c d : Fin m → ZMod 2) :
    PauliGroup.symplecticForm n (rowProduct M c).vec (rowProduct M d).vec = 0 := by
  apply (PauliGroup.commute_iff _ _).mp
  exact hS.1 _ _ (rowProduct_mem S M hmem c) (rowProduct_mem S M hmem d)

private theorem echelon_row_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (hA : A.IsRowEchelon) (j : Fin m) (hj : A.rank ≤ j.val) : A j = 0 := by
  classical
  let l : Fin m → WithTop (Fin n) := fun i =>
    if h : A i = 0 then ⊤ else
      (Classical.choose (Matrix.row_ne_zero_iff_exists_isLeadingEntry.mp h) : Fin n)
  have hl : A.IsPivotedBy l := by
    refine ⟨hA, ?_⟩
    intro i
    dsimp [l]
    split_ifs with hi
    · constructor
      · intro c _
        exact congrFun hi c
      · intro c hc
        exact False.elim (WithTop.top_ne_coe hc)
    · obtain hlead := Classical.choose_spec
        (Matrix.row_ne_zero_iff_exists_isLeadingEntry.mp hi)
      constructor
      · intro c hc
        exact hlead.1 c (WithTop.coe_lt_coe.mp hc)
      · intro c hc
        exact (WithTop.coe_injective hc) ▸ hlead.2
  have hl0 : ∀ i, l i ≠ ⊤ ↔ A i ≠ 0 := fun i => not_congr hl.eq_top_iff
  have hrank : A.rank = (Finset.univ.filter fun i => A i ≠ 0).card := by
    simpa only [hl0] using hl.rank_eq
  by_contra hzero
  have hsub : Finset.Iic j ⊆ Finset.univ.filter fun i => A i ≠ 0 := by
    intro i hi
    simp only [Finset.mem_Iic] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro hz
    rcases hi.eq_or_lt with rfl | hij
    · exact hzero hz
    · exact hzero (hA.row_eq_zero_of_lt hij hz)
  have hcard := Finset.card_le_card hsub
  rw [Fin.card_Iic, ← hrank] at hcard
  omega

private theorem first_elimination {n m : ℕ} (S : Subgroup (PauliGroup n))
    (hS : IsStabilizerGroup S) (M : Fin m → PauliGroup n) (hmem : ∀ j, M j ∈ S) :
    ∃ (P : Matrix (Fin m) (Fin m) (ZMod 2)) (N : Fin m → PauliGroup n),
      N = (fun j => rowProduct M (P j)) ∧ IsUnit P ∧ (∀ j, N j ∈ S) ∧
      Matrix.IsReducedRowEchelon (fun j i => (N j).x i) ∧
      Matrix.rank (fun j i => (N j).x i) = Matrix.rank (fun j i => (M j).x i) ∧
      (∀ j i, Matrix.rank (fun j i => (M j).x i) ≤ j.val → (N j).x i = 0) ∧
      (∀ j l, PauliGroup.symplecticForm n (N j).vec (N l).vec = 0) := by
  obtain ⟨R, P, hR, hP, hRP⟩ :=
    exists_isReducedRowEchelon_rowEquivalent
      (fun j i => (M j).x i)
  let N := fun j => rowProduct M (P j)
  have hNx : (fun j i => (N j).x i) = R := by
    rw [hRP]
    ext j i
    exact rowProduct_x M (P j) i
  have hrank : R.rank = Matrix.rank (fun j i => (M j).x i) := by
    rw [hRP]
    exact Matrix.rank_mul_eq_right_of_isUnit_det _ _
      ((Matrix.isUnit_iff_isUnit_det P).mp hP)
  refine ⟨P, N, rfl, hP, fun j => rowProduct_mem S M hmem (P j), ?_, ?_, ?_, ?_⟩
  · simpa only [hNx] using hR
  · simpa only [hNx] using hrank
  · intro j i hj
    have hz := echelon_row_zero R hR.isRowEchelon j (hrank.symm ▸ hj)
    rw [show (N j).x i = R j i from congrFun (congrFun hNx j) i, hz]
    rfl
  · intro j l
    exact rowProduct_commute S hS M hmem (P j) (P l)

private theorem rowProducts_independent {n m : ℕ} (M : Fin m → PauliGroup n)
    (hind : LinearIndependent (ZMod 2) fun j => (M j).vec)
    (P : Matrix (Fin m) (Fin m) (ZMod 2)) (hP : IsUnit P) :
    LinearIndependent (ZMod 2) fun j => (rowProduct M (P j)).vec := by
  classical
  rw [Fintype.linearIndependent_iff] at hind ⊢
  intro c hc i
  have heq : ∑ l, (c ᵥ* P) l • (M l).vec = 0 := by
    rw [← hc]
    simp_rw [rowProduct_vec, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    change (∑ j, c j * P j l) • (M l).vec = ∑ j, (c j * P j l) • (M l).vec
    exact Finset.sum_smul
  have hz : c ᵥ* P = 0 := funext (hind _ heq)
  have hinj := Matrix.vecMul_injective_iff_isUnit.mpr hP
  have hc0 : c = 0 := hinj (hz.trans (Matrix.zero_vecMul P).symm)
  exact congrFun hc0 i

private theorem rowProducts_generate {n m : ℕ} (S : Subgroup (PauliGroup n))
    (hS : IsStabilizerGroup S) (M : Fin m → PauliGroup n) (hmem : ∀ j, M j ∈ S)
    (hgen : S = Subgroup.closure (Set.range M))
    (P : Matrix (Fin m) (Fin m) (ZMod 2)) (hP : IsUnit P) :
    S = Subgroup.closure (Set.range fun j => (List.ofFn fun l => M l ^ (P j l).val).prod) := by
  classical
  let : CommGroup S := { (inferInstance : Group S) with
    mul_comm := fun a b => Subtype.ext (hS.1 _ _ a.property b.property) }
  let : Module (ZMod 2) (Additive S) := AddCommGroup.zmodModule (n := 2) (by
    intro Q
    change (Q.toMul ^ 2 : S) = 1
    apply Subtype.ext
    simpa only [pow_two, Subgroup.coe_mul, Subgroup.coe_one] using
      (stabilizer_group_state S hS).1 _ Q.toMul.property)
  let f : (Fin m → ZMod 2) →ₗ[ZMod 2] Additive S :=
    ∑ j, (LinearMap.proj j).smulRight (Additive.ofMul ⟨M j, hmem j⟩)
  have hf : ∀ c, ((f c).toMul : PauliGroup n) =
      (List.ofFn fun j => M j ^ (c j).val).prod := by
    intro c
    have hsum : f c = ∑ j, c j • Additive.ofMul (⟨M j, hmem j⟩ : S) := by
      simp [f]
    rw [hsum]
    change ((∏ j, (⟨M j, hmem j⟩ : S) ^ (c j).val : S) : PauliGroup n) = _
    rw [← List.prod_ofFn]
    exact (S.subtype.map_list_prod _).trans (by rw [List.map_ofFn]; rfl)
  let N := fun j => (List.ofFn fun l => M l ^ (P j l).val).prod
  let G := Subgroup.closure (Set.range N)
  have hGS : G ≤ S := by
    apply (Subgroup.closure_le S).mpr
    rintro _ ⟨j, rfl⟩
    change (List.ofFn fun l => M l ^ (P j l).val).prod ∈ S
    rw [← hf (P j)]
    exact (f (P j)).toMul.property
  have hSG : S ≤ G := by
    rw [hgen]
    apply (Subgroup.closure_le G).mpr
    rintro _ ⟨j, rfl⟩
    obtain ⟨c, hc⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hP (Pi.single j 1)
    change c ᵥ* P = Pi.single j 1 at hc
    have hcM : ((f (c ᵥ* P)).toMul : PauliGroup n) = M j := by
      rw [hc]
      have hs : f (Pi.single j 1) = Additive.ofMul (⟨M j, hmem j⟩ : S) := by
        simp [f, Pi.single_apply]
      rw [hs]
      rfl
    rw [← hcM, Matrix.vecMul_eq_sum, map_sum]
    change ((∏ l, (f (c l • P l)).toMul : S) : PauliGroup n) ∈ G
    change S.subtype (∏ l, (f (c l • P l)).toMul) ∈ G
    rw [← List.prod_ofFn, S.subtype.map_list_prod, List.map_ofFn]
    apply G.list_prod_mem
    intro Q hQ
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hQ
    change ((f (c l • P l)).toMul : PauliGroup n) ∈ G
    rw [f.map_smul]
    change ((f (P l)).toMul ^ (c l).val : PauliGroup n) ∈ G
    rw [hf]
    exact G.pow_mem (Subgroup.subset_closure (Set.mem_range_self l)) _
  exact le_antisymm hSG hGS

private theorem echelon_row_nonzero {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (hA : A.IsRowEchelon)
    (j : Fin m) (hj : j.val < A.rank) : A j ≠ 0 := by
  classical
  intro hz
  have hbound : A.rank ≤ (Finset.Iio j).card := by
    apply A.rank_le_card_of_support_subset
    intro i hi
    change A i ≠ 0 at hi
    simp only [Finset.mem_coe, Finset.mem_Iio]
    by_contra hlt
    rcases (le_of_not_gt hlt).eq_or_lt with h | h
    · exact hi (h ▸ hz)
    · exact hi (hA.row_eq_zero_of_lt h hz)
  rw [Fin.card_Iio] at hbound
  omega

private theorem rref_pivot_perm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (hA : A.IsReducedRowEchelon) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j i, i.val < A.rank →
      A j (σ i) = if j.val = i.val then 1 else 0 := by
  classical
  have hm : A.rank ≤ m := by simpa using A.rank_le_card_height
  have hn : A.rank ≤ n := A.rank_le_width
  have hp : ∀ j : Fin A.rank, ∃ c, A.IsLeadingEntry (Fin.castLE hm j) c := by
    intro j
    apply Matrix.row_ne_zero_iff_exists_isLeadingEntry.mp
    exact echelon_row_nonzero A hA.isRowEchelon _ j.isLt
  choose c hc using hp
  have hinj : Function.Injective c := by
    intro j k h
    have hcols : (Pi.single (Fin.castLE hm j) 1 : Fin m → ZMod 2) =
        Pi.single (Fin.castLE hm k) 1 := by
      rw [← hA.col_eq_single_of_isLeadingEntry (hc j),
        ← hA.col_eq_single_of_isLeadingEntry (hc k), h]
    exact Fin.castLE_injective hm ((Pi.single_left_inj one_ne_zero).mp hcols)
  let e : {i : Fin n // i.val < A.rank} ≃ Fin A.rank :=
    { toFun := fun i => ⟨i.val.val, i.property⟩
      invFun := fun i => ⟨Fin.castLE hn i, i.isLt⟩
      left_inv := fun _ => Subtype.ext (Fin.ext rfl)
      right_inv := fun _ => Fin.ext rfl }
  let f := e.trans (Equiv.ofInjective c hinj)
  refine ⟨f.extendSubtype, ?_⟩
  intro j i hi
  rw [Equiv.extendSubtype_apply_of_mem f i hi]
  change A j (c ⟨i.val, hi⟩) = if j.val = i.val then 1 else 0
  have hcol := congrFun (hA.col_eq_single_of_isLeadingEntry (hc ⟨i.val, hi⟩)) j
  simpa only [Matrix.col_apply, Pi.single_apply, Fin.ext_iff, Fin.val_castLE] using hcol

private theorem lower_restriction_independent {m n r : ℕ}
    (hrm : r ≤ m) (hrn : r ≤ n) (N : Fin m → PauliGroup n)
    (hind : LinearIndependent (ZMod 2) fun j => (N j).vec)
    (σ : Equiv.Perm (Fin n))
    (hx : ∀ j i, i.val < r → (N j).x (σ i) = if j.val = i.val then 1 else 0)
    (hx0 : ∀ j i, r ≤ j.val → (N j).x (σ i) = 0)
    (hcomm : ∀ j l, PauliGroup.symplecticForm n (N j).vec (N l).vec = 0) :
    LinearIndependent (ZMod 2)
      (fun j : {j : Fin m // r ≤ j.val} =>
        fun i : {i : Fin n // r ≤ i.val} => (N j.val).z (σ i.val)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let v := ∑ l : {l : Fin m // r ≤ l.val}, c l • (N l.val).vec
  have hvx : v.1 = 0 := by
    ext i
    obtain ⟨i, rfl⟩ := σ.surjective i
    simp only [v, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, PauliGroup.vec, Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro l _
    rw [hx0 l.val i l.property, mul_zero]
  have hvz : ∀ i : Fin n, r ≤ i.val → v.2 (σ i) = 0 := by
    intro i hi
    have h := congrFun hc ⟨i, hi⟩
    simpa only [v, Prod.snd_sum, Prod.smul_snd, PauliGroup.vec, Prod.snd,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h
  have hp : ∀ j, PauliGroup.symplecticForm n (N j).vec v = 0 := by
    intro j
    simp only [v, map_sum, map_smul, hcomm, smul_eq_mul, mul_zero, Finset.sum_const_zero]
  have hpz : ∀ (j : Fin m) (hj : j.val < r),
      v.2 (σ ⟨j.val, lt_of_lt_of_le hj hrn⟩) = 0 := by
    intro q hq
    let i : Fin n := ⟨q.val, lt_of_lt_of_le hq hrn⟩
    have h := hp q
    rw [PauliGroup.symplecticForm_apply, hvx, zero_dotProduct, add_zero] at h
    change (∑ a, (N q).x a * v.2 a) = 0 at h
    rw [← Equiv.sum_comp σ (fun a => (N q).x a * v.2 a)] at h
    have hterm : ∀ a : Fin n, (N q).x (σ a) * v.2 (σ a) =
        if a = i then v.2 (σ i) else 0 := by
      intro a
      by_cases ha : a.val < r
      · rw [hx q a ha]
        have heq : q.val = a.val ↔ a = i := by
          rw [Fin.ext_iff]
          exact eq_comm
        simp only [heq]
        by_cases hai : a = i <;> simp [hai]
      · rw [hvz a (Nat.le_of_not_lt ha), mul_zero]
        have hai : a ≠ i := by intro e; subst a; exact ha hq
        simp [hai]
    simpa only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h
  have hv : v = 0 := by
    apply Prod.ext hvx
    ext a
    obtain ⟨a, rfl⟩ := σ.surjective a
    by_cases ha : a.val < r
    · let q : Fin m := ⟨a.val, lt_of_lt_of_le ha hrm⟩
      exact hpz q ha
    · exact hvz a (Nat.le_of_not_lt ha)
  have hi := hind.comp (fun l : {l : Fin m // r ≤ l.val} => l.val) Subtype.val_injective
  exact Fintype.linearIndependent_iff.mp hi c hv j

private def tailEquiv (m r : ℕ) (h : r ≤ m) :
    Fin (m - r) ≃ {j : Fin m // r ≤ j.val} where
  toFun i := ⟨⟨r + i.val, by omega⟩, Nat.le_add_right r i.val⟩
  invFun j := ⟨j.val.val - r, by omega⟩
  left_inv i := Fin.ext (by dsimp; omega)
  right_inv j := Subtype.ext (Fin.ext (by dsimp; omega))

/-- **Standard form of a stabilizer code.** Let `S` be a stabilizer group on `n` qubits with
`n - k` independent generators `M`, so each `M j` lies in `S`, the binary vectors `(M j).vec`
are linearly independent over `ZMod 2`, and `S` is generated by the `M j`. Write the generators
as the rows of an `(n - k) × 2n` binary matrix `(A ∣ B)`, where `A j i = (M j).x i` records a
`1` when the generator acts on qubit `i` by `X` or `Y` and `B j i = (M j).z i` records a `1`
when it acts by `Z` or `Y` (phases dropped), and let `r` be the rank of `A`. Then replacing
generators by products of generators and permuting the qubits brings the matrix to the form
`[I_r A₁ A₂ | B C₁ C₂; 0 0 0 | D I_{n-k-r} E]`, with column blocks of widths `r`, `n - k - r`
and `k` in each half and row blocks of heights `r` and `n - k - r`: there are new generators
`M'` of `S` and a qubit permutation `σ`, applied to the columns of both halves, whose entries
are the identity on the two diagonal blocks, zero on the lower-left `X` block, and arbitrary
(`A₁ A₂ B C₁ C₂ D E`) elsewhere. The hypothesis `k ≤ n` is the source's standing assumption
that the code has `n - k` generators, so the last column block has width `k`.

Sources: R. Cleve and D. Gottesman, *Efficient computations of encodings for quantum error
correction*, Phys. Rev. A 56 (1997), 76–82, arXiv:quant-ph/9607030, Section III; D. Gottesman,
*Stabilizer codes and quantum error correction*, PhD thesis, California Institute of
Technology (1997), arXiv:quant-ph/9705052, Section 4.1, equations (4.1)–(4.4). -/
public theorem stabilizerCode_standardForm {n k : ℕ} (hk : k ≤ n)
    (S : Subgroup (PauliGroup n)) (hS : IsStabilizerGroup S)
    (M : Fin (n - k) → PauliGroup n)
    (hmem : ∀ j, M j ∈ S)
    (hind : LinearIndependent (ZMod 2) fun j => (M j).vec)
    (hgen : S = Subgroup.closure (Set.range M))
    (r : ℕ) (hr : r = Matrix.rank (fun j i => (M j).x i)) :
    ∃ (M' : Fin (n - k) → PauliGroup n),
      (∀ j, M' j ∈ S) ∧ S = Subgroup.closure (Set.range M') ∧
      ∃ (σ : Equiv.Perm (Fin n)),
        ∃ (A1 A2 B C1 C2 D E : Fin (n - k) → Fin n → ZMod 2),
          (∀ j i, j.val < r → i.val < r →
            (M' j).x (σ i) = if j.val = i.val then 1 else 0) ∧
          (∀ j i, j.val < r → r ≤ i.val → i.val < n - k →
            (M' j).x (σ i) = A1 j i) ∧
          (∀ j i, j.val < r → n - k ≤ i.val → (M' j).x (σ i) = A2 j i) ∧
          (∀ j i, j.val < r → i.val < r → (M' j).z (σ i) = B j i) ∧
          (∀ j i, j.val < r → r ≤ i.val → i.val < n - k →
            (M' j).z (σ i) = C1 j i) ∧
          (∀ j i, j.val < r → n - k ≤ i.val → (M' j).z (σ i) = C2 j i) ∧
          (∀ j i, r ≤ j.val → (M' j).x (σ i) = 0) ∧
          (∀ j i, r ≤ j.val → i.val < r → (M' j).z (σ i) = D j i) ∧
          (∀ j i, r ≤ j.val → r ≤ i.val → i.val < n - k →
            (M' j).z (σ i) = if j.val - r = i.val - r then 1 else 0) ∧
          (∀ j i, r ≤ j.val → n - k ≤ i.val → (M' j).z (σ i) = E j i)
    := by
  have hrm : r ≤ n - k := by
    rw [hr]
    simpa only [Fintype.card_fin] using Matrix.rank_le_card_height (fun j i => (M j).x i)
  obtain ⟨P, N, hNP, hP, hNmem, hNR, hNrank, hNzero, hNcomm⟩ :=
    first_elimination S hS M hmem
  have hNgen : S = Subgroup.closure (Set.range N) := by
    rw [hNP]
    exact rowProducts_generate S hS M hmem hgen P hP
  have hNind : LinearIndependent (ZMod 2) fun j => (N j).vec := by
    rw [hNP]
    exact rowProducts_independent M hind P hP
  have hrn : r ≤ n := hrm.trans (Nat.sub_le n k)
  have hNr : Matrix.rank (fun j i => (N j).x i) = r := hNrank.trans hr.symm
  obtain ⟨σ, hxR⟩ := rref_pivot_perm (fun j i => (N j).x i) hNR
  have hx : ∀ j i, i.val < r → (N j).x (σ i) = if j.val = i.val then 1 else 0 := by
    simpa only [hNr] using hxR
  have hx0 : ∀ j i, r ≤ j.val → (N j).x (σ i) = 0 := by
    intro j i hj
    exact hNzero j (σ i) (hr ▸ hj)
  let em := tailEquiv (n - k) r hrm
  let en := tailEquiv n r hrn
  let L := fun j : Fin (n - k - r) => N (em j).val
  let Z : Matrix (Fin (n - k - r)) (Fin (n - r)) (ZMod 2) :=
    fun j i => (L j).z (σ (en i).val)
  have hsub := lower_restriction_independent hrm hrn N hNind σ hx hx0 hNcomm
  let f := LinearMap.funLeft (ZMod 2) (ZMod 2) en
  have hf : Function.Injective f := by
    intro u v huv
    funext i
    obtain ⟨a, rfl⟩ := en.surjective i
    exact congrFun huv a
  have hZind : LinearIndependent (ZMod 2) Z.row := by
    exact (hsub.map' f (LinearMap.ker_eq_bot.mpr hf)).comp em em.injective
  have hZrank : Z.rank = n - k - r := by
    simpa only [Fintype.card_fin] using hZind.rank_matrix
  obtain ⟨T, Q, hT, hQ, hTQ⟩ :=
    exists_isReducedRowEchelon_rowEquivalent Z
  have hTrank : T.rank = n - k - r := by
    rw [hTQ, Matrix.rank_mul_eq_right_of_isUnit_det _ _
      ((Matrix.isUnit_iff_isUnit_det Q).mp hQ), hZrank]
  obtain ⟨τ, hτT⟩ := rref_pivot_perm T hT
  have hτ : ∀ j i, i.val < n - k - r → T j (τ i) = if j.val = i.val then 1 else 0 := by
    simpa only [hTrank] using hτT
  let K := Subgroup.closure (Set.range L)
  have hKS : K ≤ S := by
    apply (Subgroup.closure_le S).mpr
    rintro _ ⟨j, rfl⟩
    exact hNmem (em j).val
  have hK : IsStabilizerGroup K :=
    ⟨fun a b ha hb => hS.1 a b (hKS ha) (hKS hb), fun h => hS.2 (hKS h)⟩
  have hLmem : ∀ j, L j ∈ K := fun j => Subgroup.subset_closure (Set.mem_range_self j)
  let L' := fun j => rowProduct L (Q j)
  have hKgen : K = Subgroup.closure (Set.range L') :=
    rowProducts_generate K hK L hLmem rfl Q hQ
  have hL'mem : ∀ j, L' j ∈ S := fun j => rowProduct_mem S L
    (fun l => hNmem (em l).val) (Q j)
  let N' : Fin (n - k) → PauliGroup n := fun j =>
    if hj : j.val < r then N j else L' ⟨j.val - r, by omega⟩
  have hN'mem : ∀ j, N' j ∈ S := by
    intro j
    dsimp [N']
    split_ifs
    · exact hNmem j
    · exact hL'mem _
  let G := Subgroup.closure (Set.range N')
  have hGS : G ≤ S := (Subgroup.closure_le S).mpr (by
    rintro _ ⟨j, rfl⟩
    exact hN'mem j)
  have hKleG : K ≤ G := by
    rw [hKgen]
    apply (Subgroup.closure_le G).mpr
    rintro _ ⟨j, rfl⟩
    have he : N' (em j).val = L' j := by
      dsimp [N']
      rw [dite_eq_right (by have h := (em j).property; omega)]
      congr 1
      apply Fin.ext
      dsimp [em, tailEquiv]
      omega
    rw [← he]
    exact Subgroup.subset_closure (Set.mem_range_self _)
  have hNG : ∀ j, N j ∈ G := by
    intro j
    by_cases hj : j.val < r
    · have he : N' j = N j := by simp only [N', dite_eq_left hj]
      rw [← he]
      exact Subgroup.subset_closure (Set.mem_range_self j)
    · let a : Fin (n - k - r) := ⟨j.val - r, by omega⟩
      have he : (em a).val = j := by
        apply Fin.ext
        dsimp [em, tailEquiv, a]
        omega
      have hL : L a ∈ K := hLmem a
      change N (em a).val ∈ K at hL
      rw [he] at hL
      exact hKleG hL
  have hN'gen : S = Subgroup.closure (Set.range N') := by
    apply le_antisymm _ hGS
    rw [hNgen]
    exact (Subgroup.closure_le G).mpr (by rintro _ ⟨j, rfl⟩; exact hNG j)
  let ρ := τ.extendDomain en
  let σ' := ρ.trans σ
  have hρfix : ∀ i : Fin n, i.val < r → ρ i = i := by
    intro i hi
    exact Equiv.Perm.extendDomain_apply_not_subtype τ en (by omega)
  have hρtail : ∀ (i : Fin n) (hi : r ≤ i.val),
      ρ i = (en (τ (en.symm ⟨i, hi⟩))).val := by
    intro i hi
    exact Equiv.Perm.extendDomain_apply_subtype τ en hi
  have hX : ∀ j i, j.val < r → i.val < r →
      (N' j).x (σ' i) = if j.val = i.val then 1 else 0 := by
    intro j i hj hi
    change (N' j).x (σ (ρ i)) = _
    rw [hρfix i hi]
    simp only [N', dite_eq_left hj]
    exact hx j i hi
  have hX0 : ∀ j i, r ≤ j.val → (N' j).x (σ' i) = 0 := by
    intro j i hj
    change (N' j).x (σ (ρ i)) = 0
    simp only [N', dite_eq_right (by omega : ¬ j.val < r)]
    rw [rowProduct_x]
    apply Finset.sum_eq_zero
    intro l _
    rw [hx0 (em l).val (ρ i) (em l).property, mul_zero]
  have hZI : ∀ j i, r ≤ j.val → r ≤ i.val → i.val < n - k →
      (N' j).z (σ' i) = if j.val - r = i.val - r then 1 else 0 := by
    intro j i hj hi him
    let a : Fin (n - k - r) := ⟨j.val - r, by omega⟩
    let b : Fin (n - r) := ⟨i.val - r, by omega⟩
    have hb : en.symm ⟨i, hi⟩ = b := rfl
    change (N' j).z (σ (ρ i)) = _
    rw [hρtail i hi, hb]
    simp only [N', dite_eq_right (by omega : ¬ j.val < r)]
    change (rowProduct L (Q a)).z (σ (en (τ b)).val) = _
    rw [rowProduct_z]
    have hs : (∑ l, Q a l * (L l).z (σ (en (τ b)).val)) = T a (τ b) := by
      rw [hTQ]
      rfl
    rw [hs, hτ a b (by dsimp [b]; omega)]
  let X : Fin (n - k) → Fin n → ZMod 2 := fun j i => (N' j).x (σ' i)
  let Z' : Fin (n - k) → Fin n → ZMod 2 := fun j i => (N' j).z (σ' i)
  refine ⟨N', hN'mem, hN'gen, σ', X, X, Z', Z', Z', Z', Z', hX, ?_, ?_,
    ?_, ?_, ?_, hX0, ?_, hZI, ?_⟩
  all_goals intros; rfl

end CSLibExt.QuantumInformation.StabilizerCodeStandardForm

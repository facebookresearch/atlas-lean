/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Invertible matrices with zero diagonal

Append a row to a rectangular matrix of full row rank. The new row must avoid the previous
row span while lying in a coordinate hyperplane. The exceptional row spans contained in that
hyperplane are counted by deleting a zero column. Finite differences solve the resulting
recurrence and give the alternating sum in the square case.
-/

namespace Matrix.HollowCount

open Module LinearMap Submodule

variable {K : Type*} [Field K] {k n : ℕ}

private abbrev V (K : Type*) (n : ℕ) := Fin n → K
private abbrev Rows (K : Type*) [Field K] (k n : ℕ) :=
  {a : Fin k → V K n // LinearIndependent K a ∧ ∀ i j, i.val = j.val → a i j = 0}
private abbrev S (a : Rows K k n) := span K (Set.range a.val)
private abbrev H (p : Fin n) := (LinearMap.proj (R := K) (φ := fun _ : Fin n => K) p).ker
private abbrev Miss (a : Rows K k n) (p : Fin n) := ∀ i, a.val i p = 0
private noncomputable abbrev F (K : Type*) [Field K] (k n : ℕ) : ℤ := Nat.card (Rows K k n)

private def ins (p : Fin (n + 1)) : V K n →ₗ[K] V K (n + 1) where
  toFun := p.insertNth (α := fun _ => K) 0
  map_add' x y := by funext i; rcases p.eq_self_or_eq_succAbove i with rfl | ⟨j,rfl⟩ <;> simp
  map_smul' c x := by funext i; rcases p.eq_self_or_eq_succAbove i with rfl | ⟨j,rfl⟩ <;> simp

private theorem ins_inj (p : Fin (n + 1)) : Function.Injective (ins (K := K) p) := by
  intro v w h; funext i
  simpa [ins] using congrFun h (p.succAbove i)

private def hyperEquiv (p : Fin (n + 1)) : V K n ≃ H (K := K) p where
  toFun v := ⟨ins p v, by change p.insertNth (α := fun _ => K) 0 v p = 0; simp⟩
  invFun v := p.removeNth v.val
  left_inv v := by ext i; simp [ins, Fin.removeNth]
  right_inv v := by
    apply Subtype.ext
    exact Fin.insertNth_eq_iff.mpr ⟨v.prop.symm, rfl⟩

private def deleted (hk : k ≤ n) (p : Fin (n + 1)) (hp : p.val = k) :
    Rows K k n ≃ {a : Rows K k (n + 1) // Miss a p} := by
  have below (i : Fin k) : p.succAbove (i.castLE hk) = (i.castLE hk).castSucc :=
    Fin.succAbove_of_castSucc_lt _ _ (by change i.val < p.val; rw [hp]; exact i.isLt)
  let put (a : Rows K k n) : {a : Rows K k (n + 1) // Miss a p} := by
    refine ⟨⟨ins p ∘ a.val, a.prop.1.map' _ (ker_eq_bot.mpr (ins_inj p)), ?_⟩, ?_⟩
    · intro i j h
      have he : j = p.succAbove (i.castLE hk) := by rw [below]; exact Fin.ext h.symm
      subst j; simpa [ins] using a.prop.2 i (i.castLE hk) rfl
    · intro i; simp [ins]
  let erase (z : {a : Rows K k (n + 1) // Miss a p}) : Rows K k n := by
    let b := fun i : Fin k => p.removeNth (z.val.val i)
    have hb : ins p ∘ b = z.val.val := funext fun i =>
      Fin.insertNth_eq_iff.mpr ⟨(z.prop i).symm, rfl⟩
    refine ⟨b, LinearIndependent.of_comp (ins p) (hb ▸ z.val.prop.1), ?_⟩
    intro i j he
    have hj : j = i.castLE hk := Fin.ext he.symm
    subst j; change z.val.val i (p.succAbove (i.castLE hk)) = 0
    rw [below]; exact z.val.prop.2 _ _ rfl
  refine ⟨put, erase, fun a => Subtype.ext ?_, fun z => Subtype.ext (Subtype.ext ?_)⟩
  · funext i j
    change p.insertNth (α := fun _ => K) 0 (a.val i) (p.succAbove j) = _
    exact Fin.insertNth_apply_succAbove ..
  · funext i; exact Fin.insertNth_eq_iff.mpr ⟨(z.prop i).symm, rfl⟩

private abbrev Extra (a : Rows K k n) (p : Fin n) := {v : H (K := K) p // v.val ∉ S a}

private def rowSplit (p : Fin n) (hp : p.val = k) :
    Rows K (k + 1) n ≃ Σ a : Rows K k n, Extra a p := by
  let pack (a : Rows K (k + 1) n) : Σ b : Rows K k n, Extra b p := by
    let b := Fin.init a.val
    let v := a.val (Fin.last k)
    have hl : LinearIndependent K b ∧ v ∉ span K (Set.range b) := linearIndependent_finSnoc.mp
      (by simpa [b, v] using a.prop.1)
    exact ⟨⟨b, hl.1, fun i j h => a.prop.2 i.castSucc j h⟩,
      ⟨⟨v, a.prop.2 (Fin.last k) p hp.symm⟩, hl.2⟩⟩
  let unpack (z : Σ b : Rows K k n, Extra b p) : Rows K (k + 1) n := by
    refine ⟨Fin.snoc z.1.val z.2.val.val, z.1.prop.1.finSnoc z.2.prop, ?_⟩
    intro i j he; cases i using Fin.lastCases with
    | last =>
      have h : j = p := Fin.ext (he.symm.trans hp.symm)
      subst j; rw [Fin.snoc_last]; exact z.2.val.prop
    | cast i => simpa only [Fin.snoc_castSucc] using z.1.prop.2 i j he
  refine ⟨pack, unpack, fun a => Subtype.ext ?_, ?_⟩
  · exact Fin.snoc_init_self a.val
  · rintro ⟨⟨a, ha⟩, ⟨⟨v,hv⟩, hnot⟩⟩
    have h₁ : Fin.init (Fin.snoc (α := fun _ => V K n) a v) = a := Fin.init_snoc ..
    have h₂ : Fin.snoc (α := fun _ => V K n) a v (Fin.last k) = v := Fin.snoc_last ..
    apply Sigma.ext (Subtype.ext h₁)
    apply (Subtype.heq_iff_coe_eq (fun x => ?_)).mpr (Subtype.ext h₂)
    change (x : V K n) ∉ span K (Set.range (Fin.init (Fin.snoc (α := fun _ => V K n) a v))) ↔ _
    simp only [h₁]

open scoped Classical in
private theorem extra_card [Finite K] (a : Rows K k (n + 1)) (p : Fin (n + 1)) (hk : 1 ≤ k) :
    (Nat.card (Extra a p) : ℤ) = (Nat.card K : ℤ) ^ n - (Nat.card K : ℤ) ^ (k - 1) -
      (if Miss a p then (Nat.card K : ℤ) ^ k - (Nat.card K : ℤ) ^ (k - 1) else 0) := by
  classical
  let R := S a
  let H₀ := H (K := K) p
  let D := R.submoduleOf H₀
  have hH : Nat.card H₀ = Nat.card K ^ n := by
    rw [← Nat.card_congr (hyperEquiv (K := K) p), Nat.card_fun, Nat.card_fin]
  have hS : finrank K R = k := by simpa [R, S] using finrank_span_eq_card a.prop.1
  have hle : Nat.card D ≤ Nat.card H₀ := Nat.card_le_card_of_injective D.subtype D.subtype_injective
  have hsub : Nat.card (Extra a p) = Nat.card H₀ - Nat.card D :=
    Set.ncard_compl (D : Set H₀) (Set.toFinite _)
  have hD : finrank K D = if Miss a p then k else k - 1 := by
    let f := (LinearMap.proj (R := K) (φ := fun _ : Fin (n + 1) => K) p).domRestrict R
    have he : finrank K D = finrank K f.ker := by
      rw [show f.ker = H₀.submoduleOf R from LinearMap.ker_domRestrict ..,
        (R.submoduleOfEquivInf H₀).finrank_eq, (H₀.submoduleOfEquivInf R).finrank_eq, inf_comm]
    have hzero : f = 0 ↔ Miss a p := by
      constructor
      · intro hf i
        exact DFunLike.congr_fun hf ⟨a.val i, subset_span ⟨i,rfl⟩⟩
      · intro h
        have hin : R ≤ H₀ := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)
        exact LinearMap.ext (fun x => hin x.prop)
    rw [he]; split_ifs with h
    · rw [hzero.mpr h, ker_zero, finrank_top, hS]
    · have ht := Module.Dual.finrank_ker_add_one_of_ne_zero (mt hzero.mp h)
      change finrank K f.ker + 1 = finrank K R at ht
      omega
  rw [hsub, Nat.cast_sub hle, hH, Module.natCard_eq_pow_finrank (K := K) (V := D), hD]
  push_cast; split_ifs <;> ring

private theorem rectangular (K : Type*) [Field K] [Finite K] {k n : ℕ} (hk : 1 ≤ k)
    (hn : k ≤ n) :
    let q : ℤ := Nat.card K
    F K (k + 1) (n + 1) = (q ^ n - q ^ (k - 1)) * F K k (n + 1) -
      (q ^ k - q ^ (k - 1)) * F K k n := by
  classical
  let q : ℤ := Nat.card K
  let p : Fin (n + 1) := ⟨k, by omega⟩
  let _ := Fintype.ofFinite (Rows K k (n + 1))
  have hz : (∑ a : Rows K k (n + 1), if Miss a p then q ^ k - q ^ (k - 1) else 0) =
      (q ^ k - q ^ (k - 1)) * F K k n := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    rw [F, Nat.card_congr (deleted (K := K) hn p rfl), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have he := Nat.card_congr (rowSplit (K := K) p rfl)
  rw [Nat.card_sigma] at he
  change ((Nat.card (Rows K (k + 1) (n + 1))) : ℤ) = _
  rw [he, Nat.cast_sum]
  simp_rw [extra_card (hk := hk)]
  rw [Finset.sum_sub_distrib, hz, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_eq_nat_card, mul_comm (Nat.card (Rows K k (n + 1)) : ℤ)]

private theorem first_row (K : Type*) [Field K] [Finite K] (n : ℕ) :
    F K 1 (n + 1) = (Nat.card K : ℤ) ^ n - 1 := by
  classical
  let p : Fin (n + 1) := 0
  let e : Rows K 1 (n + 1) ≃ {x : H (K := K) p // x ≠ 0} := {
    toFun := fun a => ⟨⟨a.val 0, a.prop.2 _ _ rfl⟩, fun h =>
      (linearIndependent_unique_iff.mp a.prop.1) (congrArg Subtype.val h)⟩
    invFun := fun x => ⟨fun _ => x.val.val, linearIndependent_unique_iff.mpr
      (fun h => x.prop (Subtype.ext h)), fun i j h => by
        have hj : j = p := Fin.ext (by dsimp [p]; have := i.isLt; omega)
        subst j; exact x.val.prop⟩
    left_inv := fun a => Subtype.ext (funext fun i => congrArg a.val (Subsingleton.elim _ i))
    right_inv := fun _ => rfl }
  let T := H (K := K) p
  have hc : Nat.card {x : T // x ≠ 0} = Nat.card T - 1 := by
    change (({0} : Set T)ᶜ).ncard = _
    rw [Set.ncard_compl _ (Set.toFinite _), Set.ncard_singleton]
  have hT : Nat.card T = Nat.card K ^ n := by
    rw [← Nat.card_congr (hyperEquiv (K := K) p), Nat.card_fun, Nat.card_fin]
  have hpos := Nat.card_pos (α := T)
  rw [F, Nat.card_congr e, hc, Nat.cast_sub (by omega), hT, Nat.cast_pow, Nat.cast_one]

/-- The $m$-th $q$-integer. -/
private def Q (q : ℤ) (m : ℕ) : ℤ := ∑ i ∈ Finset.range m, q ^ i

/-- The product $[t+1]_q\cdots[t+i]_q$, with no denominators. -/
private def rising (q : ℤ) (t i : ℕ) : ℤ := ∏ j ∈ Finset.range i, Q q (t + j + 1)

private theorem rising_shift (q : ℤ) (t i : ℕ) :
    rising q t (i + 1) = Q q (t + 1) * rising q (t + 1) i := by
  simp only [rising, Finset.prod_range_succ', Nat.add_zero]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl; intro j _
  congr 1; omega

private def diff (q : ℤ) (k t : ℕ) : ℤ := ((fwdDiff (1 : ℕ))^[k] (rising q t)) 0

private theorem diff_step (q : ℤ) (k t : ℕ) :
    diff q (k + 1) t = Q q (t + 1) * diff q k (t + 1) - diff q k t := by
  unfold diff
  rw [Function.iterate_succ_apply', fwdDiff]
  have h := fwdDiff_iter_comp_add (1 : ℕ) (rising q t) 1 k 0
  rw [← h]
  have he : (fun i => rising q t (i + 1)) = Q q (t + 1) • rising q (t + 1) :=
    funext (rising_shift q t)
  rw [he, fwdDiff_iter_const_smul]; rfl

private theorem geom (q : ℤ) (m : ℕ) : (q - 1) * Q q m = q ^ m - 1 := by
  induction m with
  | zero => simp [Q]
  | succ m ih =>
    have hs : Q q (m + 1) = Q q m + q ^ m := Finset.sum_range_succ _ _
    rw [hs, mul_add, ih, pow_succ]; ring

/-- The scaled rectangular answer is a finite difference. Here `t` is the column excess. -/
private theorem solve_rect (K : Type*) [Field K] [Finite K] (a t : ℕ) :
    let q : ℤ := Nat.card K
    q * F K (a + 1) (a + 1 + t) = q ^ (a.choose 2) * (q - 1) ^ (a + 1) * diff q (a + 1) t := by
  let q : ℤ := Nat.card K
  change q * _ = q ^ _ * (q - 1) ^ _ * diff q _ _
  induction a generalizing t with
  | zero =>
    have b := first_row K t
    change F K 1 (t + 1) = q ^ t - 1 at b
    have h₀ (u : ℕ) : diff q 0 u = 1 := by simp [diff, rising]
    rw [show 0 + 1 + t = t + 1 by omega, b, diff_step, h₀, h₀]
    simp only [Nat.choose_zero_succ, pow_zero, zero_add, pow_one, one_mul, mul_one]
    have hg := geom q (t + 1)
    rw [pow_succ] at hg; nlinarith only [hg]
  | succ a ih =>
    have hr := rectangular K (k := a + 1) (n := a + 1 + t) (by omega) (by omega)
    change F K (a + 1 + 1) (a + 1 + t + 1) =
      (q ^ (a + 1 + t) - q ^ a) * F K (a + 1) (a + 1 + t + 1) -
      (q ^ (a + 1) - q ^ a) * F K (a + 1) (a + 1 + t) at hr
    have h₁ : q ^ (a + 1 + t) - q ^ a = q ^ a * (q - 1) * Q q (t + 1) := by
      rw [mul_assoc, geom, show a + 1 + t = a + (t + 1) by omega, pow_add]; ring
    have h₂ : q ^ (a + 1) - q ^ a = q ^ a * (q - 1) := by rw [pow_succ]; ring
    rw [h₁, h₂, show a + 1 + t + 1 = a + 1 + (t + 1) by omega] at hr
    rw [show a + 1 + 1 + t = a + 1 + (t + 1) by omega, hr]
    have comb : (a + 1).choose 2 = a.choose 2 + a := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
    rw [comb, pow_add, pow_succ (q - 1) (a + 1), diff_step]
    linear_combination (q ^ a * (q - 1) * Q q (t + 1)) * ih (t + 1) -
      (q ^ a * (q - 1)) * ih t

private def squareEquiv (K : Type*) [Field K] (n : ℕ) :
    {A : Matrix (Fin n) (Fin n) K // IsUnit A ∧ ∀ i, A i i = 0} ≃ Rows K n n where
  toFun A := ⟨A.val.row, linearIndependent_row_iff_isUnit.mpr A.prop.1,
    fun i j h => (Fin.ext h : i = j) ▸ A.prop.2 i⟩
  invFun a := ⟨Matrix.of a.val, linearIndependent_row_iff_isUnit.mp a.prop.1,
    fun i => a.prop.2 i i rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem diff_square (q : ℤ) (n : ℕ) : diff q n 0 =
    ∑ i ∈ Finset.range (n + 1), (-1) ^ i * (n.choose i : ℤ) * rising q 0 (n - i) := by
  rw [diff, fwdDiff_iter_eq_sum_shift, ← Finset.sum_range_reflect _ (n + 1)]
  apply Finset.sum_congr rfl; intro i hi
  have h : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simp only [Nat.add_one_sub_one, Nat.sub_sub_self h, Nat.choose_symm h, smul_eq_mul,
    Nat.mul_one, Nat.zero_add]

end Matrix.HollowCount

namespace Matrix

open HollowCount

/-- **Invertible matrices with zero diagonal over a finite field.** Let $F_n$ count the
invertible $n$-by-$n$ matrices over a field of order $q$ for which every diagonal entry is
zero. For $n\ge 1$, with $[m]_q!=\prod_{j=1}^m(1+q+\cdots+q^{j-1})$, one has

$$qF_n=q^{\binom{n-1}{2}}(q-1)^n\sum_{i=0}^n(-1)^i\binom ni[n-i]_q!.$$

The binomial coefficients in the sum are ordinary ones, and $[0]_q!=1$.

Source: J. B. Lewis, R. I. Liu, A. H. Morales, G. Panova, S. V. Sam and Y. X. Zhang,
*Matrices with restricted entries and $q$-analogues of permutations*, Journal of Combinatorics
2 (2011), no. 3, 355–395, [DOI](https://doi.org/10.4310/JOC.2011.v2.n3.a2), read in
[arXiv:1011.4539v3](https://arxiv.org/pdf/1011.4539v3#page=4), §2.1, Propositions 2.1–2.2,
pp. 4–5. They give the full-row-rank rectangular recurrence and its closed form; the displayed
identity is their square case multiplied by $q$. -/
public theorem natCard_isUnit_zeroDiagonal (K : Type*) [Field K] [Finite K] (n : ℕ) (hn : 0 < n) :
    let q : ℤ := Nat.card K
    let fac := fun m : ℕ => ∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), q ^ l
    q * (Nat.card {A : Matrix (Fin n) (Fin n) K // IsUnit A ∧ ∀ i, A i i = 0} : ℤ) =
      q ^ ((n - 1).choose 2) * (q - 1) ^ n *
        ∑ i ∈ Finset.range (n + 1), (-1) ^ i * (n.choose i : ℤ) * fac (n - i) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  dsimp only
  rw [Nat.card_congr (squareEquiv K _)]
  have h := solve_rect K a 0
  simpa only [Nat.add_zero, Nat.add_one_sub_one, diff_square, rising, Q, Nat.zero_add] using h

end Matrix

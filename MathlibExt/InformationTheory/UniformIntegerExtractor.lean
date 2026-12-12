/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.BitIndices
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Dyadic extraction of fair bits from a uniform integer

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §9.3, Lemma 9.3 and its proof, p. 168.
The lemma gives conditional fairness and a four-bit allowance; the three-bit bound is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
-/

@[expose] public section

namespace MathlibExt.InformationTheory.UniformIntegerExtractor

open Finset

/-- **Dyadic partition.** For each set bit $k$ of $M$, one consecutive block of $2^k$
integers is indexed by the binary words of length $k$. Blocks occur in increasing order of length.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §9.3, Lemma 9.3 and its proof, p. 168.
The proof uses sets of distinct dyadic sizes; the increasing consecutive blocks are chosen here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
def blockEquiv (M : ℕ) :
    ((i : Fin M.bitIndices.length) × (Fin (M.bitIndices.get i) → Bool)) ≃ Fin M :=
  let e (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) :=
    (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv
  (Equiv.sigmaCongrRight fun i ↦ e (M.bitIndices.get i)).trans (finSigmaFinEquiv.trans (finCongr (by
    rw [← Fin.sum_ofFn]
    change (List.ofFn (fun i : Fin M.bitIndices.length ↦
      (fun j : ℕ ↦ 2 ^ j) M.bitIndices[i.val])).sum = M
    rw [List.ofFn_getElem_eq_map, Nat.sum_map_two_pow_bitIndices])))

/-- **Variable-length extractor.** Send $x<M$ to the bit string indexing its position within
its dyadic block. A block of size one contributes the empty string.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §9.3, Lemma 9.3 and its proof, p. 168.
The proof assigns each block to words of its length; the particular indexing map is defined here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
def extract (M : ℕ) (x : Fin M) : List Bool := List.ofFn ((blockEquiv M).symm x).2

private lemma extract_block (M : ℕ)
    (b : (i : Fin M.bitIndices.length) × (Fin (M.bitIndices.get i) → Bool)) :
    extract M (blockEquiv M b) = List.ofFn b.2 := by unfold extract; rw [Equiv.symm_apply_apply]

private lemma extract_injective (M : ℕ) : Function.Injective (extract M) := by
  intro x y
  obtain ⟨⟨i, f⟩, rfl⟩ := (blockEquiv M).surjective x
  obtain ⟨⟨j, g⟩, rfl⟩ := (blockEquiv M).surjective y
  rw [extract_block, extract_block]; intro h
  have hij : i = j :=
    List.nodup_iff_injective_get.mp Nat.bitIndices_nodup (by simpa using congrArg List.length h)
  subst j
  have hfg : f = g := List.ofFn_injective h
  subst g; rfl

/-- **Conditional fairness by fiber counts.** Length $k$ has exactly $2^k$ inputs if bit $k$
of $M$ is set, and none otherwise. In the supported case each word of length $k$ has exactly
one input: under the uniform law its conditional probability is $1/2^k$.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §9.3, Lemma 9.3, p. 168 (conditional output law).
-/
theorem fiber_counts (M k : ℕ) (w : List Bool) (hw : w.length = k) :
    #{x : Fin M | (extract M x).length = k} = (if M.testBit k then 2^k else 0) ∧
    #{x : Fin M | extract M x = w} = (if M.testBit k then 1 else 0) := by
  have len (x : Fin M) : (extract M x).length = M.bitIndices.get ((blockEquiv M).symm x).1 :=
    List.length_ofFn
  by_cases h : k ∈ M.bitIndices
  · obtain ⟨i, hi⟩ := List.mem_iff_get.mp h
    simp only [Nat.mem_bitIndices.mp h, ↓reduceIte]
    let b (f : Fin (M.bitIndices.get i) → Bool) := blockEquiv M ⟨i, f⟩
    have hb : Function.Injective b := fun f g hfg ↦ by
      have he := (blockEquiv M).injective hfg
      exact eq_of_heq (Sigma.mk.inj he).2
    have hset : (univ.filter fun x ↦ (extract M x).length = k) = univ.image b := by
      ext x
      obtain ⟨⟨j, f⟩, rfl⟩ := (blockEquiv M).surjective x
      simp only [mem_filter, mem_univ, true_and, extract_block, List.length_ofFn, mem_image]
      constructor
      · intro hj
        have he : j = i := List.nodup_iff_injective_get.mp Nat.bitIndices_nodup (hj.trans hi.symm)
        subst j; exact ⟨f, rfl⟩
      · rintro ⟨g, hg⟩
        have he : i = j := congrArg Sigma.fst ((blockEquiv M).injective hg)
        exact he ▸ hi
    refine ⟨by rw [hset, card_image_of_injective _ hb, card_univ, Fintype.card_fun,
              Fintype.card_fin,
              Fintype.card_bool, hi], ?_⟩
    have hh : M.bitIndices.get i = w.length := hi.trans hw.symm
    let f (j : Fin (M.bitIndices.get i)) := w.get (j.cast hh)
    have hf : extract M (b f) = w := by
      rw [show b f = blockEquiv M ⟨i,f⟩ from rfl, extract_block]
      apply List.ext_getElem
      · exact List.length_ofFn.trans hh
      · intro j hj hj'; simp [f]
    have he : (univ.filter fun x ↦ extract M x = w) = {b f} := by
      ext x; simp [← hf, (extract_injective M).eq_iff]
    simp [he]
  · have hn := mt Nat.mem_bitIndices.mpr h
    have hlen x : (extract M x).length ≠ k := fun he ↦ h (he ▸ len x ▸ List.get_mem ..)
    simp only [hlen, filter_false, card_empty, hn, Bool.false_eq_true, ↓reduceIte, card_eq_zero,
      filter_eq_empty_iff, mem_univ, forall_const, true_and]
    exact fun x he ↦ hlen x ((congrArg List.length he).trans hw)

private lemma sum_deficits (l : ℕ) : ∑ j ∈ range (l+1), (l-j)*2^j ≤ 2^(l+1) := by
  have geom (t : ℕ) : ∑ j ∈ range t, 2^j ≤ 2^t := by
    induction t with
    | zero => simp
    | succ t ih => rw [sum_range_succ, pow_succ]; omega
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ, Nat.sub_self, zero_mul, add_zero]
    calc _ = (∑ j ∈ range (l+1), (l-j)*2^j) + ∑ j ∈ range (l+1), 2^j := by
              rw [← sum_add_distrib]; apply sum_congr rfl; intro j hj
              have := mem_range.mp hj
              rw [show l+1-j = (l-j)+1 by omega, Nat.add_mul, one_mul]
         _ ≤ _ := by rw [pow_succ]; linarith [geom (l+1)]

/-- **Expected output length.** For the uniform distribution on $M\ge1$ inputs, the mean length
lies between $\log_2 M-3$ and $\log_2 M$. In particular the loss is at most four bits.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §9.3, Lemma 9.3, p. 168 (expected length;
three-bit lower bound here strengthens the four-bit allowance). -/
theorem average_length_bounds (M : ℕ) (hM : 0 < M) :
    let avg := ((∑ x : Fin M, (extract M x).length : ℕ) : ℝ) / M
    Real.logb 2 M - 3 ≤ avg ∧ avg ≤ Real.logb 2 M := by
  let l := Nat.log 2 M
  let w := M.bitIndices.get
  let L (x : Fin M) := (extract M x).length
  have hi (i) : w i ≤ l := Nat.le_log_of_pow_le (by decide) (Nat.two_pow_le_of_mem_bitIndices
    (List.get_mem M.bitIndices i))
  have hL (x) : L x ≤ l := by
    obtain ⟨⟨i,f⟩,rfl⟩ := (blockEquiv M).surjective x
    simpa only [L, extract_block, List.length_ofFn] using hi i
  have hd : ∑ x : Fin M, (l - L x) ≤ 2*M := calc
    _ = ∑ i, (l - w i) * 2^(w i) := by
      rw [← (blockEquiv M).sum_comp, Fintype.sum_sigma]
      simp only [L, extract_block, List.length_ofFn, sum_const, card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, w]
      apply sum_congr rfl; intro i _; simp [mul_comm]
    _ ≤ ∑ j ∈ range (l+1), (l-j)*2^j := by
      apply sum_le_sum_of_injOn w (List.nodup_iff_injective_get.mp Nat.bitIndices_nodup).injOn
      · rintro j hj
        obtain ⟨i, _, rfl⟩ := mem_image.mp hj
        exact mem_range.mpr (Nat.lt_succ_of_le (hi i))
      · exact fun _ _ ↦ le_rfl
      · exact fun _ _ _ ↦ Nat.zero_le _
    _ ≤ 2^(l+1) := sum_deficits l
    _ ≤ 2*M := by rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hM.ne')
  have htotal : (∑ x : Fin M, (l - L x)) + ∑ x, L x = M*l := by
    rw [← sum_add_distrib]; simp [Nat.sub_add_cancel (hL _)]
  have hlo : M*l ≤ (∑ x, L x) + 2*M := by omega
  have hhi : (∑ x, L x) ≤ M*l := by omega
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have hmean₁ : (l : ℝ) - 2 ≤ ((∑ x, L x : ℕ) : ℝ) / M := by
    rw [le_div_iff₀ hm]
    linarith only [show (M : ℝ)*l ≤ ((∑ x, L x : ℕ) : ℝ) + 2*M by exact_mod_cast hlo]
  have hmean₂ : ((∑ x, L x : ℕ) : ℝ) / M ≤ l := by
    rw [div_le_iff₀ hm, mul_comm]; exact_mod_cast hhi
  have hlog : Real.logb 2 M < (l : ℝ) + 1 := by
    have h := Nat.lt_floor_add_one (Real.logb 2 M)
    rwa [← Nat.cast_ofNat (R := ℝ) (n := 2), Real.natFloor_logb_natCast] at h
  exact ⟨by change _ ≤ ((∑ x, L x : ℕ) : ℝ) / M; linarith, hmean₂.trans (Real.natLog_le_logb M 2)⟩

end MathlibExt.InformationTheory.UniformIntegerExtractor

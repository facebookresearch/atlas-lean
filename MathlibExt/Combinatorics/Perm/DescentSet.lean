/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Nat.Choose.Multinomial
public import MathlibExt.Combinatorics.Perm.EulerianLabelings
import MathlibExt.Combinatorics.Words.LyndonWord
import MathlibExt.Order.IncidenceAlgebra.MoebiusInversion

/-!
# Permutations with prescribed descents

A subset of the adjacent positions cuts a permutation into blocks. A permutation increasing
inside each block is determined by the sets of values assigned to the blocks. Encoding each
value by its block gives a word whose letter multiplicities are the block lengths.

We use zero-based positions: position $j$ corresponds to the cut after $j+1$ entries.

## Reference

Richard P. Stanley, [*Enumerative Combinatorics*, vol. 1](https://math.mit.edu/~rstan/ec/ec1.pdf),
second edition, Proposition 1.4.1 and equations (1.31)–(1.35), p. 38; Example 2.2.4, p. 228.
-/

@[expose] public section

open Finset

namespace Equiv.Perm

variable {n : ℕ}

-- Restrict the existing descent positions to the n − 1 adjacent pairs.
local notation "D[" σ "]" => Finset.preimage (descentPositions σ)
  (Fin.castLE (Nat.sub_le _ 1)) (Function.Injective.injOn (Fin.castLE_injective _))

/-- **Permutations with descents confined to selected positions.** Let $S$ be a subset of the
adjacent positions $j$ satisfying $0\le j$ and $j+1<n$. Then $\alpha_n(S)$ counts the permutations
of $n$ letters whose descent set is contained in $S$. Index $j$ denotes the comparison after the
first $j+1$ entries.

Source: Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., equation (1.31), p. 38. -/
noncomputable def descentSubsetCount (n : ℕ) (S : Finset (Fin (n - 1))) : ℕ :=
  (univ.filter fun σ : Perm (Fin n) => D[σ] ⊆ S).card

/-- **Permutations with descents at exactly the selected positions.** Let $S$ be a subset of the
adjacent positions $j$ satisfying $0\le j$ and $j+1<n$. Then $\beta_n(S)$ counts the permutations
of $n$ letters whose descent set equals $S$. Index $j$ denotes the comparison after the first
$j+1$ entries.

Source: Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., equation (1.32), p. 38. -/
noncomputable def descentExactCount (n : ℕ) (S : Finset (Fin (n - 1))) : ℕ :=
  (univ.filter fun σ : Perm (Fin n) => D[σ] = S).card

private lemma index_monotone (c : Composition n) : Monotone c.index := by
  intro j k hjk
  by_contra! h
  have h₁ := c.monotone_sizeUpTo (show (c.index k : ℕ) + 1 ≤ c.index j from h)
  have h₂ : (k : ℕ) < c.sizeUpTo ((c.index k : ℕ) + 1) := c.lt_sizeUpTo_index_succ k
  have h₃ := c.sizeUpTo_index_le j
  change (j : ℕ) ≤ k at hjk
  omega

private lemma index_lt_next_iff (c : Composition n) (j : Fin n) (hj : j.val + 1 < n) :
    c.index j < c.index ⟨j.val + 1, hj⟩ ↔ j.succ ∈ c.boundaries := by
  let k : Fin n := ⟨j.val + 1, hj⟩
  have h₁ : (j : ℕ) < c.sizeUpTo ((c.index j : ℕ) + 1) := c.lt_sizeUpTo_index_succ j
  have h₂ := c.sizeUpTo_index_le j
  have h₃ : c.sizeUpTo (c.index k) ≤ j.val + 1 := c.sizeUpTo_index_le k
  have h₄ : j.val + 1 < c.sizeUpTo ((c.index k : ℕ) + 1) := c.lt_sizeUpTo_index_succ k
  constructor
  · intro h
    have := c.monotone_sizeUpTo (show (c.index j : ℕ) + 1 ≤ c.index k from h)
    refine mem_map.mpr ⟨(c.index k).castSucc, mem_univ _, Fin.ext ?_⟩
    change c.sizeUpTo (c.index k) = j.val + 1
    omega
  · intro h
    obtain ⟨b, -, hb⟩ := mem_map.mp h
    have he := congrArg Fin.val hb
    change c.sizeUpTo b = j.val + 1 at he
    have hl : (c.index j : ℕ) < b := by
      by_contra! hle
      have := c.monotone_sizeUpTo hle
      omega
    have hr : (b : ℕ) ≤ c.index k := by
      by_contra! hlt
      have := c.monotone_sizeUpTo (show (c.index k : ℕ) + 1 ≤ b from hlt)
      omega
    exact hl.trans_le hr

private abbrev cutComposition (S : Finset (Fin (n - 1))) : Composition n :=
  ((compositionAsSetEquiv n).symm S).toComposition

private lemma mem_cut_boundaries (S : Finset (Fin (n - 1))) (j : Fin n) (hj : j.val + 1 < n) :
    j.succ ∈ (cutComposition S).boundaries ↔ (⟨j.val, by omega⟩ : Fin (n - 1)) ∈ S := by
  rw [cutComposition, CompositionAsSet.toComposition_boundaries]
  simp only [compositionAsSetEquiv, Equiv.coe_fn_symm_mk, Set.mem_toFinset, Set.mem_ofPred_eq,
    Fin.ext_iff, Fin.val_succ, Fin.val_zero, Fin.val_last, Nat.succ_ne_zero,
    ne_of_lt hj, false_or, Nat.add_right_cancel_iff]
  constructor
  · rintro ⟨i, hi, he⟩
    exact (show (⟨j.val, by omega⟩ : Fin (n - 1)) = i from Fin.ext he) ▸ hi
  · intro h
    exact ⟨_, h, rfl⟩

private lemma admissible_iff (S : Finset (Fin (n - 1))) (σ : Perm (Fin n)) :
    D[σ] ⊆ S ↔ ∀ (j : Fin n) (hj : j.val + 1 < n), j ∈ descentPositions σ →
      (cutComposition S).index j < (cutComposition S).index ⟨j.val + 1, hj⟩ := by
  simp_rw [index_lt_next_iff]
  constructor
  · intro h j hj hd
    apply (mem_cut_boundaries S j hj).2
    exact h (mem_preimage.mpr hd)
  · intro h i hi
    let j := i.castLE (Nat.sub_le n 1)
    have hj : j.val + 1 < n := by have := i.isLt; change i.val + 1 < n; omega
    exact (mem_cut_boundaries S j hj).1 (h j hj (mem_preimage.mp hi))

open MetaMathlibExt in
private lemma index_content (c : Composition n) :
    wittWordContent (List.ofFn c.index) = c.blocksFun := by
  funext i
  have h : (univ.filter (fun j => c.index j = i)) = univ.map (c.embedding i).toEmbedding := by
    ext j
    simp only [mem_filter_univ, mem_map, mem_univ, true_and]
    exact eq_comm.trans c.mem_range_embedding_iff'.symm
  simp [wittWordContent, h]

open MetaMathlibExt in
private noncomputable def admissibleEquivWords (S : Finset (Fin (n - 1))) :
    {σ : Perm (Fin n) // D[σ] ⊆ S} ≃ WordsOfContent (cutComposition S).blocksFun := by
  let c := cutComposition S
  -- At each value, record the block containing its preimage.
  let word (σ : Perm (Fin n)) := List.ofFn (c.index ∘ σ.symm)
  have hcontent (σ : Perm (Fin n)) : wittWordContent (word σ) = c.blocksFun := by
    refine Eq.trans ?_ (index_content c)
    exact funext ((ofFn_comp_perm σ.symm c.index).count_eq)
  let encode (p : {σ : Perm (Fin n) // D[σ] ⊆ S}) : WordsOfContent c.blocksFun :=
    ⟨word p.1, hcontent _⟩
  have decode_encode (p : {σ : Perm (Fin n) // D[σ] ⊆ S}) :
      Tuple.sort (c.index ∘ p.1.symm) = p.1 :=
    ((sortFiberEquivDescentLabeling p.1).symm
      ⟨c.index, index_monotone c, (admissible_iff S p.1).1 p.2⟩).2
  apply Equiv.ofBijective encode
  constructor
  · intro p q h
    have hw := List.ofFn_injective (congrArg Subtype.val h : word p.1 = word q.1)
    exact Subtype.ext <| (decode_encode p).symm.trans <|
      (congrArg Tuple.sort hw).trans (decode_encode q)
  · intro w
    have hlen : w.1.length = n := by rw [← sum_wittWordContent, w.2, c.sum_blocksFun]
    obtain ⟨f, hf⟩ : ∃ f : Fin n → Fin c.length, List.ofFn f = w.1 :=
      ⟨_, (List.ofFn_congr hlen w.1.get).symm.trans (List.ofFn_get _)⟩
    let σ := Tuple.sort f
    -- Sorting groups equal letters into the consecutive blocks of the composition.
    have hperm : (List.ofFn f).Perm (List.ofFn c.index) := by
      apply List.perm_iff_count.mpr
      intro i
      rw [hf]
      exact congrFun (w.2.trans (index_content c).symm) i
    have hsorted : f ∘ σ = c.index :=
      List.ofFn_injective (((σ.ofFn_comp_perm f).trans hperm).eq_of_pairwise'
        (Tuple.monotone_sort f).sortedLE_ofFn.pairwise (index_monotone c).sortedLE_ofFn.pairwise)
    have hadm := ((sortFiberEquivDescentLabeling σ) ⟨f, rfl⟩).property.2
    change ∀ j hj, j ∈ descentPositions σ → (f ∘ σ) j < (f ∘ σ) ⟨j.val + 1, hj⟩ at hadm
    rw [hsorted] at hadm
    refine ⟨⟨σ, (admissible_iff S σ).2 hadm⟩, Subtype.ext ?_⟩
    change List.ofFn (c.index ∘ σ.symm) = w.1
    simpa [← hsorted, Function.comp_def] using hf

/-- **Multinomial count for permitted descents.** Let $S$ select cuts after
$s_1 < \cdots < s_k$ entries in a permutation of $n$ letters, with $1\le s_i<n$
(the indices in $S$ are $s_i-1$). The number $\alpha_n(S)$ of permutations with no descents
outside those cuts is the multinomial coefficient for the successive block lengths
$s_1,s_2-s_1,\ldots,n-s_k$. If $S=\varnothing$, the count is $1$, including for the empty
permutation.

Source: Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Proposition 1.4.1,
equation (1.35), p. 38. -/
theorem descentSubsetCount_eq_multinomial (n : ℕ) (S : Finset (Fin (n - 1))) :
    descentSubsetCount n S =
      Nat.multinomial univ ((compositionAsSetEquiv n).symm S).toComposition.blocksFun := by
  classical
  rw [descentSubsetCount, ← Fintype.card_subtype,
    Fintype.card_congr (admissibleEquivWords S), MetaMathlibExt.card_wordsOfContent_eq_multinomial]

/-- **Inclusion–exclusion for an exact descent set.** Let $S$ be a subset of the adjacent
positions $j$ satisfying $0\le j$ and $j+1<n$ in a permutation of $n$ letters. Index $j$ denotes
the cut after $j+1$ entries.
The number $\beta_n(S)$ with descent set exactly $S$ is
$\sum_{T\subseteq S}(-1)^{|S\setminus T|}\alpha_n(T)$, where $\alpha_n(T)$ counts the
permutations whose descents are contained in $T$.

Source: Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., equation (1.34), p. 38,
and Example 2.2.4, p. 228. -/
theorem descentExactCount_eq_sum (n : ℕ) (S : Finset (Fin (n - 1))) :
    (descentExactCount n S : ℤ) =
      ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S \ T).card * descentSubsetCount n T := by
  classical
  have hz (U : Finset (Fin (n - 1))) :
      descentSubsetCount n U = ∑ T ∈ U.powerset, descentExactCount n T := by
    simpa only [descentSubsetCount, descentExactCount, mem_powerset] using
      (sum_card_fiberwise_eq_card_filter univ U.powerset (fun σ : Perm (Fin n) => D[σ])).symm
  have h := (MathlibExt.Order.IncidenceAlgebra.MoebiusInversion.moebius_inversion_iff
    (fun T => (descentExactCount n T : ℤ)) (fun T => (descentSubsetCount n T : ℤ))).mp
    (fun U => by rw [Iic_eq_powerset]; exact_mod_cast hz U) S
  rw [Iic_eq_powerset] at h
  refine h.trans (sum_congr rfl fun T hT => ?_)
  rw [MathlibExt.Order.IncidenceAlgebra.MoebiusInversion.mu_finset_of_subset (mem_powerset.mp hT),
    mul_comm]

end Equiv.Perm

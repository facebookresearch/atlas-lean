/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackRankRow
public import Domains.Biology.Phylogenetics.RobinsonFouldsStackParent
public import Domains.Biology.Phylogenetics.RobinsonFouldsRawRankRows
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackIndexedUnaryCopy
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackPaddedLookup
import Mathlib.Tactic.FinCases

/-!
# Load and check the original raw RF rank row

Fetch the rank and parent using physical indices. Resolve the raw parent with
its original default, then fetch that parent's rank and run the local test.
All row scratch is removed, so the same tables can be queried for each vertex.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **The eight long-lived fields of the rank scan.** They are the key table, vertex count,
root, current binary index, reusable fuel, parent table, current unary index and rank table.

Source: derived here. -/
def rawRankRowInputs : List (Fin 33) := [6, 11, 12, 18, 20, 21, 22, 32]

/-- **Place a fixed vector of distinct local stack indices.**

Source: derived here. -/
def rankKeyView {m : ℕ} (k : Fin 33 ↪ K) (positions : Fin m → Fin 33)
    (h : Function.Injective positions) : Fin m ↪ K := (⟨positions, h⟩ : Fin m ↪ Fin 33).trans k

/-- **Route the workspace for the raw parent lookup.**

Source: derived here. -/
def rawRankParentPeek (k : Fin 33 ↪ K) : Fin 6 ↪ K :=
  rankKeyView k ![21, 22, 19, 24, 25, 26] (by decide)

/-- **Route the workspace for the original out-of-range parent default.**

Source: derived here. -/
def rawRankParentResolve (k : Fin 33 ↪ K) : Fin 9 ↪ K :=
  rankKeyView k ![19, 11, 12, 1, 13, 14, 15, 16, 17] (by decide)

/-- **Route the resolved parent to the physically bounded index converter.**

Source: derived here. -/
def rawRankParentIndex (k : Fin 33 ↪ K) : Fin 7 ↪ K :=
  rankKeyView k ![1, 23, 20, 27, 28, 29, 30] (by decide)

/-- **Route the rank lookup for the current vertex.**

Source: derived here. -/
def rawRankThisDepth (k : Fin 33 ↪ K) : Fin 6 ↪ K :=
  rankKeyView k ![32, 22, 9, 24, 25, 26] (by decide)

/-- **Route the rank lookup for the parent.**

Source: derived here. -/
def rawRankParentDepth (k : Fin 33 ↪ K) : Fin 6 ↪ K :=
  rankKeyView k ![32, 23, 10, 24, 25, 26] (by decide)

/-- **The first eighteen stacks execute the local rank test.**

Source: derived here. -/
def rawRankTestStacks (k : Fin 33 ↪ K) : Fin 18 ↪ K where
  toFun i := k (Fin.castLE (by decide : 18 ≤ 33) i)
  inj' := fun _ _ h => Fin.ext (congrArg (fun j : Fin 33 => j.val) (k.injective h))

/-- **The loaded rank-row test.** The long-lived table, indices and fuel are preserved
and the Boolean result is returned in the finite control.

Source: derived here. -/
noncomputable def stackRawRankRow (k : Fin 33 ↪ K) : Program K Bool :=
  bind (copy (k 18) (k 0) (k 31)) fun _ =>
    bind (peekIndexedFrame (rawRankParentPeek k)) fun _ =>
      bind (resolveParentWord (rawRankParentResolve k)) fun _ =>
        bind (indexedUnaryCopy (rawRankParentIndex k)) fun _ =>
          bind (peekIndexedFrame (rawRankThisDepth k)) fun _ =>
            bind (peekIndexedFrame (rawRankParentDepth k)) fun _ =>
              bind (stackRankRow (rawRankTestStacks k)) fun passes =>
                bind (clear (k 9)) fun _ => bind (clear (k 10)) fun _ =>
                  bind (clear (k 23)) fun _ => pure passes


/-- **A common bit-length bound for loading and checking a rank row.**

Source: derived here. -/
def rawRankRowCost (B : ℕ) : ℕ :=
  let read := (B + 1) * (2 * B + 7) + 5 * B + 5
  let index := (B + 1) * (5 * B + 8) + 4 * B + 4
  let check := (6 * B + 1) * (48 * B + 11) + 180 * B + 60
  2 * B + 2 + (read + (14 * B + 16 + (index + (read + (read +
    (check + ((B + 1) + ((B + 1) + ((B + 1) + 1)))))))))

private theorem canonicalRankIndex_length_le {n : ℕ} (i : Fin n) :
    (encodeNat i.val).length ≤ n := by
  have h : n < 2 ^ n := by
    clear i
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  rw [BinaryNatEncoding.length_encodeNat, Nat.size_le]
  exact i.isLt.trans h

private theorem rankPeek_cost_le {L N B : ℕ} (hL : L ≤ B) (hN : N ≤ B) :
    3 * L + 2 * N + 5 + ((N + 1) * (2 * L + 7)) ≤ (B + 1) * (2 * B + 7) + 5 * B + 5 := by
  have hp := Nat.mul_le_mul (Nat.add_le_add_right hN 1) (show 2 * L + 7 ≤ 2 * B + 7 by omega)
  omega

open Classical in
/-- **Actual bounded run for a loaded raw rank row.** Validated padded tables are read using
physical indices, exactly reproducing the original defaults. The postcondition restores the
whole original store, so the outer row scan can reuse the inputs.

Source: derived here. -/
theorem stackRawRankRow_run (k : Fin 33 ↪ K) (S : Store K) (t : TreeCode)
    (root v : Fin t.1.length) (ranks parents : List ℕ) (rankRaw parentRaw : List Bool) (B : ℕ)
    (hRanks : bitDecode (α := List ℕ) rankRaw = some ranks)
    (hParents : bitDecode (α := List ℕ) parentRaw = some parents)
    (h6 : S (k 6) = bitEncode (t.2.map undirectedEdgeKey))
    (h11 : S (k 11) = encodeNat t.1.length) (h12 : S (k 12) = encodeNat root.val)
    (h18 : S (k 18) = encodeNat v.val) (h20 : (S (k 20)).length = t.1.length)
    (h21 : S (k 21) = parentRaw ++ List.replicate t.1.length false)
    (h22 : (S (k 22)).length = v.val)
    (h32 : S (k 32) = rankRaw ++ List.replicate t.1.length false)
    (he : ∀ i, i ∉ rawRankRowInputs → S (k i) = []) (hB : ∀ i, (S (k i)).length ≤ B) :
    Works (stackRawRankRow k) (rawRankRowCost B) S
      (some (decide (RawRankRow t root ranks parents v), S)) := by
  let p := audParent root parents v
  let readCost := (B + 1) * (2 * B + 7) + 5 * B + 5
  let idxCost := (B + 1) * (5 * B + 8) + 4 * B + 4
  let checkCost := (6 * B + 1) * (48 * B + 11) + 180 * B + 60
  let P := copy (k 18) (k 0) (k 31)
  let Q := peekIndexedFrame (rawRankParentPeek k)
  let R := resolveParentWord (rawRankParentResolve k)
  let I := indexedUnaryCopy (rawRankParentIndex k)
  let D := peekIndexedFrame (rawRankThisDepth k)
  let E := peekIndexedFrame (rawRankParentDepth k)
  let A := stackRankRow (rawRankTestStacks k)
  let F (passes : Bool) : Program K Bool :=
    bind (clear (k 9)) fun _ => bind (clear (k 10)) fun _ =>
      bind (clear (k 23)) fun _ => pure passes
  have hk {i j : Fin 33} : k i = k j ↔ i = j := k.injective.eq_iff
  let S₀ := update S (k 0) (S (k 18))
  have hS₀ {i : Fin 33} (hi : i ≠ 0) : S₀ (k i) = S (k i) :=
    update_of_ne (k.injective.ne hi) _ _
  have hP : Works P (2 * B + 2) S (some ((), S₀)) := by
    have h := copy_run (k 18) (k 0) (k 31) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) (k.injective.ne (by decide)) S (he 31 (by decide))
    rw [he 0 (by decide), List.append_nil] at h
    exact h.mono (by have hb := hB 18; omega)
  have huint : (S₀ (k 22)).length < t.1.length := by rw [hS₀ (by decide), h22]; exact v.isLt
  have hQP := peekPaddedNatTable_run (rawRankParentPeek k) S₀ parentRaw parents t.1.length
    hParents ((hS₀ (by decide)).trans h21) huint
    ((hS₀ (by decide)).trans (he 19 (by decide))) ((hS₀ (by decide)).trans (he 24 (by decide)))
    ((hS₀ (by decide)).trans (he 25 (by decide))) ((hS₀ (by decide)).trans (he 26 (by decide)))
  obtain ⟨parentBits, hParent, hParentLen, hQ⟩ := hQP
  let S₁ := update S₀ (k 19) parentBits
  have hS₁ {i : Fin 33} (hi : i ≠ 19) : S₁ (k i) = S₀ (k i) :=
    update_of_ne (k.injective.ne hi) _ _
  have hDecParent : decodeNat parentBits = parents.getD v.val 0 := by
    change decodeNat parentBits = parents.getD (S₀ (k 22)).length 0 at hParent
    rwa [hS₀ (by decide), h22] at hParent
  have hParentB : parentBits.length ≤ B := by
    change parentBits.length ≤ (S₀ (k 21)).length at hParentLen
    rw [hS₀ (by decide)] at hParentLen
    exact hParentLen.trans (hB 21)
  have hQ₀ : (S₀ (k 21)).length ≤ B := by rw [hS₀ (i := 21) (by decide)]; exact hB 21
  have hQ₁ : (S₀ (k 22)).length ≤ B := by rw [hS₀ (i := 22) (by decide)]; exact hB 22
  have hQ' : Works Q readCost S₀ (some ((), S₁)) := hQ.mono (rankPeek_cost_le hQ₀ hQ₁)
  have hResolveEmpty (i : Fin 33) (hn : i ≠ 19) (h0 : i ≠ 0) (he' : i ∉ rawRankRowInputs) :
      S₁ (k i) = [] := (hS₁ hn).trans ((hS₀ h0).trans (he i he'))
  have hRScratch (i : Fin 9) (hi : 3 ≤ i.val) : S₁ (rawRankParentResolve k i) = [] := by
    fin_cases i
    · exact ((by decide : ¬3 ≤ 0) hi).elim
    · exact ((by decide : ¬3 ≤ 1) hi).elim
    · exact ((by decide : ¬3 ≤ 2) hi).elim
    · exact hResolveEmpty 1 (by decide) (by decide) (by decide)
    · exact hResolveEmpty 13 (by decide) (by decide) (by decide)
    · exact hResolveEmpty 14 (by decide) (by decide) (by decide)
    · exact hResolveEmpty 15 (by decide) (by decide) (by decide)
    · exact hResolveEmpty 16 (by decide) (by decide) (by decide)
    · exact hResolveEmpty 17 (by decide) (by decide) (by decide)
  have hR := resolveParentWord_run (rawRankParentResolve k) S₁ root
    ((hS₁ (by decide)).trans ((hS₀ (by decide)).trans h11))
    ((hS₁ (by decide)).trans ((hS₀ (by decide)).trans h12)) hRScratch
  let S₂ := update S₀ (k 1) (encodeNat p.val)
  have hResolve : (if decodeNat (S₁ (k 19)) < t.1.length then decodeNat (S₁ (k 19))
      else root.val) = p.val := by
    rw [show S₁ (k 19) = parentBits from update_self _ _ _, hDecParent]
    exact resolvedParent_eq_audParent root v parents
  have hS₀tmp : S₀ (k 19) = [] := (hS₀ (by decide)).trans (he 19 (by decide))
  have hRS : setTwo S₁ (k 19) (k 1) [] (encodeNat p.val) = S₂ := by
    unfold S₁ S₂ setTwo
    rw [update_idem, ← hS₀tmp, update_eq_self]
  change Works R (7 * (S₁ (k 19)).length + 5 * (S₁ (k 11)).length + 2 * (S₁ (k 12)).length + 16)
    S₁ (some ((), setTwo S₁ (k 19) (k 1) []
      (encodeNat (if decodeNat (S₁ (k 19)) < t.1.length then decodeNat (S₁ (k 19))
      else root.val)))) at hR
  rw [hResolve, hRS] at hR
  have hR' : Works R (14 * B + 16) S₁ (some ((), S₂)) := by
    apply hR.mono
    rw [show S₁ (k 19) = parentBits from update_self _ _ _, hS₁ (i := 11) (by decide),
      hS₁ (i := 12) (by decide), hS₀ (i := 11) (by decide), hS₀ (i := 12) (by decide)]
    have h11B := hB 11
    have h12B := hB 12
    omega
  have hS₂ {i : Fin 33} (hi : i ≠ 1) : S₂ (k i) = S₀ (k i) :=
    update_of_ne (k.injective.ne hi) _ _
  have hS₂' {i : Fin 33} (hi : i ≠ 1) (hi' : i ≠ 0) : S₂ (k i) = S (k i) :=
    (hS₂ hi).trans (hS₀ hi')
  have hnB : t.1.length ≤ B := h20 ▸ hB 20
  have hI := indexedUnaryCopy_run (rawRankParentIndex k) S₂ p.val (update_self _ _ _)
    ((hS₂' (by decide) (by decide)).trans (he 27 (by decide)))
    ((hS₂' (by decide) (by decide)).trans (he 28 (by decide)))
    ((hS₂' (by decide) (by decide)).trans (he 29 (by decide)))
    ((hS₂' (by decide) (by decide)).trans (he 30 (by decide)))
  let S₃ := update S₂ (k 23) (List.replicate p.val true)
  have hpI : p.val ≤ (S₂ (k 20)).length := by
    rw [hS₂' (by decide) (by decide), h20]
    exact p.isLt.le
  have heI : S₂ (k 23) = [] := (hS₂' (by decide) (by decide)).trans (he 23 (by decide))
  have hIS : (S₂ (k 1)).length ≤ B := by
    rw [show S₂ (k 1) = encodeNat p.val from update_self _ _ _]
    exact (canonicalRankIndex_length_le p).trans hnB
  have hIS' : (S₂ (k 20)).length ≤ B := by rw [hS₂' (by decide) (by decide)]; exact hB 20
  have hI' : Works I idxCost S₂ (some ((), S₃)) := by
    change Works I (((S₂ (k 20)).length + 1) *
        (3 * (S₂ (k 1)).length + 2 * (S₂ (k 20)).length + 8) +
        3 * (S₂ (k 20)).length + (S₂ (k 1)).length + 4) S₂
      (if p.val ≤ (S₂ (k 20)).length then some ((), update S₂ (k 23)
        (List.replicate p.val true ++ S₂ (k 23))) else none) at hI
    rw [ite_eq_left hpI, heI, List.append_nil] at hI
    apply hI.mono
    have hm := Nat.mul_le_mul (Nat.add_le_add_right hIS' 1)
      (show 3 * (S₂ (k 1)).length + 2 * (S₂ (k 20)).length + 8 ≤ 5 * B + 8 by omega)
    dsimp only [idxCost]
    omega
  have hS₃ {i : Fin 33} (hi : i ≠ 23) : S₃ (k i) = S₂ (k i) :=
    update_of_ne (k.injective.ne hi) _ _
  have hS₃' {i : Fin 33} (hi : i ≠ 23) (hi' : i ≠ 1) (hi'' : i ≠ 0) : S₃ (k i) = S (k i) :=
    (hS₃ hi).trans (hS₂' hi' hi'')
  have hD0 : (S₃ (k 22)).length < t.1.length := by
    rw [hS₃' (by decide) (by decide) (by decide), h22]; exact v.isLt
  have hD := peekPaddedNatTable_run (rawRankThisDepth k) S₃ rankRaw ranks t.1.length hRanks
    ((hS₃' (by decide) (by decide) (by decide)).trans h32) hD0
    ((hS₃' (by decide) (by decide) (by decide)).trans (he 9 (by decide)))
    ((hS₃' (by decide) (by decide) (by decide)).trans (he 24 (by decide)))
    ((hS₃' (by decide) (by decide) (by decide)).trans (he 25 (by decide)))
    ((hS₃' (by decide) (by decide) (by decide)).trans (he 26 (by decide)))
  obtain ⟨depthBits, hDepth, hDepthLen, hD⟩ := hD
  let S₄ := update S₃ (k 9) depthBits
  have hS₄ {i : Fin 33} (hi : i ≠ 9) : S₄ (k i) = S₃ (k i) :=
    update_of_ne (k.injective.ne hi) _ _
  have hS₄' {i : Fin 33} (hi : i ≠ 9) (hi' : i ≠ 23) (hi'' : i ≠ 1) (hi''' : i ≠ 0) :
      S₄ (k i) = S (k i) := (hS₄ hi).trans (hS₃' hi' hi'' hi''')
  have hDb : (S₃ (k 32)).length ≤ B := by rw [hS₃' (by decide) (by decide) (by decide)]; exact hB 32
  have hDi : (S₃ (k 22)).length ≤ B := by rw [hS₃' (by decide) (by decide) (by decide)]; exact hB 22
  have hD' : Works D readCost S₃ (some ((), S₄)) := hD.mono (rankPeek_cost_le hDb hDi)
  have hE0 : (S₄ (k 23)).length = p.val := by
    rw [hS₄ (by decide), show S₃ (k 23) = List.replicate p.val true from update_self _ _ _,
      List.length_replicate]
  have hE := peekPaddedNatTable_run (rawRankParentDepth k) S₄ rankRaw ranks t.1.length hRanks
    ((hS₄' (by decide) (by decide) (by decide) (by decide)).trans h32) (hE0.symm ▸ p.isLt)
    ((hS₄' (by decide) (by decide) (by decide) (by decide)).trans (he 10 (by decide)))
    ((hS₄' (by decide) (by decide) (by decide) (by decide)).trans (he 24 (by decide)))
    ((hS₄' (by decide) (by decide) (by decide) (by decide)).trans (he 25 (by decide)))
    ((hS₄' (by decide) (by decide) (by decide) (by decide)).trans (he 26 (by decide)))
  obtain ⟨lowBits, hLow, hLowLen, hE⟩ := hE
  let S₅ := update S₄ (k 10) lowBits
  have hS₅ {i : Fin 33} (hi : i ≠ 10) : S₅ (k i) = S₄ (k i) :=
    update_of_ne (k.injective.ne hi) _ _
  have hS₅' {i : Fin 33} (ha : i ≠ 10) (hb : i ≠ 9) (hc : i ≠ 23) (hd : i ≠ 1)
      (hf : i ≠ 0) : S₅ (k i) = S (k i) := (hS₅ ha).trans (hS₄' hb hc hd hf)
  have hEb : (S₄ (k 32)).length ≤ B := by
    rw [hS₄' (by decide) (by decide) (by decide) (by decide)]
    exact hB 32
  have hEi : (S₄ (k 23)).length ≤ B := hE0 ▸ p.isLt.le.trans hnB
  have hE' : Works E readCost S₄ (some ((), S₅)) := hE.mono (rankPeek_cost_le hEb hEi)
  have hV₀ : S₅ (k 0) = encodeNat v.val := by
    simp only [S₅, S₄, S₃, S₂, S₀, update_of_ne (k.injective.ne (by decide : (0 : Fin 33) ≠ 10)),
      update_of_ne (k.injective.ne (by decide : (0 : Fin 33) ≠ 9)),
      update_of_ne (k.injective.ne (by decide : (0 : Fin 33) ≠ 23)),
      update_of_ne (k.injective.ne (by decide : (0 : Fin 33) ≠ 1)), update_self, h18]
  have hV₁ : S₅ (k 1) = encodeNat p.val := by
    simp only [S₅, S₄, S₃, S₂, update_of_ne (k.injective.ne (by decide : (1 : Fin 33) ≠ 10)),
      update_of_ne (k.injective.ne (by decide : (1 : Fin 33) ≠ 9)),
      update_of_ne (k.injective.ne (by decide : (1 : Fin 33) ≠ 23)), update_self]
  have hV₉ : S₅ (k 9) = depthBits := (hS₅ (by decide)).trans (update_self _ _ _)
  have hV₁₀ : S₅ (k 10) = lowBits := update_self _ _ _
  have hKeep (i : Fin 33) (hi : i ∈ rawRankRowInputs) : S₅ (k i) = S (k i) :=
    hS₅' (fun h => h ▸ hi |> (by decide : (10 : Fin 33) ∉ rawRankRowInputs))
      (fun h => h ▸ hi |> (by decide : (9 : Fin 33) ∉ rawRankRowInputs))
      (fun h => h ▸ hi |> (by decide : (23 : Fin 33) ∉ rawRankRowInputs))
      (fun h => h ▸ hi |> (by decide : (1 : Fin 33) ∉ rawRankRowInputs))
      (fun h => h ▸ hi |> (by decide : (0 : Fin 33) ∉ rawRankRowInputs))
  have hAScratch (i : Fin 18) (ha : i ≠ 0) (hb : i ≠ 1) (hc : i ≠ 6) (hd : i ≠ 9)
      (hf : i ≠ 10) (hg : i ≠ 11) (hh : i ≠ 12) : S₅ (rawRankTestStacks k i) = [] := by
    let j : Fin 33 := Fin.castLE (by decide : 18 ≤ 33) i
    have lift (x : Fin 18) (hx : i ≠ x) : j ≠ Fin.castLE (by decide : 18 ≤ 33) x :=
      fun h => hx (Fin.ext (congrArg (fun z : Fin 33 => z.val) h))
    have hhigh (x : Fin 33) (hx : 18 ≤ x.val) : j ≠ x := by
      intro heq
      have h := congrArg (fun z : Fin 33 => z.val) heq
      have hib := i.isLt
      change i.val = x.val at h
      omega
    have hne : j ∉ rawRankRowInputs := by
      simp only [rawRankRowInputs, List.mem_cons, List.not_mem_nil, or_false]
      exact fun h => h.elim (lift 6 hc) (fun h => h.elim (lift 11 hg) (fun h =>
        h.elim (lift 12 hh) (fun h => h.elim (hhigh 18 (by decide)) (fun h =>
          h.elim (hhigh 20 (by decide)) (fun h => h.elim (hhigh 21 (by decide)) (fun h =>
            h.elim (hhigh 22 (by decide)) (hhigh 32 (by decide))))))))
    exact (hS₅' (lift 10 hf) (lift 9 hd) (hhigh 23 (by decide)) (lift 1 hb) (lift 0 ha)).trans
      (he j hne)
  have hRank := stackRankRow_run (rawRankTestStacks k) S₅ t v p root hV₀ hV₁
    ((hKeep 6 (by decide)).trans h6) ((hKeep 11 (by decide)).trans h11)
    ((hKeep 12 (by decide)).trans h12) hAScratch
  let W := (S₅ (k 0)).length + (S₅ (k 1)).length + (S₅ (k 6)).length +
    (S₅ (k 9)).length + (S₅ (k 10)).length + (S₅ (k 11)).length
  let S₆ := setTwo S₅ (k 0) (k 1) [] []
  change Works A ((W + 1) * (8 * W + 11) + 30 * W + 60) S₅
    (some (decide (decodeNat (S₅ (k 9)) < t.1.length ∧
      (v = root ∨ ((graph t).Adj v p ∧ decodeNat (S₅ (k 10)) < decodeNat (S₅ (k 9))))),
      S₆)) at hRank
  have hde : decodeNat depthBits = ranks.getD v.val 0 := by
    change decodeNat depthBits = ranks.getD (S₃ (k 22)).length 0 at hDepth
    rwa [hS₃' (by decide) (by decide) (by decide), h22] at hDepth
  have hlo : decodeNat lowBits = ranks.getD p.val 0 := by
    change decodeNat lowBits = ranks.getD (S₄ (k 23)).length 0 at hLow
    rwa [hE0] at hLow
  rw [hV₉, hV₁₀, hde, hlo] at hRank
  have hDepthB : depthBits.length ≤ B := hDepthLen.trans hDb
  have hLowB : lowBits.length ≤ B := hLowLen.trans hEb
  have hW : W ≤ 6 * B := by
    have hv := hB 18
    rw [h18] at hv
    have hpB := (canonicalRankIndex_length_le p).trans hnB
    have h6B := hB 6
    have h11B := hB 11
    dsimp only [W]
    rw [hV₀, hV₁, hV₉, hV₁₀, hKeep 6 (by decide), hKeep 11 (by decide)]
    omega
  have hBool : decide (ranks.getD v.val 0 < t.1.length ∧
      (v = root ∨ ((graph t).Adj v p ∧ ranks.getD p.val 0 < ranks.getD v.val 0))) =
      decide (RawRankRow t root ranks parents v) := by
    unfold RawRankRow
    exact congrArg (@decide (ranks.getD v.val 0 < t.1.length ∧
      (v = root ∨ ((graph t).Adj v p ∧ ranks.getD p.val 0 < ranks.getD v.val 0))))
      (Subsingleton.elim _ _)
  rw [hBool] at hRank
  have hRank' : Works A checkCost S₅ (some (decide (RawRankRow t root ranks parents v), S₆)) := by
    apply hRank.mono
    dsimp only [checkCost]
    have hm := Nat.mul_le_mul (Nat.add_le_add_right hW 1)
      (show 8 * W + 11 ≤ 48 * B + 11 by omega)
    omega
  let S₇ := update S₆ (k 9) []
  let S₈ := update S₇ (k 10) []
  have hBack : update S₈ (k 23) [] = S := by
    funext j
    by_cases h0 : j = k 0
    · subst j; simp [S₈, S₇, S₆, setTwo, Function.update, hk, he 0 (by decide)]
    by_cases h1 : j = k 1
    · subst j; simp [S₈, S₇, S₆, setTwo, Function.update, hk, he 1 (by decide)]
    by_cases h9 : j = k 9
    · subst j; simp [S₈, S₇, Function.update, hk, he 9 (by decide)]
    by_cases h10 : j = k 10
    · subst j; simp [S₈, Function.update, hk, he 10 (by decide)]
    by_cases h23 : j = k 23
    · subst j; simp [he 23 (by decide)]
    simp only [S₈, S₇, S₆, S₅, S₄, S₃, S₂, S₀, setTwo, update_of_ne h0,
      update_of_ne h1, update_of_ne h9, update_of_ne h10, update_of_ne h23]
  have h9S : S₆ (k 9) = depthBits := by
    simp only [S₆, setTwo, update_of_ne (k.injective.ne (by decide : (9 : Fin 33) ≠ 1)),
      update_of_ne (k.injective.ne (by decide : (9 : Fin 33) ≠ 0)), hV₉]
  have h10S : S₇ (k 10) = lowBits := by
    simp only [S₇, S₆, setTwo, update_of_ne (k.injective.ne (by decide : (10 : Fin 33) ≠ 9)),
      update_of_ne (k.injective.ne (by decide : (10 : Fin 33) ≠ 1)),
      update_of_ne (k.injective.ne (by decide : (10 : Fin 33) ≠ 0)), hV₁₀]
  have h23S : S₈ (k 23) = List.replicate p.val true := by
    simp only [S₈, S₇, S₆, S₅, S₄, S₃, setTwo, update_self,
      update_of_ne (k.injective.ne (by decide : (23 : Fin 33) ≠ 10)),
      update_of_ne (k.injective.ne (by decide : (23 : Fin 33) ≠ 9)),
      update_of_ne (k.injective.ne (by decide : (23 : Fin 33) ≠ 1)),
      update_of_ne (k.injective.ne (by decide : (23 : Fin 33) ≠ 0))]
  have h9 := (clear_run (k 9) S₆).mono (show (S₆ (k 9)).length + 1 ≤ B + 1 by rw [h9S]; omega)
  have h10 := (clear_run (k 10) S₇).mono (show (S₇ (k 10)).length + 1 ≤ B + 1 by rw [h10S]; omega)
  have h23 := (clear_run (k 23) S₈).mono (show (S₈ (k 23)).length + 1 ≤ B + 1 by
    rw [h23S, List.length_replicate]; exact Nat.succ_le_succ (p.isLt.le.trans hnB))
  rw [hBack] at h23
  let pass := decide (RawRankRow t root ranks parents v)
  have hF : Works (F pass) ((B + 1) + ((B + 1) + ((B + 1) + 1))) S₆ (some (pass, S)) :=
    bind_some (q := fun _ : Unit => bind (clear (k 10)) fun _ =>
      bind (clear (k 23)) fun _ => pure pass) h9
        (bind_some (q := fun _ : Unit => bind (clear (k 23)) fun _ => pure pass) h10
          (bind_some (q := fun _ : Unit => pure pass) h23 (pure_run pass S)))
  let finish := bind A F
  let getLow := bind E fun _ => finish
  let getDepth := bind D fun _ => getLow
  let getIndex := bind I fun _ => getDepth
  let getParent := bind R fun _ => getIndex
  let getRawParent := bind Q fun _ => getParent
  exact bind_some (q := fun _ : Unit => getRawParent) hP
    (bind_some (q := fun _ : Unit => getParent) hQ'
      (bind_some (q := fun _ : Unit => getIndex) hR'
        (bind_some (q := fun _ : Unit => getDepth) hI'
          (bind_some (q := fun _ : Unit => getLow) hD'
            (bind_some (q := fun _ : Unit => finish) hE' (bind_some (q := F) hRank' hF))))))

end WantedExt.Biology.RobinsonFouldsMulTreesWanted

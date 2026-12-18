/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Reduction.ClosestFromDense
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Reduction.CompressionAdvice
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Reduction.CompressionArith
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Reduction.VerifierPoly
public import CSLibExt.Computability.Complexity.PolyAdviceKernels
public import CSLibExt.Computability.Complexity.CookLevin.Hardness

/-! # A polynomial kernel gives advice

An OR-composition of dense CNF-SAT into the closest permutation instances and a polynomial
kernel give short advice for the complement of any language of NP.
-/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.KernelToAdvice

open MetaMathlibExt MetaMathlibExt.ComplexityTheory BitstringEncoding

/-- The words coded by a list code, or none if the code is not valid. -/
def decodeWordsFn (w : List Bool) : List (List Bool) :=
  (bitDecode (α := List (List Bool)) w).getD []

/-- Membership of a word in a list of words. -/
def memFn (p : List Bool × List (List Bool)) : Bool := decide (p.1 ∈ p.2)

lemma decodeWordsFn_encode (l : List (List Bool)) : decodeWordsFn (bitEncode l) = l := by
  simp [decodeWordsFn, bitDecode_bitEncode]

lemma bitEncode_injective {α : Type} [BitstringEncoding α] {a b : α}
    (h : bitEncode a = bitEncode b) : a = b := by
  have := congrArg (bitDecode (α := α)) h
  rw [bitDecode_bitEncode, bitDecode_bitEncode] at this
  exact Option.some.inj this

lemma length_bitEncode_words (l : List (List Bool)) :
    (bitEncode l).length = (l.map fun y => 6 * y.length + 1).sum := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    have : bitEncode (y :: l) = delimit (bitEncode y) ++ bitEncode l := rfl
    rw [this, List.length_append, ih, DenseSAT.Converter.bitEncode_list y]
    simp [DenseSAT.Converter.encSnd, length_delimit]
    omega

lemma widthOf_le {xs : List (List Bool)} {m : ℕ} (h : ∀ x ∈ xs, x.length ≤ m) :
    OrCompose.widthOf xs ≤ m := by
  unfold OrCompose.widthOf
  have key : ∀ (l : List ℕ) (b : ℕ), b ≤ m → (∀ a ∈ l, a ≤ m) → l.foldl max b ≤ m := by
    intro l
    induction l with
    | nil => intro b hb _; simpa using hb
    | cons a l ih =>
      intro b hb hl
      exact ih _ (max_le hb (hl a (by simp))) (fun a' ha' => hl a' (by simp [ha']))
  exact key _ 0 (Nat.zero_le _) (by simpa using h)

lemma length_bitEncode_words_le {l : List (List Bool)} {D : ℕ} (h : ∀ y ∈ l, y.length ≤ D) :
    (bitEncode l).length ≤ l.length * (6 * D + 1) := by
  rw [length_bitEncode_words]
  have : ∀ (l : List (List Bool)), (∀ y ∈ l, y.length ≤ D) →
      (l.map fun y => 6 * y.length + 1).sum ≤ l.length * (6 * D + 1) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons y l ih =>
      intro hl
      have h1 := hl y (by simp)
      have h2 := ih (fun z hz => hl z (by simp [hz]))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      nlinarith
  exact this l h

open Cslib.Complexity.DenseSAT
open WantedExt.Biology.ComputationalBiology.KFlowDecompositionWanted

/-- **A polynomial kernel and a polynomial-time OR-composition give advice.** Given a kernel for
the closest decision of a metric and a polynomial-time map `inst` from lists of dense CNF
instances to closest instances, accepted exactly when one of the instances is satisfiable, with
radius bounded as in the OR-composition, every language of NP lies in coNP/poly. -/
theorem coNPPoly_of_compression
    (metric : Metric) (K : List Bool → Instance) (p : Polynomial ℕ) (hKp : IsPolyTime K)
    (hK : ∀ w, language metric .closest none w = accepts metric .closest none (K w) ∧
      (bitEncode (K w)).length ≤
        p.eval (((bitDecode (α := Instance) w).map Prod.snd).getD 0))
    (inst : List (List Bool) → Instance) (hinst : IsPolyTime inst)
    (hacc : ∀ xs, accepts metric .closest none (inst xs) = true ↔ ∃ x ∈ xs, SAT x)
    (hrad : ∀ xs, (inst xs).2 ≤ 4 * (Nat.size xs.length + OrCompose.widthOf xs) + 4)
    (hdec : IsPolyTime decodeWordsFn) (hmem : IsPolyTime memFn) :
    ∀ A : DecisionProblem, A ∈ Cslib.Complexity.NP → A ∈ coNPPoly := by
  classical
  intro A hA
  obtain ⟨f, hf, hAf⟩ := Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard A hA
  have hAf' : ∀ x, A x = true ↔ SAT (f x) := fun x => by
    rw [hAf x]; simp [Cslib.Complexity.DenseSAT.denseSatDec]
  -- the compression word
  set c : List (List Bool) → List Bool := fun xs => bitEncode (K (bitEncode (inst xs))) with hcdef
  have hbe : IsPolyTime (fun i : Instance => bitEncode i) := VerifierPoly.isPolyTime_bitEncode
  have hc : IsPolyTime c := ((hinst.comp hbe).comp hKp).comp hbe
  have hKacc : ∀ xs, accepts metric .closest none (K (bitEncode (inst xs))) = true ↔
      ∃ x ∈ xs, SAT x := by
    intro xs
    rw [← hacc xs, ← (hK (bitEncode (inst xs))).1, language_encode]
  have H1 : ∀ xs ys, c xs = c ys → ((∃ x ∈ xs, SAT x) ↔ (∃ y ∈ ys, SAT y)) := by
    intro xs ys h
    have := bitEncode_injective h
    rw [← hKacc, ← hKacc, this]
  obtain ⟨e, C, g, he1, he2⟩ := CompressionArith.exists_T p
  have H2 : ∀ m (xs : List (List Bool)), xs.length = 2 ^ e m → (∀ x ∈ xs, x.length = m) →
      (c xs).length ≤ p.eval (4 * (e m + 1 + m) + 4) := by
    intro m xs hl hx
    have h1 := (hK (bitEncode (inst xs))).2
    rw [bitDecode_bitEncode] at h1
    simp only [Option.map_some, Option.getD_some] at h1
    refine h1.trans (CompressionArith.eval_mono p ?_)
    have h2 := hrad xs
    have h3 : OrCompose.widthOf xs ≤ m := widthOf_le (fun x hx' => (hx x hx').le)
    rw [hl, Nat.size_pow] at h2
    omega
  choose Ys hYc hYl hYs hYcov using fun m =>
    CompressionAdvice.exists_advice (fun x => SAT x) c H1 (fun m => 2 ^ e m)
      (fun m => p.eval (4 * (e m + 1 + m) + 4)) (fun m => Nat.one_le_two_pow) he1 H2 m
  obtain ⟨qf, hqf⟩ := IsPolyTime.length_bound hf
  let M : ℕ → ℕ := fun n => qf.eval n
  let adviceSet : ℕ → Finset (List Bool) := fun n => (Finset.range (M n + 1)).biUnion Ys
  have hmemAdv : ∀ n y, y ∈ adviceSet n ↔ ∃ m ≤ M n, y ∈ Ys m := by
    intro n y
    simp only [adviceSet, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨m, hm, hy⟩; exact ⟨m, Nat.lt_succ_iff.mp hm, hy⟩
    · rintro ⟨m, hm, hy⟩; exact ⟨m, Nat.lt_succ_of_le hm, hy⟩
  let advice : ℕ → List Bool := fun n => bitEncode (adviceSet n).toList
  have hword : ∀ m y, y ∈ Ys m → y.length ≤ C * (m + 1) ^ g := by
    intro m y hy
    have h1 := hYl m y hy
    have h2 := he1 m
    have h3 := he2 m
    omega
  -- bounds
  have hadv : ∀ n, (advice n).length ≤
      (M n + 1) * (M n + 1) * (6 * (C * (M n + 1) ^ g) + 1) := by
    intro n
    have hl := length_bitEncode_words_le (D := C * (M n + 1) ^ g) (l := (adviceSet n).toList)
      (fun y hy => by
        obtain ⟨m, hm, hym⟩ := (hmemAdv n y).mp (Finset.mem_toList.mp hy)
        exact (hword m y hym).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hm) g)))
    have hcard : (adviceSet n).toList.length ≤ (M n + 1) * (M n + 1) := by
      rw [Finset.length_toList]
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ m ∈ Finset.range (M n + 1), (Ys m).card
          ≤ ∑ m ∈ Finset.range (M n + 1), (M n + 1) := by
            apply Finset.sum_le_sum
            intro m hm
            exact (hYc m).trans (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
        _ = (M n + 1) * (M n + 1) := by simp
    exact hl.trans (Nat.mul_le_mul_right _ hcard)
  have hPB1 : CompressionArith.PB fun n =>
      (M n + 1) * (M n + 1) * (6 * (C * (M n + 1) ^ g) + 1) := by
    have hq : CompressionArith.PB M := ⟨qf, fun n => le_rfl⟩
    have h1 : CompressionArith.PB fun n => M n + 1 := hq.add (CompressionArith.PB.const 1)
    exact (h1.mul h1).mul (((CompressionArith.PB.const 6).mul
      ((CompressionArith.PB.const C).mul (h1.pow g))).add (CompressionArith.PB.const 1))
  obtain ⟨Padv, hPadv⟩ := hPB1
  have hPB2 : CompressionArith.PB fun n => C * (M n + 1) ^ g * (6 * M n + 1) := by
    have hq : CompressionArith.PB M := ⟨qf, fun n => le_rfl⟩
    have h1 : CompressionArith.PB fun n => M n + 1 := hq.add (CompressionArith.PB.const 1)
    exact ((CompressionArith.PB.const C).mul (h1.pow g)).mul
      (((CompressionArith.PB.const 6).mul hq).add (CompressionArith.PB.const 1))
  obtain ⟨Qw, hQw⟩ := hPB2
  have hR := VerifierPoly.isPolyTime_verifier hf hdec hmem hc
  refine ⟨Padv, advice, fun n => (hadv n).trans (hPadv n), Qw,
    fun q => memFn (f q.1.1, decodeWordsFn q.2) && memFn (c (decodeWordsFn q.2),
      decodeWordsFn q.1.2), hR, fun x => ?_⟩
  have hRiff : ∀ w, (memFn (f x, decodeWordsFn w) && memFn (c (decodeWordsFn w),
      decodeWordsFn (advice x.length))) = true ↔
      f x ∈ decodeWordsFn w ∧ c (decodeWordsFn w) ∈ adviceSet x.length := by
    intro w
    simp only [Bool.and_eq_true, memFn, decide_eq_true_eq, advice, decodeWordsFn_encode,
      Finset.mem_toList]
  have hcompl : ((fun x => !A x) x = true) ↔ ¬ SAT (f x) := by
    rw [← hAf' x]; simp
  change (Aᶜ) x = true ↔ _
  have hcompl' : (Aᶜ) x = true ↔ ¬ SAT (f x) := by
    rw [← hAf' x]
    change (!A x) = true ↔ _
    simp
  rw [hcompl']
  constructor
  · intro hnS
    have hm : (f x).length ≤ M x.length := hqf x
    obtain ⟨y, hy, xs, hxl, hxm, hzx, hcy⟩ := hYcov (f x).length (f x) rfl hnS
    refine ⟨bitEncode xs, ?_, (hRiff (bitEncode xs)).mpr ⟨?_, ?_⟩⟩
    · have h1 := length_bitEncode_words_le (D := (f x).length) (l := xs) (fun z hz => (hxm z hz).le)
      refine h1.trans ?_
      rw [hxl]
      have h2 : 2 ^ e (f x).length ≤ C * ((f x).length + 1) ^ g := he2 _
      calc 2 ^ e (f x).length * (6 * (f x).length + 1)
          ≤ C * ((f x).length + 1) ^ g * (6 * (f x).length + 1) := Nat.mul_le_mul_right _ h2
        _ ≤ C * (M x.length + 1) ^ g * (6 * M x.length + 1) := by
            apply Nat.mul_le_mul
            · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hm) g)
            · omega
        _ ≤ Qw.eval x.length := hQw x.length
    · rw [decodeWordsFn_encode]; exact hzx
    · rw [decodeWordsFn_encode, hcy]
      exact (hmemAdv _ _).mpr ⟨(f x).length, hm, hy⟩
  · rintro ⟨w, _, hw⟩
    obtain ⟨hz, hy⟩ := (hRiff w).mp hw
    obtain ⟨m', _, hym⟩ := (hmemAdv _ _).mp hy
    exact hYs m' _ hym (decodeWordsFn w) rfl (f x) hz

end Cslib.Complexity.PermutationConsensus.KernelToAdvice

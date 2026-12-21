/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.PolyTimeLib
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reverse inclusion `PCP(O(log n), O(1)) ⊆ NP` and reduction closure of `PCP`

Two structural pillars of the PCP theorem proved over `MetaMathlibExt.ComplexityTheory` and
`Cslib.Complexity.Classes.PCP` using the polynomial-time combinator library `PolyTimeLib`:

* `pcp_subset_np`: every decision problem in `PCP(O(log n), O(1))` belongs to `NP`. The NP
  witness supplies the `q`-bit answer block for each of the `2 ^ (c * Nat.log 2 (n + 1))` random
  strings; the polynomial-time verifier evaluates `queries` and `decide` on every random string,
  checks pairwise consistency across all queried proof addresses, and checks the `2 / 3`
  acceptance count threshold.
* `pcp_of_polyManyOneRed`: `PCP(O(log n), O(1))` is closed under polynomial-time many-one
  reductions `Cslib.Complexity.PolyManyOneRed`.
-/

@[expose] public section

namespace Cslib.Complexity.PCPTheorem

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
  Cslib.Complexity Cslib.Complexity.Classes
  Cslib.Complexity.PolyTimeCore Cslib.Complexity.PolyTimeLib

/-! ### Slicing witnesses into fixed-size chunks and checking proof consistency -/

private def sliceStep (q : ℕ) (st : List Bool × List (List Bool)) (_ : List Bool) :
    List Bool × List (List Bool) :=
  (st.1.drop q, st.1.take q :: st.2)

private def sliceChunks (q : ℕ) (w : List Bool) (rands : List (List Bool)) : List (List Bool) :=
  (rands.foldl (sliceStep q) (w, [])).2.reverse

private theorem sliceChunks_spec (q : ℕ) (rands : List (List Bool)) :
    ∀ (w : List Bool) (acc : List (List Bool)),
      (rands.foldl (sliceStep q) (w, acc)).1 = w.drop (q * rands.length) ∧
      (rands.foldl (sliceStep q) (w, acc)).2.length = acc.length + rands.length := by
  induction rands with
  | nil => intro w acc; simp
  | cons _ t ih =>
      intro w acc
      simp only [List.foldl_cons, sliceStep, List.length_cons]
      obtain ⟨h1, h2⟩ := ih (w.drop q) (w.take q :: acc)
      refine ⟨?_, by simp only [List.length_cons] at h2; omega⟩
      rw [h1, List.drop_drop, Nat.mul_add, Nat.mul_one, Nat.add_comm]

private theorem sliceChunks_length (q : ℕ) (w : List Bool) (rands : List (List Bool)) :
    (sliceChunks q w rands).length = rands.length := by
  simp only [sliceChunks, List.length_reverse]
  have h := (sliceChunks_spec q rands w []).2
  simpa using h

private theorem sliceChunks_flatMap_eq (q : ℕ) (rands : List (List Bool))
    (f : List Bool → List Bool) (hf : ∀ r, (f r).length = q) :
    ∀ (tail : List Bool) (acc : List (List Bool)),
      (rands.foldl (sliceStep q) (rands.flatMap f ++ tail, acc)).2 =
        (rands.map f).reverse ++ acc := by
  induction rands with
  | nil => intro tail acc; simp
  | cons r t ih =>
      intro tail acc
      simp only [List.flatMap_cons, List.append_assoc, List.foldl_cons, sliceStep,
        List.map_cons, List.reverse_cons]
      have hlen : (f r).length = q := hf r
      rw [List.take_left' hlen, List.drop_left' hlen]
      simpa [List.append_assoc] using ih tail (f r :: acc)

private theorem isPolyTime_sliceChunks (q : ℕ) :
    IsPolyTime (fun p : List Bool × List (List Bool) => sliceChunks q p.1 p.2) := by
  have hstep : IsPolyTime (fun x : (List Bool × List (List Bool)) × List Bool =>
      sliceStep q x.1 x.2) :=
    isPolyTime_pair
      ((isPolyTime_pair (isPolyTime_const q) (isPolyTime_fst.comp isPolyTime_fst)).comp
        isPolyTime_drop)
      ((isPolyTime_pair
        ((isPolyTime_pair (isPolyTime_const q) (isPolyTime_fst.comp isPolyTime_fst)).comp
          isPolyTime_take)
        (isPolyTime_fst.comp isPolyTime_snd)).comp isPolyTime_cons)
  let B : Polynomial ℕ :=
    Polynomial.C 4 * Polynomial.X + Polynomial.C 2 + Polynomial.X * Polynomial.C (6 * q + 1)
  have hfold := isPolyTime_foldl_poly hstep B (fun ⟨w, acc⟩ rands i _ => by
    have hinv : ∀ (rs : List (List Bool)) (w0 : List Bool) (a0 : List (List Bool)),
        (rs.foldl (sliceStep q) (w0, a0)).1.length ≤ w0.length ∧
        (bitEncode (rs.foldl (sliceStep q) (w0, a0)).2).length ≤
          (bitEncode a0).length + rs.length * (6 * q + 1) := by
      intro rs
      induction rs with
      | nil => intro w0 a0; simp
      | cons _ t ih =>
          intro w0 a0
          simp only [List.foldl_cons, sliceStep, List.length_cons]
          obtain ⟨h1, h2⟩ := ih (w0.drop q) (w0.take q :: a0)
          refine ⟨h1.trans (by simp), ?_⟩
          have htake : (bitEncode (w0.take q)).length ≤ 3 * q := by
            rw [length_bitEncode_list_bool]
            have : (w0.take q).length ≤ q := by simp
            omega
          rw [length_bitEncode_cons] at h2
          rw [Nat.add_mul, Nat.one_mul]
          omega
    obtain ⟨hw_le, hacc_le⟩ := hinv (rands.take i) w acc
    rw [length_bitEncode_pair, length_bitEncode_list_bool]
    set N := (bitEncode ((w, acc), rands)).length
    have hN_eq : N = 2 * (2 * (3 * w.length) + 1 + (bitEncode acc).length) + 1 +
        (bitEncode rands).length := by
      simp only [N, length_bitEncode_pair, length_bitEncode_list_bool]
    have hlen_rands : (rands.take i).length ≤ N := by
      have h1 : (rands.take i).length ≤ rands.length := by simp
      have h2 := length_le_length_bitEncode_list rands
      omega
    have hmul : (rands.take i).length * (6 * q + 1) ≤ N * (6 * q + 1) :=
      Nat.mul_le_mul_right _ hlen_rands
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    set st := (rands.take i).foldl (sliceStep q) (w, acc)
    change 2 * (3 * st.1.length) + 1 + (bitEncode st.2).length ≤ _
    omega)
  have hprep : IsPolyTime (fun p : List Bool × List (List Bool) =>
      ((p.1, ([] : List (List Bool))), p.2)) :=
    isPolyTime_pair (isPolyTime_pair isPolyTime_fst (isPolyTime_const ([] : List (List Bool))))
      isPolyTime_snd
  exact ((hprep.comp hfold).comp isPolyTime_snd).comp isPolyTime_reverse

private def entriesConsistent (entries : List (ℕ × Bool)) : Bool :=
  entries.all fun e1 => entries.all fun e2 => !decide (e1.1 = e2.1) || decide (e1.2 = e2.2)

private theorem isPolyTime_entriesConsistent : IsPolyTime entriesConsistent := by
  have hinner : IsPolyTime (fun p : (ℕ × Bool) × (ℕ × Bool) =>
      !decide (p.1.1 = p.2.1) || decide (p.1.2 = p.2.2)) :=
    (isPolyTime_pair
      (((isPolyTime_pair (isPolyTime_fst.comp isPolyTime_fst)
        (isPolyTime_snd.comp isPolyTime_fst)).comp isPolyTime_beq).comp isPolyTime_not)
      ((isPolyTime_pair (isPolyTime_fst.comp isPolyTime_snd)
        (isPolyTime_snd.comp isPolyTime_snd)).comp isPolyTime_beq)).comp isPolyTime_or
  have h1 : IsPolyTime (fun p : List (ℕ × Bool) × (ℕ × Bool) =>
      p.1.all fun e2 => !decide (p.2.1 = e2.1) || decide (p.2.2 = e2.2)) :=
    (isPolyTime_pair isPolyTime_snd isPolyTime_fst).comp (isPolyTime_allWithEnv hinner)
  exact isPolyTime_dup.comp (isPolyTime_allWithEnv h1)

private theorem entriesConsistent_of_map_proof (entries : List (ℕ × Bool)) (proof : ℕ → Bool)
    (h : ∀ e ∈ entries, e.2 = proof e.1) : entriesConsistent entries = true := by
  simp only [entriesConsistent, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq]
  intro e1 he1 e2 he2
  by_cases heq : e1.1 = e2.1
  · right; rw [h e1 he1, h e2 he2, heq]
  · left; exact heq

private theorem exists_proof_of_entriesConsistent (entries : List (ℕ × Bool))
    (hc : entriesConsistent entries = true) :
    ∃ proof : ℕ → Bool, ∀ e ∈ entries, proof e.1 = e.2 := by
  refine ⟨fun idx => ((entries.find? (fun e => decide (e.1 = idx))).map Prod.snd).getD false,
    fun e he => ?_⟩
  simp only [entriesConsistent, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at hc
  cases hf : entries.find? (fun e' => decide (e'.1 = e.1)) with
  | none =>
      have hnone := List.find?_eq_none.mp hf e he
      simp at hnone
  | some e' =>
      have hmem : e' ∈ entries := List.mem_of_find?_eq_some hf
      have hpred : decide (e'.1 = e.1) = true :=
        List.find?_some (p := fun e' : ℕ × Bool => decide (e'.1 = e.1)) hf
      rw [decide_eq_true_eq] at hpred
      rcases hc e' hmem e he with hne | heq
      · exact absurd hpred hne
      · simp [hf, heq]

private theorem zip_map_eq_of_proof {qs : List ℕ} {ans : List Bool} {proof : ℕ → Bool}
    (hlen : ans.length = qs.length) (hagree : ∀ p ∈ qs.zip ans, proof p.1 = p.2) :
    qs.map proof = ans := by
  induction qs generalizing ans with
  | nil =>
      cases ans with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons q qs ih =>
      cases ans with
      | nil => simp at hlen
      | cons b ans =>
          simp only [List.map_cons, List.cons.injEq]
          refine ⟨hagree (q, b) (by simp), ih (by simpa using hlen) (fun p hp =>
            hagree p (by simp [hp]))⟩

/-! ### Counting bijection between `Fin m → Bool` and `allBitstrings m` -/

private theorem card_filter_allBitstrings_eq_ncard (m : ℕ) (P : List Bool → Bool) :
    ((allBitstrings m).filter P).length =
      Set.ncard {rand : Fin m → Bool | P (List.ofFn rand) = true} := by
  have hfin : Set.ncard {rand : Fin m → Bool | P (List.ofFn rand) = true} =
      (Finset.univ.filter fun rand : Fin m → Bool => P (List.ofFn rand) = true).card := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1; ext rand; simp
  rw [hfin]
  have hnodup : ((allBitstrings m).filter P).Nodup := (nodup_allBitstrings m).filter P
  rw [← List.toFinset_card_of_nodup hnodup]
  symm
  refine Finset.card_bij (fun rand _ => List.ofFn rand) (fun rand hrand => ?_)
    (fun r1 _ r2 _ h => ?_) (fun l hl => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrand
    simp only [List.mem_toFinset, List.mem_filter, mem_allBitstrings]
    exact ⟨List.length_ofFn, hrand⟩
  · exact List.ofFn_injective h
  · simp only [List.mem_toFinset, List.mem_filter, mem_allBitstrings] at hl
    obtain ⟨hlen, hP⟩ := hl
    refine ⟨fun i => l.get (i.cast hlen.symm), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hof : List.ofFn (fun i : Fin m => l.get (i.cast hlen.symm)) = l := by
        apply List.ext_getElem (by simp [hlen])
        intro i hi1 hi2
        simp
      rw [hof]; exact hP
    · apply List.ext_getElem (by simp [hlen])
      intro i hi1 hi2
      simp

/-! ### Direction 1: `PCP(O(log n), O(1)) ⊆ NP` -/

/-- **Every decision problem in `PCP(O(log n), O(1))` belongs to `NP`.** -/
public theorem pcp_subset_np :
    {L : DecisionProblem | ∃ c q, L ∈ PCP (fun n => c * Nat.log 2 (n + 1)) (fun _ => q)} ⊆ NP := by
  rintro L ⟨c, q, queries, dec, hq_pt, hd_pt, hq_len, h_spec⟩
  let randsOf (x : List Bool) : List (List Bool) :=
    allBitstrings (c * Nat.log 2 (x.length + 1))
  let evalRec (x : List Bool) (rc : List Bool × List Bool) : List ℕ × List Bool × Bool :=
    let qs := queries (x, rc.1)
    let ans := rc.2.take qs.length
    (qs, ans, dec (x, rc.1, ans))
  let verifier (p : List Bool × List Bool) : Bool :=
    let rands := randsOf p.1
    let chunks := sliceChunks q p.2 rands
    let recs := (rands.zip chunks).map (evalRec p.1)
    let lenOk := recs.all fun rec => decide (rec.2.1.length = rec.1.length)
    let entries := recs.flatMap fun rec => rec.1.zip rec.2.1
    let acc := (recs.filter fun rec => rec.2.2).length
    lenOk && entriesConsistent entries && decide (2 * rands.length ≤ 3 * acc)
  have hrands_pt : IsPolyTime randsOf := isPolyTime_allBitstrings_log c
  have hchunks_pt : IsPolyTime (fun p : List Bool × List Bool => sliceChunks q p.2 (randsOf p.1)) :=
    (isPolyTime_pair isPolyTime_snd (isPolyTime_fst.comp hrands_pt)).comp
      (isPolyTime_sliceChunks q)
  have heval_pt : IsPolyTime (fun p : List Bool × (List Bool × List Bool) => evalRec p.1 p.2) := by
    have hqs : IsPolyTime (fun p : List Bool × (List Bool × List Bool) => queries (p.1, p.2.1)) :=
      (isPolyTime_pair isPolyTime_fst (isPolyTime_snd.comp isPolyTime_fst)).comp hq_pt
    have hans : IsPolyTime (fun p : List Bool × (List Bool × List Bool) =>
        p.2.2.take (queries (p.1, p.2.1)).length) :=
      (isPolyTime_pair (hqs.comp isPolyTime_length) (isPolyTime_snd.comp isPolyTime_snd)).comp
        isPolyTime_take
    have hok : IsPolyTime (fun p : List Bool × (List Bool × List Bool) =>
        dec (p.1, p.2.1, p.2.2.take (queries (p.1, p.2.1)).length)) :=
      (isPolyTime_pair isPolyTime_fst
        (isPolyTime_pair (isPolyTime_snd.comp isPolyTime_fst) hans)).comp hd_pt
    exact isPolyTime_pair hqs (isPolyTime_pair hans hok)
  have hrecs_pt : IsPolyTime (fun p : List Bool × List Bool =>
      ((randsOf p.1).zip (sliceChunks q p.2 (randsOf p.1))).map (evalRec p.1)) :=
    (isPolyTime_pair isPolyTime_fst
      ((isPolyTime_pair (isPolyTime_fst.comp hrands_pt) hchunks_pt).comp isPolyTime_zip)).comp
      (isPolyTime_mapWithEnv heval_pt)
  have hlenOk_pt : IsPolyTime (fun recs : List (List ℕ × List Bool × Bool) =>
      recs.all fun rec => decide (rec.2.1.length = rec.1.length)) :=
    (isPolyTime_pair (isPolyTime_const false) isPolyTime_id).comp
      (isPolyTime_allWithEnv
        ((isPolyTime_pair (((isPolyTime_snd.comp isPolyTime_snd).comp isPolyTime_fst).comp
          isPolyTime_length) ((isPolyTime_snd.comp isPolyTime_fst).comp isPolyTime_length)).comp
          isPolyTime_beq))
  have hentries_pt : IsPolyTime (fun recs : List (List ℕ × List Bool × Bool) =>
      recs.flatMap fun rec => rec.1.zip rec.2.1) :=
    (isPolyTime_pair (isPolyTime_const false) isPolyTime_id).comp
      (isPolyTime_flatMapWithEnv
        ((isPolyTime_pair (isPolyTime_snd.comp isPolyTime_fst)
          ((isPolyTime_snd.comp isPolyTime_snd).comp isPolyTime_fst)).comp isPolyTime_zip))
  have hacc_pt : IsPolyTime (fun recs : List (List ℕ × List Bool × Bool) =>
      (recs.filter fun rec => rec.2.2).length) :=
    ((isPolyTime_pair (isPolyTime_const false) isPolyTime_id).comp
      (isPolyTime_filterWithEnv ((isPolyTime_snd.comp isPolyTime_snd).comp isPolyTime_snd))).comp
      isPolyTime_length
  have hv_pt : IsPolyTime verifier :=
    (isPolyTime_pair
      ((isPolyTime_pair (hrecs_pt.comp hlenOk_pt)
        ((hrecs_pt.comp hentries_pt).comp isPolyTime_entriesConsistent)).comp isPolyTime_and)
      ((isPolyTime_pair
        ((isPolyTime_pair (isPolyTime_const (2 : ℕ))
          ((isPolyTime_fst.comp hrands_pt).comp isPolyTime_length)).comp isPolyTime_natMul)
        ((isPolyTime_pair (isPolyTime_const (3 : ℕ)) (hrecs_pt.comp hacc_pt)).comp
          isPolyTime_natMul)).comp isPolyTime_natLe)).comp isPolyTime_and
  refine ⟨Polynomial.C q * (Polynomial.X + 1) ^ c, verifier, hv_pt, fun x => ?_⟩
  set m := c * Nat.log 2 (x.length + 1)
  have hpow_le : 2 ^ m ≤ (x.length + 1) ^ c := by
    have hlog : 2 ^ Nat.log 2 (x.length + 1) ≤ x.length + 1 := Nat.pow_log_le_self 2 (by omega)
    calc 2 ^ m = (2 ^ Nat.log 2 (x.length + 1)) ^ c := by
            simp only [m]; rw [Nat.mul_comm, Nat.pow_mul]
      _ ≤ (x.length + 1) ^ c := Nat.pow_le_pow_left hlog c
  constructor
  · intro hx
    obtain ⟨proof, hcard⟩ := (h_spec x).1 hx
    let chunkOf (r : List Bool) : List Bool :=
      let ans := (queries (x, r)).map proof
      ans ++ List.replicate (q - ans.length) false
    have hchunk_len : ∀ r, (chunkOf r).length = q := fun r => by
      simp only [chunkOf, List.length_append, List.length_map, List.length_replicate]
      have hql : (queries (x, r)).length ≤ q := hq_len x r
      omega
    let w : List Bool := (randsOf x).flatMap chunkOf
    refine ⟨w, ?_, ?_⟩
    · have hw_len : w.length = (randsOf x).length * q := by
        have hfl : ∀ rs : List (List Bool), (rs.flatMap chunkOf).length = rs.length * q := by
          intro rs
          induction rs with
          | nil => simp
          | cons r t ih =>
            simp only [List.flatMap_cons, List.length_append, hchunk_len r, ih, List.length_cons]
            ring
        exact hfl (randsOf x)
      rw [hw_len, show (randsOf x).length = 2 ^ m from length_allBitstrings m]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one]
      have := Nat.mul_le_mul_left q hpow_le
      linarith
    · have hchunks_eq : sliceChunks q w (randsOf x) = (randsOf x).map chunkOf := by
        simp only [sliceChunks, w]
        have h := sliceChunks_flatMap_eq q (randsOf x) chunkOf hchunk_len [] []
        simp only [List.append_nil] at h
        rw [h, List.reverse_reverse]
      have hzip_eq : (randsOf x).zip (sliceChunks q w (randsOf x)) =
          (randsOf x).map fun r => (r, chunkOf r) := by
        rw [hchunks_eq]
        induction randsOf x with
        | nil => rfl
        | cons r t ih => simp [ih]
      have hrecs_eq : ((randsOf x).zip (sliceChunks q w (randsOf x))).map (evalRec x) =
          (randsOf x).map fun r =>
            (queries (x, r), (queries (x, r)).map proof,
              dec (x, r, (queries (x, r)).map proof)) := by
        rw [hzip_eq, List.map_map]
        refine List.map_congr_left fun r _ => ?_
        simp only [Function.comp_apply, evalRec, chunkOf]
        have htake : ((queries (x, r)).map proof ++
            List.replicate (q - ((queries (x, r)).map proof).length) false).take
              (queries (x, r)).length = (queries (x, r)).map proof := by
          simp [List.length_map]
        rw [htake]
      simp only [verifier, hrecs_eq, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [List.all_eq_true, List.mem_map, decide_eq_true_eq]
        rintro _ ⟨r, _, rfl⟩
        simp
      · refine entriesConsistent_of_map_proof _ proof fun e he => ?_
        rw [List.mem_flatMap] at he
        obtain ⟨rec, hrec, hzip_mem⟩ := he
        rw [List.mem_map] at hrec
        obtain ⟨r, _, rfl⟩ := hrec
        have hmem_zip : ∀ (l : List ℕ) (p : ℕ × Bool),
            p ∈ l.zip (l.map proof) → p.2 = proof p.1 := by
          intro l
          induction l with
          | nil => intro p hp; simp at hp
          | cons a t ih =>
            intro p hp
            simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
            rcases hp with rfl | ht
            · rfl
            · exact ih p ht
        exact hmem_zip (queries (x, r)) e hzip_mem
      · have hfilt : ((((randsOf x).map fun r =>
            (queries (x, r), (queries (x, r)).map proof,
              dec (x, r, (queries (x, r)).map proof))).filter fun rec => rec.2.2)).length =
            ((allBitstrings m).filter fun r => dec (x, r, (queries (x, r)).map proof)).length := by
          rw [List.filter_map, List.length_map]
          rfl
        rw [hfilt, card_filter_allBitstrings_eq_ncard,
          show (randsOf x).length = 2 ^ m from length_allBitstrings m]
        exact hcard
  · rintro ⟨w, _, hv⟩
    by_contra hx
    have hx_false : L x = false := Bool.eq_false_iff.mpr hx
    simp only [verifier, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨hlenOk, hcons⟩, hcnt⟩ := hv
    set recs := ((randsOf x).zip (sliceChunks q w (randsOf x))).map (evalRec x)
    obtain ⟨proof, hproof⟩ := exists_proof_of_entriesConsistent
      (recs.flatMap fun rec => rec.1.zip rec.2.1) hcons
    have hsound := (h_spec x).2 hx_false proof
    have hrecs_match : recs = (randsOf x).map fun r =>
        (queries (x, r), (queries (x, r)).map proof, dec (x, r, (queries (x, r)).map proof)) := by
      have hlen_zip : (sliceChunks q w (randsOf x)).length = (randsOf x).length :=
        sliceChunks_length q w (randsOf x)
      have hagree : ∀ rc ∈ (randsOf x).zip (sliceChunks q w (randsOf x)),
          evalRec x rc = (queries (x, rc.1), (queries (x, rc.1)).map proof,
            dec (x, rc.1, (queries (x, rc.1)).map proof)) := by
        intro rc hrc
        have hmem_rec : evalRec x rc ∈ recs := List.mem_map_of_mem hrc
        simp only [List.all_eq_true, decide_eq_true_eq] at hlenOk
        have hlen_eq : (evalRec x rc).2.1.length = (evalRec x rc).1.length := hlenOk _ hmem_rec
        have hans_eq : (evalRec x rc).1.map proof = (evalRec x rc).2.1 :=
          zip_map_eq_of_proof hlen_eq
            (fun p hp => hproof p (List.mem_flatMap.mpr ⟨_, hmem_rec, hp⟩))
        simp only [evalRec] at hans_eq ⊢
        rw [← hans_eq]
      have hmap_fst : ((randsOf x).zip (sliceChunks q w (randsOf x))).map Prod.fst = randsOf x :=
        List.map_fst_zip (by omega)
      calc recs = ((randsOf x).zip (sliceChunks q w (randsOf x))).map fun rc =>
              (queries (x, rc.1), (queries (x, rc.1)).map proof,
                dec (x, rc.1, (queries (x, rc.1)).map proof)) :=
            List.map_congr_left hagree
        _ = (((randsOf x).zip (sliceChunks q w (randsOf x))).map Prod.fst).map fun r =>
              (queries (x, r), (queries (x, r)).map proof,
                dec (x, r, (queries (x, r)).map proof)) := by rw [List.map_map]; rfl
        _ = _ := by rw [hmap_fst]
    have hfilt : (recs.filter fun rec => rec.2.2).length =
        ((allBitstrings m).filter fun r => dec (x, r, (queries (x, r)).map proof)).length := by
      rw [hrecs_match, List.filter_map, List.length_map]
      rfl
    rw [hfilt, card_filter_allBitstrings_eq_ncard,
      show (randsOf x).length = 2 ^ m from length_allBitstrings m] at hcnt
    have hsound' : 3 * Set.ncard {rand : Fin m → Bool |
        dec (x, List.ofFn rand, (queries (x, List.ofFn rand)).map proof) = true} ≤ 2 ^ m := hsound
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    omega

/-! ### Closure of `PCP(O(log n), O(1))` under polynomial-time many-one reductions -/

private theorem exists_log_poly_linear_bound (P : Polynomial ℕ) :
    ∃ K : ℕ, ∀ n : ℕ, 1 ≤ n → Nat.log 2 (P.eval (3 * n) + 1) ≤ K * Nat.log 2 (n + 1) := by
  -- For any polynomial `P`, `P.eval (3 * n) + 1 ≤ A * (n + 1) ^ d` for `n ≥ 1`.
  have hpoly : ∃ A d : ℕ, 1 ≤ A ∧ ∀ n : ℕ, P.eval (3 * n) + 1 ≤ A * (n + 1) ^ d := by
    induction P using Polynomial.induction_on' with
    | add p q ihp ihq =>
        obtain ⟨A1, d1, hA1, hp⟩ := ihp
        obtain ⟨A2, d2, hA2, hq⟩ := ihq
        refine ⟨A1 + A2, max d1 d2, by omega, fun n => ?_⟩
        rw [Polynomial.eval_add]
        have h1 := hp n
        have h2 := hq n
        have hp1 : (n + 1) ^ d1 ≤ (n + 1) ^ max d1 d2 :=
          Nat.pow_le_pow_right (by omega) (le_max_left _ _)
        have hp2 : (n + 1) ^ d2 ≤ (n + 1) ^ max d1 d2 :=
          Nat.pow_le_pow_right (by omega) (le_max_right _ _)
        have hm1 : A1 * (n + 1) ^ d1 ≤ A1 * (n + 1) ^ max d1 d2 := Nat.mul_le_mul_left A1 hp1
        have hm2 : A2 * (n + 1) ^ d2 ≤ A2 * (n + 1) ^ max d1 d2 := Nat.mul_le_mul_left A2 hp2
        rw [Nat.add_mul]
        omega
    | monomial k a =>
        refine ⟨(a + 1) * 3 ^ k, k, Nat.succ_le_of_lt (by positivity), fun n => ?_⟩
        rw [Polynomial.eval_monomial]
        have h1 : (3 * n) ^ k ≤ 3 ^ k * (n + 1) ^ k := by
          rw [Nat.mul_pow]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k)
        have h2 : a * (3 * n) ^ k ≤ a * (3 ^ k * (n + 1) ^ k) := Nat.mul_le_mul_left a h1
        have h3 : 1 ≤ 3 ^ k * (n + 1) ^ k := Nat.succ_le_of_lt (by positivity)
        nlinarith
  obtain ⟨A, d, _, hAd⟩ := hpoly
  refine ⟨A.size + 2 * d, fun n hn => ?_⟩
  have hlog_pos : 1 ≤ Nat.log 2 (n + 1) := by
    have : 2 ^ 1 ≤ n + 1 := by omega
    exact Nat.le_log_of_pow_le (by omega) this
  have hlt_n : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) := Nat.lt_pow_succ_log_self (by omega) (n + 1)
  have hle_n : n + 1 ≤ 2 ^ (2 * Nat.log 2 (n + 1)) := by
    have h2 : Nat.log 2 (n + 1) + 1 ≤ 2 * Nat.log 2 (n + 1) := by omega
    exact hlt_n.le.trans (Nat.pow_le_pow_right (by omega) h2)
  have hA_lt : A < 2 ^ A.size := Nat.lt_size_self A
  have hA_le : A ≤ 2 ^ (A.size * Nat.log 2 (n + 1)) :=
    hA_lt.le.trans (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right A.size hlog_pos))
  have hbound : P.eval (3 * n) + 1 < 2 ^ ((A.size + 2 * d) * Nat.log 2 (n + 1) + 1) := by
    have hpow_d : (n + 1) ^ d ≤ 2 ^ (2 * d * Nat.log 2 (n + 1)) := by
      calc (n + 1) ^ d ≤ (2 ^ (2 * Nat.log 2 (n + 1))) ^ d := Nat.pow_le_pow_left hle_n d
        _ = 2 ^ (2 * d * Nat.log 2 (n + 1)) := by rw [← Nat.pow_mul]; congr 1; ring
    have hprod : A * (n + 1) ^ d ≤ 2 ^ ((A.size + 2 * d) * Nat.log 2 (n + 1)) := by
      calc A * (n + 1) ^ d
          ≤ 2 ^ (A.size * Nat.log 2 (n + 1)) * 2 ^ (2 * d * Nat.log 2 (n + 1)) :=
            Nat.mul_le_mul hA_le hpow_d
        _ = 2 ^ ((A.size + 2 * d) * Nat.log 2 (n + 1)) := by
            rw [← Nat.pow_add]; congr 1; ring
    have hstep := (hAd n).trans hprod
    have hpow_lt : 2 ^ ((A.size + 2 * d) * Nat.log 2 (n + 1)) <
        2 ^ ((A.size + 2 * d) * Nat.log 2 (n + 1) + 1) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hbound)

private theorem ncard_prefix_eq_mul_pow {r r' : ℕ} (hle : r' ≤ r) (P : List Bool → Bool) :
    Set.ncard {rand : Fin r → Bool | P ((List.ofFn rand).take r') = true} =
      2 ^ (r - r') * Set.ncard {rand' : Fin r' → Bool | P (List.ofFn rand') = true} := by
  have hcard1 : Set.ncard {rand : Fin r → Bool | P ((List.ofFn rand).take r') = true} =
      (Finset.univ.filter fun rand : Fin r → Bool =>
        P ((List.ofFn rand).take r') = true).card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext; simp
  have hcard2 : Set.ncard {rand' : Fin r' → Bool | P (List.ofFn rand') = true} =
      (Finset.univ.filter fun rand' : Fin r' → Bool =>
        P (List.ofFn rand') = true).card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext; simp
  rw [hcard1, hcard2]
  let S2 : Finset (Fin r' → Bool) :=
    Finset.univ.filter fun rand' : Fin r' → Bool => P (List.ofFn rand') = true
  have hprod : (Finset.univ (α := Fin (r - r') → Bool) ×ˢ S2).card =
      2 ^ (r - r') * S2.card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  rw [← hprod]
  let splitFn : (Fin r → Bool) → (Fin (r - r') → Bool) × (Fin r' → Bool) := fun rand =>
    (fun j => rand ⟨r' + j.val, by omega⟩, fun i => rand ⟨i.val, by omega⟩)
  have htake : ∀ rand : Fin r → Bool,
      (List.ofFn rand).take r' = List.ofFn (fun i : Fin r' => rand ⟨i.val, by omega⟩) := by
    intro rand
    apply List.ext_getElem (by simp [hle])
    intro i hi1 hi2
    simp
  refine Finset.card_bij (fun rand _ => splitFn rand) (fun rand hrand => ?_)
    (fun a _ b _ hab => ?_) (fun p hp => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, htake] at hrand
    simp only [Finset.mem_product, Finset.mem_univ, true_and, S2, Finset.mem_filter, splitFn]
    exact hrand
  · funext k
    by_cases hk : k.val < r'
    · have h := congrFun (congrArg Prod.snd hab) ⟨k.val, hk⟩
      simpa [splitFn] using h
    · have h := congrFun (congrArg Prod.fst hab) ⟨k.val - r', by omega⟩
      have heq : r' + (k.val - r') = k.val := by omega
      simpa [splitFn, heq] using h
  · rcases p with ⟨suf, pre⟩
    simp only [Finset.mem_product, Finset.mem_univ, true_and, S2, Finset.mem_filter] at hp
    let rand : Fin r → Bool := fun k =>
      if h : k.val < r' then pre ⟨k.val, h⟩ else suf ⟨k.val - r', by omega⟩
    refine ⟨rand, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, htake]
      have hpre : (fun i : Fin r' => rand ⟨i.val, by omega⟩) = pre := by
        funext i; simp [rand, i.isLt]
      rw [hpre]; exact hp
    · apply Prod.ext
      · funext j
        have hnot : ¬ r' + j.val < r' := by omega
        simp [splitFn, rand, hnot]
      · funext i
        simp [splitFn, rand, i.isLt]

/-- **`PCP(O(log n), O(1))` is closed under polynomial-time many-one reductions.** -/
public theorem pcp_of_polyManyOneRed {L₁ L₂ : DecisionProblem} {c₀ q : ℕ}
    (hred : PolyManyOneRed L₁ L₂)
    (hL₂ : L₂ ∈ PCP (fun n => c₀ * Nat.log 2 (n + 1)) (fun _ => q)) :
    ∃ c, L₁ ∈ PCP (fun n => c * Nat.log 2 (n + 1)) (fun _ => q) := by
  obtain ⟨red, hred_pt, hred_eq⟩ := hred
  obtain ⟨queries, dec, hq_pt, hd_pt, hq_len, h_spec⟩ := hL₂
  obtain ⟨P, hP⟩ := isPolyTime_length_bound hred_pt
  obtain ⟨K, hK⟩ := exists_log_poly_linear_bound P
  refine ⟨c₀ * K, ?_⟩
  let rLen (x : List Bool) : ℕ := c₀ * Nat.log 2 ((red x).length + 1)
  let queries' (p : List Bool × List Bool) : List ℕ :=
    if p.1.isEmpty then [] else queries (red p.1, p.2.take (rLen p.1))
  let dec' (p : List Bool × List Bool × List Bool) : Bool :=
    if p.1.isEmpty then L₁ [] else dec (red p.1, p.2.1.take (rLen p.1), p.2.2)
  have hrLen_pt : IsPolyTime rLen :=
    (isPolyTime_pair (isPolyTime_const c₀)
      (((isPolyTime_pair (hred_pt.comp isPolyTime_length) (isPolyTime_const (1 : ℕ))).comp
        isPolyTime_natAdd).comp isPolyTime_natLog2)).comp isPolyTime_natMul
  have hq'_pt : IsPolyTime queries' :=
    isPolyTime_ite
      (isPolyTime_fst.comp isPolyTime_isEmpty)
      (isPolyTime_const ([] : List ℕ))
      ((isPolyTime_pair (isPolyTime_fst.comp hred_pt)
        ((isPolyTime_pair (isPolyTime_fst.comp hrLen_pt) isPolyTime_snd).comp
          isPolyTime_take)).comp hq_pt)
  have hd'_pt : IsPolyTime dec' :=
    isPolyTime_ite
      (isPolyTime_fst.comp isPolyTime_isEmpty)
      (isPolyTime_const (L₁ []))
      ((isPolyTime_pair (isPolyTime_fst.comp hred_pt)
        (isPolyTime_pair
          ((isPolyTime_pair (isPolyTime_fst.comp hrLen_pt)
            (isPolyTime_snd.comp isPolyTime_fst)).comp isPolyTime_take)
          (isPolyTime_snd.comp isPolyTime_snd))).comp hd_pt)
  refine ⟨queries', dec', hq'_pt, hd'_pt, ?_, ?_⟩
  · intro x rand
    simp only [queries']
    cases x.isEmpty <;> simp [hq_len]
  · intro x
    cases x with
    | nil =>
        have hzero : c₀ * K * Nat.log 2 (([]: List Bool).length + 1) = 0 := by simp
        constructor
        · intro htrue
          refine ⟨fun _ => false, ?_⟩
          dsimp only
          have huniv : {rand : Fin (c₀ * K * Nat.log 2 (([]: List Bool).length + 1)) → Bool |
              dec' ([], List.ofFn rand, (queries' ([], List.ofFn rand)).map fun _ => false) =
                true} = Set.univ := by
            ext rand; simp [dec', htrue]
          rw [huniv, Set.ncard_univ, Nat.card_fun, Nat.card_eq_fintype_card,
            Nat.card_eq_fintype_card, Fintype.card_bool, Fintype.card_fin, hzero]
          simp
        · intro hfalse proof
          dsimp only
          have hempty : {rand : Fin (c₀ * K * Nat.log 2 (([]: List Bool).length + 1)) → Bool |
              dec' ([], List.ofFn rand, (queries' ([], List.ofFn rand)).map proof) = true} = ∅ := by
            ext rand; simp [dec', hfalse]
          rw [hempty, Set.ncard_empty]
          exact Nat.zero_le _
    | cons b xs =>
        have hlen_red : (red (b :: xs)).length ≤ P.eval (3 * (b :: xs).length) := by
          have h1 := hP (b :: xs)
          rw [length_bitEncode_list_bool, length_bitEncode_list_bool] at h1
          omega
        have hlog_le : Nat.log 2 ((red (b :: xs)).length + 1) ≤
            K * Nat.log 2 ((b :: xs).length + 1) :=
          (Nat.log_mono_right (by omega)).trans (hK (b :: xs).length (by simp))
        have hr_le : rLen (b :: xs) ≤ c₀ * K * Nat.log 2 ((b :: xs).length + 1) := by
          simp only [rLen, Nat.mul_assoc]
          exact Nat.mul_le_mul_left c₀ hlog_le
        have hpow_split : 2 ^ (c₀ * K * Nat.log 2 ((b :: xs).length + 1)) =
            2 ^ (c₀ * K * Nat.log 2 ((b :: xs).length + 1) - rLen (b :: xs)) *
              2 ^ (rLen (b :: xs)) := by
          rw [← Nat.pow_add, Nat.sub_add_cancel hr_le]
        constructor
        · intro htrue
          have h2 : L₂ (red (b :: xs)) = true := by rw [← hred_eq]; exact htrue
          obtain ⟨proof, hcard⟩ := (h_spec (red (b :: xs))).1 h2
          refine ⟨proof, ?_⟩
          have hset : {rand : Fin (c₀ * K * Nat.log 2 ((b :: xs).length + 1)) → Bool |
              dec' (b :: xs, List.ofFn rand, (queries' (b :: xs, List.ofFn rand)).map proof) =
                true} =
              {rand : Fin (c₀ * K * Nat.log 2 ((b :: xs).length + 1)) → Bool |
                dec (red (b :: xs), (List.ofFn rand).take (rLen (b :: xs)),
                  (queries (red (b :: xs), (List.ofFn rand).take (rLen (b :: xs)))).map proof) =
                  true} := by
            ext rand; simp [dec', queries']
          rw [hset, ncard_prefix_eq_mul_pow hr_le
            (fun r => dec (red (b :: xs), r, (queries (red (b :: xs), r)).map proof)), hpow_split]
          have hmul := Nat.mul_le_mul_left
            (2 ^ (c₀ * K * Nat.log 2 ((b :: xs).length + 1) - rLen (b :: xs))) hcard
          linarith
        · intro hfalse proof
          have h2 : L₂ (red (b :: xs)) = false := by rw [← hred_eq]; exact hfalse
          have hcard := (h_spec (red (b :: xs))).2 h2 proof
          have hset : {rand : Fin (c₀ * K * Nat.log 2 ((b :: xs).length + 1)) → Bool |
              dec' (b :: xs, List.ofFn rand, (queries' (b :: xs, List.ofFn rand)).map proof) =
                true} =
              {rand : Fin (c₀ * K * Nat.log 2 ((b :: xs).length + 1)) → Bool |
                dec (red (b :: xs), (List.ofFn rand).take (rLen (b :: xs)),
                  (queries (red (b :: xs), (List.ofFn rand).take (rLen (b :: xs)))).map proof) =
                  true} := by
            ext rand; simp [dec', queries']
          rw [hset, ncard_prefix_eq_mul_pow hr_le
            (fun r => dec (red (b :: xs), r, (queries (red (b :: xs), r)).map proof)), hpow_split]
          have hmul := Nat.mul_le_mul_left
            (2 ^ (c₀ * K * Nat.log 2 ((b :: xs).length + 1) - rLen (b :: xs))) hcard
          linarith

end Cslib.Complexity.PCPTheorem

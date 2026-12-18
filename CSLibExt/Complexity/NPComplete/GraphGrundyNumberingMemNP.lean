/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.GraphGrundyNumberingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# GRAPH GRUNDY NUMBERING belongs to NP

A certificate for an instance `(n, A)` lists, for each arc `(u, v)` of `A` in order, the record
`(u, v, a, b)` of that arc with the values `a = f(u)` and `b = f(v)` of a Grundy numbering `f`.
The check `check i R` asks that the instance is well formed, that the records name the arcs of
`A` in order and give equal values to equal vertices, and that each record `(u, v, a, b)` has
`a ≠ b` and satisfies the following:

* `a = 0`, or some record with tail `u` has head value `a - 1`;
* `a ≤ b`, `b = 0`, or some record with tail `u` has head value `b - 1`;
* `b = 0`, or `v` is the tail of some record.

Going down from `a - 1`, the first two conditions give every value below `a` to an out-neighbour
of `u`, and `a ≠ b` keeps `a` off the out-neighbours; the third condition gives the value `0` to
every vertex without out-arcs, and a vertex on no arc gets `0` as well. Vertices are only
compared, never enumerated, so the certificate stays short when `n` is large, and a value is at
most the number of arcs.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  Grundy numbering, and a well-formed instance with a Grundy numbering passes the certificate of
  that numbering, which has at most `14 (|x| + 1)²` bits on an encoding `x`
  (`length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`). The arcs, with both
  numerals normalized, are pairwise distinct by the frame-multiplicity check
  `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck`, and a head value `t - 1` is
  recognized by adding one to its normalized numeral with a finite-state scan. `checkRaw_eq`
  relates the raw check to `check`.
* `graphGrundyNumbering_mem_NP`: GRAPH GRUNDY NUMBERING belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphGrundyNumbering

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyScan polyPair)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- A record `(u, v, a, b)`: an arc `u → v`, the value `a` at its tail and the value `b` at its
head. -/
private abbrev ArcRecord := ℕ × ℕ × ℕ × ℕ

/-- The certificate: one record per arc. -/
private abbrev Certificate := List ArcRecord

/-- An arc has both ends below `n` and is no loop. -/
private def arcOk (n : ℕ) (e : ℕ × ℕ) : Bool :=
  decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2)

/-- The record `r` names the arc `e`. -/
private def sameArc (e : ℕ × ℕ) (r : ArcRecord) : Bool :=
  decide (e.1 = r.1) && decide (e.2 = r.2.1)

/-- Two records give equal values to equal vertices. -/
private def consistent (r s : ArcRecord) : Bool :=
  (!decide (r.1 = s.1) || decide (r.2.2.1 = s.2.2.1)) &&
    (!decide (r.1 = s.2.1) || decide (r.2.2.1 = s.2.2.2)) &&
    (!decide (r.2.1 = s.2.1) || decide (r.2.2.2 = s.2.2.2))

/-- `t = 0`, or some record with tail `u` has head value `t - 1`. -/
private def hasPred (R : Certificate) (u t : ℕ) : Bool :=
  decide (t = 0) || R.any fun s => decide (s.1 = u) && decide (s.2.2.2 + 1 = t)

/-- The conditions on one record `(u, v, a, b)`. -/
private def recordOk (R : Certificate) (r : ArcRecord) : Bool :=
  !decide (r.2.2.1 = r.2.2.2) && hasPred R r.1 r.2.2.1 &&
    (decide (r.2.2.1 ≤ r.2.2.2) || hasPred R r.1 r.2.2.2) &&
    (decide (r.2.2.2 = 0) || R.any fun s => decide (s.1 = r.2.1))

/-- The check of a certificate against a decoded instance. -/
private def check (i : GraphGrundyNumberingInstance) (R : Certificate) : Bool :=
  i.2.all (arcOk i.1) && decide i.2.Nodup &&
    (decide (i.2.length = R.length) && (i.2.zip R).all fun p => sameArc p.1 p.2) &&
    R.all (fun r => R.all (consistent r)) && R.all (recordOk R)

private theorem consistent_iff (r s : ArcRecord) :
    consistent r s = true ↔ (r.1 = s.1 → r.2.2.1 = s.2.2.1) ∧
      (r.1 = s.2.1 → r.2.2.1 = s.2.2.2) ∧ (r.2.1 = s.2.1 → r.2.2.2 = s.2.2.2) := by
  simp only [consistent, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, imp_iff_not_or, and_assoc]

private theorem hasPred_iff (R : Certificate) (u t : ℕ) :
    hasPred R u t = true ↔ t = 0 ∨ ∃ s ∈ R, s.1 = u ∧ s.2.2.2 + 1 = t := by
  simp only [hasPred, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true]

private theorem recordOk_iff (R : Certificate) (r : ArcRecord) :
    recordOk R r = true ↔ r.2.2.1 ≠ r.2.2.2 ∧ hasPred R r.1 r.2.2.1 = true ∧
      (r.2.2.1 ≤ r.2.2.2 ∨ hasPred R r.1 r.2.2.2 = true) ∧
      (r.2.2.2 = 0 ∨ ∃ s ∈ R, s.1 = r.2.1) := by
  simp only [recordOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, List.any_eq_true, and_assoc]

/-- The records name the arcs in order. -/
private theorem eq_map_of_zip :
    ∀ (A : List (ℕ × ℕ)) (R : Certificate), A.length = R.length →
      (∀ p ∈ A.zip R, sameArc p.1 p.2 = true) → A = R.map fun r => (r.1, r.2.1)
  | [], [], _, _ => rfl
  | e :: A, r :: R, hl, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at h
    have he := h.1
    simp only [sameArc, Bool.and_eq_true, decide_eq_true_eq] at he
    simp only [List.map_cons, eq_map_of_zip A R hl h.2]
    exact congrArg (· :: _) (Prod.ext he.1 he.2)

/-- The value of a vertex `x`: the tail value of the first record with tail `x`, else the head
value of the first record with head `x`, else `0`. -/
private def value (R : Certificate) (x : ℕ) : ℕ :=
  match R.find? (fun r => decide (r.1 = x)) with
  | some r => r.2.2.1
  | none =>
    match R.find? (fun r => decide (r.2.1 = x)) with
    | some r => r.2.2.2
    | none => 0

private theorem value_tail {R : Certificate}
    (hc : ∀ r ∈ R, ∀ s ∈ R, consistent r s = true) {r : ArcRecord} (hr : r ∈ R) :
    value R r.1 = r.2.2.1 := by
  cases h : R.find? (fun s => decide (s.1 = r.1)) with
  | none => exact absurd (List.find?_eq_none.mp h r hr) (by simp)
  | some s =>
    have hs := List.mem_of_find?_eq_some h
    have he : s.1 = r.1 := by simpa using List.find?_some h
    simp only [value, h]
    exact ((consistent_iff s r).mp (hc s hs r hr)).1 he

private theorem value_head {R : Certificate}
    (hc : ∀ r ∈ R, ∀ s ∈ R, consistent r s = true) {r : ArcRecord} (hr : r ∈ R) :
    value R r.2.1 = r.2.2.2 := by
  cases h : R.find? (fun s => decide (s.1 = r.2.1)) with
  | some s =>
    have hs := List.mem_of_find?_eq_some h
    have he : s.1 = r.2.1 := by simpa using List.find?_some h
    simp only [value, h]
    exact ((consistent_iff s r).mp (hc s hs r hr)).2.1 he
  | none =>
    cases h' : R.find? (fun s => decide (s.2.1 = r.2.1)) with
    | none => exact absurd (List.find?_eq_none.mp h' r hr) (by simp)
    | some s =>
      have hs := List.mem_of_find?_eq_some h'
      have he : s.2.1 = r.2.1 := by simpa using List.find?_some h'
      simp only [value, h, h']
      exact ((consistent_iff s r).mp (hc s hs r hr)).2.2 he

/-- A vertex that is the tail of no record has the value `0`. -/
private theorem value_eq_zero {R : Certificate} (hok : ∀ r ∈ R, recordOk R r = true) {x : ℕ}
    (hx : ∀ r ∈ R, r.1 ≠ x) : value R x = 0 := by
  have h : R.find? (fun s => decide (s.1 = x)) = none :=
    List.find?_eq_none.mpr fun r hr => by simpa using hx r hr
  cases h' : R.find? (fun s => decide (s.2.1 = x)) with
  | none => simp only [value, h, h']
  | some s =>
    have hs := List.mem_of_find?_eq_some h'
    have he : s.2.1 = x := by simpa using List.find?_some h'
    simp only [value, h, h']
    rcases ((recordOk_iff R s).mp (hok s hs)).2.2.2 with h0 | ⟨t, ht, hte⟩
    · exact h0
    · exact absurd (hte.trans he) (hx t ht)

/-- Every value below the tail value of a record with tail `u` is the head value of a record
with tail `u`. -/
private theorem exists_head_value {R : Certificate}
    (hc : ∀ r ∈ R, ∀ s ∈ R, consistent r s = true) (hok : ∀ r ∈ R, recordOk R r = true)
    {r : ArcRecord} (hr : r ∈ R) : ∀ k < r.2.2.1, ∃ s ∈ R, s.1 = r.1 ∧ s.2.2.2 = k := by
  have key : ∀ j k, k + j + 1 = r.2.2.1 → ∃ s ∈ R, s.1 = r.1 ∧ s.2.2.2 = k := by
    intro j
    induction j with
    | zero =>
      intro k hk
      rcases (hasPred_iff R _ _).mp ((recordOk_iff R r).mp (hok r hr)).2.1 with
        h0 | ⟨s, hs, h1, h2⟩
      · omega
      · exact ⟨s, hs, h1, by omega⟩
    | succ j ih =>
      intro k hk
      obtain ⟨s, hs, h1, h2⟩ := ih (k + 1) (by omega)
      have hsa : s.2.2.1 = r.2.2.1 := by
        rw [← value_tail hc hs, ← value_tail hc hr, h1]
      rcases ((recordOk_iff R s).mp (hok s hs)).2.2.1 with hle | hp
      · omega
      · rcases (hasPred_iff R _ _).mp hp with h0 | ⟨s', hs', h1', h2'⟩
        · omega
        · exact ⟨s', hs', h1'.trans h1, by omega⟩
  intro k hk
  exact key (r.2.2.1 - k - 1) k (by omega)

/-- **Soundness.** A passing certificate gives a well-formed instance with a Grundy
numbering. -/
private theorem check_sound {i : GraphGrundyNumberingInstance} {R : Certificate}
    (h : check i R = true) : WellFormed i ∧ GraphGrundyNumberingFeasible i := by
  obtain ⟨n, A⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨harcs, hnd⟩, hlen, hsame⟩, hc⟩, hok⟩ := h
  have hA := eq_map_of_zip A R hlen hsame
  have harc : ∀ e ∈ A, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
    intro e he
    have := harcs e he
    simp only [arcOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hrec : ∀ r ∈ R, (r.1, r.2.1) ∈ A := fun r hr => hA ▸ List.mem_map_of_mem hr
  refine ⟨⟨hnd, harc⟩, fun v => value R v, fun v => ⟨?_, fun k hk => ?_⟩⟩
  · rintro ⟨u, hu, hvu⟩
    change ((v : ℕ), (u : ℕ)) ∈ A at hu
    rw [hA] at hu
    obtain ⟨r, hr, hre⟩ := List.mem_map.mp hu
    simp only [Prod.mk.injEq] at hre
    apply ((recordOk_iff R r).mp (hok r hr)).1
    rw [← value_tail hc hr, ← value_head hc hr, hre.1, hre.2]
    exact hvu.symm
  · by_contra hlt
    rw [not_le] at hlt
    by_cases hv : ∃ r ∈ R, r.1 = v
    · obtain ⟨r, hr, hrv⟩ := hv
      simp only [← hrv, value_tail hc hr] at hlt
      obtain ⟨s, hs, hs1, hs2⟩ := exists_head_value hc hok hr k hlt
      have hsA := hrec s hs
      refine hk ⟨⟨s.2.1, (harc _ hsA).2.1⟩, ?_, ?_⟩
      · change ((v : ℕ), s.2.1) ∈ A
        rw [← hrv, ← hs1]
        exact hsA
      · change value R s.2.1 = k
        rw [value_head hc hs, hs2]
    · push Not at hv
      simp only [value_eq_zero hok hv] at hlt
      omega

/-- The records of the arcs of `A` for the values `g`. -/
private def certificateOf (A : List (ℕ × ℕ)) (g : ℕ → ℕ) : Certificate :=
  A.map fun e => (e.1, e.2, g e.1, g e.2)

/-- A function on `Fin n`, extended by `0`. -/
private def extend {n : ℕ} (f : Fin n → ℕ) (x : ℕ) : ℕ :=
  if h : x < n then f ⟨x, h⟩ else 0

private theorem extend_fin {n : ℕ} (f : Fin n → ℕ) (v : Fin n) : extend f v = f v := by
  simp [extend]

/-- Every value below that of a vertex `u` is the value of an out-neighbour of `u`. -/
private theorem lt_image {n : ℕ} {G : Digraph (Fin n)} {f : Fin n → ℕ} {u : Fin n}
    (h : IsLeast (f '' {w | G.Adj u w})ᶜ (f u)) {k : ℕ} (hk : k < f u) :
    ∃ w, G.Adj u w ∧ f w = k := by
  by_contra hne
  have := h.2 (show k ∈ (f '' {w | G.Adj u w})ᶜ from fun ⟨w, hw, he⟩ => hne ⟨w, hw, he⟩)
  omega

/-- **Completeness.** A well-formed instance with a Grundy numbering passes the certificate of
that numbering. -/
private theorem check_complete {i : GraphGrundyNumberingInstance} (hw : WellFormed i)
    {f : Fin i.1 → ℕ} (hf : ∀ v, IsLeast (f '' {u | (Graph i).Adj v u})ᶜ (f v)) :
    check i (certificateOf i.2 (extend f)) = true := by
  obtain ⟨n, A⟩ := i
  obtain ⟨hnd, harc⟩ := hw
  dsimp only at hf hnd harc ⊢
  have hmem : ∀ e ∈ A, (e.1, e.2, extend f e.1, extend f e.2) ∈ certificateOf A (extend f) :=
    fun e he => List.mem_map_of_mem (f := fun e => (e.1, e.2, extend f e.1, extend f e.2)) he
  -- the out-neighbours of a vertex give every value below its own
  have hlow : ∀ e ∈ A, ∀ k < extend f e.1,
      ∃ s ∈ certificateOf A (extend f), s.1 = e.1 ∧ s.2.2.2 = k := by
    intro e he k hk
    have h1 := (harc e he).1
    rw [show extend f e.1 = f ⟨e.1, h1⟩ by simp [extend, h1]] at hk
    obtain ⟨w, hw, rfl⟩ := lt_image (hf ⟨e.1, h1⟩) hk
    exact ⟨_, hmem (e.1, w) hw, rfl, extend_fin f w⟩
  have hpred : ∀ e ∈ A, ∀ t ≤ extend f e.1,
      hasPred (certificateOf A (extend f)) e.1 t = true := by
    intro e he t hle
    rw [hasPred_iff]
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · exact Or.inl h0
    · obtain ⟨s, hs, h1, h2⟩ := hlow e he (t - 1) (by omega)
      exact Or.inr ⟨s, hs, h1, by omega⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨fun e he => ?_, hnd⟩, ?_, ?_⟩, ?_⟩, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := harc e he
    simp [arcOk, h1, h2, h3]
  · simp [certificateOf]
  · intro p hp
    have hz : A.zip (certificateOf A (extend f)) =
        A.map fun e => (e, (e.1, e.2, extend f e.1, extend f e.2)) := by
      simpa [certificateOf] using
        List.zip_map' (f := id) (g := fun e => (e.1, e.2, extend f e.1, extend f e.2)) (l := A)
    rw [hz] at hp
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hp
    simp [sameArc]
  · intro r hr s hs
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hr
    obtain ⟨e', -, rfl⟩ := List.mem_map.mp hs
    rw [consistent_iff]
    exact ⟨fun h => by simp only at h ⊢; rw [h], fun h => by simp only at h ⊢; rw [h],
      fun h => by simp only at h ⊢; rw [h]⟩
  · intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    obtain ⟨h1, h2, -⟩ := harc e he
    have hu : extend f e.1 = f ⟨e.1, h1⟩ := by simp [extend, h1]
    have hv : extend f e.2 = f ⟨e.2, h2⟩ := by simp [extend, h2]
    rw [recordOk_iff]
    dsimp only
    refine ⟨?_, hpred e he _ le_rfl, ?_, ?_⟩
    · intro heq
      apply (hf ⟨e.1, h1⟩).1
      exact ⟨⟨e.2, h2⟩, (show ((e.1, e.2) : ℕ × ℕ) ∈ A from he), by rw [← hu, ← hv, heq]⟩
    · by_cases hle : extend f e.1 ≤ extend f e.2
      · exact Or.inl hle
      · exact Or.inr (hpred e he _ (by omega))
    · by_cases hout : ∃ e' ∈ A, e'.1 = e.2
      · obtain ⟨e', he', he'1⟩ := hout
        exact Or.inr ⟨_, hmem e' he', he'1⟩
      · push Not at hout
        refine Or.inl ?_
        rw [hv]
        by_contra hne
        obtain ⟨w, hw, -⟩ := lt_image (hf ⟨e.2, h2⟩) (Nat.pos_of_ne_zero hne)
        exact hout _ hw rfl

/-! ### The certificate is short -/

/-- The value of a vertex is at most the number of arcs. -/
private theorem le_length {n : ℕ} {A : List (ℕ × ℕ)} {f : Fin n → ℕ}
    (hf : ∀ v, IsLeast (f '' {u | (Graph (n, A)).Adj v u})ᶜ (f v)) (v : Fin n) :
    f v ≤ A.length := by
  classical
  have hsub : Finset.range (f v) ⊆ (A.map fun e => extend f e.2).toFinset := by
    intro k hk
    obtain ⟨w, hw, rfl⟩ := lt_image (hf v) (Finset.mem_range.mp hk)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨((v : ℕ), (w : ℕ)), hw, extend_fin f w⟩)
  have h := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
  simpa using h

private theorem length_record_le (r : ArcRecord) (M : ℕ) (h₁ : r.1.size ≤ M)
    (h₂ : r.2.1.size ≤ M) (h₃ : r.2.2.1.size ≤ M) (h₄ : r.2.2.2.size ≤ M) :
    (bitEncode r).length ≤ 7 * M + 3 := by
  change (delimit (encodeNat r.1) ++ (delimit (encodeNat r.2.1) ++
    (delimit (encodeNat r.2.2.1) ++ encodeNat r.2.2.2))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  omega

private theorem length_encode_records_le (R : Certificate) (M : ℕ)
    (h : ∀ r ∈ R, r.1.size ≤ M ∧ r.2.1.size ≤ M ∧ r.2.2.1.size ≤ M ∧ r.2.2.2.size ≤ M) :
    (bitEncode R).length ≤ R.length * (14 * M + 7) := by
  induction R with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons r R ih =>
    have hr := h r (by simp)
    have hR := ih fun s hs => h s (by simp [hs])
    have hl := length_record_le r M hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
    change (delimit (bitEncode r) ++ bitEncode R).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

/-- **The certificate is short.** The certificate of a Grundy numbering of a well-formed instance
is at most `14 (|x| + 1)²` bits long on an encoding `x`. -/
private theorem length_certificateOf_le {x : List Bool} {i : GraphGrundyNumberingInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {f : Fin i.1 → ℕ}
    (hf : ∀ v, IsLeast (f '' {u | (Graph i).Adj v u})ᶜ (f v)) :
    (bitEncode (certificateOf i.2 (extend f))).length ≤ 14 * (x.length + 1) ^ 2 := by
  obtain ⟨n, A⟩ := i
  obtain ⟨Np, Ap, rfl, hNp, hAp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have en : decodeNat Np = n := Option.some.inj hNp
  have hA := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hAp
  have hsn := size_decodeNat_le Np
  rw [en] at hsn
  have hX : (delimit Np ++ Ap).length = 2 * Np.length + 1 + Ap.length := by
    simp only [List.length_append, length_delimit]
  set X := (delimit Np ++ Ap).length
  have hval : ∀ y, y < n → (extend f y).size ≤ X := by
    intro y hy
    have h₁ : extend f y = f ⟨y, hy⟩ := by simp [extend, hy]
    have h₂ := le_length hf ⟨y, hy⟩
    have h₃ : (extend f y).size ≤ extend f y := Nat.size_le.mpr (extend f y).lt_two_pow_self
    omega
  have hM : ∀ r ∈ certificateOf A (extend f), r.1.size ≤ X ∧ r.2.1.size ≤ X ∧
      r.2.2.1.size ≤ X ∧ r.2.2.2.size ≤ X := by
    intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    obtain ⟨h₁, h₂, -⟩ := hw.2 e he
    have hs₁ : e.1.size ≤ n.size := Nat.size_le_size h₁.le
    have hs₂ : e.2.size ≤ n.size := Nat.size_le_size h₂.le
    refine ⟨?_, ?_, hval _ h₁, hval _ h₂⟩ <;> dsimp only <;> omega
  have hl := length_encode_records_le _ X hM
  have hlen : (certificateOf A (extend f)).length = A.length := by simp [certificateOf]
  rw [hlen] at hl
  have h₁ : A.length * (14 * X + 7) ≤ X * (14 * X + 7) := Nat.mul_le_mul_right _ (by omega)
  change (bitEncode (certificateOf A (extend f))).length ≤ 14 * (X + 1) ^ 2
  nlinarith

/-! ### The check on raw bit strings -/

/-- The tail of a raw record `delimit u ++ delimit v ++ delimit a ++ b`. -/
private def tailRaw (r : List Bool) : List Bool := firstFrame r

/-- The head of a raw record. -/
private def headRaw (r : List Bool) : List Bool := firstFrame (afterFrame r)

/-- The tail value of a raw record. -/
private def tailValRaw (r : List Bool) : List Bool := firstFrame (afterFrame (afterFrame r))

/-- The head value of a raw record. -/
private def headValRaw (r : List Bool) : List Bool := afterFrame (afterFrame (afterFrame r))

/-- An arc `e`, read on `delimit N ++ e`: both ends below `N`, and no loop. -/
private def arcOkRaw (N e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) < decodeNat N) &&
    decide (decodeNat (afterFrame e) < decodeNat N) &&
    !decide (decodeNat (firstFrame e) = decodeNat (afterFrame e))

/-- A record `r` naming the arc `e`, read on `delimit c ++ delimit e ++ r`; the context `c` is
not read. -/
private def sameArcRaw (_ e r : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat (tailRaw r)) &&
    decide (decodeNat (afterFrame e) = decodeNat (headRaw r))

/-- Two records `p` and `q` that give equal values to equal vertices, read on
`delimit p ++ q`. -/
private def consistentRaw (p q : List Bool) : Bool :=
  (!decide (decodeNat (tailRaw p) = decodeNat (tailRaw q)) ||
      decide (decodeNat (tailValRaw p) = decodeNat (tailValRaw q))) &&
    (!decide (decodeNat (tailRaw p) = decodeNat (headRaw q)) ||
      decide (decodeNat (tailValRaw p) = decodeNat (headValRaw q))) &&
    (!decide (decodeNat (headRaw p) = decodeNat (headRaw q)) ||
      decide (decodeNat (headValRaw p) = decodeNat (headValRaw q)))

/-- A record `s` with tail `u` and head value `t - 1`, read on `delimit (delimit u ++ t) ++ s`. -/
private def predRaw (c s : List Bool) : Bool :=
  decide (decodeNat (tailRaw s) = decodeNat (firstFrame c)) &&
    decide (decodeNat (headValRaw s) + 1 = decodeNat (afterFrame c))

/-- `t = 0`, or some record of `W` with tail `u` has head value `t - 1`. -/
private def hasPredRaw (W u t : List Bool) : Bool :=
  t.isEmpty || anyF predRaw (delimit u ++ t) W

/-- A record `s` with tail `v`, read on `delimit v ++ s`. -/
private def tailIsRaw (v s : List Bool) : Bool :=
  decide (decodeNat (tailRaw s) = decodeNat v)

/-- The conditions on a record `r` against the records `W`, read on `delimit W ++ r`. -/
private def recordOkRaw (W r : List Bool) : Bool :=
  !decide (decodeNat (tailValRaw r) = decodeNat (headValRaw r)) &&
    hasPredRaw W (tailRaw r) (tailValRaw r) &&
    (!decide (decodeNat (headValRaw r) < decodeNat (tailValRaw r)) ||
      hasPredRaw W (tailRaw r) (headValRaw r)) &&
    ((headValRaw r).isEmpty || anyF tailIsRaw (headRaw r) W)

/-- One step of normalizing both numerals of a raw arc `delimit p ++ q`. The state records
whether the first frame is being read, whether its next bit is a payload bit, and the last payload
bit read. -/
private def arcNormStep :
    Bool × Bool × Option Bool → Bool → (Bool × Bool × Option Bool) × List Bool
  | (true, false, l), true => ((true, true, l), [])
  | (true, false, l), false =>
    ((false, false, none), (if l = some false then [true, true] else []) ++ [false])
  | (true, true, _), b => ((true, false, some b), [true, b])
  | (false, m, _), b => ((false, m, some b), [b])

/-- The final output of the normalization of a raw arc. -/
private def arcNormFinish : Bool × Bool × Option Bool → List Bool
  | (false, _, l) => if l = some false then [true] else []
  | _ => []

/-- The raw arcs with both numerals of each normalized. -/
private def normArcs : List Bool → List Bool :=
  Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap arcNormStep arcNormFinish
    (true, false, none)

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF arcOkRaw (firstFrame x) (afterFrame x) &&
    Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false (normArcs (afterFrame x))
      [true, true] &&
    all2 sameArcRaw [] (afterFrame x) w &&
    allF (fun W p => allF consistentRaw p W) w w &&
    allF recordOkRaw w w

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := GraphGrundyNumberingInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem arc_fields {e : List Bool} {a : ℕ × ℕ} (h : bitDecode e = some a) :
    decodeNat (firstFrame e) = a.1 ∧ decodeNat (afterFrame e) = a.2 := by
  obtain ⟨u, v⟩ := a
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact ⟨Option.some.inj h₁, Option.some.inj h₂⟩

private theorem record_fields {r : List Bool} {x : ArcRecord} (h : bitDecode r = some x) :
    decodeNat (tailRaw r) = x.1 ∧ decodeNat (headRaw r) = x.2.1 ∧
      decodeNat (tailValRaw r) = x.2.2.1 ∧ decodeNat (headValRaw r) = x.2.2.2 := by
  obtain ⟨u, v, a, b⟩ := x
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₂
  obtain ⟨h₅, h₆⟩ := decode_pair_fields h₄
  exact ⟨Option.some.inj h₁, Option.some.inj h₃, Option.some.inj h₅, Option.some.inj h₆⟩

private theorem isEmpty_eq_decide (t : List Bool) : t.isEmpty = decide (decodeNat t = 0) := by
  rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, decodeNat_eq_zero_iff]

private theorem arcOkRaw_eq (N e : List Bool) {a : ℕ × ℕ} (h : bitDecode e = some a) :
    arcOkRaw N e = arcOk (decodeNat N) a := by
  obtain ⟨h₁, h₂⟩ := arc_fields h
  simp only [arcOkRaw, arcOk, h₁, h₂]

private theorem sameArcRaw_eq (c e r : List Bool) {a : ℕ × ℕ} {x : ArcRecord}
    (he : bitDecode e = some a) (hr : bitDecode r = some x) :
    sameArcRaw c e r = sameArc a x := by
  obtain ⟨h₁, h₂⟩ := arc_fields he
  obtain ⟨h₃, h₄, -, -⟩ := record_fields hr
  simp only [sameArcRaw, sameArc, h₁, h₂, h₃, h₄]

private theorem consistentRaw_eq {p q : List Bool} {x y : ArcRecord}
    (hp : bitDecode p = some x) (hq : bitDecode q = some y) :
    consistentRaw p q = consistent x y := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := record_fields hp
  obtain ⟨h₅, h₆, h₇, h₈⟩ := record_fields hq
  simp only [consistentRaw, consistent, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]

private theorem hasPredRaw_eq {W : List Bool} {R : Certificate} (hW : bitDecode W = some R)
    (u t : List Bool) : hasPredRaw W u t = hasPred R (decodeNat u) (decodeNat t) := by
  simp only [hasPredRaw, hasPred, isEmpty_eq_decide]
  congr 1
  refine anyF_decode hW fun s x hs => ?_
  obtain ⟨h₁, -, -, h₄⟩ := record_fields hs
  simp only [predRaw, firstFrame_delimit, afterFrame_delimit, h₁, h₄]

private theorem recordOkRaw_eq {W r : List Bool} {R : Certificate} {x : ArcRecord}
    (hW : bitDecode W = some R) (hr : bitDecode r = some x) :
    recordOkRaw W r = recordOk R x := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := record_fields hr
  have ht : anyF tailIsRaw (headRaw r) W = R.any fun s => decide (s.1 = x.2.1) := by
    refine anyF_decode hW fun s y hs => ?_
    simp only [tailIsRaw, (record_fields hs).1, h₂]
  have hle : (!decide (x.2.2.2 < x.2.2.1)) = decide (x.2.2.1 ≤ x.2.2.2) := by
    rw [Bool.eq_iff_iff]
    simp [not_lt]
  simp only [recordOkRaw, recordOk, hasPredRaw_eq hW, isEmpty_eq_decide, ht, h₁, h₃, h₄, hle]

private theorem scan_arcNorm_snd (m : Bool) (l : Option Bool) (q : List Bool) :
    scan arcNormStep arcNormFinish (false, m, l) q =
      q ++ (if q.getLast?.or l = some false then [true] else []) := by
  induction q generalizing l with
  | nil => by_cases hl : l = some false <;> simp [scan, arcNormFinish, hl]
  | cons b q ih =>
    simp only [scan, arcNormStep, ih, List.cons_append, List.nil_append]
    cases q <;> simp [List.getLast?_cons]

private theorem scan_arcNorm_fst (l : Option Bool) (p r : List Bool) :
    scan arcNormStep arcNormFinish (true, false, l) (delimit p ++ r) =
      p.flatMap (fun b => [true, b]) ++
        (if p.getLast?.or l = some false then [true, true] else []) ++ [false] ++
        scan arcNormStep arcNormFinish (false, false, none) r := by
  induction p generalizing l with
  | nil => by_cases hl : l = some false <;> simp [delimit, scan, arcNormStep, hl]
  | cons b p ih =>
    simp only [delimit, List.cons_append, scan, arcNormStep, List.nil_append, ih,
      List.flatMap_cons, List.append_assoc]
    cases p <;> simp [List.getLast?_cons]

/-- The normalization of a raw arc that decodes as `a` is the canonical encoding of `a`. -/
private theorem scan_arcNorm {e : List Bool} {a : ℕ × ℕ} (h : bitDecode e = some a) :
    scan arcNormStep arcNormFinish (true, false, none) e = bitEncode a := by
  obtain ⟨u, v⟩ := a
  obtain ⟨p, q, rfl, hp, hq⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  have hu : decodeNat p = u := Option.some.inj hp
  have hv : decodeNat q = v := Option.some.inj hq
  rw [scan_arcNorm_fst, scan_arcNorm_snd]
  change _ = delimit (encodeNat u) ++ encodeNat v
  rw [← hu, ← hv, ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  simp only [Option.or_none, Cslib.Complexity.FramedCNF.normalizeNat]
  have hd (c : List Bool) : delimit c = c.flatMap (fun b => [true, b]) ++ [false] := by
    simpa [delimit] using Cslib.Complexity.PolynomialEncoding.FrameMap.delimit_append c []
  split_ifs <;> simp [hd, List.append_assoc]

/-- The frame-multiplicity check on the normalized raw arcs tests that the arcs are pairwise
distinct. -/
private theorem countCheck_normArcs {Ar : List Bool} {A : List (ℕ × ℕ)}
    (h : bitDecode Ar = some A) :
    Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false (normArcs Ar) [true, true] =
      decide A.Nodup := by
  change (undelimitBlocks Ar).bind (List.mapM bitDecode) = some A at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  have hmap : bs.map (scan arcNormStep arcNormFinish (true, false, none)) = A.map bitEncode := by
    clear hb hm h
    induction hf with
    | nil => rfl
    | cons hba _ ih => simp [scan_arcNorm hba, ih]
  have he : (bs.map fun p => delimit (scan arcNormStep arcNormFinish (true, false, none) p)) =
      (A.map bitEncode).map delimit := by
    rw [← hmap, List.map_map]
    rfl
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb, normArcs,
    Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap_frames, he]
  have hinj : Function.Injective (bitEncode : ℕ × ℕ → List Bool) := fun a b hab =>
    Option.some.inj (by rw [← bitDecode_bitEncode a, ← bitDecode_bitEncode b, hab])
  rw [Bool.eq_iff_iff, decide_eq_true_eq, ← List.nodup_map_iff hinj,
    List.nodup_iff_count_le_one]
  simp only [Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck,
    undelimitBlocks_flatten_delimit, List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not,
    not_le, List.length_cons, List.length_nil]
  constructor
  · intro hc a
    by_cases ha : a ∈ A.map bitEncode
    · have := hc a ha
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro hc a _
    have := hc a
    omega

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : GraphGrundyNumberingInstance}
    {R : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some R) :
    checkRaw x w = check i R := by
  obtain ⟨n, A⟩ := i
  obtain ⟨hN, hA⟩ := decode_pair_fields hx
  have en : decodeNat (firstFrame x) = n := Option.some.inj hN
  simp only [checkRaw, check]
  rw [allF_decode hA (fun e a he => arcOkRaw_eq _ e he), countCheck_normArcs hA,
    all2_decode hA hw (fun e r a y he hr => sameArcRaw_eq [] e r he hr),
    allF_decode hw (fun p y hp => by
      rw [allF_decode hw (fun q z hq => consistentRaw_eq hp hq)]),
    allF_decode hw (fun r y hr => recordOkRaw_eq hw hr), en]

private theorem verify_of_decode {x w : List Bool} {i : GraphGrundyNumberingInstance}
    {R : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some R) :
    verify (x, w) = check i R := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := GraphGrundyNumberingInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

/-- One step of adding one to a binary numeral, least significant bit first; the state is the
carry. -/
private def incStep (c b : Bool) : Bool × List Bool := (c && b, [b ^^ c])

/-- The final output of adding one: the last carry. -/
private def incFinish (c : Bool) : List Bool := if c then [true] else []

private theorem scan_inc_false (l : List Bool) : scan incStep incFinish false l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [scan, incStep, ih]

private theorem scan_inc_encodePosNum (p : PosNum) :
    scan incStep incFinish true (encodePosNum p) = encodePosNum p.succ := by
  induction p with
  | one => rfl
  | bit1 p ih => simp [encodePosNum, scan, incStep, ih, PosNum.succ]
  | bit0 p => simp [encodePosNum, scan, incStep, scan_inc_false, PosNum.succ]

/-- Adding one to the canonical encoding of `n` gives an encoding of `n + 1`. -/
private theorem decodeNat_scan_inc (n : ℕ) :
    decodeNat (scan incStep incFinish true (encodeNat n)) = n + 1 := by
  have hn : ((n : Num) : ℕ) = n := Num.to_of_nat n
  rw [encodeNat]
  cases h : (n : Num) with
  | zero =>
    rw [h] at hn
    subst hn
    rfl
  | pos p =>
    rw [h] at hn
    subst hn
    rw [encodeNum, scan_inc_encodePosNum]
    change ((decodeNum (encodeNum (Num.pos p.succ)) : Num) : ℕ) = _
    rw [decode_encodeNum]
    simp [PosNum.cast_succ]

/-- **Recognizing a successor** on binary payloads is polynomial-time. -/
private theorem polySucc {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (decodeNat (a s) + 1 = decodeNat (b s)) := by
  have h := polyNatEq ((ha.comp
    Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat).comp
    (polyScan incStep incFinish true)) hb
  simpa [Function.comp_def, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    decodeNat_scan_inc] using h

private theorem polyRecord {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime (fun s => tailRaw (g s)) ∧ IsPolyTime (fun s => headRaw (g s)) ∧
      IsPolyTime (fun s => tailValRaw (g s)) ∧ IsPolyTime (fun s => headValRaw (g s)) :=
  ⟨hg.comp polyFirstFrame, (hg.comp polyAfterFrame).comp polyFirstFrame,
    ((hg.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame,
    ((hg.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame⟩

private theorem polyHasPred {W u t : List Bool → List Bool} (hW : IsPolyTime W)
    (hu : IsPolyTime u) (ht : IsPolyTime t) :
    IsPolyTime fun s => hasPredRaw (W s) (u s) (t s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hPred : IsPolyTime fun s => predRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (polyRecord hA).1 (hF.comp hF))
      (polySucc (polyRecord hA).2.2.2 (hF.comp hA))
  exact combine Bool.or (ht.comp polyIsEmpty) (polyAnyF hPred (polyPack hu ht) hW)

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hArc : IsPolyTime fun s => arcOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatLt (hA.comp hF) hF) (polyNatLt (hA.comp hA) hF))
      (polyNotB (polyNatEq (hA.comp hF) (hA.comp hA)))
  have hSame : IsPolyTime fun s => sameArcRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    obtain ⟨rt, rh, -, -⟩ := polyRecord (hA.comp hA)
    exact combine Bool.and (polyNatEq ((hA.comp hF).comp hF) rt)
      (polyNatEq ((hA.comp hF).comp hA) rh)
  have hCons : IsPolyTime fun s => consistentRaw (firstFrame s) (afterFrame s) := by
    obtain ⟨pt, ph, pa, pb⟩ := polyRecord hF
    obtain ⟨qt, qh, qa, qb⟩ := polyRecord hA
    exact combine Bool.and (combine Bool.and
      (combine Bool.or (polyNotB (polyNatEq pt qt)) (polyNatEq pa qa))
      (combine Bool.or (polyNotB (polyNatEq pt qh)) (polyNatEq pa qb)))
      (combine Bool.or (polyNotB (polyNatEq ph qh)) (polyNatEq pb qb))
  have hRec : IsPolyTime fun s => recordOkRaw (firstFrame s) (afterFrame s) := by
    obtain ⟨rt, rh, ra, rb⟩ := polyRecord hA
    have hTail : IsPolyTime fun s => tailIsRaw (firstFrame s) (afterFrame s) := polyNatEq rt hF
    exact combine Bool.and (combine Bool.and (combine Bool.and
      (polyNotB (polyNatEq ra rb)) (polyHasPred hF rt ra))
      (combine Bool.or (polyNotB (polyNatLt rb ra)) (polyHasPred hF rt rb)))
      (combine Bool.or (rb.comp polyIsEmpty) (polyAnyF hTail rh hF))
  have hAr := hX.comp hA
  have harcs := polyAllF hArc (hX.comp hF) hAr
  have hnodup : IsPolyTime fun s => Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck
      false (normArcs (afterFrame (X s))) [true, true] :=
    (polyPair (hAr.comp (Cslib.Complexity.PolynomialEncoding.FrameMap.polyFrameMap arcNormStep
      arcNormFinish (true, false, none))) (polyConst [true, true])).comp
      (Cslib.Complexity.PolynomialEncoding.FrameCount.isPolyTime_countCheck false)
  have hsame := polyAll2 hSame (polyConst []) hAr hW
  have hRow := polyAllF hCons hA hF
  have hcons := polyAllF (P := fun W p => allF consistentRaw p W) hRow hW hW
  have hrecs := polyAllF hRec hW hW
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and harcs hnodup)
    hsame) hcons) hrecs

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable GraphGrundyNumberingInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-- **GRAPH GRUNDY NUMBERING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem graphGrundyNumbering_mem_NP :
    graphGrundyNumberingDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 14 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := GraphGrundyNumberingInstance) x with
  | none =>
    simp [graphGrundyNumberingDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [graphGrundyNumberingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, f, hf⟩
      refine ⟨bitEncode (certificateOf i.2 (extend f)), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hw hf
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hf
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some R =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.GraphGrundyNumbering

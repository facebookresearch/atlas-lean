/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP.Spec
public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP.Decode
public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP.Pipeline

/-!
# The verifier accepts exactly the yes-instances

A certificate for an instance of minimum weighted vertex removal is accepted by the pair-table
verifier exactly when it describes a set of removed SNPs and a phasing that satisfy the pair
conditions, within the weight bound.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph
open WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted
open Cslib.Complexity.Karp.SSVerify (pick)

theorem badOf_eq_false_iff (p : List Bool) : badOf p = false ↔ Computability.decodeNat p ≤ 2 := by
  have := (classify_spec p).1
  unfold badOf
  rw [this]
  simp

theorem classOf_eq (p : List Bool) (h : Computability.decodeNat p ≤ 2) :
    classOf p = cls (Computability.decodeNat p) := by
  have := (classify_spec p).2 h
  unfold classOf entOf cls
  exact this

theorem posCount_reverse (rows : List (List ℕ)) (k l : ℕ) :
    posCount rows.reverse k l = posCount rows k l := by
  simp [posCount, colPairs, List.map_reverse, List.filter_reverse]

theorem negCount_reverse (rows : List (List ℕ)) (k l : ℕ) :
    negCount rows.reverse k l = negCount rows k l := by
  simp [negCount, colPairs, List.map_reverse, List.filter_reverse]

theorem allPairs_reverse (rows : List (List ℕ)) (m : ℕ) (Lm hm : List Bool) :
    AllPairs rows.reverse m Lm hm ↔ AllPairs rows m Lm hm := by
  simp [AllPairs, posCount_reverse, negCount_reverse]

theorem rowsE_eq (fin : List (List (List Bool)))
    (hok : ∀ r ∈ fin, ∀ p ∈ r, badOf p = false) :
    (fin.map fun r => r.map classOf) =
      (fin.map fun r => r.map Computability.decodeNat).map fun r => r.map cls := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro r hr
  simp only [Function.comp]
  rw [List.map_map]
  apply List.map_congr_left
  intro p hp
  exact classOf_eq p ((badOf_eq_false_iff p).mp (hok r hr p hp))

theorem mwvrDec_of_accept (x w : List Bool)
    (h : accOf (tick1^[(bitEncode (initV (x, w))).length + 1] (initV (x, w))) = true) :
    mwvrDec x = true := by
  obtain ⟨M, RR, KB, qs, fin, L, h', SL, FU, rfl, hRR, hok, rfl, hl, e1, e2, e3, hrow, htab⟩ :=
    verifier_sound x w h
  subst hRR
  unfold mwvrDec
  rw [decode_instance]
  have hws : (qs.map Computability.decodeNat).length = Computability.decodeNat M := by simp [e1]
  classical
  rw [decide_eq_true_eq]
  refine ⟨?_, hws, ?_⟩
  · intro r hr
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
    refine ⟨by simp [hrow r0 hr0, e2], ?_⟩
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    exact (badOf_eq_false_iff p).mp (hok r0 hr0 p hp)
  · have hsum : (pick (qs.map Computability.decodeNat) L).sum ≤ Computability.decodeNat KB := by
      omega
    refine (feasible_iff _ _ _ _ _ hws).mpr ⟨L, h', e2, by omega, hsum, ?_⟩
    have hrows : ∀ r ∈ (fin.map fun r => r.map Computability.decodeNat).reverse,
        r.length = Computability.decodeNat M := by
      intro r hr
      simp only [List.mem_reverse, List.mem_map] at hr
      obtain ⟨r0, hr0, rfl⟩ := hr
      simp [hrow r0 hr0, e2]
    refine (allPairs_reverse _ _ _ _).mp ((allOk_iff _ _ L h' hrows e2 (by omega)).mpr ?_)
    have h2 : (fin.map fun r => r.map classOf).reverse =
        ((fin.map fun r => r.map Computability.decodeNat).reverse).map fun r => r.map cls := by
      rw [rowsE_eq fin hok, List.map_reverse]
    rw [← h2]
    exact htab

theorem rowTicks_le (u : List E) : rowTicks u ≤ (u.length + 1) * (u.length + 3) := by
  induction u with
  | nil => simp [rowTicks]
  | cons a t ih =>
    simp only [rowTicks, List.length_cons]
    nlinarith [ih]

theorem loopTicks_le (m : ℕ) (R : List (List E)) :
    ∀ u : List E, u.length = m → (∀ r ∈ R, r.length = m) →
      loopTicks R u ≤ (R.length + 1) * ((m + 1) * (m + 3) + 1) := by
  induction R with
  | nil =>
    intro u hu _
    have := rowTicks_le u
    simp only [loopTicks, hu, List.length_nil] at this ⊢
    omega
  | cons r R ih =>
    intro u hu hR
    have h1 := rowTicks_le u
    have h2 := ih r (hR r (List.mem_cons_self ..)) (fun r' hr' => hR r' (List.mem_cons_of_mem _
        hr'))
    simp only [loopTicks, hu, List.length_cons] at h1 h2 ⊢
    nlinarith [h1, h2]

theorem length_xEnc (M RR KB : List Bool) (qs : List (List Bool)) :
    (xEnc M RR KB qs).length =
      2 * ((2 * M.length + 1) + (2 * RR.length + 1 + KB.length)) + 1 + (frames qs).length := by
  simp [xEnc, length_delimit]

theorem length_wEnc (LH SL FU : List Bool) :
    (wEnc LH SL FU).length = 2 * LH.length + 1 + (2 * SL.length + 1 + FU.length) := by
  simp [wEnc, length_delimit]

theorem length_outer_ge (fin : List (List (List Bool))) : fin.length ≤ (outer fin).length := by
  induction fin with
  | nil => simp [outer]
  | cons r fin ih =>
    have : (outer (r :: fin)).length = (2 * (frames r).length + 1) + (outer fin).length := by
      simp [outer, length_delimit]
    simp only [List.length_cons]
    omega

theorem length_interleave (L h : List Bool) : (interleave L h).length = 2 * (List.zip L h).length
    := by
  simp [interleave, List.length_flatMap]
  omega

/-- The length bound of the certificate. -/
def certBound (L : ℕ) : ℕ := (L + 1) * ((L + 1) * (L + 3) + 1) + 6 * L + 6

theorem accept_of_mwvrDec (x : List Bool) (h : mwvrDec x = true) :
    ∃ w : List Bool, w.length ≤ certBound x.length ∧
      accOf (tick1^[(bitEncode (initV (x, w))).length + 1] (initV (x, w))) = true := by
  classical
  unfold mwvrDec at h
  cases hd : bitDecode (α := MWVRInstance) x with
  | none => simp [hd] at h
  | some i =>
    obtain ⟨⟨m, rows, K⟩, ws⟩ := i
    simp only [hd, decide_eq_true_eq] at h
    obtain ⟨hwf, hws, hfeas⟩ := h
    obtain ⟨M, KB, fin, qs, rfl, rfl, rfl, rfl, rfl⟩ := decode_instance_inv x m rows K ws hd
    have hwf' : Complexity.NPComplete.MinimumErrorCorrection.WellFormed
        (Computability.decodeNat M, fin.map (fun r => r.map Computability.decodeNat),
          Computability.decodeNat KB) := hwf
    have hws' : (qs.map Computability.decodeNat).length = Computability.decodeNat M := hws
    obtain ⟨Lm, hm', hLm, hhm, hsum, hAll⟩ := (feasible_iff _ _ _ _ _ hws').mp hfeas
    have hsum' : (pick (qs.map Computability.decodeNat) Lm).sum ≤ Computability.decodeNat KB := hsum
    have hrowfin : ∀ r ∈ fin, r.length = Computability.decodeNat M ∧
        ∀ p ∈ r, Computability.decodeNat p ≤ 2 := by
      intro r hr
      have := hwf' (r.map Computability.decodeNat) (List.mem_map.mpr ⟨r, hr, rfl⟩)
      exact ⟨by simpa using this.1, fun p hp => this.2 _ (List.mem_map.mpr ⟨p, hp, rfl⟩)⟩
    have hok : ∀ r ∈ fin, ∀ p ∈ r, badOf p = false :=
      fun r hr p hp => (badOf_eq_false_iff p).mpr ((hrowfin r hr).2 p hp)
    have hl : Lm.length = hm'.length := by omega
    have hrow : ∀ r ∈ fin, r.length = Lm.length := by
      intro r hr; rw [hLm]; exact (hrowfin r hr).1
    have e1 : qs.length = Computability.decodeNat M := by simpa using hws'
    have hrows : ∀ r ∈ (fin.map fun r => r.map Computability.decodeNat).reverse,
        r.length = Computability.decodeNat M := by
      intro r hr
      simp only [List.mem_reverse, List.mem_map] at hr
      obtain ⟨r0, hr0, rfl⟩ := hr
      simp [(hrowfin r0 hr0).1]
    have htab : ∀ c ∈ finalTab (List.zip Lm hm') (fin.map fun r => r.map classOf).reverse,
        okCell c = true := by
      have hAll' := (allOk_iff _ _ Lm hm' hrows hLm hhm).mp ((allPairs_reverse _ _ _ _).mpr hAll)
      have h2 : (fin.map fun r => r.map classOf).reverse =
          ((fin.map fun r => r.map Computability.decodeNat).reverse).map fun r => r.map cls := by
        rw [rowsE_eq fin hok, List.map_reverse]
      rw [h2]
      exact hAll'
    set slack := Computability.decodeNat KB - (pick (qs.map Computability.decodeNat) Lm).sum
      with hslack
    have e3 : (pick (qs.map Computability.decodeNat) Lm).sum +
        Computability.decodeNat (Computability.encodeNat slack) = Computability.decodeNat KB := by
      rw [Computability.decode_encodeNat]
      omega
    set N := loopTicks (fin.map fun r => r.map classOf).reverse (List.zip Lm hm') with hN
    refine ⟨wEnc (interleave Lm hm') (Computability.encodeNat slack) (List.replicate N false),
      ?_, verifier_complete M (outer fin) KB qs fin Lm hm' _ _ rfl hok hl e1 hLm e3 hrow htab
        (by rw [List.length_replicate])⟩
    -- the length of the certificate
    have hzip : (List.zip Lm hm').length = Computability.decodeNat M := by simp [hl] at *; omega
    have hNle : N ≤ (fin.length + 1) * ((Computability.decodeNat M + 1) *
        (Computability.decodeNat M + 3) + 1) := by
      have := loopTicks_le (Computability.decodeNat M) (fin.map fun r => r.map classOf).reverse
        (List.zip Lm hm') hzip (by
          intro r hr
          simp only [List.mem_reverse, List.mem_map] at hr
          obtain ⟨r0, hr0, rfl⟩ := hr
          simp [(hrowfin r0 hr0).1])
      simpa using this
    have hLx := length_xEnc M (outer fin) KB qs
    have hn := length_outer_ge fin
    have hmq := frames_length_le qs
    have hSL : (Computability.encodeNat slack).length ≤ KB.length + 1 := by
      have h1 : (Computability.encodeNat slack).length ≤
          (Computability.encodeNat (Computability.decodeNat KB)).length := by
        simp only [MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
        exact Nat.size_le_size (Nat.sub_le _ _)
      rw [← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode] at h1
      exact h1.trans (Cslib.Complexity.FramedCNF.length_normalizeNat_le KB)
    rw [length_wEnc, length_interleave, List.length_replicate, hzip]
    set L := (xEnc M (outer fin) KB qs).length with hL
    have hnL : fin.length ≤ L := by omega
    have hmL : Computability.decodeNat M ≤ L := by omega
    have hmul : (fin.length + 1) * ((Computability.decodeNat M + 1) *
          (Computability.decodeNat M + 3) + 1) ≤ (L + 1) * ((L + 1) * (L + 3) + 1) :=
      Nat.mul_le_mul (by omega) (by
        have := Nat.mul_le_mul (show Computability.decodeNat M + 1 ≤ L + 1 by omega)
          (show Computability.decodeNat M + 3 ≤ L + 3 by omega)
        omega)
    unfold certBound
    omega

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP

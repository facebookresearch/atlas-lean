/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP.Front

/-!
# The verifier pipeline

The verifier turns a pair (instance, certificate) into the initial state of the row-reading
machine, reads the rows, turns the result into the initial state of the pair-table machine, runs
it for the number of steps the state has bits, and tests the final state.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.Fueled
open Cslib.Complexity.Karp.SSVerify (ssCheck pick)

/-- The pair `(x, w)` of bit strings as the single raw string `delimit x ++ w`. -/
def toRaw (q : List Bool × List Bool) : RawBits := ⟨delimit q.1 ++ q.2⟩

theorem rep_toRaw : Rep toRaw := by
  refine ⟨fun s => delimit (unframeBits (field true false s)) ++ unframeBits (field false true s),
    ?_, fun q => ?_⟩
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    exact polyAppend (((polyField true false).comp hu).comp polyDelimit)
      ((polyField false true).comp hu)
  · obtain ⟨x, w⟩ := q
    change field true false (delimit (bitEncode x) ++ bitEncode w) |> fun a =>
      delimit (unframeBits a) ++ unframeBits (field false true (delimit (bitEncode x) ++ bitEncode
          w)) =
        delimit x ++ w
    simp [field_delimit, unframeBits_encode]

/-- The first state of the row-reading machine. -/
def start0 (r : RawBits) : St0 :=
  init0 ⟨rrOf (xOf r.bits)⟩ (pairUpList (lhOf (wOf r.bits))) ⟨fuOf (wOf r.bits)⟩ (!okF r.bits)

theorem rep_start0 : Rep start0 := by
  have hRR : Rep (fun r : RawBits => (⟨rrOf (xOf r.bits)⟩ : RawBits)) :=
    rep_ofRaw (poly_xOf.comp poly_rrOf)
  have hlh0 : Rep (fun r : RawBits => (⟨lhOf (wOf r.bits)⟩ : RawBits)) :=
    rep_ofRaw (poly_wOf.comp poly_lhOf)
  have hlh := Rep.comp hlh0 rep_lhOf
  have hfu : Rep (fun r : RawBits => (⟨fuOf (wOf r.bits)⟩ : RawBits)) :=
    rep_ofRaw (poly_wOf.comp poly_fuOf)
  have hbad : Rep (fun r : RawBits => !okF r.bits) := Rep.comp (rep_ofBool poly_okF) rep_bnot
  have hpad : Rep (fun r : RawBits => (⟨rrOf (xOf r.bits) ++ rrOf (xOf r.bits) ++
      rrOf (xOf r.bits)⟩ : RawBits)) :=
    rep_ofRaw (polyAppend (polyAppend (poly_xOf.comp poly_rrOf) (poly_xOf.comp poly_rrOf))
      (poly_xOf.comp poly_rrOf))
  have key := Rep.comp (Rep.pair hRR (Rep.pair (Rep.const (⟨[]⟩ : RawBits))
    (Rep.pair (Rep.const ([] : List (List E))) (Rep.pair (Rep.const false)
      (Rep.pair hbad (Rep.pair hpad (Rep.pair hlh hfu))))))) rep0_ofT
  exact key

/-- The first state of the pair-table machine, from the state of the row-reading machine. -/
def toSt (s : St0) : St := ⟨s.rows, s.pad.2.1, [], [], [], [], true, !done0 s, false, s.pad.2.2⟩

theorem rep_toSt : Rep toSt := by
  have hrows := rep0_rows
  have hlh : Rep (fun s : St0 => s.pad.2.1) :=
    Rep.comp (f := fun s : St0 => s.pad) (g := fun c : Carry => c.2.1) rep0_pad
      (Rep.comp Rep.snd Rep.fst)
  have hfu : Rep (fun s : St0 => s.pad.2.2) :=
    Rep.comp (f := fun s : St0 => s.pad) (g := fun c : Carry => c.2.2) rep0_pad
      (Rep.comp Rep.snd Rep.snd)
  have hd : Rep (fun s : St0 => done0 s) := by
    have key := rep_and (rep_and (rep_and rep_regE rep_curE) (rep_not rep0_inRow))
      (rep_not rep0_bad)
    exact key
  have key := Rep.comp (Rep.pair hrows (Rep.pair hlh (Rep.pair (Rep.const ([] : List E))
    (Rep.pair (Rep.const ([] : List E)) (Rep.pair (Rep.const ([] : List Cell))
      (Rep.pair (Rep.const ([] : List Cell)) (Rep.pair (Rep.const true)
        (Rep.pair (rep_not hd) (Rep.pair (Rep.const false) hfu))))))))) rep_ofT
  exact key

/-- The initial state of the pair-table machine for the pair `(x, w)`. -/
def initV (q : List Bool × List Bool) : St := toSt (run0 (start0 (toRaw q)))

theorem isPolyTime_initV : IsPolyTime initV := by
  have hr0 : IsPolyTime run0 := rep_tick0.isPolyTime.iterate 100 tick0_growth
  exact rep_toRaw.isPolyTime.comp (rep_start0.isPolyTime.comp (hr0.comp rep_toSt.isPolyTime))

theorem start0_pair (x w : List Bool) :
    start0 (toRaw (x, w)) =
      init0 ⟨rrOf x⟩ (pairUpList (lhOf w)) ⟨fuOf w⟩ (!okF (delimit x ++ w)) := by
  simp [start0, toRaw]

theorem tick0_pad (s : St0) : (tick0 s).pad = s.pad := rfl

theorem tick0_iter_pad (s : St0) (n : ℕ) : (tick0^[n] s).pad = s.pad := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', tick0_pad, ih]

theorem run0_pad_lh (r : RawBits) (lh : List E) (fuel : RawBits) (bad0 : Bool) :
    (run0 (init0 r lh fuel bad0)).pad.2.1 = lh := by
  unfold run0
  rw [tick0_iter_pad]
  rfl

theorem verifier_sound (x w : List Bool)
    (h : accOf (tick1^[(bitEncode (initV (x, w))).length + 1] (initV (x, w))) = true) :
    ∃ (M RR KB : List Bool) (qs : List (List Bool)) (fin : List (List (List Bool)))
      (L h' SL FU : List Bool),
      x = xEnc M RR KB qs ∧ RR = outer fin ∧ (∀ r ∈ fin, ∀ p ∈ r, badOf p = false) ∧
      w = wEnc (interleave L h') SL FU ∧ L.length = h'.length ∧
      qs.length = Computability.decodeNat M ∧ L.length = Computability.decodeNat M ∧
      (pick (qs.map Computability.decodeNat) L).sum + Computability.decodeNat SL =
        Computability.decodeNat KB ∧
      (∀ r ∈ fin, r.length = L.length) ∧
      ∀ c ∈ finalTab (List.zip L h') (fin.map fun r => r.map classOf).reverse,
        okCell c = true := by
  have e : initV (x, w) = init1 (run0 (start0 (toRaw (x, w)))).rows
      (run0 (start0 (toRaw (x, w)))).pad.2.1 (!done0 (run0 (start0 (toRaw (x, w)))))
      (run0 (start0 (toRaw (x, w)))).pad.2.2 := rfl
  rw [e, accOf_eq] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hfin, hbad⟩, htab⟩ := h
  have hf := run1_fin _ _ _ _ _ hfin
  rw [hf] at hbad htab
  simp only [final1, Bool.or_eq_false_iff, Bool.not_eq_false'] at hbad htab
  obtain ⟨hdone, ho⟩ := hbad
  rw [start0_pair] at hdone
  obtain ⟨hbad0, fin, hr, hok, hrows⟩ := run0_sound _ _ _ _ hdone
  have hokF : okF (delimit x ++ w) = true := by simpa using hbad0
  obtain ⟨M, RR, KB, qs, L, h', SL, FU, rfl, rfl, hl, e1, e2, e3⟩ := (okF_iff x w).mp hokF
  simp only [rrOf_xEnc] at hr
  rw [start0_pair, hrows, run0_pad_lh, lhOf_wEnc, pairUpList_interleave] at ho htab
  obtain ⟨hlen, htabeq⟩ := loop_true (fin.map fun r => r.map classOf).reverse (List.zip L h')
  refine ⟨M, RR, KB, qs, fin, L, h', SL, FU, rfl, hr, hok, rfl, hl, e1, e2, e3, ?_, ?_⟩
  · intro r hr'
    have hu := (hlen.mp ho) (r.map classOf) (List.mem_reverse.mpr (List.mem_map.mpr ⟨r, hr', rfl⟩))
    simpa [List.length_zip, hl] using hu
  · have hall := List.all_eq_true.mp htab
    rw [htabeq (fun u hu => (hlen.mp ho) u hu)] at hall
    intro c hc
    exact hall c hc

theorem verifier_complete (M RR KB : List Bool) (qs : List (List Bool))
    (fin : List (List (List Bool))) (L h' SL FU : List Bool) (hRR : RR = outer fin)
    (hok : ∀ r ∈ fin, ∀ p ∈ r, badOf p = false) (hl : L.length = h'.length)
    (e1 : qs.length = Computability.decodeNat M) (e2 : L.length = Computability.decodeNat M)
    (e3 : (pick (qs.map Computability.decodeNat) L).sum + Computability.decodeNat SL =
      Computability.decodeNat KB)
    (hrow : ∀ r ∈ fin, r.length = L.length)
    (htab : ∀ c ∈ finalTab (List.zip L h') (fin.map fun r => r.map classOf).reverse,
      okCell c = true)
    (hfu : loopTicks (fin.map fun r => r.map classOf).reverse (List.zip L h') ≤ FU.length) :
    accOf (tick1^[(bitEncode (initV (xEnc M RR KB qs, wEnc (interleave L h') SL FU))).length + 1]
      (initV (xEnc M RR KB qs, wEnc (interleave L h') SL FU))) = true := by
  have hokF : okF (delimit (xEnc M RR KB qs) ++ wEnc (interleave L h') SL FU) = true :=
    (okF_iff _ _).mpr ⟨M, RR, KB, qs, L, h', SL, FU, rfl, rfl, hl, e1, e2, e3⟩
  have hs : run0 (start0 (toRaw (xEnc M RR KB qs, wEnc (interleave L h') SL FU))) =
      ⟨⟨[]⟩, ⟨[]⟩, (fin.map fun r => r.map classOf).reverse, false, false,
        (⟨RR ++ RR ++ RR⟩, List.zip L h', ⟨FU⟩)⟩ := by
    rw [start0_pair, hokF]
    simp only [rrOf_xEnc, lhOf_wEnc, fuOf_wEnc, pairUpList_interleave, Bool.not_true]
    exact run0_complete RR (List.zip L h') ⟨FU⟩ fin hRR hok
  have e : initV (xEnc M RR KB qs, wEnc (interleave L h') SL FU) =
      init1 (fin.map fun r => r.map classOf).reverse (List.zip L h') false ⟨FU⟩ := by
    unfold initV toSt
    rw [hs]
    simp [done0, regE, curE, init1]
  rw [e]
  have hlen := len_init1_fuel (fin.map fun r => r.map classOf).reverse (List.zip L h') false ⟨FU⟩
  rw [run1_ge _ _ _ _ _ (by simp only at hlen; omega), accOf_eq]
  obtain ⟨hl1, hl2⟩ := loop_true (fin.map fun r => r.map classOf).reverse (List.zip L h')
  have hrows : ∀ u ∈ (fin.map fun r => r.map classOf).reverse, u.length = (List.zip L h').length :=
      by
    intro u hu
    simp only [List.mem_reverse, List.mem_map] at hu
    obtain ⟨r, hr, rfl⟩ := hu
    simpa [List.length_zip, hl] using hrow r hr
  have ho := hl1.mpr hrows
  have htb := hl2 hrows
  simp only [final1, ho, htb, Bool.or_false, Bool.not_false, Bool.true_and, Bool.and_true,
    List.all_eq_true]
  exact htab

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP

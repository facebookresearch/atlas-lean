/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP.Front
public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphDecision
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import MathlibExt.Computability.BinaryNatEncoding

/-!
# Decoding the raw form of an instance

An instance `((m, rows, K), ws)` is decoded from `delimit (delimit M ++ (delimit RR ++ KB)) ++ WS`,
with `M` and `KB` numerals, `RR` the frames of the frames of the entries of the rows and `WS` the
frames of the weights.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP

open MetaMathlibExt ComplexityTheory BitstringEncoding
open WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted (MWVRInstance)

theorem decode_pair_of {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {a : α} {b : β} {p r : List Bool} (ha : bitDecode p = some a) (hb : bitDecode r = some b) :
    bitDecode (delimit p ++ r) = some (a, b) := by
  unfold bitDecode BitstringEncoding.instProd
  simp [ha, hb]

theorem decode_nat_raw (p : List Bool) : bitDecode (α := ℕ) p = some (Computability.decodeNat p) :=
  rfl

theorem decode_weights (qs : List (List Bool)) :
    bitDecode (α := List ℕ) (frames qs) = some (qs.map Computability.decodeNat) := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat]
  simp [frames, undelimitBlocks_flatten_delimit]

theorem decode_weights_inv (WS : List Bool) (ws : List ℕ) (h : bitDecode (α := List ℕ) WS = some
    ws) :
    ∃ qs : List (List Bool), WS = frames qs ∧ ws = qs.map Computability.decodeNat := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h
  obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨qs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hq, rfl⟩

theorem mapM_decode_rows (fin : List (List (List Bool))) :
    (fin.map frames).mapM (bitDecode (α := List ℕ)) =
      some (fin.map fun r => r.map Computability.decodeNat) := by
  induction fin with
  | nil => rfl
  | cons r fin ih =>
    rw [List.map_cons, List.mapM_cons, decode_weights, ih]
    rfl

theorem decode_rows (fin : List (List (List Bool))) :
    bitDecode (α := List (List ℕ)) (outer fin) =
      some (fin.map fun r => r.map Computability.decodeNat) := by
  have h : outer fin = ((fin.map frames).map delimit).flatten := by
    simp [outer, List.map_map, Function.comp_def]
  change (undelimitBlocks (outer fin)).bind (List.mapM bitDecode) = _
  rw [h, undelimitBlocks_flatten_delimit]
  exact mapM_decode_rows fin

theorem mapM_decode_rows_inv : ∀ (bs : List (List Bool)) (rows : List (List ℕ)),
    bs.mapM (bitDecode (α := List ℕ)) = some rows →
      ∃ fin : List (List (List Bool)), bs = fin.map frames ∧
        rows = fin.map fun r => r.map Computability.decodeNat
  | [], rows, h => by
    have h' : ([] : List (List ℕ)) = rows := Option.some.inj h
    exact ⟨[], rfl, by simp [← h']⟩
  | b :: bs, rows, h => by
    rw [List.mapM_cons] at h
    cases hb : bitDecode (α := List ℕ) b with
    | none => simp [hb] at h
    | some r =>
      cases hr : bs.mapM (bitDecode (α := List ℕ)) with
      | none => simp [hb, hr] at h
      | some rest =>
        simp only [hb, hr] at h
        have h' : rows = r :: rest := by simpa using h.symm
        obtain ⟨qs, hq, rfl⟩ := decode_weights_inv b r hb
        obtain ⟨fin, hfin, hrest⟩ := mapM_decode_rows_inv bs rest hr
        exact ⟨qs :: fin, by simp [hq, hfin, frames], by simp [h', hrest]⟩

theorem decode_rows_inv (RR : List Bool) (rows : List (List ℕ))
    (h : bitDecode (α := List (List ℕ)) RR = some rows) :
    ∃ fin : List (List (List Bool)), RR = outer fin ∧
      rows = fin.map fun r => r.map Computability.decodeNat := by
  change (undelimitBlocks RR).bind (List.mapM bitDecode) = _ at h
  obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨fin, hfin, hrows⟩ := mapM_decode_rows_inv bs rows hm
  have hR := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hbs
  refine ⟨fin, ?_, hrows⟩
  rw [hR, hfin]
  simp [outer, List.map_map, Function.comp_def, frames]

theorem decode_instance (M KB : List Bool) (fin : List (List (List Bool)))
    (qs : List (List Bool)) :
    bitDecode (α := MWVRInstance) (xEnc M (outer fin) KB qs) =
      some ((Computability.decodeNat M, fin.map (fun r => r.map Computability.decodeNat),
        Computability.decodeNat KB), qs.map Computability.decodeNat) := by
  unfold xEnc
  exact decode_pair_of (decode_pair_of (decode_nat_raw M)
    (decode_pair_of (decode_rows fin) (decode_nat_raw KB))) (decode_weights qs)

theorem decode_instance_inv (x : List Bool) (m : ℕ) (rows : List (List ℕ)) (K : ℕ) (ws : List ℕ)
    (h : bitDecode (α := MWVRInstance) x = some ((m, rows, K), ws)) :
    ∃ (M KB : List Bool) (fin : List (List (List Bool))) (qs : List (List Bool)),
      x = xEnc M (outer fin) KB qs ∧ m = Computability.decodeNat M ∧
        rows = fin.map (fun r => r.map Computability.decodeNat) ∧
        K = Computability.decodeNat KB ∧ ws = qs.map Computability.decodeNat := by
  obtain ⟨P, WS, rfl, hP, hWS⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  obtain ⟨Mb, R1, rfl, hM, hR1⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hP
  obtain ⟨RR, KB, rfl, hRR, hK⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hR1
  obtain ⟨fin, rfl, hrows⟩ := decode_rows_inv RR rows hRR
  obtain ⟨qs, rfl, hws⟩ := decode_weights_inv WS ws hWS
  rw [decode_nat_raw] at hM hK
  exact ⟨Mb, KB, fin, qs, rfl, (Option.some.inj hM).symm, hrows, (Option.some.inj hK).symm, hws⟩

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP

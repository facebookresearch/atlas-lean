/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian.Internal.Paths
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
public import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
public import CSLibExt.Computability.CookLevin
public import Mathlib.Tactic.Ring
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Certificates and their size

A certificate is an increasing seed, an uncharged trace to the center, and three charged traces
from that center. A move specifies five consecutive pieces instead of binary cut indices. The
standard list encodings give a cubic witness-size bound.
-/

@[expose] public section

section

open Cslib.Complexity.PermutationConsensus

namespace Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Witness

-- The machine can recognize a move by comparing five complete row segments in order.
-- Leave the cut-based representation as an intermediate proof of the stock `neighbors`.
structure Pieces where
  pre : List ℕ
  left : List ℕ
  middle : List ℕ
  right : List ℕ
  post : List ℕ

def Pieces.before (p : Pieces) : List ℕ := p.pre ++ p.left ++ p.middle ++ p.right ++ p.post

def Pieces.after (p : Pieces) : List ℕ := p.pre ++ p.right ++ p.middle ++ p.left ++ p.post

def Pieces.ofCuts (x : List ℕ) (c : Cuts) : Pieces :=
  let (i, j, k, l) := c
  ⟨x.take i, x.extract i j, x.extract j k, x.extract k l, x.drop l⟩

def Pieces.cuts (p : Pieces) : Cuts :=
  let i := p.pre.length
  let j := i + p.left.length
  let k := j + p.middle.length
  (i, j, k, k + p.right.length)

lemma extract_append_drop' (x : List ℕ) {i j : ℕ} (h : i ≤ j) :
    x.extract i j ++ x.drop j = x.drop i := by
  have he : i + (j - i) = j := by omega
  rw [List.extract_eq_take_drop]
  simpa only [he] using List.drop_take_append_drop x i (j - i)

lemma ofCuts_before {x : List ℕ} {c : Cuts} (h : legal x.length c = true) :
    (Pieces.ofCuts x c).before = x := by
  rcases c with ⟨i, j, k, l⟩
  simp only [legal, decide_eq_true_eq] at h
  rcases h with ⟨hij, hjk, hkl, hl⟩
  simp only [Pieces.ofCuts, Pieces.before, List.append_assoc, extract_append_drop' x hkl.le,
    extract_append_drop' x hjk, extract_append_drop' x hij.le, List.take_append_drop]

lemma ofCuts_after (x : List ℕ) (c : Cuts) : (Pieces.ofCuts x c).after = move x c := by
  rcases c with ⟨i, j, k, l⟩
  rfl

lemma ofCuts_nonempty {x : List ℕ} {c : Cuts} (h : legal x.length c = true) :
    (Pieces.ofCuts x c).left ≠ [] ∧ (Pieces.ofCuts x c).right ≠ [] := by
  rcases c with ⟨i, j, k, l⟩
  simp only [legal, decide_eq_true_eq] at h
  rcases h with ⟨hij, hjk, hkl, hl⟩
  simp only [Pieces.ofCuts, List.extract_eq_take_drop]
  constructor <;> intro e <;>
    have he := congrArg List.length e <;> simp only [List.length_take, List.length_drop,
      List.length_nil] at he <;> omega

lemma cuts_legal {p : Pieces} (hL : p.left ≠ []) (hR : p.right ≠ []) :
    legal p.before.length p.cuts = true := by
  have hl := List.length_pos_iff_ne_nil.mpr hL
  have hr := List.length_pos_iff_ne_nil.mpr hR
  simp only [Pieces.cuts, Pieces.before, List.length_append, legal, decide_eq_true_eq]
  omega

lemma move_cuts (p : Pieces) : move p.before p.cuts = p.after := by
  rcases p with ⟨a, b, c, d, e⟩
  let w := a ++ b ++ c ++ d ++ e
  have t0 : w.take a.length = a := by
    simpa only [w, List.append_assoc] using
      (List.take_append_length (l₁ := a) (l₂ := b ++ c ++ d ++ e))
  have d1 : w.drop a.length = b ++ c ++ d ++ e := by
    simpa only [w, List.append_assoc] using
      (List.drop_append_length (l₁ := a) (l₂ := b ++ c ++ d ++ e))
  have d2 : w.drop (a.length+b.length) = c ++ d ++ e := by
    simpa only [w, List.append_assoc, List.length_append] using
      (List.drop_append_length (l₁ := a ++ b) (l₂ := c ++ d ++ e))
  have d3 : w.drop (a.length+b.length+c.length) = d ++ e := by
    simpa only [w, List.append_assoc, List.length_append, Nat.add_assoc] using
      (List.drop_append_length (l₁ := a ++ b ++ c) (l₂ := d ++ e))
  have d4 : w.drop (a.length+b.length+c.length+d.length) = e := by
    simpa only [w, List.length_append] using
      (List.drop_append_length (l₁ := a ++ b ++ c ++ d) (l₂ := e))
  change w.take a.length ++
      (w.drop (a.length+b.length+c.length)).take
        (a.length+b.length+c.length+d.length-(a.length+b.length+c.length)) ++
      (w.drop (a.length+b.length)).take (a.length+b.length+c.length-(a.length+b.length)) ++
      (w.drop a.length).take (a.length+b.length-a.length) ++
      w.drop (a.length+b.length+c.length+d.length) = a ++ d ++ c ++ b ++ e
  simp only [Nat.add_sub_cancel_left, t0, d1, d2, d3, d4, List.append_assoc,
    List.take_append_length]

lemma Pieces.after_perm_before (p : Pieces) : p.after.Perm p.before := by
  rcases p with ⟨a, b, c, d, e⟩
  unfold Pieces.after Pieces.before
  apply List.Perm.append_right
  simp only [List.append_assoc]
  apply List.Perm.append_left
  calc
    (d ++ (c ++ b)).Perm ((c ++ b) ++ d) := List.perm_append_comm
    ((c ++ b) ++ d).Perm (c ++ (d ++ b)) := by
      rw [List.append_assoc]
      exact List.Perm.append_left c List.perm_append_comm
    (c ++ (d ++ b)).Perm ((c ++ d) ++ b) := by rw [List.append_assoc]
    ((c ++ d) ++ b).Perm (b ++ (c ++ d)) := List.perm_append_comm

/- A move certificate rejects mismatched source rows or empty exchanged blocks. -/
def checkPieces : List ℕ → List Pieces → Option (List ℕ)
  | x, [] => some x
  | x, p :: ps =>
    if x = p.before ∧ p.left ≠ [] ∧ p.right ≠ [] then checkPieces p.after ps else none

lemma checkPieces_perm {x y : List ℕ} {ps : List Pieces} (h : checkPieces x ps = some y) :
    x.Perm y := by
  induction ps generalizing x with
  | nil =>
    simp only [checkPieces, Option.some.injEq] at h
    simp [h]
  | cons p ps ih =>
    by_cases h₁ : x = p.before ∧ p.left ≠ [] ∧ p.right ≠ []
    · rw [checkPieces, ite_eq_left h₁] at h
      rw [h₁.1]
      exact p.after_perm_before.symm.trans (ih h)
    · simp [checkPieces, h₁] at h

lemma readPath_to_pieces {x y : List ℕ} {cs : List Cuts} (h : readPath x cs = some y) :
    ∃ ps, ps.length = cs.length ∧ checkPieces x ps = some y := by
  induction cs generalizing x with
  | nil => exact ⟨[], rfl, h⟩
  | cons c cs ih =>
    cases hl : legal x.length c with
    | false => simp [readPath, hl] at h
    | true =>
      obtain ⟨ps, hh, hp⟩ := ih (by simpa [readPath, hl] using h)
      let p := Pieces.ofCuts x c
      have hB : p.before = x := ofCuts_before hl
      have hA : p.after = move x c := ofCuts_after x c
      have hn : p.left ≠ [] ∧ p.right ≠ [] := ofCuts_nonempty hl
      refine ⟨p :: ps, by simp [hh], ?_⟩
      simpa [checkPieces, hB, hA, hn] using hp

lemma checkPieces_to_path {x y : List ℕ} {ps : List Pieces} (h : checkPieces x ps = some y) :
    ∃ cs, cs.length = ps.length ∧ readPath x cs = some y := by
  induction ps generalizing x with
  | nil => exact ⟨[], rfl, h⟩
  | cons p ps ih =>
    by_cases hv : x = p.before ∧ p.left ≠ [] ∧ p.right ≠ []
    · obtain ⟨c, hc, hr⟩ := ih (by simpa [checkPieces, hv] using h)
      refine ⟨p.cuts :: c, by simp [hc], ?_⟩
      rw [hv.1]
      simpa [readPath, cuts_legal hv.2.1 hv.2.2, move_cuts] using hr
    · simp [checkPieces, hv] at h

end Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Witness

end

section

open Cslib.Complexity.PermutationConsensus

namespace Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Witness

-- Starting from the increasing row lets the move checks prove every permutation
-- condition, rather than requiring a separate membership scan for each row and center.
structure Certificate where
  seed : List ℕ
  toCenter : List Pieces
  toFirst : List Pieces
  toSecond : List Pieces
  toThird : List Pieces

def Certificate.Fits (w : Certificate) (a b c : List ℕ) (t : ℕ) : Prop :=
  w.seed = List.range' 1 w.seed.length ∧
    ∃ s : List ℕ, checkPieces w.seed w.toCenter = some s ∧
      checkPieces s w.toFirst = some a ∧ checkPieces s w.toSecond = some b ∧
      checkPieces s w.toThird = some c ∧ w.toFirst.length + w.toSecond.length + w.toThird.length ≤ t

def Certificate.Short (w : Certificate) (n : ℕ) : Prop :=
  w.seed.length ≤ n ∧ w.toCenter.length ≤ n ∧ w.toFirst.length ≤ n ∧
    w.toSecond.length ≤ n ∧ w.toThird.length ≤ n

lemma fits_sound {w : Certificate} {a b c : List ℕ} {t : ℕ} (h : w.Fits a b c t) :
    accepts (.moves .blockInterchange) .median (some 3) ([a, b, c], t) = true := by
  obtain ⟨hseed, s, hc, hx, hy, hz, ht⟩ := h
  have hp := checkPieces_perm hc
  have hpa := hp.trans (checkPieces_perm hx)
  have hpb := hp.trans (checkPieces_perm hy)
  have hpc := hp.trans (checkPieces_perm hz)
  have hlen := hpa.length_eq
  have hid : w.seed = List.range' 1 a.length := by rwa [hlen] at hseed
  have hs : s.Perm (List.range' 1 a.length) := hid ▸ hp.symm
  have hw : wellFormed [a, b, c] = true := (wellFormed_three a b c).2
    ⟨hid ▸ hpa.symm, hid ▸ hpb.symm, hid ▸ hpc.symm⟩
  obtain ⟨xs, hxs, hxp⟩ := checkPieces_to_path hx
  obtain ⟨ys, hys, hyp⟩ := checkPieces_to_path hy
  obtain ⟨zs, hzs, hzp⟩ := checkPieces_to_path hz
  have hf : fits (.moves .blockInterchange) .median s [a, b, c] t = true := by
    apply paths_imp_fits s (.cons hxp (.cons hyp (.cons hzp .nil)))
    simpa [cost, hxs, hys, hzs, Nat.add_assoc] using ht
  have hmem := (mem_permutation_alphabet a s).2 hs
  have hAny : (List.range' 1 a.length).permutations.any
      (fun q => fits (.moves .blockInterchange) .median q [a, b, c] t) = true :=
    List.any_eq_true.mpr ⟨s, hmem, hf⟩
  simpa [accepts, hw] using hAny

lemma fits_complete {a b c : List ℕ} {t : ℕ}
    (h : accepts (.moves .blockInterchange) .median (some 3) ([a, b, c], t) = true) :
    ∃ w : Certificate, w.Fits a b c t ∧ w.Short a.length := by
  obtain ⟨_, s, hs, ps, hp, ht, hn⟩ := (accepts_three_has_short_paths a b c t).1 h
  let seed := List.range' 1 a.length
  have hsLen : seed.length = a.length := List.length_range'
  have hcenterLen : s.length = a.length := hs.length_eq.trans hsLen
  obtain ⟨cs, hcs, hr⟩ := diameter_path hs.symm
  obtain ⟨center, hcenter, hcenterRun⟩ := readPath_to_pieces hr
  cases hp with
  | cons h1 hp =>
    cases hp with
    | cons h2 hp =>
      cases hp with
      | cons h3 hp =>
        cases hp with
        | nil =>
          rename_i i j k
          obtain ⟨ps1, hp1, hh1⟩ := readPath_to_pieces h1
          obtain ⟨ps2, hp2, hh2⟩ := readPath_to_pieces h2
          obtain ⟨ps3, hp3, hh3⟩ := readPath_to_pieces h3
          exact ⟨⟨seed, center, ps1, ps2, ps3⟩,
            ⟨by simp [seed], s, hcenterRun, hh1, hh2, hh3, by simpa [hp1, hp2, hp3, cost,
              Nat.add_assoc] using ht⟩,
            ⟨hsLen.le, by simpa [hcenter, hcenterLen] using hcs,
              by simpa [hp1] using hn i (by simp),
              by simpa [hp2] using hn j (by simp),
              by simpa [hp3] using hn k (by simp)⟩⟩

end Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Witness

end

section

open Cslib.Complexity.PermutationConsensus
open MetaMathlibExt.BitstringEncoding

namespace Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Witness

abbrev PieceWire := List (List ℕ)
abbrev PathWire := List PieceWire
abbrev CertificateWire := List PathWire

def Pieces.toWire (p : Pieces) : PieceWire := [p.pre, p.left, p.middle, p.right, p.post]

def Pieces.ofWire : PieceWire → Option Pieces
  | [a, b, c, d, e] => some ⟨a, b, c, d, e⟩
  | _ => none

@[simp] lemma pieces_roundtrip (p : Pieces) : Pieces.ofWire p.toWire = some p := rfl

lemma pieces_map_roundtrip (p : List Pieces) : (p.map Pieces.toWire).mapM Pieces.ofWire
  = some p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [ih]

def Certificate.toWire (w : Certificate) : CertificateWire :=
  [[[w.seed]], w.toCenter.map Pieces.toWire, w.toFirst.map Pieces.toWire,
    w.toSecond.map Pieces.toWire, w.toThird.map Pieces.toWire]

def encodeCert (w : Certificate) : List Bool := bitEncode w.toWire

end Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Witness

end

section

open Cslib.Complexity.PermutationConsensus
open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt MetaMathlibExt.BitstringEncoding

namespace Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Witness

def BoundedRow (n : ℕ) (x : List ℕ) : Prop :=
  x.length ≤ n ∧ ∀ i ∈ x, i < n + 1

def BoundedPieces (n : ℕ) (x : PieceWire) : Prop :=
  x.length ≤ 5 ∧ ∀ r ∈ x, BoundedRow n r

def BoundedPath (n : ℕ) (x : PathWire) : Prop :=
  x.length ≤ n + 1 ∧ ∀ p ∈ x, BoundedPieces n p

private lemma perm_row_bound {n : ℕ} {x y : List ℕ} (h : x.Perm y) (hx : BoundedRow n x) :
    BoundedRow n y := by
  refine ⟨h.length_eq ▸ hx.1, fun a ha => hx.2 a (h.mem_iff.mpr ha)⟩

private lemma segments_bound {p : Pieces} {n : ℕ} (h : BoundedRow n p.before) :
    BoundedPieces n p.toWire := by
  refine ⟨by simp [Pieces.toWire], ?_⟩
  intro x hx
  have hl := h.1
  simp only [Pieces.before, List.length_append] at hl
  simp only [Pieces.toWire, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by omega, fun i hi => h.2 i ?_⟩ <;> simp [Pieces.before, hi]

private lemma valid_paths_bound {n : ℕ} {x y : List ℕ} {ps : List Pieces}
    (h : checkPieces x ps = some y) (hx : BoundedRow n x) :
    ∀ p ∈ ps, BoundedPieces n p.toWire := by
  induction ps generalizing x with
  | nil => simp
  | cons p ps ih =>
    by_cases hv : x = p.before ∧ p.left ≠ [] ∧ p.right ≠ []
    · rw [checkPieces, ite_eq_left hv] at h
      have hrow : BoundedRow n p.before := hv.1 ▸ hx
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact segments_bound hrow
      · exact ih h (perm_row_bound p.after_perm_before.symm hrow) q hq
    · simp [checkPieces, hv] at h

private lemma path_bound {n : ℕ} {x y : List ℕ} {ps : List Pieces} (hl : ps.length ≤ n)
    (h : checkPieces x ps = some y) (hx : BoundedRow n x) :
    BoundedPath n (ps.map Pieces.toWire) := by
  refine ⟨by simpa using Nat.le_succ_of_le hl, ?_⟩
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact valid_paths_bound h hx p hp

private lemma seed_bound {n : ℕ} {s : List ℕ} (hl : s.length ≤ n)
    (h : s = List.range' 1 s.length) : BoundedRow n s := by
  refine ⟨hl, ?_⟩
  intro v hv
  have hx : v ∈ List.range' 1 s.length := h ▸ hv
  have hh := (List.mem_range'_1.mp hx).2
  omega

private lemma certificate_bounds {w : Certificate} {a b c : List ℕ} {t : ℕ}
    (hw : w.Fits a b c t) (hn : w.Short a.length) :
    ∀ p ∈ w.toWire, BoundedPath a.length p := by
  obtain ⟨hseed, s, h0, h1, h2, h3, _⟩ := hw
  obtain ⟨n0, n1, n2, n3, n4⟩ := hn
  have hrow := seed_bound n0 hseed
  have hcenter := perm_row_bound (checkPieces_perm h0) hrow
  intro p hp
  simp only [Certificate.toWire, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by simp, by simpa [BoundedPieces] using hrow⟩
  · exact path_bound n1 h0 hrow
  · exact path_bound n2 h1 hcenter
  · exact path_bound n3 h2 hcenter
  · exact path_bound n4 h3 hcenter

private lemma list_encode_le {α : Type} [BitstringEncoding α] (x : List α) (m : ℕ)
    (h : ∀ a ∈ x, (bitEncode a).length ≤ m) : (bitEncode x).length ≤ x.length * (2*m+1) := by
  induction x with
  | nil =>
    change 0 ≤ 0 * (2*m+1)
    omega
  | cons a x ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    change (delimit (bitEncode a) ++ bitEncode x).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private lemma row_bits {n : ℕ} {r : List ℕ} (h : BoundedRow n r) :
    (bitEncode r).length ≤ 3 * (n + 1)^2 := calc
  _ ≤ (n+1) * (2*(n+1)+1) :=
    bounded_nat_list_encode_length_le r (n+1) (Nat.le_succ_of_le h.1) h.2
  _ ≤ (n+1) * (3*(n+1)) := Nat.mul_le_mul_left _ (by omega)
  _ = _ := by ring

private lemma piece_bits {n : ℕ} {p : PieceWire} (h : BoundedPieces n p) :
    (bitEncode p).length ≤ 35 * (n + 1)^2 := by
  have ht : 1 ≤ (n + 1)^2 := Nat.succ_le_iff.mpr (pow_pos (Nat.succ_pos _) _)
  calc
    _ ≤ p.length * (2 * (3*(n+1)^2)+1) := list_encode_le _ _ (fun r hr => row_bits (h.2 r hr))
    _ ≤ 5 * (7*(n+1)^2) := Nat.mul_le_mul h.1 (by omega)
    _ = _ := by ring

private lemma path_bits {n : ℕ} {p : PathWire} (h : BoundedPath n p) :
    (bitEncode p).length ≤ 71 * (n + 1)^3 := by
  have ht : 1 ≤ (n + 1)^2 := Nat.succ_le_iff.mpr (pow_pos (Nat.succ_pos _) _)
  calc
    _ ≤ p.length * (2 * (35*(n+1)^2)+1) := list_encode_le _ _ (fun r hr => piece_bits (h.2 r hr))
    _ ≤ (n+1) * (71*(n+1)^2) := Nat.mul_le_mul h.1 (by omega)
    _ = _ := by ring

lemma certificate_bits {w : Certificate} {a b c : List ℕ} {t : ℕ}
    (hw : w.Fits a b c t) (hn : w.Short a.length) :
    (encodeCert w).length ≤ 1000 * (a.length + 1)^3 := by
  have ht : 1 ≤ (a.length + 1)^3 := Nat.succ_le_iff.mpr (pow_pos (Nat.succ_pos _) _)
  have hb := list_encode_le w.toWire (71 * (a.length+1)^3)
    (fun p hp => path_bits (certificate_bounds hw hn p hp))
  change (bitEncode w.toWire).length ≤ _
  have hlen : w.toWire.length = 5 := rfl
  rw [hlen] at hb
  omega

lemma first_row_latent_size {x : List Bool} {a b c : List ℕ} {t : ℕ}
    (h : bitDecode (α := Instance) x = some ([a, b, c], t)) : a.length ≤ x.length := by
  obtain ⟨p, r, rfl, hp, _⟩ := decoded_pair_parts h
  have hn : p ≠ [] := by
    intro e
    subst p
    change some ([] : List (List ℕ)) = some [a, b, c] at hp
    cases hp
  cases hu : undelimit p with
  | none =>
    rw [decode_list_none_of_undelimit_none hn hu] at hp
    cases hp
  | some qr =>
    obtain ⟨q, s⟩ := qr
    have hp' := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 hu
    rw [hp', decode_list_delimit] at hp
    obtain ⟨a', ha, hs⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨r', _, hEq⟩ := Option.map_eq_some_iff.mp hs
    have he : a' = a := (List.cons.inj hEq).1
    subst a'
    have hl := decoded_list_length_le ha
    rw [hp']
    simp only [List.length_append, length_delimit]
    omega

end Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Witness

end

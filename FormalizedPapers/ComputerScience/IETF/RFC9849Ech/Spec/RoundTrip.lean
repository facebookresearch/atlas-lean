/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9849Ech.Spec.OuterExtensions

/-!
# RFC 9849 §5.1: the server's reconstruction inverts the client's encoding

`decode_compress`: when the client compresses one contiguous run of ClientHelloInner's
extensions and meets §5.1's obligations (`ValidCompression`), the client-facing server's
reconstruction returns exactly the original extension block. It also needs the outer list's
types distinct, the inner block's types distinct, and no outer-extension marker in the
inner block.
-/

namespace Rfc9849.Ech

theorem flatMap_noOE (outer : List Ext) (refs : List Nat) (es : List Ext)
    (h : es.filter (fun e => e.type = OE) = []) :
    (es.flatMap fun e => if e.type = OE then outer.filter (fun o => o.type ∈ refs) else [e]) = es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.filter_cons] at h
    by_cases he : e.type = OE
    · rw [ite_eq_left ((decide_eq_true he))] at h; cases h
    · rw [ite_eq_right ((by simp [he]))] at h
      rw [List.flatMap_cons, ite_eq_right he, ih h]
      rfl

/-- Filtering the outer extensions by a sublist's types returns that sublist, when the outer
list has distinct types. -/
theorem filter_of_sublist {sel outer : List Ext} (h : sel.Sublist outer) (ho : (types outer).Nodup) :
    outer.filter (fun o => o.type ∈ types sel) = sel := by
  induction h with
  | slnil => rfl
  | @cons l₁ l₂ a h ih =>
    rw [types_cons] at ho
    have ha : a.type ∉ types l₂ := (List.nodup_cons.mp ho).1
    have ha' : a.type ∉ types l₁ := fun hm => ha ((h.map (·.type)).subset hm)
    rw [List.filter_cons, ite_eq_right (by simp [ha']), ih (List.nodup_cons.mp ho).2]
  | @cons_cons l₁ l₂ a h ih =>
    rw [types_cons] at ho
    have ha : a.type ∉ types l₂ := (List.nodup_cons.mp ho).1
    rw [List.filter_cons, types_cons, ite_eq_left (by simp)]
    congr 1
    rw [List.filter_congr (l := l₂) (p := _) (q := fun o => decide (o.type ∈ types l₁)) (fun e he => by
      have hne : e.type ≠ a.type := fun h' => ha (h' ▸ List.mem_map_of_mem he)
      simp [hne])]
    exact ih (List.nodup_cons.mp ho).2

theorem filter_OE_nil (l : List Ext) (h : OE ∉ types l) : l.filter (fun e => e.type = OE) = [] :=
  List.filter_eq_nil_iff.mpr (fun e he => by
    have : e.type ≠ OE := fun h' => h (h' ▸ List.mem_map_of_mem he)
    simp [this])

/-- **§5.1.** The server's reconstruction inverts the client's encoding whenever the client meets its
obligations, the outer extensions have distinct types, the inner block has distinct
types, and the inner block has no outer-extension marker. -/
theorem decode_compress (pre sel post outer : List Ext) (hv : ValidCompression sel outer)
    (ho : (types outer).Nodup) (hin : (types (pre ++ sel ++ post)).Nodup)
    (hoe : OE ∉ types (pre ++ sel ++ post)) :
    decode (compress pre sel post) outer = some (pre ++ sel ++ post) := by
  rw [types_append, types_append] at hin hoe
  have hpre : OE ∉ types pre := fun h => hoe (List.mem_append_left _ (List.mem_append_left _ h))
  have hpost : OE ∉ types post := fun h => hoe (List.mem_append_right _ h)
  have htne : types sel ≠ [] := fun h => hv.nonempty (List.map_eq_nil_iff.mp h)
  have hlen : (types sel).length ≤ 127 := by rw [types, List.length_map]; exact hv.fits
  unfold decode compress
  rw [List.filter_append, filter_OE_nil pre hpre, List.nil_append, List.filter_cons,
    ite_eq_left (decide_eq_true rfl), filter_OE_nil post hpost]
  simp only
  rw [parseTypes_encodeTypes (types sel) htne hlen hv.small]
  dsimp only
  have hsub : subseq (types sel) (types outer) = true :=
    (subseq_iff _ _).mpr (hv.inOuter.map _)
  have hnd : (types (pre ++ ⟨OE, encodeTypes (types sel)⟩ :: post) ++ types sel).Nodup := by
    rw [types_append, types_cons, List.append_assoc, List.cons_append]
    have p1 := (List.perm_middle (a := OE) (l₁ := types pre) (l₂ := types post ++ types sel))
    rw [p1.nodup_iff, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro h
      apply hoe
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · rcases List.mem_append.mp h with h | h
        · exact List.mem_append_right _ h
        · exact List.mem_append_left _ (List.mem_append_right _ h)
    · have p2 := ((List.perm_append_comm (l₁ := types post) (l₂ := types sel)).append_left (types pre))
      rw [p2.nodup_iff, ← List.append_assoc]
      exact hin
  rw [ite_eq_left ⟨hv.noEch, hsub, hnd⟩, List.flatMap_append, List.flatMap_cons,
    ite_eq_left rfl, flatMap_noOE outer (types sel) pre (filter_OE_nil pre hpre),
    flatMap_noOE outer (types sel) post (filter_OE_nil post hpost), filter_of_sublist hv.inOuter ho,
    List.append_assoc]

/-- §6.1.3: the recommended padding rounds the EncodedClientHelloInner up to a multiple of
32 octets. -/
theorem padding_mod (sni : Option Nat) (encodedLen maxLen : Nat)
    (hpos : 1 ≤ encodedLen + (match sni with | some d => maxLen - d | none => maxLen + 9)) :
    (encodedLen + padding sni encodedLen maxLen) % 32 = 0 := by
  unfold padding
  cases sni <;> (simp only at hpos ⊢; omega)

end Rfc9849.Ech

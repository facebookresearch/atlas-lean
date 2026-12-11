/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.FourColor.Reducibility.Packed
public import MathlibExt.Combinatorics.FourColor.Reducibility.OrbitSpec

/-!
# Soundness of the Kempe closure loop

If the Kempe closure loop of the reducibility check succeeds from a packed set whose valid traces
lie in the Kempe co-closure of a predicate `P`, then every trace of the contract set lies in that
co-closure: each round adds only traces covered by the co-closure (the coverage pass) and colour
permutations of them.

## Main results

* `MetaMathlibExt.FourColor.Kempe.tracesB_applyInv`: the traces of the base-3 image of a packed
  set are the valid traces it stores.
* `MetaMathlibExt.FourColor.Kempe.closure_sound`: soundness of `Kempe.closure`.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

namespace Kempe

open Trace3 ConvNet

theorem tracesB_applyInv {n : ℕ} {net : List (ℕ × ℕ)} (hnet : Wf net) (y : ℕ) (et : Colseq) :
    et ∈ tracesB n (applyInv net y) ↔
      ∃ o, y.testBit o = true ∧ PValid n net o ∧ et = packedTrace n net o := by
  constructor
  · rintro ⟨t, ht, hb, hs, rfl⟩
    rw [testBit_applyInv hnet] at hb
    refine ⟨pos net.reverse t, hb, ?_, ?_⟩ <;>
      simp only [PValid, packedTrace, pos_pos_reverse hnet]
    exact ⟨ht, hs⟩
  · rintro ⟨o, hb, ⟨ht, hs⟩, rfl⟩
    refine ⟨pos net o, ht, ?_, hs, rfl⟩
    rw [testBit_applyInv hnet, pos_reverse_pos hnet]
    exact hb

theorem tracesB_mono {n v v' : ℕ} (h : ∀ t, v.testBit t = true → v'.testBit t = true) :
    tracesB n v ⊆ tracesB n v' := by
  rintro et ⟨t, ht, hb, hs, rfl⟩
  exact ⟨t, ht, h t hb, hs, rfl⟩

/-- **Soundness of the closure loop**: with a well-formed network giving every packed group the
slot structure and matching programs passing `progCheck`, if `closure n net c fuel r` succeeds
and every valid trace stored in `r` is in the Kempe co-closure of `P`, then so is every trace of
the shortened base-3 set `c`. -/
theorem closure_sound {n : ℕ} {net : List (ℕ × ℕ)} (hnet : Wf net) (hn : 2 ≤ n)
    (hG : ∀ i < n / 2, GroupOK n net (2 * (i + 1)))
    (hP : ∀ i < n / 2, progCheck (2 * (i + 1)) = true) {P : Colseq → Prop} {c : ℕ} :
    ∀ (fuel r : ℕ), closure n net c fuel r = true →
      (∀ o, r.testBit o = true → PValid n net o → KempeCoclosure P (packedTrace n net o)) →
      ∀ et ∈ tracesB n c, KempeCoclosure P et := by
  intro fuel
  induction fuel with
  | zero => intro r h; simp [closure] at h
  | succ fuel ih =>
    intro r h hr
    -- the traces of `b` are in the co-closure
    have hpass := pass_sound hG hP (K := KempeCoclosure P)
      (fun c hc => kempeCoclosure_of_cover hc) hr
    have hb : ∀ et ∈ tracesB n (orbit (n - 1) (applyInv net (pass n r))),
        KempeCoclosure P et := by
      intro et het
      obtain ⟨g, et', het', rfl⟩ := tracesB_orbit hn et het
      obtain ⟨o, ho, hv, rfl⟩ := (tracesB_applyInv hnet _ et').mp het'
      exact kempeCoclosure_permt (hpass o ho hv) g
    simp only [closure] at h
    split_ifs at h with hc hr'
    · intro et het
      apply hb
      refine tracesB_mono (fun t ht => ?_) het
      have := congrArg (fun z => z.testBit t) hc
      simp only [Nat.testBit_and, ht, Bool.true_and] at this
      exact this
    · exact ih _ h (fun o ho hv => by
        rw [testBit_apply hnet] at ho
        exact hb _ ⟨pos net o, hv.1, ho, hv.2, rfl⟩)

end Kempe

end MetaMathlibExt.FourColor

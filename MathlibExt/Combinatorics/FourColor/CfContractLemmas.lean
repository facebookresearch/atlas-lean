/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`theories/proof/cfcontract.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Licensed under the CeCILL-B license (https://cecill.info/licences/Licence_CeCILL-B_V1-en.html).
Authors: Georges Gonthier
-/
module

public import MathlibExt.Combinatorics.FourColor.CfContractMap
public import MathlibExt.Combinatorics.FourColor.CfMapLemmas

/-!
# Configuration contracts: correctness

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`cfcontract.v`).

This file holds the proof side of the contracts of configurations: the properties of the
transversal `ctrenum` of the kernel edges of a configuration map and of the contract
`cfcontract cf` it selects, and the correctness of the contracted program `cfctr` and of the
validity test of the contract.

## Main results

* `MetaMathlibExt.FourColor.cprsize_cfctr`: the ring of a contracted program has one dart for each
  ring dart that the contract keeps.
* `MetaMathlibExt.FourColor.ctrband_proper`, `MetaMathlibExt.FourColor.cpadj_proper`: contract
  bands and adjacent face masks are proper.
* `MetaMathlibExt.FourColor.cfctr_correct`: a contract colouring of the map of a configuration
  program induces a colouring of the map of the contracted program with the same colours on the
  ring darts the contract keeps (Gonthier's `cfctr_correct`).

## References

* math-comp/fourcolor, `theories/proof/cfcontract.v`.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

/-! ### Masks -/

section Masks

variable {α β : Type*}

@[simp] lemma bmask_nil_left (s : List α) : bmask [] s = [] := by cases s <;> rfl

@[simp] lemma bmask_nil_right (m : List Bool) : bmask m ([] : List α) = [] := by
  cases m <;> rfl

@[simp] lemma bmask_cons_cons (b : Bool) (m : List Bool) (x : α) (s : List α) :
    bmask (b :: m) (x :: s) = if b then x :: bmask m s else bmask m s := rfl

lemma bmask_true_cons (m : List Bool) (x : α) (s : List α) :
    bmask (true :: m) (x :: s) = x :: bmask m s := rfl

lemma bmask_false_cons (m : List Bool) (x : α) (s : List α) :
    bmask (false :: m) (x :: s) = bmask m s := rfl

lemma length_bmask : ∀ (m : List Bool) (s : List α), m.length = s.length →
    (bmask m s).length = m.count true
  | [], [], _ => rfl
  | b :: m, x :: s, h => by
    cases b <;> simp [length_bmask m s (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

lemma map_bmask (f : α → β) : ∀ (m : List Bool) (s : List α),
    (bmask m s).map f = bmask m (s.map f)
  | [], _ => by simp
  | _ :: _, [] => by simp
  | b :: m, x :: s => by cases b <;> simp [map_bmask f m s]

lemma bmask_append : ∀ (m₁ m₂ : List Bool) (s₁ s₂ : List α), m₁.length = s₁.length →
    bmask (m₁ ++ m₂) (s₁ ++ s₂) = bmask m₁ s₁ ++ bmask m₂ s₂
  | [], _, [], _, _ => by simp
  | b :: m₁, m₂, x :: s₁, s₂, h => by
    cases b <;> simp [bmask_append m₁ m₂ s₁ s₂ (by simpa using h)]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h

lemma bmask_sublist : ∀ (m : List Bool) (s : List α), (bmask m s).Sublist s
  | [], _ => by simp
  | _ :: _, [] => by simp
  | b :: m, x :: s => by
    cases b
    · exact (bmask_sublist m s).cons x
    · exact (bmask_sublist m s).cons_cons x

lemma mem_of_mem_bmask {m : List Bool} {s : List α} {x : α} (h : x ∈ bmask m s) : x ∈ s :=
  (bmask_sublist m s).subset h

lemma bmask_replicate_false : ∀ (n : ℕ) (s : List α), bmask (List.replicate n false) s = []
  | 0, _ => by simp
  | _ + 1, [] => by simp
  | n + 1, x :: s => by simp [List.replicate_succ, bmask_replicate_false n s]

lemma bmask_replicate_true : ∀ (s : List α), bmask (List.replicate s.length true) s = s
  | [] => by simp
  | x :: s => by simp [List.replicate_succ, bmask_replicate_true s]

end Masks

/-! ### Kernel edge transversals -/

/-- Gonthier's `size_ctrmask`. -/
lemma length_ctrmaskRec (cci : List ℕ) : ∀ i n, (ctrmaskRec cci i n).length = n
  | _, 0 => rfl
  | i, n + 1 => by simp [ctrmaskRec, length_ctrmaskRec cci (i + 1) n]

/-- Gonthier's `size_ctrmask`: `(ctrmask cp cci).length = ctrmsize cp`. -/
lemma length_ctrmask (cp : Cprog) (cci : List ℕ) : (ctrmask cp cci).length = ctrmsize cp :=
  length_ctrmaskRec _ _ _

/-- Gonthier's `size_ctrenum`: `(ctrenum cp).length = ctrmsize cp`. -/
lemma length_ctrenum : ∀ cp : Cprog, (ctrenum cp).length = ctrmsize cp
  | [] => rfl
  | .r _ :: cp => length_ctrenum cp
  | [.y] => rfl
  | .y :: s :: cp => (List.length_map _).trans (congrArg Nat.succ (length_ctrenum (s :: cp)))
  | .h :: cp => congrArg Nat.succ
      ((List.length_map _).trans (congrArg (· + 2) (length_ctrenum cp)))
  | .r' :: _ => rfl
  | .u :: _ => rfl
  | .k :: _ => rfl
  | .a :: _ => rfl

/-! ### The contracted program -/

/-- Gonthier's `cfctr_config_prog`: the contracted program exists only for configuration
programs. -/
lemma configProg_of_cfctr : ∀ (mr mc : List Bool) (cp : Cprog) (cpc : Cprog),
    cfctr mr mc cp = some cpc → configProg cp = true
  | mr, mc, .r n :: cp, cpc, h => by
    simp only [cfctr, Option.map_eq_some_iff] at h
    obtain ⟨c, hc, -⟩ := h
    exact configProg_of_cfctr _ _ cp c hc
  | b₁ :: b₂ :: b₃ :: _, _, [.y], _, _ => rfl
  | b₁ :: b₂ :: mr, b₃ :: mc, .y :: s :: cp, cpc, h => by
    simp only [cfctr] at h
    by_cases hn : nsp b₁ b₂ b₃ = true
    · simp [hn] at h
    · simp only [hn, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨c, hc, -⟩ := h
      exact configProg_of_cfctr _ _ (s :: cp) c hc
  | b₁ :: b₂ :: mr, b₃ :: b₄ :: b₅ :: mc, .h :: cp, cpc, h => by
    simp only [cfctr] at h
    by_cases h1 : (nsp b₃ b₁ b₄ || nsp b₃ b₂ b₅) = true
    · simp [h1] at h
    by_cases h2 : (b₁ && b₂ && mr.all id) = true
    · simp [h1, h2] at h
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
    obtain ⟨c, hc, -⟩ := h
    exact configProg_of_cfctr _ _ cp c hc
  | [], _, [.y], _, h => by cases h
  | [_], _, [.y], _, h => by cases h
  | [_, _], [], [.y], _, h => by cases h
  | [b₁, b₂], _ :: _, [.y], _, h => by
    simp only [cfctr] at h
    split_ifs at h <;> simp at h
  | [], _, .y :: _ :: _, _, h => by cases h
  | [_], _, .y :: _ :: _, _, h => by cases h
  | _ :: _ :: _, [], .y :: _ :: _, _, h => by cases h
  | [], _, .h :: _, _, h => by cases h
  | [_], _, .h :: _, _, h => by cases h
  | _ :: _ :: _, [], .h :: _, _, h => by cases h
  | _ :: _ :: _, [_], .h :: _, _, h => by cases h
  | _ :: _ :: _, [_, _], .h :: _, _, h => by cases h
  | _, _, [], _, h => by cases h
  | _, _, .r' :: _, _, h => by cases h
  | _, _, .u :: _, _, h => by cases h
  | _, _, .k :: _, _, h => by cases h
  | _, _, .a :: _, _, h => by cases h

/-! ### Rotations of lists -/

section Rot

variable {α : Type*}

lemma length_rotr (n : ℕ) (l : List α) : (rotr n l).length = l.length := length_rot _ _

lemma count_rot' [BEq α] (a : α) (n : ℕ) (l : List α) : (rot n l).count a = l.count a := by
  unfold rot
  have := List.take_append_drop n l
  rw [List.count_append, add_comm, ← List.count_append, this]

lemma count_rotr [BEq α] (a : α) (n : ℕ) (l : List α) : (rotr n l).count a = l.count a :=
  count_rot' _ _ _

end Rot

lemma sub2ifgt2_add_two {n : ℕ} (hn : 0 < n) : sub2ifgt2 (n + 1 + 1) = n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rfl

/-- The ring of the contracted program has one dart for each unselected ring edge. -/
lemma cprsize_cfctr : ∀ (mr mc : List Bool) (cp : Cprog) (cpc : Cprog),
    cfctr mr mc cp = some cpc → mr.length = cprsize cp → cprsize cpc = mr.count false
  | mr, mc, .r n :: cp, cpc, h, hl => by
    simp only [cfctr, Option.map_eq_some_iff] at h
    obtain ⟨c, hc, rfl⟩ := h
    have := cprsize_cfctr _ _ cp c hc (by rw [length_rotr]; exact hl)
    simp only [cprsize]
    rw [this, count_rotr]
  | [b₁, b₂, b₃], _, [.y], cpc, h, _ => by
    simp only [cfctr] at h
    rcases b₁ <;> rcases b₂ <;> rcases b₃ <;> cases h <;> rfl
  | b₁ :: b₂ :: b₃ :: b₄ :: _, _, [.y], _, _, hl => by simp [cprsize] at hl
  | b₁ :: b₂ :: mr, b₃ :: mc, .y :: s :: cp, cpc, h, hl => by
    simp only [cfctr] at h
    by_cases hn : nsp b₁ b₂ b₃ = true
    · simp [hn] at h
    simp only [hn, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
    obtain ⟨c, hc, rfl⟩ := h
    have hl' : (b₃ :: mr).length = cprsize (s :: cp) := by
      simp only [cprsize, List.length_cons] at hl ⊢; omega
    have := cprsize_cfctr _ _ (s :: cp) c hc hl'
    unfold nsp at hn
    rcases b₁ <;> rcases b₂ <;> rcases b₃ <;> simp_all [cprsize]
  | b₁ :: b₂ :: mr, b₃ :: b₄ :: b₅ :: mc, .h :: cp, cpc, h, hl => by
    simp only [cfctr] at h
    by_cases h1 : (nsp b₃ b₁ b₄ || nsp b₃ b₂ b₅) = true
    · simp [h1] at h
    by_cases h2 : (b₁ && b₂ && mr.all id) = true
    · simp [h1, h2] at h
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
    obtain ⟨c, hc, rfl⟩ := h
    have hl' : (b₄ :: b₅ :: mr).length = cprsize cp := by
      simp only [cprsize, List.length_cons] at hl ⊢; omega
    have := cprsize_cfctr _ _ cp c hc hl'
    unfold nsp at h1
    rcases b₁ <;> rcases b₂ <;> rcases b₃ <;> rcases b₄ <;> rcases b₅ <;>
      simp_all [cprsize, sub2ifgt2_add_two]
  | [], _, [.y], _, h, _ => by cases h
  | [_], _, [.y], _, h, _ => by cases h
  | [_, _], [], [.y], _, h, _ => by cases h
  | [b₁, b₂], _ :: _, [.y], _, h, _ => by
    simp only [cfctr] at h
    split_ifs at h <;> simp at h
  | [], _, .y :: _ :: _, _, h, _ => by cases h
  | [_], _, .y :: _ :: _, _, h, _ => by cases h
  | _ :: _ :: _, [], .y :: _ :: _, _, h, _ => by cases h
  | [], _, .h :: _, _, h, _ => by cases h
  | [_], _, .h :: _, _, h, _ => by cases h
  | _ :: _ :: _, [], .h :: _, _, h, _ => by cases h
  | _ :: _ :: _, [_], .h :: _, _, h, _ => by cases h
  | _ :: _ :: _, [_, _], .h :: _, _, h, _ => by cases h
  | _, _, [], _, h, _ => by cases h
  | _, _, .r' :: _, _, h, _ => by cases h
  | _, _, .u :: _, _, h, _ => by cases h
  | _, _, .k :: _, _, h, _ => by cases h
  | _, _, .a :: _, _, h, _ => by cases h

/-! ### Face masks -/

@[simp] lemma cprsize_r (n : ℕ) (cp : Cprog) : cprsize (.r n :: cp) = cprsize cp := rfl
@[simp] lemma cprsize_h (cp : Cprog) : cprsize (.h :: cp) = cprsize cp := rfl
@[simp] lemma cprsize_y (cp : Cprog) : cprsize (.y :: cp) = cprsize cp + 1 := rfl
@[simp] lemma cpksize_r (n : ℕ) (cp : Cprog) : cpksize (.r n :: cp) = cpksize cp := rfl
@[simp] lemma cpksize_h (cp : Cprog) : cpksize (.h :: cp) = cpksize cp + 1 := rfl
@[simp] lemma cpksize_y (cp : Cprog) : cpksize (.y :: cp) = cpksize cp := rfl

lemma properCpmask_iff (cp : Cprog) (cm : Cfmask) :
    properCpmask cp cm = true ↔ cm.ring.length = cprsize cp ∧ cm.kernel.length = cpksize cp := by
  simp [properCpmask]

/-- **The darts selected by a face mask** (Gonthier's `cpmask`): the ring darts of `cpmap cp`
selected by `cm.ring` followed by the kernel darts (from `cpker cp`) selected by `cm.kernel`. -/
noncomputable def cpmask (cm : Cfmask) (cp : Cprog) : List (cpmap cp).map.Dart :=
  bmask cm.ring ((cpmap cp).map.cpring (cpmap cp).pt) ++ bmask cm.kernel (cpker cp)

/-- Gonthier's `proper_cpmask1`. -/
lemma properCpmask_cfmask1 (cp : Cprog) (i : ℕ) : properCpmask cp (cfmask1 cp i) = true := by
  simp [properCpmask, cfmask1]

/-- Gonthier's `cpadj_proper`: adjacency preserves the sizes of a proper mask. -/
lemma cpadj_proper : ∀ (cp : Cprog) (cm : Cfmask), properCpmask cp cm = true →
    properCpmask cp (cpadj cm cp) = true
  | [], ⟨mr, mk⟩, h => by
    rw [properCpmask_iff] at h ⊢
    obtain ⟨h1, h2⟩ := h
    match mr, mk, h1, h2 with
    | [b0, b1], [], _, _ => simp [cpadj, cprsize, cpksize]
  | .r n :: cp, ⟨mr, mk⟩, h => by
    rw [properCpmask_iff] at h
    have h' : properCpmask cp ⟨rotr n mr, mk⟩ = true := by
      rw [properCpmask_iff]; exact ⟨by rw [length_rotr]; exact h.1, h.2⟩
    have ih := (properCpmask_iff _ _).mp (cpadj_proper cp _ h')
    rw [properCpmask_iff]
    simp only [cpadj, length_rot]
    exact ⟨ih.1, ih.2⟩
  | .y :: cp, ⟨mr, mk⟩, h => by
    rw [properCpmask_iff] at h
    obtain ⟨h1, h2⟩ := h
    match mr, h1 with
    | b0 :: b1 :: b2 :: mr, h1 =>
      have h' : properCpmask cp ⟨b0 :: b2 :: mr, mk⟩ = true := by
        rw [properCpmask_iff]; simp only [cprsize, List.length_cons] at h1 ⊢; exact ⟨by omega, h2⟩
      have ih := (properCpmask_iff _ _).mp (cpadj_proper cp _ h')
      simp only [cpadj]
      split
      · next a0 a2 mr' mk' heq =>
        rw [heq] at ih
        rw [properCpmask_iff]
        simp only [cprsize, cpksize, List.length_cons] at ih h1 h2 ⊢
        exact ⟨by omega, ih.2⟩
      · rw [properCpmask_iff]; exact ⟨h1, h2⟩
    | [], h1 => simp at h1
    | [b], h1 =>
      have e : cpadj ⟨[b], mk⟩ (.y :: cp) = ⟨[b], mk⟩ := rfl
      rw [e, properCpmask_iff]; exact ⟨h1, h2⟩
    | [b, b'], h1 =>
      have e : cpadj ⟨[b, b'], mk⟩ (.y :: cp) = ⟨[b, b'], mk⟩ := rfl
      rw [e, properCpmask_iff]; exact ⟨h1, h2⟩
  | .h :: cp, ⟨mr, mk⟩, h => by
    rw [properCpmask_iff] at h
    obtain ⟨h1, h2⟩ := h
    match mr, mk, h1, h2 with
    | b0 :: b1 :: mr, b1' :: mk, h1, h2 =>
      have h' : properCpmask cp ⟨b0 :: b1' :: mr, mk⟩ = true := by
        rw [properCpmask_iff]
        simp only [cprsize, cpksize, List.length_cons] at h1 h2 ⊢; exact ⟨by omega, by omega⟩
      have ih := (properCpmask_iff _ _).mp (cpadj_proper cp _ h')
      simp only [cpadj]
      split
      · next a0 a1 mr' mk' heq =>
        rw [heq] at ih
        rw [properCpmask_iff]
        simp only [cprsize, cpksize, List.length_cons] at ih h1 h2 ⊢
        refine ⟨?_, by omega⟩
        cases mr' <;> simp at ih ⊢ <;> omega
      · rw [properCpmask_iff]; exact ⟨h1, h2⟩
    | [], mk, h1, h2 =>
      have e : cpadj ⟨[], mk⟩ (.h :: cp) = ⟨[], mk⟩ := rfl
      rw [e, properCpmask_iff]; exact ⟨h1, h2⟩
    | [b0], mk, h1, h2 =>
      have e : cpadj ⟨[b0], mk⟩ (.h :: cp) = ⟨[b0], mk⟩ := rfl
      rw [e, properCpmask_iff]; exact ⟨h1, h2⟩
    | b0 :: b1 :: mr, [], h1, h2 =>
      have e : cpadj ⟨b0 :: b1 :: mr, []⟩ (.h :: cp) = ⟨b0 :: b1 :: mr, []⟩ := rfl
      rw [e, properCpmask_iff]; exact ⟨h1, h2⟩
  | .r' :: cp, cm, h => by simpa [cpadj] using h
  | .u :: cp, cm, h => by simpa [cpadj] using h
  | .k :: cp, cm, h => by simpa [cpadj] using h
  | .a :: cp, cm, h => by simpa [cpadj] using h

/-- Configuration programs build rings of at least three darts. -/
lemma three_le_cprsize : ∀ {cp : Cprog}, configProg cp = true → 3 ≤ cprsize cp
  | .r _ :: cp, h => by simp only [cprsize]; exact three_le_cprsize (cp := cp) h
  | [.y], _ => by simp [cprsize]
  | .y :: s :: cp, h => by
    simp only [cprsize]
    have := three_le_cprsize (cp := s :: cp) h
    omega
  | .h :: cp, h => by simp only [cprsize]; exact three_le_cprsize (cp := cp) h
  | [], h => by simp [configProg] at h
  | .r' :: _, h => by simp [configProg] at h
  | .u :: _, h => by simp [configProg] at h
  | .k :: _, h => by simp [configProg] at h
  | .a :: _, h => by simp [configProg] at h

/-- The size part of Gonthier's `ctrband_correct`: contract bands are proper masks. -/
lemma ctrband_proper : ∀ (cp : Cprog) (cm : List Bool), cm.length = ctrmsize cp →
    configProg cp = true → properCpmask cp (ctrband cm cp) = true
  | .r n :: cp, cm, hl, hc => by
    have ih := (properCpmask_iff _ _).mp (ctrband_proper cp cm hl hc)
    rw [properCpmask_iff]
    simp only [ctrband, length_rot]
    exact ⟨ih.1, ih.2⟩
  | [.y], cm, _, _ => by simp [ctrband, properCpmask, cprsize, cpksize]
  | .y :: s :: cp, b₁ :: cm, hl, hc => by
    have hl' : cm.length = ctrmsize (s :: cp) := by
      simp only [ctrmsize, List.length_cons] at hl; omega
    have ih := (properCpmask_iff _ _).mp (ctrband_proper (s :: cp) cm hl' hc)
    have h3 := three_le_cprsize (cp := s :: cp) hc
    rcases hcb : ctrband cm (s :: cp) with ⟨_ | ⟨a0, _ | ⟨a1, mr⟩⟩, mk⟩ <;>
      rw [hcb] at ih <;> simp only [List.length_cons, List.length_nil] at ih
    · omega
    · omega
    · have e : ctrband (b₁ :: cm) (.y :: s :: cp) =
          ⟨(b₁ || a0) :: false :: (b₁ || a1) :: mr, mk⟩ := by
        simp only [ctrband, hcb]
      rw [e, properCpmask_iff]
      simp only [cprsize_y, List.length_cons, cpksize_y]
      exact ⟨by omega, ih.2⟩
  | .y :: s :: cp, [], hl, _ => by simp [ctrmsize] at hl
  | .h :: cp, b₁ :: b₀ :: b₂ :: cm, hl, hc => by
    have hl' : cm.length = ctrmsize cp := by
      simp only [ctrmsize, List.length_cons] at hl; omega
    have ih := (properCpmask_iff _ _).mp (ctrband_proper cp cm hl' hc)
    have h3 := three_le_cprsize (cp := cp) hc
    rcases hcb : ctrband cm cp with ⟨_ | ⟨a0, _ | ⟨a1, _ | ⟨a2, mr⟩⟩⟩, mk⟩ <;>
      rw [hcb] at ih <;> simp only [List.length_cons, List.length_nil] at ih
    · omega
    · omega
    · omega
    · have e : ctrband (b₁ :: b₀ :: b₂ :: cm) (.h :: cp) =
          ⟨(b₀ || a0) :: b₁ :: (b₂ || a2) :: mr, (b₀ || b₁ || b₂ || a1) :: mk⟩ := by
        simp only [ctrband, hcb]
      rw [e, properCpmask_iff]
      simp only [cprsize_h, List.length_cons, cpksize_h]
      exact ⟨by omega, by omega⟩
  | .h :: cp, [], hl, _ => by simp [ctrmsize] at hl
  | .h :: cp, [_], hl, _ => by simp [ctrmsize] at hl
  | .h :: cp, [_, _], hl, _ => by simp [ctrmsize] at hl
  | [], _, _, hc => by simp [configProg] at hc
  | .r' :: _, _, _, hc => by simp [configProg] at hc
  | .u :: _, _, _, hc => by simp [configProg] at hc
  | .k :: _, _, _, hc => by simp [configProg] at hc
  | .a :: _, _, _, hc => by simp [configProg] at hc

/-! ### Correctness of the contracted program -/

section RotMask

variable {α β : Type*}

lemma rot_of_length_le {n : ℕ} {l : List α} (h : l.length ≤ n) : rot n l = l := by
  simp [rot, List.drop_of_length_le h, List.take_of_length_le h]

lemma rot_append_length (l l' : List α) : rot l.length (l ++ l') = l' ++ l := by
  simp [rot]

/-- mathcomp's `rotrK`, in the form `rot n (rotr n l) = l`. -/
lemma rot_rotr (n : ℕ) (l : List α) : rot n (rotr n l) = l := by
  unfold rotr
  rcases Nat.lt_or_ge l.length n with h | h
  · rw [show l.length - n = 0 by omega]
    rw [show rot 0 l = l by simp [rot], rot_of_length_le h.le]
  · rw [rot_eq_rotate (n := l.length - n) (l := l) (by omega),
      rot_eq_rotate (n := n) (by rw [List.length_rotate]; exact h),
      List.rotate_rotate, show l.length - n + n = l.length by omega, List.rotate_length]

lemma map_rot (f : α → β) (n : ℕ) (l : List α) : (rot n l).map f = rot n (l.map f) := by
  simp [rot, List.map_drop, List.map_take]

/-- mathcomp's `mask_rot`. -/
lemma bmask_rot (n : ℕ) {m : List Bool} {s : List α} (h : m.length = s.length) :
    bmask (rot n m) (rot n s) = rot ((m.take n).count true) (bmask m s) := by
  have e1 : bmask m s = bmask (m.take n) (s.take n) ++ bmask (m.drop n) (s.drop n) := by
    rw [← bmask_append _ _ _ _ (by simp [h]), List.take_append_drop, List.take_append_drop]
  rw [e1, ← length_bmask (m.take n) (s.take n) (by simp [h]), rot_append_length]
  unfold rot
  exact bmask_append _ _ _ _ (by simp [h])

lemma count_true_map_not (l : List Bool) : (l.map not).count true = l.count false := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [ih]

lemma countP_not_eq_count_false (l : List Bool) : l.countP (!·) = l.count false := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [ih]

end RotMask

namespace Hypermap

variable {G : Hypermap}

lemma mem_insertE_iff (p : List G.Dart) (x : G.Dart) :
    x ∈ G.insertE p ↔ ∃ y ∈ p, x = y ∨ x = G.edge y := by
  induction p with
  | nil => simp [insertE]
  | cons y p ih =>
    simp only [insertE, List.mem_cons, ih]
    constructor
    · rintro (h | h | ⟨z, hz, h⟩)
      · exact ⟨y, Or.inl rfl, Or.inl h⟩
      · exact ⟨y, Or.inl rfl, Or.inr h⟩
      · exact ⟨z, Or.inr hz, h⟩
    · rintro ⟨z, hz, h⟩
      rcases hz with rfl | hz
      · rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨z, hz, h⟩)

lemma mem_insertE_congr {p p' : List G.Dart} (h : ∀ y, y ∈ p ↔ y ∈ p') (x : G.Dart) :
    x ∈ G.insertE p ↔ x ∈ G.insertE p' := by
  simp only [mem_insertE_iff]
  exact ⟨fun ⟨y, hy, h'⟩ => ⟨y, (h y).mp hy, h'⟩, fun ⟨y, hy, h'⟩ => ⟨y, (h y).mpr hy, h'⟩⟩

lemma ccColoring_congr {p p' : List G.Dart} (h : ∀ y, y ∈ p ↔ y ∈ p') {k : G.Dart → Color} :
    G.CcColoring p k ↔ G.CcColoring p' k := by
  unfold CcColoring
  simp only [mem_insertE_congr h]

end Hypermap

namespace Hypermap

variable {G : Hypermap}

/-- A contract colouring is constant on faces. -/
lemma CcColoring.eq_of_cface {cc : List G.Dart} {k : G.Dart → Color} (hk : G.CcColoring cc k)
    {x y : G.Dart} (h : G.cface x y) : k x = k y :=
  Equiv.Perm.SameCycle.eq_of_invariant (σ := G.facePerm) k (fun a => hk.2 a) h

lemma Coloring.eq_of_cface' {k : G.Dart → Color} (hk : G.Coloring k) {x y : G.Dart}
    (h : G.cface x y) : k x = k y :=
  Equiv.Perm.SameCycle.eq_of_invariant (σ := G.facePerm) k (fun a => hk.2 a) h

/-- In a face-invariant colouring, the colour of `edge (node y)` is that of `y`. -/
lemma eq_edge_node_of_face {k : G.Dart → Color} (hk : ∀ x, k (G.face x) = k x) (y : G.Dart) :
    k (G.edge (G.node y)) = k y := by
  rw [← hk, G.face_edge_node]

open Classical in
/-- The extension of a colouring `h` of `Gc` to a map `M` containing it through `i`: the colour
of a face of `M` meeting the image of `i` is that of a preimage, and `d` otherwise (Gonthier's
`oapp h' d [pick x | cface u (i x)]`). -/
noncomputable def extColor {Gc M : Hypermap} (i : Gc.Dart → M.Dart) (h : Gc.Dart → Color)
    (d : Color) (u : M.Dart) : Color :=
  if hx : ∃ x, M.cface u (i x) then h (Classical.choose hx) else d

lemma extColor_of_cface {Gc M : Hypermap} {i : Gc.Dart → M.Dart} {h : Gc.Dart → Color}
    (hi : ∀ x y, M.cface (i x) (i y) ↔ Gc.cface x y) (hh : ∀ x, h (Gc.face x) = h x) (d : Color)
    {u : M.Dart} {x : Gc.Dart} (hux : M.cface u (i x)) : extColor i h d u = h x := by
  unfold extColor
  have hu : ∃ x, M.cface u (i x) := ⟨x, hux⟩
  simp only [hu, ↓reduceDIte]
  have hc := Classical.choose_spec hu
  exact Equiv.Perm.SameCycle.eq_of_invariant (σ := Gc.facePerm) h (fun a => hh a)
    ((hi _ _).mp (hc.symm.trans hux))

lemma extColor_default {Gc M : Hypermap} (i : Gc.Dart → M.Dart) (h : Gc.Dart → Color) (d : Color)
    {u : M.Dart} (hu : ∀ x, ¬ M.cface u (i x)) : extColor i h d u = d := by
  unfold extColor
  have : ¬ ∃ x, M.cface u (i x) := fun ⟨x, hx⟩ => hu x hx
  simp only [this, ↓reduceDIte]

lemma extColor_congr {Gc M : Hypermap} {i : Gc.Dart → M.Dart} {h : Gc.Dart → Color}
    (hi : ∀ x y, M.cface (i x) (i y) ↔ Gc.cface x y) (hh : ∀ x, h (Gc.face x) = h x) (d : Color)
    {u v : M.Dart} (huv : M.cface u v) : extColor i h d u = extColor i h d v := by
  by_cases hu : ∃ x, M.cface u (i x)
  · obtain ⟨x, hx⟩ := hu
    rw [extColor_of_cface hi hh d hx, extColor_of_cface hi hh d (huv.symm.trans hx)]
  · push Not at hu
    rw [extColor_default i h d hu, extColor_default i h d fun x hx => hu x (huv.trans hx)]

lemma extColor_face {Gc M : Hypermap} {i : Gc.Dart → M.Dart} {h : Gc.Dart → Color}
    (hi : ∀ x y, M.cface (i x) (i y) ↔ Gc.cface x y) (hh : ∀ x, h (Gc.face x) = h x) (d : Color)
    (u : M.Dart) : extColor i h d (M.face u) = extColor i h d u :=
  (extColor_congr hi hh d ((Equiv.Perm.SameCycle.refl _ _).apply_right)).symm

lemma extColor_apply {Gc M : Hypermap} {i : Gc.Dart → M.Dart} {h : Gc.Dart → Color}
    (hi : ∀ x y, M.cface (i x) (i y) ↔ Gc.cface x y) (hh : ∀ x, h (Gc.face x) = h x) (d : Color)
    (x : Gc.Dart) : extColor i h d (i x) = h x :=
  extColor_of_cface hi hh d (Equiv.Perm.SameCycle.refl _ _)

/-- Membership in an edge closure through an injection commuting with `edge`. -/
lemma mem_insertE_map {Gc M : Hypermap} {i : Gc.Dart → M.Dart} (hinj : Function.Injective i)
    (hedge : ∀ x, M.edge (i x) = i (Gc.edge x)) (L : List Gc.Dart) (x : Gc.Dart) :
    i x ∈ M.insertE (L.map i) ↔ x ∈ Gc.insertE L := by
  simp only [mem_insertE_iff, List.mem_map]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, h | h⟩
    · exact ⟨y, hy, Or.inl (hinj h)⟩
    · rw [hedge] at h; exact ⟨y, hy, Or.inr (hinj h)⟩
  · rintro ⟨y, hy, h | h⟩
    · exact ⟨i y, ⟨y, hy, rfl⟩, Or.inl (by rw [h])⟩
    · exact ⟨i y, ⟨y, hy, rfl⟩, Or.inr (by rw [hedge, h])⟩

/-- Darts unrelated to `y` do not change membership of `y` in an edge closure. -/
lemma mem_insertE_append_of_ne {N L : List G.Dart} {y : G.Dart}
    (hN : ∀ n ∈ N, n ≠ y ∧ G.edge n ≠ y) : y ∈ G.insertE (N ++ L) ↔ y ∈ G.insertE L := by
  simp only [mem_insertE_iff, List.mem_append]
  constructor
  · rintro ⟨z, hz | hz, h⟩
    · exact absurd h (by rintro (h | h) <;> [exact (hN z hz).1 h.symm; exact (hN z hz).2 h.symm])
    · exact ⟨z, hz, h⟩
  · rintro ⟨z, hz, h⟩
    exact ⟨z, Or.inr hz, h⟩

/-- The colour of the head of the unselected part of a list propagates back along a prefix of
selected entries, each of which has the colour of its successor. -/
lemma head_bmask_not {α : Type*} (h : α → Color) :
    ∀ (R : List α) (m : List Bool) (a : Color) (rest : List Color) (x : α) (R' : List α),
      R = x :: R' → m.length = R.length →
      (∀ i (hi : i + 1 < R.length) (hm : i < m.length), m[i] = true → h R[i] = h R[i + 1]) →
      (bmask (m.map not) R).map h = a :: rest → h x = a
  | [], _, _, _, _, _, hR, _, _, _ => by simp at hR
  | _ :: _, [], _, _, _, _, _, hm, _, _ => by simp at hm
  | y :: R, b :: m, a, rest, x, R', hR, hm, hprop, heq => by
    obtain ⟨rfl, rfl⟩ := List.cons.inj hR
    cases b with
    | false =>
      simp only [List.map_cons, Bool.not_false, bmask_cons_cons, ↓reduceIte, List.map_cons,
        List.cons.injEq] at heq
      exact heq.1
    | true =>
      simp only [List.map_cons, Bool.not_true, bmask_cons_cons, Bool.false_eq_true,
        ↓reduceIte] at heq
      cases R with
      | nil => cases m <;> simp at heq
      | cons z R =>
        have h0 := hprop 0 (by simp) (by simp) rfl
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0
        rw [h0]
        refine head_bmask_not h (z :: R) m a rest z R rfl (by simpa using hm) ?_ heq
        intro i hi hmi hb
        have := hprop (i + 1) (by simp at hi ⊢; omega) (by simp; omega) (by simpa using hb)
        simpa using this

end Hypermap

namespace Hypermap

variable {G : Hypermap}

/-- Consecutive darts of a configuration ring are related by `node`. -/
lemma cpring_getElem_eq_node (x₀ : G.Dart) (i : ℕ) (hi : i + 1 < (G.cpring x₀).length) :
    (G.cpring x₀)[i] = G.node (G.cpring x₀)[i + 1] := by
  rw [getElem_cpring, getElem_cpring]
  have hl := G.size_cpring x₀
  rw [← Function.iterate_succ_apply' G.node]
  congr 1
  omega

/-- A colourable pointed map has a proper ring (Gonthier's `coloring_proper_cpring`). -/
lemma properCpring_of_coloring {k : G.Dart → Color} (hk : G.Coloring k) (x₀ : G.Dart) :
    G.ProperCpring x₀ := by
  intro h
  apply hk.1 x₀
  calc k (G.edge x₀) = k (G.edge (G.node x₀)) := by rw [← h]
    _ = k x₀ := eq_edge_node_of_face hk.2 x₀

/-- In a contract colouring, a ring dart whose edge is contracted has the colour of the next ring
dart. -/
lemma ccColoring_ring_propagate {cc : List G.Dart} {k : G.Dart → Color} (hk : G.CcColoring cc k)
    (x₀ : G.Dart) (i : ℕ) (hi : i + 1 < (G.cpring x₀).length)
    (hmem : (G.cpring x₀)[i] ∈ cc) : k (G.cpring x₀)[i] = k (G.cpring x₀)[i + 1] := by
  have h1 := (hk.1 (G.cpring x₀)[i]).mpr ((mem_insertE_iff _ _).mpr ⟨_, hmem, Or.inl rfl⟩)
  rw [← h1]
  conv_lhs => rw [cpring_getElem_eq_node x₀ i hi]
  exact eq_edge_node_of_face hk.2 _

end Hypermap

namespace Hypermap

/-! #### Darts of the `U` and `Y` steps -/

section StepDarts

variable (G : Hypermap) (x₀ : G.Dart)

lemma ecpY_pt_ne_icpY (x : G.Dart) : (G.ecpY x₀).pt ≠ G.icpY x₀ x := nofun

lemma ecpY_edge_pt_ne_icpY (x : G.Dart) :
    (G.ecpY x₀).map.edge (G.ecpY x₀).pt ≠ G.icpY x₀ x := nofun

lemma ecpY_node_pt_ne_icpY (x : G.Dart) :
    (G.ecpY x₀).map.node (G.ecpY x₀).pt ≠ G.icpY x₀ x := by
  rw [node_ecpY]; nofun

lemma ecpY_edge_node_pt_ne_icpY (x : G.Dart) :
    (G.ecpY x₀).map.edge ((G.ecpY x₀).map.node (G.ecpY x₀).pt) ≠ G.icpY x₀ x := by
  rw [node_ecpY]; nofun

lemma ecpY_face_edge_pt (hp : G.ProperCpring x₀) :
    (G.ecpY x₀).map.face ((G.ecpY x₀).map.edge (G.ecpY x₀).pt) = G.icpY x₀ x₀ := by
  have hl := G.longCpring_ecpU x₀
  have hp' : ¬ x₀ = G.node x₀ := hp
  simp only [ecpY, ecpNMap, ecpNFace, ecpEdge, ecpUFace, ecpUMap, hl, ↓reduceIte,
    G.face_edge_node, icpY, hp']

lemma ecpY_edge_edge_of_cface (u : (G.ecpY x₀).map.Dart)
    (h : (G.ecpY x₀).map.cface (G.ecpY x₀).pt ((G.ecpY x₀).map.edge u)) :
    (G.ecpY x₀).map.edge ((G.ecpY x₀).map.edge u) = u := by
  rw [cface_ecpY, face_ecpY_pt] at h
  change (G.ecpUMap x₀).ecpEdge u = EcpDart.icpX ∨
    (G.ecpUMap x₀).ecpEdge u = EcpDart.icp EcpDart.icpX at h
  rcases h with h | h <;> rcases u with _ | _ | (_ | _ | _) <;> simp [ecpEdge] at h ⊢

lemma not_cface_ecpY_pt_icpY (x : G.Dart) :
    ¬ (G.ecpY x₀).map.cface (G.ecpY x₀).pt (G.icpY x₀ x) := by
  rw [cface_ecpY, face_ecpY_pt]
  rintro (h | h) <;> cases h

lemma not_cface_ecpU_pt_icpU (x : G.Dart) :
    ¬ (G.ecpU x₀).map.cface (G.ecpU x₀).pt (G.icpU x₀ x) := by
  rw [cface_ecpU]; nofun

/-- Transport of a contract colouring along the `Y` step. -/
lemma ccColoring_icpY {cc : List (G.ecpY x₀).map.Dart} {k : (G.ecpY x₀).map.Dart → Color}
    (hk : (G.ecpY x₀).map.CcColoring cc k) {N : List (G.ecpY x₀).map.Dart} {L : List G.Dart}
    (hcc : ∀ y, y ∈ cc ↔ y ∈ N ++ L.map (G.icpY x₀))
    (hN : ∀ n ∈ N, n = (G.ecpY x₀).map.node (G.ecpY x₀).pt ∨ n = (G.ecpY x₀).pt) :
    G.CcColoring L (k ∘ G.icpY x₀) := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · change k ((G.ecpY x₀).map.edge (G.icpY x₀ x)) = k (G.icpY x₀ x) ↔ _
    rw [hk.1, mem_insertE_congr hcc, mem_insertE_append_of_ne, mem_insertE_map (G.icpY_inj x₀)
      (fun _ => rfl)]
    intro n hn
    rcases hN n hn with rfl | rfl
    · exact ⟨ecpY_node_pt_ne_icpY G x₀ x, ecpY_edge_node_pt_ne_icpY G x₀ x⟩
    · exact ⟨ecpY_pt_ne_icpY G x₀ x, ecpY_edge_pt_ne_icpY G x₀ x⟩
  · exact hk.eq_of_cface ((G.cface_icpY x₀ _ _).mpr ((Equiv.Perm.SameCycle.refl _ _).apply_left))

end StepDarts

/-! #### Extensions of colourings through the `U` and `Y` steps -/

section StepColorings

variable {Gc : Hypermap} (xc : Gc.Dart) {h' : Gc.Dart → Color}

/-- A colouring of `Gc` extends to the `U` map, the new face taking any colour `a` different
from that of `node xc`. -/
lemma coloring_ecpU_extColor (hh : Gc.Coloring h') (a : Color) (ha : h' (Gc.node xc) ≠ a) :
    (Gc.ecpU xc).map.Coloring (extColor (Gc.icpU xc) h' a) ∧
      extColor (Gc.icpU xc) h' a (Gc.ecpU xc).pt = a ∧
      extColor (Gc.icpU xc) h' a ((Gc.ecpU xc).map.node (Gc.ecpU xc).pt) = h' (Gc.node xc) := by
  have hi := Gc.cface_icpU xc
  have hpt : extColor (Gc.icpU xc) h' a (Gc.ecpU xc).pt = a :=
    extColor_default _ _ _ (not_cface_ecpU_pt_icpU Gc xc)
  have hnpt : extColor (Gc.icpU xc) h' a ((Gc.ecpU xc).map.node (Gc.ecpU xc).pt) =
      h' (Gc.node xc) := by
    rw [← extColor_face hi hh.2]
    exact extColor_apply hi hh.2 a (Gc.node xc)
  refine ⟨⟨fun u => ?_, extColor_face hi hh.2 a⟩, hpt, hnpt⟩
  rcases u with _ | _ | x
  · change extColor _ _ _ ((Gc.ecpU xc).map.node (Gc.ecpU xc).pt) ≠ extColor _ _ _ (Gc.ecpU xc).pt
    rw [hnpt, hpt]; exact ha
  · change extColor _ _ _ (Gc.ecpU xc).pt ≠ extColor _ _ _ ((Gc.ecpU xc).map.node (Gc.ecpU xc).pt)
    rw [hnpt, hpt]; exact fun h => ha h.symm
  · change extColor _ _ _ (Gc.icpU xc (Gc.edge x)) ≠ extColor _ _ _ (Gc.icpU xc x)
    rw [extColor_apply hi hh.2, extColor_apply hi hh.2]
    exact hh.1 x

/-- A colouring of `Gc` extends to the `Y` map, the new face taking any colour `a` different
from those of `node xc` and `xc`. -/
lemma coloring_ecpY_extColor (hh : Gc.Coloring h') (a : Color) (ha1 : h' (Gc.node xc) ≠ a)
    (ha2 : h' xc ≠ a) :
    (Gc.ecpY xc).map.Coloring (extColor (Gc.icpY xc) h' a) ∧
      extColor (Gc.icpY xc) h' a (Gc.ecpY xc).pt = a ∧
      extColor (Gc.icpY xc) h' a ((Gc.ecpY xc).map.node (Gc.ecpY xc).pt) = h' (Gc.node xc) := by
  have hi := Gc.cface_icpY xc
  have hp := properCpring_of_coloring hh xc
  have hpt : extColor (Gc.icpY xc) h' a (Gc.ecpY xc).pt = a :=
    extColor_default _ _ _ (not_cface_ecpY_pt_icpY Gc xc)
  have hnpt : extColor (Gc.icpY xc) h' a ((Gc.ecpY xc).map.node (Gc.ecpY xc).pt) =
      h' (Gc.node xc) :=
    extColor_of_cface hi hh.2 a (Gc.cface_node_ecpY xc)
  have hB : ∀ u, (Gc.ecpY xc).map.cface (Gc.ecpY xc).pt u →
      extColor (Gc.icpY xc) h' a ((Gc.ecpY xc).map.edge u) ≠ extColor (Gc.icpY xc) h' a u := by
    intro u hu
    rw [← extColor_congr hi hh.2 a hu, hpt]
    have hadj : (Gc.ecpY xc).map.adj (Gc.ecpY xc).pt ((Gc.ecpY xc).map.edge u) :=
      ⟨u, hu, rlink_edge _ u⟩
    obtain ⟨y, hy, hyu⟩ := (Gc.adj_ecpY xc hp _).mp hadj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · rw [extColor_of_cface hi hh.2 a hyu]; exact ha1
    · rw [extColor_of_cface hi hh.2 a hyu]; exact ha2
  refine ⟨⟨fun u => ?_, extColor_face hi hh.2 a⟩, hpt, hnpt⟩
  rcases Gc.fband_icpY xc u with ⟨x, hux⟩ | hu
  · rcases Gc.fband_icpY xc ((Gc.ecpY xc).map.edge u) with ⟨y, hey⟩ | heu
    · rw [extColor_of_cface hi hh.2 a hux, extColor_of_cface hi hh.2 a hey]
      have hadj : (Gc.ecpY xc).map.adj (Gc.icpY xc x) (Gc.icpY xc y) := ⟨u, hux.symm, hey⟩
      obtain ⟨z, hxz, hzy⟩ := (Gc.adj_icpY xc x y).mp hadj
      rw [hh.eq_of_cface' hxz, hh.eq_of_cface' hzy.symm]
      exact hh.1 z
    · have := hB _ heu
      rw [ecpY_edge_edge_of_cface Gc xc u heu] at this
      exact fun h => this h.symm
  · exact hB u hu

end StepColorings

end Hypermap

lemma mem_bmask_of_getElem {α : Type*} :
    ∀ (m : List Bool) (R : List α) (i : ℕ) (hi : i < R.length) (hm : i < m.length),
      m[i] = true → R[i] ∈ bmask m R
  | [], _, _, _, hm, _ => by simp at hm
  | _ :: _, [], _, hi, _, _ => by simp at hi
  | b :: m, x :: R, 0, _, _, hb => by
    simp only [List.getElem_cons_zero] at hb
    simp [hb]
  | b :: m, x :: R, i + 1, hi, hm, hb => by
    have := mem_bmask_of_getElem m R i (by simpa using hi) (by simpa using hm) (by simpa using hb)
    cases b <;> simp [this]

namespace Hypermap

section YMembership

variable (G : Hypermap) (x₀ : G.Dart)

lemma ecpY_node_pt_not_mem_insertE {N : List (G.ecpY x₀).map.Dart} {L : List G.Dart}
    (hN : ∀ n ∈ N, n = (G.ecpY x₀).pt) :
    (G.ecpY x₀).map.node (G.ecpY x₀).pt ∉ (G.ecpY x₀).map.insertE (N ++ L.map (G.icpY x₀)) := by
  rw [mem_insertE_iff]
  rintro ⟨y, hy, h | h⟩ <;> rcases List.mem_append.mp hy with hy | hy
  · rw [hN y hy, node_ecpY] at h; cases h
  · obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
    exact ecpY_node_pt_ne_icpY G x₀ z h
  · rw [hN y hy, node_ecpY] at h; cases h
  · obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
    rw [node_ecpY] at h; cases h

lemma ecpY_pt_not_mem_insertE {N : List (G.ecpY x₀).map.Dart} {L : List G.Dart}
    (hN : ∀ n ∈ N, n = (G.ecpY x₀).map.node (G.ecpY x₀).pt) :
    (G.ecpY x₀).pt ∉ (G.ecpY x₀).map.insertE (N ++ L.map (G.icpY x₀)) := by
  rw [mem_insertE_iff]
  rintro ⟨y, hy, h | h⟩ <;> rcases List.mem_append.mp hy with hy | hy
  · rw [hN y hy, node_ecpY] at h; cases h
  · obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
    exact ecpY_pt_ne_icpY G x₀ z h
  · rw [hN y hy, node_ecpY] at h; cases h
  · obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
    cases h

end YMembership

end Hypermap

namespace Hypermap

/-- Transport of a contract colouring along an injection of maps commuting with `edge` and
preserving faces, the extra darts of the contract and their edges lying outside the image. -/
lemma ccColoring_comp {Gc M : Hypermap} {i : Gc.Dart → M.Dart} (hinj : Function.Injective i)
    (hedge : ∀ x, M.edge (i x) = i (Gc.edge x)) (hface : ∀ x, M.cface (i x) (i (Gc.face x)))
    {cc : List M.Dart} {k : M.Dart → Color} (hk : M.CcColoring cc k) {N : List M.Dart}
    {L : List Gc.Dart} (hcc : ∀ y, y ∈ cc ↔ y ∈ N ++ L.map i)
    (hN : ∀ n ∈ N, ∀ x, n ≠ i x ∧ M.edge n ≠ i x) : Gc.CcColoring L (k ∘ i) := by
  refine ⟨fun x => ?_, fun x => (hk.eq_of_cface (hface x)).symm⟩
  change k (i (Gc.edge x)) = k (i x) ↔ _
  rw [← hedge, hk.1, mem_insertE_congr hcc, mem_insertE_append_of_ne, mem_insertE_map hinj hedge]
  exact fun n hn => hN n hn x

/-! #### Darts of the `H` step -/

section HDarts

variable (G : Hypermap) (x₀ : G.Dart)

lemma ecpH_new_ne (hp : G.ProperCpring x₀) (x : G.Dart) :
    ((G.ecpH x₀).pt ≠ G.icpH x₀ x ∧ (G.ecpH x₀).map.edge (G.ecpH x₀).pt ≠ G.icpH x₀ x) ∧
    ((G.ecpH x₀).map.node (G.ecpH x₀).pt ≠ G.icpH x₀ x ∧
      (G.ecpH x₀).map.edge ((G.ecpH x₀).map.node (G.ecpH x₀).pt) ≠ G.icpH x₀ x) ∧
    ((G.ecpH x₀).map.face (G.ecpH x₀).pt ≠ G.icpH x₀ x ∧
      (G.ecpH x₀).map.edge ((G.ecpH x₀).map.face (G.ecpH x₀).pt) ≠ G.icpH x₀ x) := by
  refine ⟨⟨nofun, nofun⟩, ⟨?_, ?_⟩, ⟨nofun, nofun⟩⟩ <;> rw [node_ecpH _ _ hp, node_ecpY] <;> nofun

lemma ecpH_face_edge_pt (hp : G.ProperCpring x₀) (hl : G.LongCpring x₀) :
    (G.ecpH x₀).map.face ((G.ecpH x₀).map.edge (G.ecpH x₀).pt) =
      G.icpH x₀ (G.face (G.edge x₀)) := by
  have hlY := (G.longCpring_ecpY_iff x₀).mpr hp
  have h1 : G.edge x₀ ≠ G.edge (G.node x₀) := fun h => hp (G.edgePerm.injective h)
  have hl' : ¬ G.face (G.edge x₀) = G.node x₀ := hl
  simp only [ecpH, ecpNMap, ecpNFace, ecpEdge, hlY, ↓reduceIte]
  have hlU := G.longCpring_ecpU x₀
  have hp' : ¬ x₀ = G.node x₀ := hp
  simp [ecpY, ecpNMap, ecpUFace, ecpUMap, ecpUNode, h1, hl', icpH, hlU, G.face_edge_node, hp']

lemma ecpH_face_edge_face_pt (hp : G.ProperCpring x₀) :
    (G.ecpH x₀).map.face ((G.ecpH x₀).map.edge ((G.ecpH x₀).map.face (G.ecpH x₀).pt)) =
      G.icpH x₀ x₀ := by
  have hl := G.longCpring_ecpU x₀
  have hp' : ¬ x₀ = G.node x₀ := hp
  have hn := G.node_ecpY x₀
  simp only [ecpY, ecpNMap, ecpUMap] at hn
  simp [ecpY, ecpNMap, ecpNFace, ecpEdge, ecpUFace, ecpUMap, hl, G.face_edge_node, icpH, hp', hn]

lemma ecpH_edge_edge_of_cface (hp : G.ProperCpring x₀) (u : (G.ecpH x₀).map.Dart)
    (h : (G.ecpH x₀).map.cface (G.ecpH x₀).pt ((G.ecpH x₀).map.edge u)) :
    (G.ecpH x₀).map.edge ((G.ecpH x₀).map.edge u) = u := by
  rw [cface_ecpH _ _ hp, face_face_ecpH_pt _ _ hp, face_ecpH_pt] at h
  change (G.ecpY x₀).map.ecpEdge u = EcpDart.icpX ∨ (G.ecpY x₀).map.ecpEdge u =
    EcpDart.icp (G.ecpY x₀).pt ∨
    (G.ecpY x₀).map.ecpEdge u = EcpDart.icp (EcpDart.icp EcpDart.icpX) at h
  rcases h with h | h | h <;> rcases u with _ | _ | (_ | _ | (_ | _ | _)) <;> simp [ecpEdge] at h ⊢

lemma not_cface_ecpH_pt_icpH (hp : G.ProperCpring x₀) (x : G.Dart) :
    ¬ (G.ecpH x₀).map.cface (G.ecpH x₀).pt (G.icpH x₀ x) := by
  rw [cface_ecpH _ _ hp, face_face_ecpH_pt _ _ hp, face_ecpH_pt]
  rintro (h | h | h) <;> cases h

end HDarts

end Hypermap

namespace Hypermap

section MoreStepColorings

variable {Gc : Hypermap} (xc : Gc.Dart) {h' : Gc.Dart → Color}

lemma ecpK_face_icpX : (Gc.ecpK xc).map.face EcpDart.icpX = Gc.icpK xc (Gc.node xc) := by
  have e : Gc.node^[Function.minimalPeriod Gc.node xc - (Function.minimalPeriod Gc.node xc - 1)]
      xc = Gc.node xc := Gc.ecpR'_eq xc
  simp [ecpK, ecpR', ecpR, ecpNMap, ecpNFace, icpK, e]

lemma ecpK_face_icpXe (hl : xc ≠ Gc.node (Gc.node xc)) :
    (Gc.ecpK xc).map.face EcpDart.icpXe = Gc.icpK xc (Gc.face (Gc.edge xc)) := by
  have e : Gc.node^[Function.minimalPeriod Gc.node xc - (Function.minimalPeriod Gc.node xc - 1)]
      xc = Gc.node xc := Gc.ecpR'_eq xc
  have hl' : Gc.LongCpring (Gc.node xc) := by
    unfold LongCpring; rw [Gc.face_edge_node]; exact hl
  simp [ecpK, ecpR', ecpR, ecpNMap, ecpNFace, icpK, e, hl', Gc.face_edge_node]

/-- A colouring of `Gc` in which `node xc` and `face (edge xc)` have different colours is also a
colouring of the `K` map. -/
lemma coloring_ecpK_extColor (hh : Gc.Coloring h') (d : Color)
    (hne : h' (Gc.node xc) ≠ h' (Gc.face (Gc.edge xc))) :
    (Gc.ecpK xc).map.Coloring (extColor (Gc.icpK xc) h' d) := by
  have hi := Gc.cface_icpK xc
  have hl : xc ≠ Gc.node (Gc.node xc) := by
    intro e
    apply hne
    conv_rhs => rw [e, Gc.face_edge_node]
  have hX : extColor (Gc.icpK xc) h' d (EcpDart.icpX : (Gc.ecpK xc).map.Dart) =
      h' (Gc.node xc) := by
    rw [← extColor_face hi hh.2 d, ecpK_face_icpX, extColor_apply hi hh.2]
  have hXe : extColor (Gc.icpK xc) h' d (EcpDart.icpXe : (Gc.ecpK xc).map.Dart) =
      h' (Gc.face (Gc.edge xc)) := by
    rw [← extColor_face hi hh.2 d, ecpK_face_icpXe xc hl, extColor_apply hi hh.2]
  refine ⟨fun u => ?_, extColor_face hi hh.2 d⟩
  rcases u with _ | _ | x
  · change extColor (Gc.icpK xc) h' d (EcpDart.icpXe : (Gc.ecpK xc).map.Dart) ≠
      extColor (Gc.icpK xc) h' d (EcpDart.icpX : (Gc.ecpK xc).map.Dart)
    rw [hX, hXe]; exact fun h => hne h.symm
  · change extColor (Gc.icpK xc) h' d (EcpDart.icpX : (Gc.ecpK xc).map.Dart) ≠
      extColor (Gc.icpK xc) h' d (EcpDart.icpXe : (Gc.ecpK xc).map.Dart)
    rw [hX, hXe]; exact hne
  · change extColor _ _ _ (Gc.icpK xc (Gc.edge x)) ≠ extColor _ _ _ (Gc.icpK xc x)
    rw [extColor_apply hi hh.2, extColor_apply hi hh.2]
    exact hh.1 x

/-- A colouring of `Gc` extends to the `H` map, the new face taking any colour `a` different
from those of `node xc`, `xc` and `face (edge xc)`. -/
lemma coloring_ecpH_extColor (hh : Gc.Coloring h') (a : Color) (ha1 : h' (Gc.node xc) ≠ a)
    (ha2 : h' xc ≠ a) (ha3 : h' (Gc.face (Gc.edge xc)) ≠ a) :
    (Gc.ecpH xc).map.Coloring (extColor (Gc.icpH xc) h' a) ∧
      extColor (Gc.icpH xc) h' a (Gc.ecpH xc).pt = a ∧
      extColor (Gc.icpH xc) h' a ((Gc.ecpH xc).map.node (Gc.ecpH xc).pt) = h' (Gc.node xc) := by
  have hi := Gc.cface_icpH xc
  have hp := properCpring_of_coloring hh xc
  have hpt : extColor (Gc.icpH xc) h' a (Gc.ecpH xc).pt = a :=
    extColor_default _ _ _ (not_cface_ecpH_pt_icpH Gc xc hp)
  have hnpt : extColor (Gc.icpH xc) h' a ((Gc.ecpH xc).map.node (Gc.ecpH xc).pt) =
      h' (Gc.node xc) :=
    extColor_of_cface hi hh.2 a (Gc.cface_node_ecpH xc hp)
  have hB : ∀ u, (Gc.ecpH xc).map.cface (Gc.ecpH xc).pt u →
      extColor (Gc.icpH xc) h' a ((Gc.ecpH xc).map.edge u) ≠ extColor (Gc.icpH xc) h' a u := by
    intro u hu
    rw [← extColor_congr hi hh.2 a hu, hpt]
    have hadj : (Gc.ecpH xc).map.adj (Gc.ecpH xc).pt ((Gc.ecpH xc).map.edge u) :=
      ⟨u, hu, rlink_edge _ u⟩
    obtain ⟨y, hy, hyu⟩ := (Gc.adj_ecpH xc hp _).mp hadj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · rw [extColor_of_cface hi hh.2 a hyu]; exact ha1
    · rw [extColor_of_cface hi hh.2 a hyu]; exact ha2
    · rw [extColor_of_cface hi hh.2 a hyu]; exact ha3
  refine ⟨⟨fun u => ?_, extColor_face hi hh.2 a⟩, hpt, hnpt⟩
  rcases Gc.fband_icpH xc u with ⟨x, hux⟩ | hu
  · rcases Gc.fband_icpH xc ((Gc.ecpH xc).map.edge u) with ⟨y, hey⟩ | heu
    · rw [extColor_of_cface hi hh.2 a hux, extColor_of_cface hi hh.2 a hey]
      have hadj : (Gc.ecpH xc).map.adj (Gc.icpH xc x) (Gc.icpH xc y) := ⟨u, hux.symm, hey⟩
      obtain ⟨z, hxz, hzy⟩ := (Gc.adj_icpH xc x y).mp hadj
      rw [hh.eq_of_cface' hxz, hh.eq_of_cface' hzy.symm]
      exact hh.1 z
    · have := hB _ heu
      rw [ecpH_edge_edge_of_cface Gc xc hp u heu] at this
      exact fun h => this h.symm
  · exact hB u hu

/-- A colouring of `Gc` in which `node xc` and `face (edge xc)` have the same colour is also a
colouring of the merged map. -/
lemma coloring_ecpA (hh : Gc.Coloring h') (heq : h' (Gc.node xc) = h' (Gc.face (Gc.edge xc))) :
    (Gc.ecpA xc).map.Coloring h' := by
  have hF := hh.2
  have hE := hh.1
  have hfe : h' (Gc.edge xc) = h' (Gc.node xc) := by rw [heq, hF]
  have hnn : h' (Gc.edge (Gc.node (Gc.node xc))) = h' (Gc.node xc) :=
    eq_edge_node_of_face hF _
  refine ⟨fun x => ?_, fun x => ?_⟩
  · change h' (Gc.ecpAEdge xc x) ≠ h' x
    unfold ecpAEdge
    by_cases h1 : Gc.cface (Gc.edge xc) (Gc.node xc)
    · by_cases h2 : x = xc
      · simp only [h1, not_true_eq_false, ↓reduceIte, h2]
        rw [hnn, ← hfe]; exact hE xc
      · by_cases h3 : x = Gc.node (Gc.node xc)
        · rw [h3] at h2
          simp only [h1, h2, h3, not_true_eq_false, ↓reduceIte]
          rw [hfe, ← hnn]; exact hE _
        · simp only [h1, h2, h3, not_true_eq_false, ↓reduceIte]
          exact hE x
    · simp only [h1, not_false_eq_true, ↓reduceIte]
      exact hE x
  · change h' (Gc.ecpAFace xc x) = h' x
    unfold ecpAFace
    split_ifs with h1 h2 h3
    · exact hF x
    · rw [h2]; exact hfe.symm
    · rw [← hF x, h3, heq]
    · exact hF x

end MoreStepColorings

end Hypermap

namespace Hypermap

/-- When every entry of a list is selected, the colour propagates from the head to the entry
after the end. -/
lemma head_eq_of_bmask_not_eq_nil {α : Type*} (h : α → Color) :
    ∀ (R : List α) (m : List Bool) (z : α) (hR : 0 < R.length), m.length = R.length →
      (∀ i (hi : i < R.length) (hm : i < m.length), m[i] = true →
        h R[i] = h ((R ++ [z])[i + 1]'(by simp; omega))) →
      bmask (m.map not) R = [] → h R[0] = h z
  | [], _, _, hR, _, _, _ => by simp at hR
  | _ :: _, [], _, _, hm, _, _ => by simp at hm
  | y :: R, b :: m, z, _, hm, hprop, he => by
    cases b with
    | false => simp [bmask_cons_cons] at he
    | true =>
      simp only [List.map_cons, Bool.not_true, bmask_cons_cons, Bool.false_eq_true,
        ↓reduceIte] at he
      have h0 := hprop 0 (by simp) (by simp) rfl
      simp only [List.getElem_cons_zero, List.cons_append, List.getElem_cons_succ] at h0 ⊢
      rw [h0]
      cases R with
      | nil => simp
      | cons w R =>
        simp only [List.cons_append, List.getElem_cons_zero]
        refine head_eq_of_bmask_not_eq_nil h (w :: R) m z (by simp) (by simpa using hm) ?_ he
        intro i hi hmi hb
        have := hprop (i + 1) (by simp at hi ⊢; omega) (by simp; omega) (by simpa using hb)
        simpa using this

variable {G : Hypermap}

/-- The last dart of a configuration ring is the `node` of its first. -/
lemma cpring_getElem_last (x₀ : G.Dart) (hL : 0 < (G.cpring x₀).length) :
    (G.cpring x₀)[(G.cpring x₀).length - 1] = G.node (G.cpring x₀)[0] := by
  rw [getElem_cpring, getElem_cpring, ← Function.iterate_succ_apply' G.node]
  have hl := G.size_cpring x₀
  rw [hl] at hL ⊢
  rw [show Function.minimalPeriod G.node x₀ + 1 - (Function.minimalPeriod G.node x₀ - 1) = 2 by
      omega,
    show (Function.minimalPeriod G.node x₀ + 1 - 0).succ = 2 + Function.minimalPeriod G.node x₀ by
      omega, Function.iterate_add_apply, Function.iterate_minimalPeriod]

/-- In a contract colouring, a contracted dart `node y` has the colour of `y`. -/
lemma ccColoring_node_propagate {cc : List G.Dart} {k : G.Dart → Color} (hk : G.CcColoring cc k)
    {y : G.Dart} (hmem : G.node y ∈ cc) : k (G.node y) = k y := by
  rw [← (hk.1 _).mpr ((mem_insertE_iff _ _).mpr ⟨_, hmem, Or.inl rfl⟩)]
  exact eq_edge_node_of_face hk.2 y

/-- Membership of a dart outside the image of an injection commuting with `edge`. -/
lemma mem_insertE_append_map_of_not_mem {Gc M : Hypermap} {i : Gc.Dart → M.Dart}
    (hedge : ∀ x, M.edge (i x) = i (Gc.edge x)) {N : List M.Dart} {L : List Gc.Dart}
    {y : M.Dart} (hy : ∀ w, y ≠ i w) :
    y ∈ M.insertE (N ++ L.map i) ↔ ∃ n ∈ N, y = n ∨ y = M.edge n := by
  rw [mem_insertE_iff]
  constructor
  · rintro ⟨z, hz, hyz⟩
    rcases List.mem_append.mp hz with hz | hz
    · exact ⟨z, hz, hyz⟩
    · obtain ⟨w, -, rfl⟩ := List.mem_map.mp hz
      rcases hyz with h | h
      · exact absurd h (hy w)
      · rw [hedge] at h; exact absurd h (hy _)
  · rintro ⟨z, hz, hyz⟩
    exact ⟨z, List.mem_append_left _ hz, hyz⟩

end Hypermap

/-- The ring of the map of a program. -/
noncomputable abbrev cpRing (cp : Cprog) : List (cpmap cp).map.Dart :=
  (cpmap cp).map.cpring (cpmap cp).pt

/-- The statement of Gonthier's `cfctr_correct` for one program: a contract colouring of the map
of `cp`, for the contract selecting the ring edges `mr` and the kernel edges `mc`, induces a
colouring of the map of the contracted program `cpc` whose ring colours are those of the ring
darts of `cp` not selected by `mr`. -/
def CfctrCorrect (cp : Cprog) : Prop :=
  ∀ (mr mc : List Bool) (cpc : Cprog), cfctr mr mc cp = some cpc → mr.length = cprsize cp →
    mc.length = ctrmsize cp → ∀ k : (cpmap cp).map.Dart → Color,
      (cpmap cp).map.CcColoring (bmask mr (cpRing cp) ++ bmask mc (ctrenum cp)) k →
      ∃ k' : (cpmap cpc).map.Dart → Color, (cpmap cpc).map.Coloring k' ∧
        (cpRing cpc).map k' = (bmask (mr.map not) (cpRing cp)).map k

lemma cpRing_r (n : ℕ) (cp : Cprog) : cpRing (.r n :: cp) = rot n (cpRing cp) :=
  (cpmap cp).map.cpring_ecpR (cpmap cp).pt n

/-- The rotation case of Gonthier's `cfctr_correct`. -/
lemma cfctrCorrect_r (n : ℕ) {cp : Cprog} (ih : CfctrCorrect cp) :
    CfctrCorrect (.r n :: cp) := by
  intro mr mc cpc h hlen hmc
  simp only [cfctr, Option.map_eq_some_iff] at h
  obtain ⟨c, hc, rfl⟩ := h
  have hlr : (cpRing cp).length = cprsize cp := Hypermap.size_ring_cpmap_of_cubic
    (cubicProg_of_configProg (configProg_of_cfctr _ _ _ _ hc))
  have hlen' : (rotr n mr).length = cprsize cp := by rw [length_rotr]; exact hlen
  set mr' := rotr n mr with hmr'
  set c' := (mr'.take n).countP (!·)
  have hmr : mr = rot n mr' := (rot_rotr n mr).symm
  rw [cpRing_r, cpRing_r]
  change ∀ k : (cpmap cp).map.Dart → Color,
    (cpmap cp).map.CcColoring (bmask mr (rot n (cpRing cp)) ++ bmask mc (ctrenum cp)) k →
    ∃ k' : (cpmap c).map.Dart → Color, (cpmap c).map.Coloring k' ∧
      (rot c' (cpRing c)).map k' = (bmask (mr.map not) (rot n (cpRing cp))).map k
  intro k hk
  have hk' : (cpmap cp).map.CcColoring (bmask mr' (cpRing cp) ++ bmask mc (ctrenum cp)) k := by
    refine (Hypermap.ccColoring_congr fun y => ?_).mp hk
    rw [List.mem_append, List.mem_append, hmr, bmask_rot n (by rw [hlen', hlr]), mem_rot]
  obtain ⟨k', hk'c, hk'r⟩ := ih _ _ c hc hlen' hmc k hk'
  refine ⟨k', hk'c, ?_⟩
  rw [map_rot, hk'r, hmr, map_rot, bmask_rot n (by rw [List.length_map, hlen', hlr]), map_rot,
    ← List.map_take, count_true_map_not, ← countP_not_eq_count_false]

lemma cpRing_tail_length (cp : Cprog) : (cpRing cp).tail.length + 1 = cprsize cp := by
  rw [List.length_tail, Hypermap.size_ring_cpmap]
  have := List.length_pos_of_ne_nil ((cpmap cp).map.cpring_ne_nil (cpmap cp).pt)
  rw [Hypermap.size_ring_cpmap] at this
  omega

/-- The `Y` case of Gonthier's `cfctr_correct`. -/
lemma cfctrCorrect_y {s : CpStep} {cp : Cprog} (ih : CfctrCorrect (s :: cp)) :
    CfctrCorrect (.y :: s :: cp) := by
  intro mr mc cpc h hlen hmc
  match mr, mc, h with
  | [], _, h => cases h
  | [_], _, h => cases h
  | _ :: _ :: _, [], h => cases h
  | b1 :: b2 :: mr0, b3 :: mc0, h =>
  simp only [cfctr] at h
  by_cases hn : nsp b1 b2 b3 = true
  · simp [hn] at h
  simp only [hn, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
  obtain ⟨c, hc, rfl⟩ := h
  -- the map of `s :: cp` and the new `Y` map
  set P := s :: cp with hP
  set G := (cpmap P).map
  set x₀ := (cpmap P).pt
  have hcub : cubicProg P = true := cubicProg_of_configProg (configProg_of_cfctr _ _ _ _ hc)
  have hp : G.ProperCpring x₀ := Hypermap.cpmap_proper hcub
  have hring : cpRing (.y :: P) = (G.ecpY x₀).map.node (G.ecpY x₀).pt :: (G.ecpY x₀).pt ::
      (cpRing P).tail.map (G.icpY x₀) := G.cpring_ecpY x₀
  have hRP : cpRing P = G.node x₀ :: (cpRing P).tail := G.head_cpring x₀
  have hlenT : mr0.length = (cpRing P).tail.length := by
    have := cpRing_tail_length P
    simp only [List.length_cons, cprsize_y] at hlen
    omega
  rw [hring]
  change ∀ k : (G.ecpY x₀).map.Dart → Color, (G.ecpY x₀).map.CcColoring
    (bmask (b1 :: b2 :: mr0) ((G.ecpY x₀).map.node (G.ecpY x₀).pt :: (G.ecpY x₀).pt ::
      (cpRing P).tail.map (G.icpY x₀)) ++
      bmask (b3 :: mc0) ((G.node x₀ :: ctrenum P).map (G.icpY x₀))) k → _
  intro k hk
  have hT : (cpRing P).tail.length + 1 = cprsize P := cpRing_tail_length P
  set T := (cpRing P).tail
  set E := ctrenum P
  set nY := (G.ecpY x₀).map.node (G.ecpY x₀).pt
  set Y := (G.ecpY x₀).pt
  have e1 : bmask (b1 :: b2 :: mr0) (nY :: Y :: T.map (G.icpY x₀)) =
      ((if b1 then [nY] else []) ++ (if b2 then [Y] else [])) ++ (bmask mr0 T).map (G.icpY x₀) := by
    rw [map_bmask]; cases b1 <;> cases b2 <;> rfl
  have e2 : bmask (b3 :: mc0) ((G.node x₀ :: E).map (G.icpY x₀)) =
      ((if b3 then [G.node x₀] else []) ++ bmask mc0 E).map (G.icpY x₀) := by
    rw [List.map_cons, List.map_append, map_bmask]; cases b3 <;> rfl
  have e3 : bmask (b3 :: mr0) (cpRing P) = (if b3 then [G.node x₀] else []) ++ bmask mr0 T := by
    rw [hRP]; cases b3 <;> rfl
  have hcc : ∀ y, y ∈ bmask (b1 :: b2 :: mr0) (nY :: Y :: T.map (G.icpY x₀)) ++
      bmask (b3 :: mc0) ((G.node x₀ :: E).map (G.icpY x₀)) ↔
      y ∈ ((if b1 then [nY] else []) ++ (if b2 then [Y] else [])) ++
        (bmask (b3 :: mr0) (cpRing P) ++ bmask mc0 E).map (G.icpY x₀) := by
    intro y
    rw [e1, e2, e3]
    simp only [List.map_append, List.mem_append]
    tauto
  have hk' : G.CcColoring (bmask (b3 :: mr0) (cpRing P) ++ bmask mc0 E) (k ∘ G.icpY x₀) :=
    Hypermap.ccColoring_icpY G x₀ hk hcc (by
      intro n hn
      rw [List.mem_append] at hn
      rcases hn with hn | hn
      · split_ifs at hn
        · exact Or.inl (List.mem_singleton.mp hn)
        · exact absurd hn List.not_mem_nil
      · split_ifs at hn
        · exact Or.inr (List.mem_singleton.mp hn)
        · exact absurd hn List.not_mem_nil)
  have hmcl : mc0.length = ctrmsize P := by
    have e : ctrmsize (.y :: P) = ctrmsize P + 1 := rfl
    simp only [List.length_cons, e] at hmc
    omega
  -- basic colour facts in the `Y` map
  have kN : k nY = k (G.icpY x₀ (G.node x₀)) := hk.eq_of_cface (G.cface_node_ecpY x₀)
  have kEnY : k ((G.ecpY x₀).map.edge nY) = k Y :=
    Hypermap.eq_edge_node_of_face hk.2 Y
  have kEY : k ((G.ecpY x₀).map.edge Y) = k (G.icpY x₀ x₀) := by
    rw [← hk.2, Hypermap.ecpY_face_edge_pt G x₀ hp]
  have hmem : ∀ y, k ((G.ecpY x₀).map.edge y) = k y ↔
      y ∈ (G.ecpY x₀).map.insertE (((if b1 then [nY] else []) ++ (if b2 then [Y] else [])) ++
        (bmask (b3 :: mr0) (cpRing P) ++ bmask mc0 E).map (G.icpY x₀)) := fun y =>
    (hk.1 y).trans (Hypermap.mem_insertE_congr hcc y)
  -- the contracted map
  set Gc := (cpmap c).map
  set xc := (cpmap c).pt
  have hRc : cpRing c = Gc.node xc :: (cpRing c).tail := Gc.head_cpring xc
  -- propagation along the ring of `P`
  have hprop : ∀ i (hi : i + 1 < (cpRing P).length) (hm : i < (b3 :: mr0).length),
      (b3 :: mr0)[i] = true →
        (k ∘ G.icpY x₀) (cpRing P)[i] = (k ∘ G.icpY x₀) (cpRing P)[i + 1] := by
    intro i hi hm hb
    exact Hypermap.ccColoring_ring_propagate hk' x₀ i hi (List.mem_append_left _
      (mem_bmask_of_getElem _ _ i (by omega) hm hb))
  have hlenR : (b3 :: mr0).length = (cpRing P).length := by
    rw [hRP]; simp [hlenT]
  have e4 : ∀ m : List Bool,
      (bmask m (T.map (G.icpY x₀))).map k = (bmask m T).map (k ∘ G.icpY x₀) :=
    fun m => by rw [map_bmask, map_bmask, List.map_map]
  suffices key : ∀ cpc' : Cprog, cpc' = (if (b1 || b2) = true then c else
        (if b3 = true then CpStep.u else CpStep.y) :: c) →
      ∀ h' : Gc.Dart → Color, Gc.Coloring h' →
      (cpRing c).map h' = (bmask ((b3 :: mr0).map not) (cpRing P)).map (k ∘ G.icpY x₀) →
      ∃ k' : (cpmap cpc').map.Dart → Color, (cpmap cpc').map.Coloring k' ∧
        (cpRing cpc').map k' =
        (bmask ((b1 :: b2 :: mr0).map not) (nY :: Y :: T.map (G.icpY x₀))).map k by
    obtain ⟨h', hh', Eh⟩ := ih (b3 :: mr0) mc0 c hc (by simp only [List.length_cons]; omega)
      hmcl (k ∘ G.icpY x₀) hk'
    exact key _ rfl h' hh' Eh
  unfold nsp at hn
  cases b1 <;> cases b2 <;> cases b3 <;>
    simp only [Bool.or_true, Bool.or_false, Bool.true_and,
      Bool.false_and, Bool.and_true, ↓reduceIte, Bool.false_eq_true, not_true_eq_false,
      not_false_eq_true] at hn ⊢
  · -- b1 = b2 = b3 = false: a new `Y` step
    intro cpc' hcpc h' hh' Eh
    subst hcpc
    have hpc : Gc.ProperCpring xc := Hypermap.properCpring_of_coloring hh' xc
    have hringc : cpRing (.y :: c) = (Gc.ecpY xc).map.node (Gc.ecpY xc).pt :: (Gc.ecpY xc).pt ::
        (cpRing c).tail.map (Gc.icpY xc) := Gc.cpring_ecpY xc
    rw [hRc] at Eh
    rw [hRP] at Eh
    simp only [List.map_cons, Bool.not_false, bmask_cons_cons, ↓reduceIte,
      List.cons.injEq] at Eh
    obtain ⟨hb, Et⟩ := Eh
    have hTc : (cpRing c).tail = xc :: ((cpRing c).drop 2) := by
      have := Gc.head_proper_cpring xc hpc
      change (Gc.cpring xc).tail = xc :: (Gc.cpring xc).drop 2
      rw [this]
      rfl
    have hT0 : T = x₀ :: (cpRing P).drop 2 := by
      have := G.head_proper_cpring x₀ hp
      change (G.cpring x₀).tail = x₀ :: (G.cpring x₀).drop 2
      rw [this]
      rfl
    have hb2 : (k ∘ G.icpY x₀) x₀ = h' xc := by
      refine Hypermap.head_bmask_not (k ∘ G.icpY x₀) T mr0 (h' xc) _ x₀ _ hT0 hlenT ?_
        (by rw [← Et, hTc]; rfl)
      intro i hi hm hb'
      have e5 : ∀ j (hj : j < T.length), T[j] = (cpRing P)[j + 1]'(by
          have := congrArg List.length hRP; simp at this; omega) := by
        intro j hj
        simp only [hRP, List.getElem_cons_succ]
      rw [e5 i (by omega), e5 (i + 1) hi]
      exact hprop (i + 1) (by have := congrArg List.length hRP; simp at this; omega)
        (by simp; omega) (by simpa using hb')
    have hne1 : k nY ≠ k Y := by
      intro e
      have := (hmem nY).not.mpr (Hypermap.ecpY_node_pt_not_mem_insertE G x₀ (N := [])
        (by simp))
      exact this (kEnY.trans e.symm)
    have hne2 : k (G.icpY x₀ x₀) ≠ k Y := by
      intro e
      have := (hmem Y).not.mpr (Hypermap.ecpY_pt_not_mem_insertE G x₀ (N := []) (by simp))
      exact this (kEY.trans e)
    obtain ⟨hcol, hpt, hnpt⟩ := Hypermap.coloring_ecpY_extColor xc hh' (k Y)
      (fun e => hne1 (kN.trans (hb.symm.trans e))) (fun e => hne2 (hb2.trans e))
    rw [hringc]
    refine ⟨Hypermap.extColor (Gc.icpY xc) h' (k Y), hcol, ?_⟩
    change List.map (Hypermap.extColor (Gc.icpY xc) h' (k Y) : (Gc.ecpY xc).map.Dart → Color)
      ((Gc.ecpY xc).map.node (Gc.ecpY xc).pt :: (Gc.ecpY xc).pt ::
        (cpRing c).tail.map (Gc.icpY xc)) = _
    rw [List.map_cons, List.map_cons, hnpt, hpt, hb, List.map_map]
    simp only [List.map_cons, Bool.not_false, bmask_cons_cons, ↓reduceIte, Function.comp_apply,
      ← kN, e4, ← Et]
    congr 2
    exact List.map_congr_left fun x _ => Hypermap.extColor_apply (Gc.cface_icpY xc) hh'.2 _ x
  · -- b3 = true: a new `U` step
    intro cpc' hcpc h' hh' Eh
    subst hcpc
    have hringc : cpRing (.u :: c) = (Gc.ecpU xc).map.node (Gc.ecpU xc).pt :: (Gc.ecpU xc).pt ::
        (cpRing c).map (Gc.icpU xc) := Gc.cpring_ecpU xc
    have hb : (k ∘ G.icpY x₀) (G.node x₀) = h' (Gc.node xc) :=
      Hypermap.head_bmask_not (k ∘ G.icpY x₀) (cpRing P) (true :: mr0) _ ((cpRing c).tail.map h')
        (G.node x₀) T hRP hlenR hprop (by rw [← Eh, hRc]; rfl)
    have hne1 : k nY ≠ k Y := by
      intro e
      have := (hmem nY).not.mpr (Hypermap.ecpY_node_pt_not_mem_insertE G x₀ (N := [])
        (by simp))
      exact this (kEnY.trans e.symm)
    obtain ⟨hcol, hpt, hnpt⟩ := Hypermap.coloring_ecpU_extColor xc hh' (k Y)
      (fun e => hne1 (kN.trans (hb.trans e)))
    rw [hringc]
    refine ⟨Hypermap.extColor (Gc.icpU xc) h' (k Y), hcol, ?_⟩
    change List.map (Hypermap.extColor (Gc.icpU xc) h' (k Y) : (Gc.ecpU xc).map.Dart → Color)
      ((Gc.ecpU xc).map.node (Gc.ecpU xc).pt :: (Gc.ecpU xc).pt ::
        (cpRing c).map (Gc.icpU xc)) = _
    rw [List.map_cons, List.map_cons, hnpt, hpt, ← hb, List.map_map]
    rw [hRP] at Eh
    simp only [List.map_cons, Bool.not_false, Bool.not_true, bmask_cons_cons, ↓reduceIte,
      Bool.false_eq_true, Function.comp_apply, ← kN, e4] at Eh ⊢
    rw [← Eh]
    congr 2
    exact List.map_congr_left fun x _ => Hypermap.extColor_apply (Gc.cface_icpU xc) hh'.2 _ x
  · -- b2 = true
    intro cpc' hcpc h' hh' Eh
    subst hcpc
    refine ⟨h', hh', ?_⟩
    rw [Eh, hRP]
    simp only [List.map_cons, Bool.not_false, Bool.not_true, bmask_cons_cons, ↓reduceIte,
      Bool.false_eq_true, e4, List.cons.injEq, and_true]
    exact kN.symm
  · -- b1 = true
    intro cpc' hcpc h' hh' Eh
    subst hcpc
    refine ⟨h', hh', ?_⟩
    rw [Eh, hRP]
    simp only [List.map_cons, Bool.not_false, Bool.not_true, bmask_cons_cons, ↓reduceIte,
      Bool.false_eq_true, e4, List.cons.injEq, and_true, Function.comp_apply]
    rw [← kN, ← kEnY]
    exact ((hmem nY).mpr ((Hypermap.mem_insertE_iff _ _).mpr ⟨nY, by simp, Or.inl rfl⟩)).symm

/-- The initial `Y` case of Gonthier's `cfctr_correct`. -/
lemma cfctrCorrect_y0 : CfctrCorrect [.y] := by
  intro mr mc cpc h hlen hmc
  match mr, h, hlen with
  | [b1, b2, b3], h, _ =>
  simp only [cfctr] at h
  by_cases hn : nsp b1 b2 b3 = true
  · simp [hn] at h
  simp only [hn, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
  subst h
  set H := (cpmap0.ecpY true).map
  set nY := H.node (cpmap0.ecpY true).pt
  set Y := (cpmap0.ecpY true).pt
  set t := cpmap0.icpY true true
  have hring : cpRing [.y] = [nY, Y, t] := by
    have := cpmap0.cpring_ecpY true
    rw [cpring0] at this
    exact this
  rw [hring]
  change ∀ k : H.Dart → Color,
    H.CcColoring (bmask [b1, b2, b3] [nY, Y, t] ++ bmask mc ([] : List H.Dart)) k → _
  intro k hk
  rw [bmask_nil_right, List.append_nil] at hk
  generalize hcpc : (if (b1 || b2 || b3) = true then [] else [CpStep.y]) = cpc2
  have hp : cpmap0.ProperCpring true := by intro h; cases h
  have kEnY : k (H.edge nY) = k Y := Hypermap.eq_edge_node_of_face hk.2 Y
  have kEY : k (H.edge Y) = k (cpmap0.icpY true true) := by
    rw [← hk.2, Hypermap.ecpY_face_edge_pt cpmap0 true hp]
  have kN : k nY = k (cpmap0.icpY true false) := hk.eq_of_cface (cpmap0.cface_node_ecpY true)
  have kEt : H.edge t = cpmap0.icpY true false := rfl
  have mnY : nY ∈ H.insertE (bmask [b1, b2, b3] [nY, Y, t]) ↔ b1 = true := by
    simp only [nY]; rw [Hypermap.node_ecpY]; cases b1 <;> cases b2 <;> cases b3 <;> decide
  have mY : Y ∈ H.insertE (bmask [b1, b2, b3] [nY, Y, t]) ↔ b2 = true := by
    simp only [nY]; rw [Hypermap.node_ecpY]; cases b1 <;> cases b2 <;> cases b3 <;> decide
  have mt : t ∈ H.insertE (bmask [b1, b2, b3] [nY, Y, t]) ↔ b3 = true := by
    simp only [nY]; rw [Hypermap.node_ecpY]; cases b1 <;> cases b2 <;> cases b3 <;> decide
  have hEnY := (hk.1 nY).trans mnY
  have hEY := (hk.1 Y).trans mY
  have hEt := (hk.1 t).trans mt
  rw [kEnY] at hEnY
  rw [kEY] at hEY
  rw [kEt] at hEt
  unfold nsp at hn
  cases b1 <;> cases b2 <;> cases b3 <;>
    simp only [Bool.or_true, Bool.or_false, Bool.true_and, Bool.false_and, Bool.and_true,
      ↓reduceIte, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, iff_false,
      iff_true] at hn hEnY hEY hEt hcpc ⊢ <;> subst hcpc
  · -- no contraction: the same map
    refine ⟨k, ⟨fun x hx => ?_, hk.2⟩, ?_⟩
    · obtain ⟨y, hy, -⟩ := (Hypermap.mem_insertE_iff _ _).mp ((hk.1 x).mp hx)
      simp [bmask_cons_cons] at hy
    · rw [hring]; rfl
  · -- the third ring edge is contracted
    refine ⟨(fun b : Bool => if b then k Y else k nY : (cpmap []).map.Dart → Color),
      ⟨fun b => ?_, fun b => rfl⟩, ?_⟩
    · cases b
      · exact hEnY
      · exact fun e => hEnY e.symm
    · rw [show cpRing [] = [false, true] from cpring0 true]; rfl
  · -- the second ring edge is contracted
    refine ⟨k ∘ cpmap0.icpY true, ⟨fun b => ?_, fun b => rfl⟩, ?_⟩
    · cases b
      · exact fun e => hEt e.symm
      · exact hEt
    · rw [show cpRing [] = [false, true] from cpring0 true]
      change [k (cpmap0.icpY true false), k t] = [k nY, k t]
      rw [kN]
  · -- the first ring edge is contracted
    have e0 : k (cpmap0.icpY true false) = k Y := kN.symm.trans hEnY.symm
    refine ⟨k ∘ cpmap0.icpY true, ⟨fun b => ?_, fun b => rfl⟩, ?_⟩
    · cases b
      · exact fun e => hEY (e.trans e0)
      · exact fun e => hEY (e.symm.trans e0)
    · rw [show cpRing [] = [false, true] from cpring0 true]
      change [k (cpmap0.icpY true false), k t] = [k Y, k t]
      rw [e0]

/-- The `H` case of Gonthier's `cfctr_correct`. -/
lemma cfctrCorrect_h {cp : Cprog} (ih : CfctrCorrect cp) : CfctrCorrect (.h :: cp) := by
  intro mr mc cpc h hlen hmc
  match mr, mc, h with
  | [], _, h => cases h
  | [_], _, h => cases h
  | _ :: _ :: _, [], h => cases h
  | _ :: _ :: _, [_], h => cases h
  | _ :: _ :: _, [_, _], h => cases h
  | b1 :: b2 :: mr0, b3 :: b4 :: b5 :: mc0, h =>
  simp only [cfctr] at h
  by_cases hn : (nsp b3 b1 b4 || nsp b3 b2 b5) = true
  · simp [hn] at h
  by_cases hall : (b1 && b2 && mr0.all id) = true
  · simp [hn, hall] at h
  simp only [hn, hall, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
  obtain ⟨c, hc, rfl⟩ := h
  set G := (cpmap cp).map
  set x₀ := (cpmap cp).pt
  have hcfg : configProg cp = true := configProg_of_cfctr _ _ _ _ hc
  have hcub : cubicProg cp = true := cubicProg_of_configProg hcfg
  have hp : G.ProperCpring x₀ := Hypermap.cpmap_proper hcub
  have hLG : (cpRing cp).length = cprsize cp := Hypermap.size_ring_cpmap cp
  have hl : G.LongCpring x₀ := (G.size_long_cpring x₀).mpr (by
    have := three_le_cprsize hcfg; change 2 < (cpRing cp).length; omega)
  have hRG : cpRing cp = G.node x₀ :: x₀ :: (cpRing cp).drop 2 := G.head_proper_cpring x₀ hp
  have hD : (cpRing cp).drop 2 = G.face (G.edge x₀) :: (cpRing cp).drop 3 := by
    change (G.cpring x₀).drop 2 = G.face (G.edge x₀) :: (G.cpring x₀).drop 3
    conv_lhs => rw [G.head_long_cpring x₀ hl]
    rfl
  have hring : cpRing (.h :: cp) = (G.ecpH x₀).map.node (G.ecpH x₀).pt :: (G.ecpH x₀).pt ::
      ((cpRing cp).drop 2).map (G.icpH x₀) := G.cpring_ecpH x₀ hp
  have hlenD : mr0.length = ((cpRing cp).drop 2).length := by
    simp only [List.length_cons, cprsize_h] at hlen
    rw [List.length_drop]; omega
  have hmcl : mc0.length = ctrmsize cp := by
    have e : ctrmsize (.h :: cp) = ctrmsize cp + 3 := rfl
    simp only [List.length_cons, e] at hmc
    omega
  rw [hring]
  change ∀ k : (G.ecpH x₀).map.Dart → Color, (G.ecpH x₀).map.CcColoring
    (bmask (b1 :: b2 :: mr0) ((G.ecpH x₀).map.node (G.ecpH x₀).pt :: (G.ecpH x₀).pt ::
      ((cpRing cp).drop 2).map (G.icpH x₀)) ++
      bmask (b3 :: b4 :: b5 :: mc0) ((G.ecpH x₀).map.face (G.ecpH x₀).pt ::
        ([G.node x₀, x₀] ++ ctrenum cp).map (G.icpH x₀))) k → _
  intro k hk
  set D := (cpRing cp).drop 2
  set E := ctrenum cp
  set X := (G.ecpH x₀).pt
  set nX := (G.ecpH x₀).map.node X
  set fX := (G.ecpH x₀).map.face X
  set i := G.icpH x₀
  have e1 : bmask (b1 :: b2 :: mr0) (nX :: X :: D.map i) =
      ((if b1 then [nX] else []) ++ (if b2 then [X] else [])) ++ (bmask mr0 D).map i := by
    rw [map_bmask]; cases b1 <;> cases b2 <;> rfl
  have e2 : bmask (b3 :: b4 :: b5 :: mc0) (fX :: ([G.node x₀, x₀] ++ E).map i) =
      (if b3 then [fX] else []) ++
        ((if b4 then [G.node x₀] else []) ++ (if b5 then [x₀] else []) ++ bmask mc0 E).map i := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_append, map_bmask]
    cases b3 <;> cases b4 <;> cases b5 <;> rfl
  have e3 : bmask (b4 :: b5 :: mr0) (cpRing cp) =
      (if b4 then [G.node x₀] else []) ++ (if b5 then [x₀] else []) ++ bmask mr0 D := by
    rw [hRG]; cases b4 <;> cases b5 <;> rfl
  have hcc : ∀ y, y ∈ bmask (b1 :: b2 :: mr0) (nX :: X :: D.map i) ++
      bmask (b3 :: b4 :: b5 :: mc0) (fX :: ([G.node x₀, x₀] ++ E).map i) ↔
      y ∈ ((if b1 then [nX] else []) ++ (if b2 then [X] else []) ++ (if b3 then [fX] else [])) ++
        (bmask (b4 :: b5 :: mr0) (cpRing cp) ++ bmask mc0 E).map i := by
    intro y
    rw [e1, e2, e3]
    simp only [List.map_append, List.mem_append]
    tauto
  have hnew := Hypermap.ecpH_new_ne G x₀ hp
  have hk' : G.CcColoring (bmask (b4 :: b5 :: mr0) (cpRing cp) ++ bmask mc0 E) (k ∘ i) :=
    Hypermap.ccColoring_comp (G.icpH_inj x₀) (fun _ => rfl)
      (fun x => (G.cface_icpH x₀ _ _).mpr ((Equiv.Perm.SameCycle.refl _ _).apply_right)) hk hcc
      (by
        intro n hn x
        simp only [List.mem_append] at hn
        rcases hn with (hn | hn) | hn <;> split_ifs at hn <;>
          simp only [List.mem_singleton, List.not_mem_nil] at hn <;> subst hn
        exacts [(hnew x).2.1, (hnew x).1, (hnew x).2.2])
  -- the colour facts of the `H` map
  have hmem : ∀ y, k ((G.ecpH x₀).map.edge y) = k y ↔ y ∈ (G.ecpH x₀).map.insertE
      (((if b1 then [nX] else []) ++ (if b2 then [X] else []) ++ (if b3 then [fX] else [])) ++
        (bmask (b4 :: b5 :: mr0) (cpRing cp) ++ bmask mc0 E).map i) := fun y =>
    (hk.1 y).trans (Hypermap.mem_insertE_congr hcc y)
  have hnXd : nX = EcpDart.icp (EcpDart.icp EcpDart.icpXe) := by
    change (G.ecpH x₀).map.node (G.ecpH x₀).pt = _
    rw [Hypermap.node_ecpH _ _ hp, Hypermap.node_ecpY]
  have hXd : X = EcpDart.icpX := rfl
  have hfXd : fX = EcpDart.icp EcpDart.icpX := rfl
  have hnY := G.node_ecpY x₀
  simp only [Hypermap.ecpY, Hypermap.ecpNMap, Hypermap.ecpUMap] at hnY
  have hnH : (G.ecpH x₀).map.node (G.ecpH x₀).pt = EcpDart.icp (EcpDart.icp EcpDart.icpXe) := hnXd
  simp only [Hypermap.ecpH, Hypermap.ecpNMap, Hypermap.ecpY, Hypermap.ecpUMap] at hnH
  have hfH : (G.ecpH x₀).map.face (G.ecpH x₀).pt = EcpDart.icp EcpDart.icpX := rfl
  simp only [Hypermap.ecpH, Hypermap.ecpNMap, Hypermap.ecpY, Hypermap.ecpUMap] at hfH
  have bnX : k ((G.ecpH x₀).map.edge nX) = k nX ↔ b1 = true := by
    rw [hmem, Hypermap.mem_insertE_append_map_of_not_mem (i := i) (fun _ => rfl)
      (fun w => (hnew w).2.1.1), hnXd, hXd, hfXd]
    cases b1 <;> cases b2 <;> cases b3 <;>
      simp [Hypermap.ecpH, Hypermap.ecpNMap, Hypermap.ecpEdge, hnH]
  have bX : k ((G.ecpH x₀).map.edge X) = k X ↔ b2 = true := by
    rw [hmem, Hypermap.mem_insertE_append_map_of_not_mem (i := i) (fun _ => rfl)
      (fun w => (hnew w).1.1), hnXd, hXd, hfXd]
    cases b1 <;> cases b2 <;> cases b3 <;> simp [Hypermap.ecpH, Hypermap.ecpNMap, Hypermap.ecpEdge]
  have bfX : k ((G.ecpH x₀).map.edge fX) = k fX ↔ b3 = true := by
    rw [hmem, Hypermap.mem_insertE_append_map_of_not_mem (i := i) (fun _ => rfl)
      (fun w => (hnew w).2.2.1), hnXd, hXd, hfXd]
    cases b1 <;> cases b2 <;> cases b3 <;>
      simp [Hypermap.ecpH, Hypermap.ecpNMap, Hypermap.ecpEdge, hfH]
  have kN : k nX = k (i (G.node x₀)) := hk.eq_of_cface (G.cface_node_ecpH x₀ hp)
  have kEnX : k ((G.ecpH x₀).map.edge nX) = k X := Hypermap.eq_edge_node_of_face hk.2 X
  have kEX : k ((G.ecpH x₀).map.edge X) = k (i (G.face (G.edge x₀))) := by
    rw [← hk.2, Hypermap.ecpH_face_edge_pt G x₀ hp hl]
  have kEfX : k ((G.ecpH x₀).map.edge fX) = k (i x₀) := by
    rw [← hk.2, Hypermap.ecpH_face_edge_face_pt G x₀ hp]
  have kfX : k fX = k X := hk.2 X
  -- the colour facts of `G`
  have hb4 : b4 = true → (k ∘ i) (G.node x₀) = (k ∘ i) x₀ := fun hb =>
    Hypermap.ccColoring_node_propagate hk' (by rw [e3]; simp [hb])
  have hb5 : b5 = true → (k ∘ i) x₀ = (k ∘ i) (G.face (G.edge x₀)) := fun hb => by
    have := Hypermap.ccColoring_node_propagate hk' (y := G.face (G.edge x₀))
      (by rw [G.node_face_edge, e3]; simp [hb])
    rwa [G.node_face_edge] at this
  have hLD : (cpRing cp).length = D.length + 2 := by
    have := three_le_cprsize hcfg
    simp only [D, List.length_drop]; omega
  have hpropD : ∀ j (hj : j < D.length) (hm : j < mr0.length), mr0[j] = true →
      (k ∘ i) D[j] = (k ∘ i) ((D ++ [G.node x₀])[j + 1]'(by simp; omega)) := by
    intro j hj hm hb
    have hmemj : (cpRing cp)[j + 2] ∈ bmask (b4 :: b5 :: mr0) (cpRing cp) ++ bmask mc0 E :=
      List.mem_append_left _ (mem_bmask_of_getElem _ _ (j + 2) (by omega) (by simp; omega)
        (by simpa using hb))
    have hDj : D[j] = (cpRing cp)[j + 2] := by
      simp only [D, List.getElem_drop]; congr 1; omega
    rw [hDj]
    rcases Nat.lt_or_ge (j + 1) D.length with hj1 | hj1
    · rw [List.getElem_append_left hj1]
      have hDj1 : D[j + 1] = (cpRing cp)[j + 3] := by
        simp only [D, List.getElem_drop]; congr 1; omega
      rw [hDj1]
      exact Hypermap.ccColoring_ring_propagate hk' x₀ (j + 2)
        (by change j + 2 + 1 < (cpRing cp).length; omega) hmemj
    · rw [List.getElem_append_right (by omega)]
      simp only [show j + 1 - D.length = 0 by omega, List.getElem_singleton]
      have hlast : (cpRing cp)[j + 2] = G.node (G.node x₀) := by
        have := Hypermap.cpring_getElem_last (G := G) x₀ (by change 0 < (cpRing cp).length; omega)
        have e5 : (G.cpring x₀)[0]'(by change 0 < (cpRing cp).length; omega) = G.node x₀ := by
          simp only [show G.cpring x₀ = cpRing cp from rfl, hRG, List.getElem_cons_zero]
        rw [e5] at this
        convert this using 2
        change j + 2 = (cpRing cp).length - 1
        omega
      rw [hlast] at hmemj ⊢
      exact Hypermap.ccColoring_node_propagate hk' hmemj
  have headD : ∀ a rest, (bmask (mr0.map not) D).map (k ∘ i) = a :: rest →
      (k ∘ i) (G.face (G.edge x₀)) = a := fun a rest he =>
    Hypermap.head_bmask_not (k ∘ i) D mr0 a rest _ _ hD hlenD (fun j hj hm hb => by
      have := hpropD j (by omega) hm hb
      rwa [List.getElem_append_left hj] at this) he
  have nilD : bmask (mr0.map not) D = [] →
      (k ∘ i) (G.face (G.edge x₀)) = (k ∘ i) (G.node x₀) := fun he => by
    have h0 : D[0]'(by rw [hD]; simp) = G.face (G.edge x₀) := by
      simp only [hD, List.getElem_cons_zero]
    rw [← h0]
    exact Hypermap.head_eq_of_bmask_not_eq_nil (k ∘ i) D mr0 _ (by rw [hD]; simp) hlenD hpropD he
  have e4 : ∀ m : List Bool,
      (bmask m (D.map i)).map k = (bmask m D).map (k ∘ i) :=
    fun m => by rw [map_bmask, map_bmask, List.map_map]
  -- the contracted map
  set Gc := (cpmap c).map
  set xc := (cpmap c).pt
  have feq : ∀ h' : Gc.Dart → Color, Gc.Coloring h' → h' (Gc.node xc) = (k ∘ i) (G.node x₀) →
      ((cpRing c).drop 2).map h' = (bmask (mr0.map not) D).map (k ∘ i) →
      h' (Gc.face (Gc.edge xc)) = (k ∘ i) (G.face (G.edge x₀)) := by
    intro h' hh' hb1 Ed
    by_cases hlc : Gc.LongCpring xc
    · have e6 : (cpRing c).drop 2 = Gc.face (Gc.edge xc) :: (cpRing c).drop 3 := by
        change (Gc.cpring xc).drop 2 = Gc.face (Gc.edge xc) :: (Gc.cpring xc).drop 3
        conv_lhs => rw [Gc.head_long_cpring xc hlc]
        rfl
      rw [e6, List.map_cons] at Ed
      exact (headD _ _ Ed.symm).symm
    · rw [Gc.face_edge_node_eq_of_not_long xc hlc, hb1]
      have hlen2 : (cpRing c).length ≤ 2 := by
        have := (Gc.size_long_cpring xc).not.mp hlc; change ¬ 2 < (cpRing c).length at this
        omega
      rw [List.drop_of_length_le hlen2, List.map_nil] at Ed
      exact (nilD (List.map_eq_nil_iff.mp Ed.symm)).symm
  have hRc : cpRing c = Gc.node xc :: (cpRing c).tail := Gc.head_cpring xc
  have hne1 : b1 = false → k nX ≠ k X := fun hb e => by
    have := bnX.mp (kEnX.trans e.symm); simp [hb] at this
  have hne2 : b2 = false → k (i (G.face (G.edge x₀))) ≠ k X := fun hb e => by
    have := bX.mp (kEX.trans e); simp [hb] at this
  have hne3 : b3 = false → k (i x₀) ≠ k X := fun hb e => by
    have := bfX.mp (kEfX.trans (e.trans kfX.symm)); simp [hb] at this
  have hsel1 : b1 = true → k nX = k X := fun hb => (bnX.mpr hb).symm.trans kEnX
  have hsel2 : b2 = true → k (i (G.face (G.edge x₀))) = k X := fun hb =>
    kEX.symm.trans (bX.mpr hb)
  have hsel3 : b3 = true → k (i x₀) = k X := fun hb =>
    kEfX.symm.trans ((bfX.mpr hb).trans kfX)
  suffices key : ∀ cpc' : Cprog, cpc' = (if b3 = true then c else
        if b1 = true then (if b2 = true then .a :: c else if b5 = true then c else .k :: c)
        else if b2 = true then (if b4 = true then c else .k :: c)
        else if b4 = true then (if b5 = true then .u :: c else .y :: c)
        else if b5 = true then .y :: c else .h :: c) →
      ∀ h' : Gc.Dart → Color, Gc.Coloring h' →
      (cpRing c).map h' = (bmask ((b4 :: b5 :: mr0).map not) (cpRing cp)).map (k ∘ i) →
      ∃ k' : (cpmap cpc').map.Dart → Color, (cpmap cpc').map.Coloring k' ∧
        (cpRing cpc').map k' = (bmask ((b1 :: b2 :: mr0).map not) (nX :: X :: D.map i)).map k by
    obtain ⟨h', hh', Eh⟩ := ih (b4 :: b5 :: mr0) mc0 c hc (by simp only [List.length_cons]; omega)
      hmcl (k ∘ i) hk'
    exact key _ rfl h' hh' Eh
  unfold nsp at hn
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    simp only [Bool.or_true, Bool.or_false, Bool.true_and, Bool.false_and, Bool.and_true,
      Bool.and_false, ↓reduceIte, Bool.false_eq_true,
      not_true_eq_false, not_false_eq_true] at hn hall ⊢ <;>
    intro cpc' hcpc h' hh' Eh <;> subst hcpc <;> rw [hRG] at Eh <;>
    simp only [List.map_cons, Bool.not_false, Bool.not_true, bmask_cons_cons, ↓reduceIte,
      Bool.false_eq_true, Function.comp_apply, e4] at Eh ⊢
  · -- (F,F,F,F,F): a new `H` step
    have hpc : Gc.ProperCpring xc := Hypermap.properCpring_of_coloring hh' xc
    have hRc2 : cpRing c = Gc.node xc :: xc :: (cpRing c).drop 2 := Gc.head_proper_cpring xc hpc
    rw [hRc2] at Eh
    simp only [List.map_cons, List.cons.injEq] at Eh
    obtain ⟨hb1', hb2', Ed⟩ := Eh
    have hfe := feq h' hh' hb1' Ed
    obtain ⟨hcol, hpt, hnpt⟩ := Hypermap.coloring_ecpH_extColor xc hh' (k X)
      (by rw [hb1']; exact fun e => hne1 rfl (kN.trans e)) (by rw [hb2']; exact hne3 rfl)
      (by rw [hfe]; exact hne2 rfl)
    have hringc : cpRing (.h :: c) = (Gc.ecpH xc).map.node (Gc.ecpH xc).pt :: (Gc.ecpH xc).pt ::
        ((cpRing c).drop 2).map (Gc.icpH xc) := Gc.cpring_ecpH xc hpc
    rw [hringc]
    refine ⟨Hypermap.extColor (Gc.icpH xc) h' (k X), hcol, ?_⟩
    change List.map (Hypermap.extColor (Gc.icpH xc) h' (k X) : (Gc.ecpH xc).map.Dart → Color)
      ((Gc.ecpH xc).map.node (Gc.ecpH xc).pt :: (Gc.ecpH xc).pt ::
        ((cpRing c).drop 2).map (Gc.icpH xc)) = _
    rw [List.map_cons, List.map_cons, hnpt, hpt, hb1', ← kN, List.map_map, ← Ed]
    congr 2
    exact List.map_congr_left fun x _ => Hypermap.extColor_apply (Gc.cface_icpH xc) hh'.2 _ x
  · -- (F,F,F,F,T): a new `Y` step
    have hpc : Gc.ProperCpring xc := Hypermap.properCpring_of_coloring hh' xc
    rw [hRc] at Eh
    simp only [List.map_cons, List.cons.injEq] at Eh
    obtain ⟨hb1', Et⟩ := Eh
    have hTc : (cpRing c).tail = xc :: ((cpRing c).drop 2) := by
      have := Gc.head_proper_cpring xc hpc
      change (Gc.cpring xc).tail = xc :: (Gc.cpring xc).drop 2
      rw [this]; rfl
    have hhead := headD _ _ (by rw [← Et, hTc]; rfl)
    obtain ⟨hcol, hpt, hnpt⟩ := Hypermap.coloring_ecpY_extColor xc hh' (k X)
      (by rw [hb1']; exact fun e => hne1 rfl (kN.trans e))
      (by rw [← hhead]; exact hne2 rfl)
    have hringc : cpRing (.y :: c) = (Gc.ecpY xc).map.node (Gc.ecpY xc).pt :: (Gc.ecpY xc).pt ::
        (cpRing c).tail.map (Gc.icpY xc) := Gc.cpring_ecpY xc
    rw [hringc]
    refine ⟨Hypermap.extColor (Gc.icpY xc) h' (k X), hcol, ?_⟩
    change List.map (Hypermap.extColor (Gc.icpY xc) h' (k X) : (Gc.ecpY xc).map.Dart → Color)
      ((Gc.ecpY xc).map.node (Gc.ecpY xc).pt :: (Gc.ecpY xc).pt ::
        (cpRing c).tail.map (Gc.icpY xc)) = _
    rw [List.map_cons, List.map_cons, hnpt, hpt, hb1', ← kN, List.map_map, ← Et]
    congr 2
    exact List.map_congr_left fun x _ => Hypermap.extColor_apply (Gc.cface_icpY xc) hh'.2 _ x
  · -- (F,F,F,T,F): a new `Y` step
    have hpc : Gc.ProperCpring xc := Hypermap.properCpring_of_coloring hh' xc
    rw [hRc] at Eh
    simp only [List.map_cons, List.cons.injEq] at Eh
    obtain ⟨hb1', Et⟩ := Eh
    have hnx : k (i x₀) = k nX := (kN.trans (hb4 rfl)).symm
    have hTc : (cpRing c).tail = xc :: ((cpRing c).drop 2) := by
      have := Gc.head_proper_cpring xc hpc
      change (Gc.cpring xc).tail = xc :: (Gc.cpring xc).drop 2
      rw [this]; rfl
    have hhead := headD _ _ (by rw [← Et, hTc]; rfl)
    obtain ⟨hcol, hpt, hnpt⟩ := Hypermap.coloring_ecpY_extColor xc hh' (k X)
      (by rw [hb1', hnx]; exact hne1 rfl)
      (by rw [← hhead]; exact hne2 rfl)
    have hringc : cpRing (.y :: c) = (Gc.ecpY xc).map.node (Gc.ecpY xc).pt :: (Gc.ecpY xc).pt ::
        (cpRing c).tail.map (Gc.icpY xc) := Gc.cpring_ecpY xc
    rw [hringc]
    refine ⟨Hypermap.extColor (Gc.icpY xc) h' (k X), hcol, ?_⟩
    change List.map (Hypermap.extColor (Gc.icpY xc) h' (k X) : (Gc.ecpY xc).map.Dart → Color)
      ((Gc.ecpY xc).map.node (Gc.ecpY xc).pt :: (Gc.ecpY xc).pt ::
        (cpRing c).tail.map (Gc.icpY xc)) = _
    rw [List.map_cons, List.map_cons, hnpt, hpt, hb1', hnx, List.map_map, ← Et]
    congr 2
    exact List.map_congr_left fun x _ => Hypermap.extColor_apply (Gc.cface_icpY xc) hh'.2 _ x
  · -- (F,F,F,T,T): a new `U` step
    have hhead := headD _ _ (by rw [← Eh, hRc]; rfl)
    have hnx : (k ∘ i) (G.face (G.edge x₀)) = k nX :=
      ((hb5 rfl).symm.trans (hb4 rfl).symm).trans kN.symm
    obtain ⟨hcol, hpt, hnpt⟩ := Hypermap.coloring_ecpU_extColor xc hh' (k X)
      (by rw [← hhead]; exact hne2 rfl)
    have hringc : cpRing (.u :: c) = (Gc.ecpU xc).map.node (Gc.ecpU xc).pt :: (Gc.ecpU xc).pt ::
        (cpRing c).map (Gc.icpU xc) := Gc.cpring_ecpU xc
    rw [hringc]
    refine ⟨Hypermap.extColor (Gc.icpU xc) h' (k X), hcol, ?_⟩
    change List.map (Hypermap.extColor (Gc.icpU xc) h' (k X) : (Gc.ecpU xc).map.Dart → Color)
      ((Gc.ecpU xc).map.node (Gc.ecpU xc).pt :: (Gc.ecpU xc).pt ::
        (cpRing c).map (Gc.icpU xc)) = _
    rw [List.map_cons, List.map_cons, hnpt, hpt, ← hhead, hnx, List.map_map, ← Eh]
    congr 2
    exact List.map_congr_left fun x _ => Hypermap.extColor_apply (Gc.cface_icpU xc) hh'.2 _ x
  · -- (F,F,T,F,F): the crossbar is contracted
    refine ⟨h', hh', ?_⟩
    rw [Eh, ← kN, hsel3 rfl]
  · -- (F,T,F,F,F): a new `K` step
    have hpc : Gc.ProperCpring xc := Hypermap.properCpring_of_coloring hh' xc
    have hRc2 : cpRing c = Gc.node xc :: xc :: (cpRing c).drop 2 := Gc.head_proper_cpring xc hpc
    rw [hRc2] at Eh
    simp only [List.map_cons, List.cons.injEq] at Eh
    obtain ⟨hb1', -, Ed⟩ := Eh
    have hfe := feq h' hh' hb1' Ed
    have hcol := Hypermap.coloring_ecpK_extColor xc hh' (k X) (by
      rw [hb1', hfe]; exact fun e => hne1 rfl (kN.trans (e.trans (hsel2 rfl))))
    have hringc : cpRing (.k :: c) = (Gc.ecpK xc).map.node (Gc.ecpK xc).pt ::
        ((cpRing c).drop 2).map (Gc.icpK xc) := Gc.cpring_ecpK xc
    rw [hringc]
    refine ⟨Hypermap.extColor (Gc.icpK xc) h' (k X), hcol, ?_⟩
    change List.map (Hypermap.extColor (Gc.icpK xc) h' (k X) : (Gc.ecpK xc).map.Dart → Color)
      ((Gc.ecpK xc).map.node (Gc.ecpK xc).pt :: ((cpRing c).drop 2).map (Gc.icpK xc)) = _
    rw [List.map_cons, Hypermap.extColor_of_cface (Gc.cface_icpK xc) hh'.2 _
      (Gc.cface_node_ecpK xc), hb1', ← kN, List.map_map, ← Ed]
    congr 1
    exact List.map_congr_left fun x _ => Hypermap.extColor_apply (Gc.cface_icpK xc) hh'.2 _ x
  · -- (F,T,F,T,F)
    refine ⟨h', hh', ?_⟩
    rw [Eh, kN]
    exact congrArg (· :: _) (hb4 rfl).symm
  · -- (T,F,F,F,F): a new `K` step
    have hpc : Gc.ProperCpring xc := Hypermap.properCpring_of_coloring hh' xc
    have hRc2 : cpRing c = Gc.node xc :: xc :: (cpRing c).drop 2 := Gc.head_proper_cpring xc hpc
    rw [hRc2] at Eh
    simp only [List.map_cons, List.cons.injEq] at Eh
    obtain ⟨hb1', -, Ed⟩ := Eh
    have hfe := feq h' hh' hb1' Ed
    have hcol := Hypermap.coloring_ecpK_extColor xc hh' (k X) (by
      rw [hb1', hfe]; exact fun e => hne2 rfl (e.symm.trans (kN.symm.trans (hsel1 rfl))))
    have hringc : cpRing (.k :: c) = (Gc.ecpK xc).map.node (Gc.ecpK xc).pt ::
        ((cpRing c).drop 2).map (Gc.icpK xc) := Gc.cpring_ecpK xc
    rw [hringc]
    refine ⟨Hypermap.extColor (Gc.icpK xc) h' (k X), hcol, ?_⟩
    change List.map (Hypermap.extColor (Gc.icpK xc) h' (k X) : (Gc.ecpK xc).map.Dart → Color)
      ((Gc.ecpK xc).map.node (Gc.ecpK xc).pt :: ((cpRing c).drop 2).map (Gc.icpK xc)) = _
    rw [List.map_cons, Hypermap.extColor_of_cface (Gc.cface_icpK xc) hh'.2 _
      (Gc.cface_node_ecpK xc), hb1', ← kN, hsel1 rfl, List.map_map, ← Ed]
    congr 1
    exact List.map_congr_left fun x _ => Hypermap.extColor_apply (Gc.cface_icpK xc) hh'.2 _ x
  · -- (T,F,F,F,T)
    refine ⟨h', hh', ?_⟩
    rw [Eh, ← kN, hsel1 rfl]
  · -- (T,T,F,F,F): a merge step
    have hpc : Gc.ProperCpring xc := Hypermap.properCpring_of_coloring hh' xc
    have hRc2 : cpRing c = Gc.node xc :: xc :: (cpRing c).drop 2 := Gc.head_proper_cpring xc hpc
    rw [hRc2] at Eh
    simp only [List.map_cons, List.cons.injEq] at Eh
    obtain ⟨hb1', -, Ed⟩ := Eh
    have hfe := feq h' hh' hb1' Ed
    have hne0 : bmask (mr0.map not) D ≠ [] := by
      obtain ⟨b, hb, hbf⟩ : ∃ b ∈ mr0, ¬ id b = true := by
        simpa [List.all_eq_true] using hall
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
      exact List.ne_nil_of_mem (mem_bmask_of_getElem _ D j (by omega) (by simpa using hj)
        (by simpa using hbf))
    have hlc : Gc.LongCpring xc := by
      rw [Gc.size_long_cpring]
      change 2 < (cpRing c).length
      have h1 : (cpRing c).drop 2 ≠ [] := fun he => hne0 (by
        rw [he, List.map_nil] at Ed; exact List.map_eq_nil_iff.mp Ed.symm)
      have := List.length_pos_of_ne_nil h1
      rw [List.length_drop] at this
      omega
    have hcol := Hypermap.coloring_ecpA xc hh' (by
      rw [hb1', hfe, ← kN, hsel1 rfl]; exact (hsel2 rfl).symm)
    have hringc : cpRing (.a :: c) = (cpRing c).drop 2 := by
      have := Gc.cpring_ecpA xc
      simp only [hlc, ↓reduceIte] at this
      exact this.trans (by rw [← List.drop_one, ← List.drop_one, List.drop_drop])
    refine ⟨h', hcol, ?_⟩
    change List.map h' (cpRing (.a :: c)) = _
    rw [hringc]
    exact Ed

/-- **Correctness of the contracted program** (Gonthier's `cfctr_correct`): a contract colouring
of the map of `cp` induces a colouring of the map of the contracted program, with the ring colours
of the ring darts not erased by the contract. -/
theorem cfctr_correct : ∀ cp : Cprog, CfctrCorrect cp
  | [] => fun mr mc cpc h => by cases mr <;> cases mc <;> simp [cfctr] at h
  | .r n :: cp => cfctrCorrect_r n (cfctr_correct cp)
  | [.y] => cfctrCorrect_y0
  | .y :: s :: cp => cfctrCorrect_y (cfctr_correct (s :: cp))
  | .h :: cp => cfctrCorrect_h (cfctr_correct cp)
  | .r' :: _ => fun mr mc cpc h => by simp [cfctr] at h
  | .u :: _ => fun mr mc cpc h => by simp [cfctr] at h
  | .k :: _ => fun mr mc cpc h => by simp [cfctr] at h
  | .a :: _ => fun mr mc cpc h => by simp [cfctr] at h

end MetaMathlibExt.FourColor

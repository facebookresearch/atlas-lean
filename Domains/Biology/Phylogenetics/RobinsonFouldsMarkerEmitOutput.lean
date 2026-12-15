/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsMarkerEmitShape
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackPrepend

/-!
# The unit-marker reduction on the stack machine, part 3: the emitter

From the store of an accepted read, the emitter writes the positive output of the marker
reduction, reversed, on an accumulator stack: the vertex labels from binary counters, the two
parent-edge lists from a binary vertex index, and the threshold from unary counts. Every loop is
driven by a unary count already on the stacks (the rows, the elements, or the entries of the
table), never by a binary value.

The construction and its proof are derived here.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker.Emit

open MetaMathlibExt BitstringEncoding Computability Function
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

/-! ### Stacks of the emitter -/

-- The vertex index of the edge lists.
abbrev kIDX : K := kE0
-- The root of the current gadget.
abbrev kRR : K := kE1
-- The junction of the current branch.
abbrev kJ : K := kE2
-- The child index of an edge.
abbrev kEW : K := kC0
-- The parent index of an edge.
abbrev kPW : K := kC1
-- The pair word of an edge.
abbrev kP : K := kC2
-- The first cherry parent of the current gadget.
abbrev kR1 : K := kT2
-- The second cherry parent of the current gadget.
abbrev kR2 : K := kT3
-- The tree accumulator.
abbrev kAT : K := kTB

/-! ### One edge -/

/-- **The frame of one parent edge** `(a, b)`.

Source: derived here. -/
def edgeFrame (a b : ℕ) : List Bool := delimit (delimit (encodeNat a) ++ encodeNat b)

/-- **Emit the edge from the current index to the index on `c`**, then advance the index.

Source: derived here. -/
noncomputable def edgeFrom (c : K) : Program K Unit :=
  bind (copy kIDX kEW kT0) fun _ =>
  bind (copy c kPW kT0) fun _ =>
  bind (prependPair kEW kPW kP kT0) fun _ =>
  bind (frame kP kAT) fun _ =>
  bump kIDX kT0

/-- **Emit the edge from the current index to the hub**, then advance the index.

Source: derived here. -/
noncomputable def edgeZero : Program K Unit :=
  bind (copy kIDX kEW kT0) fun _ =>
  bind (prependPair kEW kPW kP kT0) fun _ =>
  bind (frame kP kAT) fun _ =>
  bump kIDX kT0

/-- **The scratch stacks of one edge are empty.**

Source: derived here. -/
def EdgeScratch (S : Store K) : Prop := S kEW = [] ∧ S kPW = [] ∧ S kP = [] ∧ S kT0 = []

theorem edgeFrom_run (c : K) (_hc1 : c ≠ kIDX) (hc2 : c ≠ kEW) (hc3 : c ≠ kPW) (_hc4 : c ≠ kP)
    (hc5 : c ≠ kT0) (_hc6 : c ≠ kAT) (S : Store K) (i v Z : ℕ) (hI : S kIDX = encodeNat i)
    (hv : S c = encodeNat v) (hs : EdgeScratch S) (hiZ : (encodeNat i).length ≤ Z)
    (hvZ : (encodeNat v).length ≤ Z) :
    Works (edgeFrom c) (14 * Z + 13) S
      (some ((), update (update S kAT ((edgeFrame i v).reverse ++ S kAT)) kIDX
        (encodeNat (i + 1)))) := by
  obtain ⟨hEW, hPW, hP, hT0⟩ := hs
  have h₁ := copy_run kIDX kEW kT0 (by decide) (by decide) (by decide) S hT0
  set S₁ := update S kEW (S kIDX ++ S kEW) with hS₁
  have h₂ := copy_run c kPW kT0 hc3 hc5 (by decide) S₁
    (by simp +decide [S₁, hI, hEW, hT0])
  set S₂ := update S₁ kPW (S₁ c ++ S₁ kPW) with hS₂
  have h₃ := prependPair_run kEW kPW kP kT0 ⟨by decide, by decide, by decide, by decide,
    by decide, by decide⟩ S₂ (by simp +decide [S₂, S₁, hc2, hI, hv, hEW, hPW, hT0])
  set S₃ := update (setTwo S₂ kEW kPW [] []) kP (delimit (S₂ kEW) ++ S₂ kPW ++ S₂ kP) with hS₃
  have h₄ := frame_run kP kAT (by decide) S₃
  set S₄ := setTwo S₃ kP kAT [] ((delimit (S₃ kP)).reverse ++ S₃ kAT) with hS₄
  have h₅ := bump_run kIDX kT0 (by decide) S₄
    (by simp +decide [S₄, S₃, S₂, S₁, setTwo, hc2, hI, hv, hEW, hPW, hP, hT0])
  have e2EW : S₂ kEW = encodeNat i := by
    simp +decide [S₂, S₁, hc2, hI, hv, hEW, hPW]
  have e2PW : S₂ kPW = encodeNat v := by
    simp +decide [S₂, S₁, hc2, hI, hv, hEW, hPW]
  have e3P : S₃ kP = delimit (encodeNat i) ++ encodeNat v := by
    simp +decide [S₃, S₂, S₁, hc2, hI, hv, hEW, hPW, hP]
  have e4I : S₄ kIDX = encodeNat i := by
    simp +decide [S₄, S₃, S₂, S₁, setTwo, hc2, hI, hv, hEW, hPW, hP]
  rw [e4I, BinarySucc.incBits_encodeNat] at h₅
  have hfin : update S₄ kIDX (encodeNat (i + 1)) =
      update (update S kAT ((edgeFrame i v).reverse ++ S kAT)) kIDX (encodeNat (i + 1)) := by
    funext k
    by_cases hk1 : k = kIDX
    · subst hk1; simp
    by_cases hk2 : k = kAT
    · subst hk2
      simp +decide [S₄, S₃, S₂, S₁, setTwo, edgeFrame,
        hc2, hI, hv, hEW, hPW, hP]
    by_cases hk3 : k = kEW
    · subst hk3; simp +decide [S₄, S₃, S₂, S₁, setTwo, hc2, hI, hv, hEW, hPW, hP]
    by_cases hk4 : k = kPW
    · subst hk4; simp +decide [S₄, S₃, S₂, S₁, setTwo, hc2, hI, hv, hEW, hPW, hP]
    by_cases hk5 : k = kP
    · subst hk5; simp +decide [S₄, S₃, S₂, S₁, setTwo, hc2, hI, hv, hEW, hPW, hP]
    simp [S₄, S₃, S₂, S₁, setTwo, Function.update_apply, hk1, hk2, hk3, hk4, hk5]
  rw [hfin] at h₅
  have l1 : (S kIDX).length ≤ Z := by rw [hI]; exact hiZ
  have l2 : (S₁ c).length ≤ Z := by
    have : S₁ c = encodeNat v := by simp [S₁, hc2, hv]
    rw [this]; exact hvZ
  have l3 : (S₂ kEW).length ≤ Z := by rw [e2EW]; exact hiZ
  have l4 : (S₂ kPW).length ≤ Z := by rw [e2PW]; exact hvZ
  have l5 : (S₃ kP).length ≤ 2 * Z + 1 + Z := by
    rw [e3P, List.length_append, length_delimit]; omega
  have l6 : (S₄ kIDX).length ≤ Z := by rw [e4I]; exact hiZ
  refine Works.mono (B := 2 * (S kIDX).length + 2 + (2 * (S₁ c).length + 2 +
    (3 * (S₂ kEW).length + 2 * (S₂ kPW).length + 5 + ((S₃ kP).length + 1 +
      (2 * (S₄ kIDX).length + 2))))) ?_ (by omega)
  unfold edgeFrom
  rw [← e4I] at h₅
  exact bind_some h₁ (bind_some h₂ (bind_some h₃ (bind_some h₄ h₅)))


theorem edgeZero_run (S : Store K) (i Z : ℕ) (hI : S kIDX = encodeNat i) (hs : EdgeScratch S)
    (hiZ : (encodeNat i).length ≤ Z) :
    Works edgeZero (14 * Z + 13) S
      (some ((), update (update S kAT ((edgeFrame i 0).reverse ++ S kAT)) kIDX
        (encodeNat (i + 1)))) := by
  obtain ⟨hEW, hPW, hP, hT0⟩ := hs
  have h₁ := copy_run kIDX kEW kT0 (by decide) (by decide) (by decide) S hT0
  set S₁ := update S kEW (S kIDX ++ S kEW) with hS₁
  have h₃ := prependPair_run kEW kPW kP kT0 ⟨by decide, by decide, by decide, by decide,
    by decide, by decide⟩ S₁ (by simp +decide [S₁, hT0])
  set S₃ := update (setTwo S₁ kEW kPW [] []) kP (delimit (S₁ kEW) ++ S₁ kPW ++ S₁ kP) with hS₃
  have h₄ := frame_run kP kAT (by decide) S₃
  set S₄ := setTwo S₃ kP kAT [] ((delimit (S₃ kP)).reverse ++ S₃ kAT) with hS₄
  have h₅ := bump_run kIDX kT0 (by decide) S₄
    (by simp +decide [S₄, S₃, S₁, setTwo, hT0])
  have e1EW : S₁ kEW = encodeNat i := by simp +decide [S₁, hEW, hI]
  have e3P : S₃ kP = delimit (encodeNat i) := by
    simp +decide [S₃, S₁, hP, hPW, hI, hEW]
  have e4I : S₄ kIDX = encodeNat i := by
    simp +decide [S₄, S₃, S₁, setTwo, hI]
  rw [e4I, BinarySucc.incBits_encodeNat] at h₅
  have hfin : update S₄ kIDX (encodeNat (i + 1)) =
      update (update S kAT ((edgeFrame i 0).reverse ++ S kAT)) kIDX (encodeNat (i + 1)) := by
    funext k
    have h0 : encodeNat 0 = [] := rfl
    fin_cases k <;> simp +decide [S₄, S₃, S₁, setTwo, edgeFrame,
      hEW, hPW, hP, hI, h0]
  rw [hfin] at h₅
  have l3 : (S₁ kEW).length ≤ Z := by rw [e1EW]; exact hiZ
  have l5 : (S₃ kP).length ≤ 2 * Z + 1 := by rw [e3P, length_delimit]; omega
  have l1 : (S kIDX).length ≤ Z := by rw [hI]; exact hiZ
  have l0 : (S₁ kPW).length = 0 := by simp +decide [S₁, hPW]
  refine Works.mono (B := 2 * (S kIDX).length + 2 + (3 * (S₁ kEW).length +
    2 * (S₁ kPW).length + 5 + ((S₃ kP).length + 1 + (2 * (encodeNat i).length + 2)))) ?_
    (by omega)
  unfold edgeZero
  rw [← e4I] at h₅ ⊢
  exact bind_some h₁ (bind_some h₃ (bind_some h₄ h₅))

theorem length_encodeNat_mono {a b : ℕ} (h : a ≤ b) :
    (encodeNat a).length ≤ (encodeNat b).length := by
  rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat,
    MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
  exact Nat.size_le_size h


theorem update_update_two {a b : K} (hab : a ≠ b) (T : Store K) (x y x' y' : List Bool) :
    update (update (update (update T a x) b y) a x') b y' = update (update T a x') b y' := by
  funext k
  by_cases hkb : k = b
  · subst hkb; simp
  by_cases hka : k = a
  · subst hka; simp [hkb]
  simp [hka, hkb]

/-- **One edge on a store written as a base with a tree accumulator and an index.**

Source: derived here. -/
theorem edgeFrom_step (c : K) (hc1 : c ≠ kIDX) (hc2 : c ≠ kEW) (hc3 : c ≠ kPW) (hc4 : c ≠ kP)
    (hc5 : c ≠ kT0) (hc6 : c ≠ kAT) (S : Store K) (A : List Bool) (j v Z : ℕ)
    (hv : S c = encodeNat v) (hs : EdgeScratch S) (hjZ : (encodeNat j).length ≤ Z)
    (hvZ : (encodeNat v).length ≤ Z) :
    Works (edgeFrom c) (14 * Z + 13) (update (update S kAT A) kIDX (encodeNat j))
      (some ((), update (update S kAT ((edgeFrame j v).reverse ++ A)) kIDX
        (encodeNat (j + 1)))) := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have h := edgeFrom_run c hc1 hc2 hc3 hc4 hc5 hc6 (update (update S kAT A) kIDX (encodeNat j))
    j v Z (by simp) (by simp [hc1, hc6, hv])
    ⟨by simp +decide [h1], by simp +decide [h2], by simp +decide [h3], by simp +decide [h4]⟩
    hjZ hvZ
  have e : (update (update S kAT A) kIDX (encodeNat j)) kAT = A := by simp +decide
  rw [e, update_update_two (by decide)] at h
  exact h

theorem edgeZero_step (S : Store K) (A : List Bool) (j Z : ℕ) (hs : EdgeScratch S)
    (hjZ : (encodeNat j).length ≤ Z) :
    Works edgeZero (14 * Z + 13) (update (update S kAT A) kIDX (encodeNat j))
      (some ((), update (update S kAT ((edgeFrame j 0).reverse ++ A)) kIDX
        (encodeNat (j + 1)))) := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have h := edgeZero_run (update (update S kAT A) kIDX (encodeNat j)) j Z (by simp)
    ⟨by simp +decide [h1], by simp +decide [h2], by simp +decide [h3], by simp +decide [h4]⟩
    hjZ
  have e : (update (update S kAT A) kIDX (encodeNat j)) kAT = A := by simp +decide
  rw [e, update_update_two (by decide)] at h
  exact h

/-! ### One gadget -/

/-- **Prepare the gadget indices**: the root `R` from the current index, and `R + 1`, `R + 2`.

Source: derived here. -/
noncomputable def gadgetSetup : Program K Unit :=
  bind (copy kIDX kRR kT0) fun _ =>
  bind (copy kRR kR1 kT0) fun _ =>
  bind (bump kR1 kT0) fun _ =>
  bind (copy kR1 kR2 kT0) fun _ =>
  bump kR2 kT0

/-- **The six edges of a gadget below its root**, then clear the gadget indices.

Source: derived here. -/
noncomputable def gadgetBody (crossed : Bool) : Program K Unit :=
  bind (edgeFrom kRR) fun _ =>
  bind (edgeFrom kRR) fun _ =>
  bind (edgeFrom kR1) fun _ =>
  bind (edgeFrom (if crossed then kR2 else kR1)) fun _ =>
  bind (edgeFrom (if crossed then kR1 else kR2)) fun _ =>
  bind (edgeFrom kR2) fun _ =>
  bind (clear kRR) fun _ =>
  bind (clear kR1) fun _ =>
  clear kR2

/-- **The edges of a left gadget**, whose root hangs from the hub.

Source: derived here. -/
noncomputable def leftGadget (crossed : Bool) : Program K Unit :=
  bind gadgetSetup fun _ => bind edgeZero fun _ => gadgetBody crossed

/-- **The edges of a branch gadget**, whose root hangs from the junction on `kJ`.

Source: derived here. -/
noncomputable def blockGadget (crossed : Bool) : Program K Unit :=
  bind gadgetSetup fun _ => bind (edgeFrom kJ) fun _ => gadgetBody crossed

/-- **The edge stacks are ready for a gadget**: the edge scratch and the gadget indices empty.

Source: derived here. -/
def GadgetReady (S : Store K) : Prop :=
  EdgeScratch S ∧ S kRR = [] ∧ S kR1 = [] ∧ S kR2 = []

theorem gadgetSetup_run (S : Store K) (R Z : ℕ) (hI : S kIDX = encodeNat R)
    (hr : GadgetReady S) (hZ : (encodeNat (R + 2)).length ≤ Z) :
    Works gadgetSetup (10 * Z + 10) S
      (some ((), update (update (update S kRR (encodeNat R)) kR1 (encodeNat (R + 1))) kR2
        (encodeNat (R + 2)))) := by
  obtain ⟨⟨hEW, hPW, hP, hT0⟩, hRR, hR1, hR2⟩ := hr
  have z0 := length_encodeNat_mono (show R ≤ R + 2 by omega)
  have z1 := length_encodeNat_mono (show R + 1 ≤ R + 2 by omega)
  have h₁ := copy_run kIDX kRR kT0 (by decide) (by decide) (by decide) S hT0
  set S₁ := update S kRR (S kIDX ++ S kRR) with hS₁
  have h₂ := copy_run kRR kR1 kT0 (by decide) (by decide) (by decide) S₁ (by simp +decide [S₁, hT0])
  set S₂ := update S₁ kR1 (S₁ kRR ++ S₁ kR1) with hS₂
  have h₃ := bump_run kR1 kT0 (by decide) S₂ (by simp +decide [S₂, S₁, hT0])
  have e2 : S₂ kR1 = encodeNat R := by simp +decide [S₂, S₁, hI, hRR, hR1]
  rw [e2, BinarySucc.incBits_encodeNat] at h₃
  set S₃ := update S₂ kR1 (encodeNat (R + 1)) with hS₃
  have h₄ := copy_run kR1 kR2 kT0 (by decide) (by decide) (by decide) S₃ (by simp +decide [S₃, S₂,
      S₁, hT0])
  set S₄ := update S₃ kR2 (S₃ kR1 ++ S₃ kR2) with hS₄
  have h₅ := bump_run kR2 kT0 (by decide) S₄ (by simp +decide [S₄, S₃, S₂, S₁, hT0])
  have e4 : S₄ kR2 = encodeNat (R + 1) := by simp +decide [S₄, S₃, S₂, S₁, hR2]
  rw [e4, BinarySucc.incBits_encodeNat] at h₅
  have hfin : update S₄ kR2 (encodeNat (R + 1 + 1)) = update (update (update S kRR
      (encodeNat R)) kR1 (encodeNat (R + 1))) kR2 (encodeNat (R + 2)) := by
    funext k
    fin_cases k <;> simp +decide [S₄, S₃, S₂, S₁, hI, hRR, hR2]
  rw [hfin] at h₅
  have l1 : (S kIDX).length ≤ Z := by rw [hI]; omega
  have l2 : (S₁ kRR).length ≤ Z := by
    rw [show S₁ kRR = encodeNat R by simp +decide [S₁, hI, hRR]]; omega
  have l3 : (S₃ kR1).length ≤ Z := by
    rw [show S₃ kR1 = encodeNat (R + 1) by simp +decide [S₃]]; omega
  refine Works.mono (B := 2 * (S kIDX).length + 2 + (2 * (S₁ kRR).length + 2 +
    (2 * (encodeNat R).length + 2 + (2 * (S₃ kR1).length + 2 +
      (2 * (encodeNat (R + 1)).length + 2))))) ?_ (by omega)
  unfold gadgetSetup
  exact bind_some h₁ (bind_some h₂ (bind_some h₃ (bind_some h₄ h₅)))


theorem gadgetBody_run (crossed : Bool) (S : Store K) (A : List Bool) (R Z : ℕ)
    (hs : EdgeScratch S) (hRR : S kRR = encodeNat R) (hR1 : S kR1 = encodeNat (R + 1))
    (hR2 : S kR2 = encodeNat (R + 2)) (hZ : (encodeNat (R + 7)).length ≤ Z) :
    Works (gadgetBody crossed) (6 * (14 * Z + 13) + 3 * (Z + 1))
      (update (update S kAT A) kIDX (encodeNat (R + 1)))
      (some ((), update (update (update (update (update S kAT
        ((edgeFrame (R + 1) R ++ edgeFrame (R + 2) R ++ edgeFrame (R + 3) (R + 1) ++
          edgeFrame (R + 4) (R + if crossed then 2 else 1) ++
          edgeFrame (R + 5) (R + if crossed then 1 else 2) ++
          edgeFrame (R + 6) (R + 2)).reverse ++ A)) kIDX (encodeNat (R + 7))) kRR []) kR1 [])
        kR2 [])) := by
  have z : ∀ t, t ≤ 7 → (encodeNat (R + t)).length ≤ Z := fun t ht =>
    (length_encodeNat_mono (by omega)).trans hZ
  have z0 : (encodeNat R).length ≤ Z := (length_encodeNat_mono (by omega)).trans hZ
  cases crossed with
  | false =>
    have e1 := edgeFrom_step kRR (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) S (A) (R + 1) (R) Z hRR hs (z 1 (by omega)) z0
    have e2 := edgeFrom_step kRR (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) S ((edgeFrame (R + 1) (R)).reverse ++ (A)) (R + 1 + 1) (R) Z hRR hs (z 2 (by
          omega)) z0
    have e3 := edgeFrom_step kR1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) S ((edgeFrame (R + 1 + 1) (R)).reverse ++ ((edgeFrame (R + 1) (R)).reverse ++
          (A))) (R + 1 + 1 + 1) (R + 1) Z hR1 hs (z 3 (by omega)) (z 1 (by omega))
    have e4 := edgeFrom_step kR1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) S ((edgeFrame (R + 1 + 1 + 1) (R + 1)).reverse ++ ((edgeFrame (R + 1 + 1)
          (R)).reverse ++ ((edgeFrame (R + 1) (R)).reverse ++ (A)))) (R + 1 + 1 + 1 + 1) (R + 1) Z
              hR1 hs (z 4 (by omega)) (z 1 (by omega))
    have e5 := edgeFrom_step kR2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) S ((edgeFrame (R + 1 + 1 + 1 + 1) (R + 1)).reverse ++ ((edgeFrame (R + 1 + 1 + 1)
          (R + 1)).reverse ++ ((edgeFrame (R + 1 + 1) (R)).reverse ++ ((edgeFrame (R + 1)
              (R)).reverse ++ (A))))) (R + 1 + 1 + 1 + 1 + 1) (R + 2) Z hR2 hs (z 5 (by omega)) (z
                  2 (by omega))
    have e6 := edgeFrom_step kR2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) S ((edgeFrame (R + 1 + 1 + 1 + 1 + 1) (R + 2)).reverse ++ ((edgeFrame (R + 1 + 1
          + 1 + 1) (R + 1)).reverse ++ ((edgeFrame (R + 1 + 1 + 1) (R + 1)).reverse ++ ((edgeFrame
              (R + 1 + 1) (R)).reverse ++ ((edgeFrame (R + 1) (R)).reverse ++ (A)))))) (R + 1 + 1 +
                  1 + 1 + 1 + 1) (R + 2) Z hR2 hs (z 6 (by omega)) (z 2 (by omega))
    set Y := update (update S kAT ((edgeFrame (R + 1 + 1 + 1 + 1 + 1 + 1) (R + 2)).reverse ++
        ((edgeFrame (R + 1 + 1 + 1 + 1 + 1) (R + 2)).reverse ++ ((edgeFrame (R + 1 + 1 + 1 + 1) (R
            + 1)).reverse ++ ((edgeFrame (R + 1 + 1 + 1) (R + 1)).reverse ++ ((edgeFrame (R + 1 +
                1) (R)).reverse ++ ((edgeFrame (R + 1) (R)).reverse ++ (A)))))))) kIDX (encodeNat
                    (R + 1 + 1 + 1 + 1 + 1 + 1 + 1)) with hY
    have c1 := clear_run kRR Y
    have c2 := clear_run kR1 (update Y kRR [])
    have c3 := clear_run kR2 (update (update Y kRR []) kR1 [])
    have lRR : (Y kRR).length ≤ Z := by
      rw [show Y kRR = encodeNat R by simp +decide [Y, hRR]]; exact z0
    have lR1 : ((update Y kRR []) kR1).length ≤ Z := by
      rw [show (update Y kRR []) kR1 = encodeNat (R + 1) by simp +decide [Y, hR1]]
      exact z 1 (by omega)
    have lR2 : ((update (update Y kRR []) kR1 []) kR2).length ≤ Z := by
      rw [show (update (update Y kRR []) kR1 []) kR2 = encodeNat (R + 2) by
        simp +decide [Y, hR2]]
      exact z 2 (by omega)
    have hfin : update (update (update Y kRR []) kR1 []) kR2 [] = update (update (update
        (update (update S kAT
        ((edgeFrame (R + 1) R ++ edgeFrame (R + 2) R ++ edgeFrame (R + 3) (R + 1) ++
          edgeFrame (R + 4) (R + if false then 2 else 1) ++
          edgeFrame (R + 5) (R + if false then 1 else 2) ++
          edgeFrame (R + 6) (R + 2)).reverse ++ A)) kIDX (encodeNat (R + 7))) kRR []) kR1 [])
        kR2 [] := by
      rw [hY]
      simp only [Bool.false_eq_true, ite_false, List.reverse_append, List.append_assoc]
    rw [hfin] at c3
    refine Works.mono (B := 14 * Z + 13 + (14 * Z + 13 + (14 * Z + 13 + (14 * Z + 13 +
      (14 * Z + 13 + (14 * Z + 13 + ((Y kRR).length + 1 +
      (((update Y kRR []) kR1).length + 1 +
      (((update (update Y kRR []) kR1 []) kR2).length + 1))))))))) ?_ (by omega)
    unfold gadgetBody
    simp only [Bool.false_eq_true, ite_false]
    exact bind_some e1 (bind_some e2 (bind_some e3 (bind_some e4 (bind_some e5
      (bind_some e6 (bind_some c1 (bind_some c2 c3)))))))
  | true =>
    have e1 := edgeFrom_step kRR (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) S (A) (R + 1) (R) Z hRR hs (z 1 (by omega)) z0
    have e2 := edgeFrom_step kRR (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) S ((edgeFrame (R + 1) (R)).reverse ++ (A)) (R + 1 + 1) (R) Z hRR hs (z 2 (by
          omega)) z0
    have e3 := edgeFrom_step kR1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) S ((edgeFrame (R + 1 + 1) (R)).reverse ++ ((edgeFrame (R + 1) (R)).reverse ++
          (A))) (R + 1 + 1 + 1) (R + 1) Z hR1 hs (z 3 (by omega)) (z 1 (by omega))
    have e4 := edgeFrom_step kR2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) S ((edgeFrame (R + 1 + 1 + 1) (R + 1)).reverse ++ ((edgeFrame (R + 1 + 1)
          (R)).reverse ++ ((edgeFrame (R + 1) (R)).reverse ++ (A)))) (R + 1 + 1 + 1 + 1) (R + 2) Z
              hR2 hs (z 4 (by omega)) (z 2 (by omega))
    have e5 := edgeFrom_step kR1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) S ((edgeFrame (R + 1 + 1 + 1 + 1) (R + 2)).reverse ++ ((edgeFrame (R + 1 + 1 + 1)
          (R + 1)).reverse ++ ((edgeFrame (R + 1 + 1) (R)).reverse ++ ((edgeFrame (R + 1)
              (R)).reverse ++ (A))))) (R + 1 + 1 + 1 + 1 + 1) (R + 1) Z hR1 hs (z 5 (by omega)) (z
                  1 (by omega))
    have e6 := edgeFrom_step kR2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) S ((edgeFrame (R + 1 + 1 + 1 + 1 + 1) (R + 1)).reverse ++ ((edgeFrame (R + 1 + 1
          + 1 + 1) (R + 2)).reverse ++ ((edgeFrame (R + 1 + 1 + 1) (R + 1)).reverse ++ ((edgeFrame
              (R + 1 + 1) (R)).reverse ++ ((edgeFrame (R + 1) (R)).reverse ++ (A)))))) (R + 1 + 1 +
                  1 + 1 + 1 + 1) (R + 2) Z hR2 hs (z 6 (by omega)) (z 2 (by omega))
    set Y := update (update S kAT ((edgeFrame (R + 1 + 1 + 1 + 1 + 1 + 1) (R + 2)).reverse ++
        ((edgeFrame (R + 1 + 1 + 1 + 1 + 1) (R + 1)).reverse ++ ((edgeFrame (R + 1 + 1 + 1 + 1) (R
            + 2)).reverse ++ ((edgeFrame (R + 1 + 1 + 1) (R + 1)).reverse ++ ((edgeFrame (R + 1 +
                1) (R)).reverse ++ ((edgeFrame (R + 1) (R)).reverse ++ (A)))))))) kIDX (encodeNat
                    (R + 1 + 1 + 1 + 1 + 1 + 1 + 1)) with hY
    have c1 := clear_run kRR Y
    have c2 := clear_run kR1 (update Y kRR [])
    have c3 := clear_run kR2 (update (update Y kRR []) kR1 [])
    have lRR : (Y kRR).length ≤ Z := by
      rw [show Y kRR = encodeNat R by simp +decide [Y, hRR]]; exact z0
    have lR1 : ((update Y kRR []) kR1).length ≤ Z := by
      rw [show (update Y kRR []) kR1 = encodeNat (R + 1) by simp +decide [Y, hR1]]
      exact z 1 (by omega)
    have lR2 : ((update (update Y kRR []) kR1 []) kR2).length ≤ Z := by
      rw [show (update (update Y kRR []) kR1 []) kR2 = encodeNat (R + 2) by
        simp +decide [Y, hR2]]
      exact z 2 (by omega)
    have hfin : update (update (update Y kRR []) kR1 []) kR2 [] = update (update (update
        (update (update S kAT
        ((edgeFrame (R + 1) R ++ edgeFrame (R + 2) R ++ edgeFrame (R + 3) (R + 1) ++
          edgeFrame (R + 4) (R + if true then 2 else 1) ++
          edgeFrame (R + 5) (R + if true then 1 else 2) ++
          edgeFrame (R + 6) (R + 2)).reverse ++ A)) kIDX (encodeNat (R + 7))) kRR []) kR1 [])
        kR2 [] := by
      rw [hY]
      simp only [ite_true, List.reverse_append, List.append_assoc]
    rw [hfin] at c3
    refine Works.mono (B := 14 * Z + 13 + (14 * Z + 13 + (14 * Z + 13 + (14 * Z + 13 +
      (14 * Z + 13 + (14 * Z + 13 + ((Y kRR).length + 1 +
      (((update Y kRR []) kR1).length + 1 +
      (((update (update Y kRR []) kR1 []) kR2).length + 1))))))))) ?_ (by omega)
    unfold gadgetBody
    simp only [ite_true]
    exact bind_some e1 (bind_some e2 (bind_some e3 (bind_some e4 (bind_some e5
      (bind_some e6 (bind_some c1 (bind_some c2 c3)))))))


theorem gadget_frames (crossed : Bool) (R P : ℕ) (A : List Bool) :
    (edgeFrame (R + 1) R ++ edgeFrame (R + 2) R ++ edgeFrame (R + 3) (R + 1) ++
      edgeFrame (R + 4) (R + if crossed then 2 else 1) ++
      edgeFrame (R + 5) (R + if crossed then 1 else 2) ++
      edgeFrame (R + 6) (R + 2)).reverse ++ ((edgeFrame R P).reverse ++ A) =
      (edgeFrames (gadgetEdges crossed R P)).reverse ++ A := by
  cases crossed <;> simp [edgeFrames, gadgetEdges, edgeFrame, List.reverse_append]

/-- **The left-gadget program appends its gadget's seven edges.** From index `R`, the left gadget
appends the seven edges of `gadgetEdges crossed R 0` to the tree accumulator and advances the
index to `R + 7`.

Source: derived here. -/
theorem leftGadget_run (crossed : Bool) (S : Store K) (R Z : ℕ) (hI : S kIDX = encodeNat R)
    (hr : GadgetReady S) (hZ : (encodeNat (R + 7)).length ≤ Z) :
    Works (leftGadget crossed) (120 * Z + 120) S
      (some ((), update (update S kAT ((edgeFrames (gadgetEdges crossed R 0)).reverse ++
        S kAT)) kIDX (encodeNat (R + 7)))) := by
  have z2 : (encodeNat (R + 2)).length ≤ Z := (length_encodeNat_mono (by omega)).trans hZ
  have z0 : (encodeNat R).length ≤ Z := (length_encodeNat_mono (by omega)).trans hZ
  have h₁ := gadgetSetup_run S R Z hI hr z2
  obtain ⟨⟨hEW, hPW, hP, hT0⟩, hRR, hR1, hR2⟩ := hr
  set S₀ := update (update (update S kRR (encodeNat R)) kR1 (encodeNat (R + 1))) kR2
    (encodeNat (R + 2)) with hS₀
  have hs₀ : EdgeScratch S₀ := ⟨by simp +decide [S₀, hEW], by simp +decide [S₀, hPW],
    by simp +decide [S₀, hP], by simp +decide [S₀, hT0]⟩
  have hself : update (update S₀ kAT (S kAT)) kIDX (encodeNat R) = S₀ := by
    funext k
    fin_cases k <;> simp +decide [S₀, hI]
  have h₂ := edgeZero_step S₀ (S kAT) R Z hs₀ z0
  rw [hself] at h₂
  have h₃ := gadgetBody_run crossed S₀ ((edgeFrame R 0).reverse ++ S kAT) R Z hs₀
    (by simp +decide [S₀]) (by simp +decide [S₀]) (by simp +decide [S₀]) hZ
  rw [gadget_frames] at h₃
  have hfin : update (update (update (update (update S₀ kAT
      ((edgeFrames (gadgetEdges crossed R 0)).reverse ++ S kAT)) kIDX (encodeNat (R + 7)))
      kRR []) kR1 []) kR2 [] = update (update S kAT ((edgeFrames (gadgetEdges crossed R 0)).reverse
        ++ S kAT)) kIDX (encodeNat (R + 7)) := by
    funext k
    fin_cases k <;> simp +decide [S₀, hRR, hR1, hR2]
  rw [hfin] at h₃
  refine Works.mono (B := 10 * Z + 10 + (14 * Z + 13 + (6 * (14 * Z + 13) + 3 * (Z + 1)))) ?_
    (by omega)
  unfold leftGadget
  exact bind_some h₁ (bind_some h₂ h₃)

/-- **The branch-gadget program appends its gadget's seven edges.** From index `R` with the
junction `J` on `kJ`, the branch gadget appends the seven edges of `gadgetEdges crossed R J` and
advances the index to `R + 7`.

Source: derived here. -/
theorem blockGadget_run (crossed : Bool) (S : Store K) (R J Z : ℕ) (hI : S kIDX = encodeNat R)
    (hJ : S kJ = encodeNat J) (hr : GadgetReady S) (hZ : (encodeNat (R + 7)).length ≤ Z)
    (hJZ : (encodeNat J).length ≤ Z) :
    Works (blockGadget crossed) (120 * Z + 120) S
      (some ((), update (update S kAT ((edgeFrames (gadgetEdges crossed R J)).reverse ++
        S kAT)) kIDX (encodeNat (R + 7)))) := by
  have z2 : (encodeNat (R + 2)).length ≤ Z := (length_encodeNat_mono (by omega)).trans hZ
  have z0 : (encodeNat R).length ≤ Z := (length_encodeNat_mono (by omega)).trans hZ
  have h₁ := gadgetSetup_run S R Z hI hr z2
  obtain ⟨⟨hEW, hPW, hP, hT0⟩, hRR, hR1, hR2⟩ := hr
  set S₀ := update (update (update S kRR (encodeNat R)) kR1 (encodeNat (R + 1))) kR2
    (encodeNat (R + 2)) with hS₀
  have hs₀ : EdgeScratch S₀ := ⟨by simp +decide [S₀, hEW], by simp +decide [S₀, hPW],
    by simp +decide [S₀, hP], by simp +decide [S₀, hT0]⟩
  have hself : update (update S₀ kAT (S kAT)) kIDX (encodeNat R) = S₀ := by
    funext k
    fin_cases k <;> simp +decide [S₀, hI]
  have h₂ := edgeFrom_step kJ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) S₀ (S kAT) R J Z (by simp +decide [S₀, hJ]) hs₀ z0 hJZ
  rw [hself] at h₂
  have h₃ := gadgetBody_run crossed S₀ ((edgeFrame R J).reverse ++ S kAT) R Z hs₀
    (by simp +decide [S₀]) (by simp +decide [S₀]) (by simp +decide [S₀]) hZ
  rw [gadget_frames] at h₃
  have hfin : update (update (update (update (update S₀ kAT
      ((edgeFrames (gadgetEdges crossed R J)).reverse ++ S kAT)) kIDX (encodeNat (R + 7)))
      kRR []) kR1 []) kR2 [] = update (update S kAT ((edgeFrames (gadgetEdges crossed R J)).reverse
        ++ S kAT)) kIDX (encodeNat (R + 7)) := by
    funext k
    fin_cases k <;> simp +decide [S₀, hRR, hR1, hR2]
  rw [hfin] at h₃
  refine Works.mono (B := 10 * Z + 10 + (14 * Z + 13 + (6 * (14 * Z + 13) + 3 * (Z + 1)))) ?_
    (by omega)
  unfold blockGadget
  exact bind_some h₁ (bind_some h₂ h₃)


/-! ### The edge loops -/

-- The fuel of the edge loops.
abbrev kEF : K := kX

theorem edgeFrames_append (a b : List (ℕ × ℕ)) :
    edgeFrames (a ++ b) = edgeFrames a ++ edgeFrames b := by
  simp [edgeFrames, List.flatMap_append]

theorem range_succ_flatMap {α : Type} (k : ℕ) (F : ℕ → List α) :
    (List.range (k + 1)).flatMap F = F 0 ++ (List.range k).flatMap (fun s => F (s + 1)) := by
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]

/-- **One step of the left-gadget loop**: on a fuel bit, the next left gadget.

Source: derived here. -/
noncomputable def leftEdgeStep (r : Bool) : Program K Bool :=
  bind (pop kEF) fun o => if o.isSome then bind (leftGadget r) (fun _ => pure true) else pure false

/-- **The left-gadget loop.** With `k` fuel bits from index `R`, the loop appends the edges of
the gadgets rooted at `R`, `R + 7`, …, `R + 7 (k - 1)`, all hanging from the hub.

Source: derived here. -/
theorem leftEdges_run (r : Bool) (Z : ℕ) : ∀ (k R : ℕ) (S : Store K),
    S kEF = List.replicate k true → S kIDX = encodeNat R → GadgetReady S →
    (encodeNat (R + 7 * k)).length ≤ Z →
    Works (iterate (leftEdgeStep r)) ((k + 1) * (120 * Z + 122)) S
      (some ((), update (update (update S kAT ((edgeFrames ((List.range k).flatMap
        fun s => gadgetEdges r (R + 7 * s) 0)).reverse ++ S kAT)) kIDX (encodeNat (R + 7 * k)))
        kEF [])) := by
  intro k
  induction k with
  | zero =>
    intro R S hF hI hr hZ
    have h₁ := pop_run kEF S
    rw [hF] at h₁
    have hst : update (update (update S kAT ((edgeFrames ((List.range 0).flatMap
        fun s => gadgetEdges r (R + 7 * s) 0)).reverse ++ S kAT)) kIDX (encodeNat (R + 7 * 0)))
        kEF [] = update S kEF ([] : List Bool).tail := by
      funext k
      fin_cases k <;> simp +decide [edgeFrames, hI]
    rw [hst]
    have h₂ := pure_run (Γ := fun _ : K => Bool) false (update S kEF ([] : List Bool).tail)
    have hstep : Works (leftEdgeStep r) (1 + 1) S
        (some (false, update S kEF ([] : List Bool).tail)) := by
      unfold leftEdgeStep
      exact bind_some (q := fun o => if o.isSome then bind (leftGadget r) (fun _ => pure true)
        else pure false) h₁ (by simpa using h₂)
    exact (repeat_stop hstep).mono (by nlinarith)
  | succ k ih =>
    intro R S hF hI hr hZ
    have h₁ := pop_run kEF S
    rw [hF] at h₁
    simp only [List.replicate_succ, List.head?_cons, List.tail_cons] at h₁
    set S₁ := update S kEF (List.replicate k true) with hS₁
    obtain ⟨⟨hEW, hPW, hP, hT0⟩, hRR, hR1, hR2⟩ := hr
    have hZ7 : (encodeNat (R + 7)).length ≤ Z := (length_encodeNat_mono (by omega)).trans hZ
    have h₂ := leftGadget_run r S₁ R Z (by simp +decide [S₁, hI])
      ⟨⟨by simp +decide [S₁, hEW], by simp +decide [S₁, hPW], by simp +decide [S₁, hP],
        by simp +decide [S₁, hT0]⟩, by simp +decide [S₁, hRR], by simp +decide [S₁, hR1],
        by simp +decide [S₁, hR2]⟩ hZ7
    set S₂ := update (update S₁ kAT ((edgeFrames (gadgetEdges r R 0)).reverse ++ S₁ kAT)) kIDX
      (encodeNat (R + 7)) with hS₂
    have h₃ := ih (R + 7) S₂ (by simp +decide [S₂, S₁]) (by simp +decide [S₂])
      ⟨⟨by simp +decide [S₂, S₁, hEW], by simp +decide [S₂, S₁, hPW],
        by simp +decide [S₂, S₁, hP], by simp +decide [S₂, S₁, hT0]⟩,
        by simp +decide [S₂, S₁, hRR], by simp +decide [S₂, S₁, hR1],
        by simp +decide [S₂, S₁, hR2]⟩
        (by rw [show R + 7 + 7 * k = R + 7 * (k + 1) by ring]; exact hZ)
    have hfin : update (update (update S₂ kAT ((edgeFrames ((List.range k).flatMap
        fun s => gadgetEdges r (R + 7 + 7 * s) 0)).reverse ++ S₂ kAT)) kIDX
        (encodeNat (R + 7 + 7 * k))) kEF [] =
        update (update (update S kAT ((edgeFrames ((List.range (k + 1)).flatMap
        fun s => gadgetEdges r (R + 7 * s) 0)).reverse ++ S kAT)) kIDX
        (encodeNat (R + 7 * (k + 1)))) kEF [] := by
      have e1 : (List.range (k + 1)).flatMap (fun s => gadgetEdges r (R + 7 * s) 0) =
          gadgetEdges r R 0 ++ (List.range k).flatMap
            (fun s => gadgetEdges r (R + 7 + 7 * s) 0) := by
        rw [range_succ_flatMap]
        congr 1
        congr 1
        funext s
        congr 1
        ring
      rw [e1, edgeFrames_append, List.reverse_append, List.append_assoc,
        show R + 7 + 7 * k = R + 7 * (k + 1) by ring]
      funext k'
      fin_cases k' <;> simp +decide [S₂, S₁]
    rw [hfin] at h₃
    have h₄ := pure_run (Γ := fun _ : K => Bool) true S₂
    have hstep : Works (leftEdgeStep r) (1 + (120 * Z + 120 + 1)) S (some (true, S₂)) := by
      unfold leftEdgeStep
      exact bind_some (q := fun o => if o.isSome then bind (leftGadget r) (fun _ => pure true)
        else pure false) h₁ (by simpa using bind_some h₂ h₄)
    exact (repeat_more hstep h₃).mono (by nlinarith)


/-- **The edges of one triple branch**: the junction, its marker and its three gadgets.

Source: derived here. -/
noncomputable def blockEdgeBody (r : Bool) : Program K Unit :=
  bind (copy kIDX kJ kT0) fun _ =>
  bind edgeZero fun _ =>
  bind (edgeFrom kJ) fun _ =>
  bind (blockGadget (!r)) fun _ =>
  bind (blockGadget (!r)) fun _ =>
  bind (blockGadget (!r)) fun _ =>
  clear kJ

theorem blockEdgeBody_run (r : Bool) (S : Store K) (J Z : ℕ) (hI : S kIDX = encodeNat J)
    (hr : GadgetReady S) (hJ0 : S kJ = []) (hZ : (encodeNat (J + 23)).length ≤ Z) :
    Works (blockEdgeBody r) (400 * Z + 400) S
      (some ((), update (update S kAT ((edgeFrames (blockEdges (!r) J)).reverse ++ S kAT)) kIDX
        (encodeNat (J + 23)))) := by
  have z : ∀ t, t ≤ 23 → (encodeNat (J + t)).length ≤ Z := fun t ht =>
    (length_encodeNat_mono (by omega)).trans hZ
  have z0 : (encodeNat J).length ≤ Z := (length_encodeNat_mono (by omega)).trans hZ
  obtain ⟨⟨hEW, hPW, hP, hT0⟩, hRR, hR1, hR2⟩ := hr
  have h₁ := copy_run kIDX kJ kT0 (by decide) (by decide) (by decide) S hT0
  set S₁ := update S kJ (S kIDX ++ S kJ) with hS₁
  have hs₁ : EdgeScratch S₁ := ⟨by simp +decide [S₁, hEW], by simp +decide [S₁, hPW],
    by simp +decide [S₁, hP], by simp +decide [S₁, hT0]⟩
  have hself : update (update S₁ kAT (S kAT)) kIDX (encodeNat J) = S₁ := by
    funext k
    fin_cases k <;> simp +decide [S₁, hI]
  have h₂ := edgeZero_step S₁ (S kAT) J Z hs₁ z0
  rw [hself] at h₂
  have hJ : S₁ kJ = encodeNat J := by simp +decide [S₁, hI, hJ0]
  have h₃ := edgeFrom_step kJ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) S₁ ((edgeFrame J 0).reverse ++ S kAT) (J + 1) J Z hJ hs₁ (z 1 (by omega)) z0
  set A₃ := (edgeFrame (J + 1) J).reverse ++ ((edgeFrame J 0).reverse ++ S kAT) with hA₃
  set S₃ := update (update S₁ kAT A₃) kIDX (encodeNat (J + 1 + 1)) with hS₃
  have hr₃ : GadgetReady S₃ := ⟨⟨by simp +decide [S₃, S₁, hEW], by simp +decide [S₃, S₁, hPW],
    by simp +decide [S₃, S₁, hP], by simp +decide [S₃, S₁, hT0]⟩, by simp +decide [S₃, S₁, hRR],
    by simp +decide [S₃, S₁, hR1], by simp +decide [S₃, S₁, hR2]⟩
  have h₄ := blockGadget_run (!r) S₃ (J + 2) J Z (by simp +decide [S₃]) (by simp +decide [S₃, hJ])
    hr₃ (z 9 (by omega)) z0
  set S₄ := update (update S₃ kAT ((edgeFrames (gadgetEdges (!r) (J + 2) J)).reverse ++ S₃ kAT))
    kIDX (encodeNat (J + 2 + 7)) with hS₄
  have hr₄ : GadgetReady S₄ := ⟨⟨by simp +decide [S₄, S₃, S₁, hEW],
    by simp +decide [S₄, S₃, S₁, hPW], by simp +decide [S₄, S₃, S₁, hP],
    by simp +decide [S₄, S₃, S₁, hT0]⟩, by simp +decide [S₄, S₃, S₁, hRR],
    by simp +decide [S₄, S₃, S₁, hR1], by simp +decide [S₄, S₃, S₁, hR2]⟩
  have h₅ := blockGadget_run (!r) S₄ (J + 9) J Z (by simp +decide [S₄])
    (by simp +decide [S₄, S₃, hJ]) hr₄ (z 16 (by omega)) z0
  set S₅ := update (update S₄ kAT ((edgeFrames (gadgetEdges (!r) (J + 9) J)).reverse ++ S₄ kAT))
    kIDX (encodeNat (J + 9 + 7)) with hS₅
  have hr₅ : GadgetReady S₅ := ⟨⟨by simp +decide [S₅, S₄, S₃, S₁, hEW],
    by simp +decide [S₅, S₄, S₃, S₁, hPW], by simp +decide [S₅, S₄, S₃, S₁, hP],
    by simp +decide [S₅, S₄, S₃, S₁, hT0]⟩, by simp +decide [S₅, S₄, S₃, S₁, hRR],
    by simp +decide [S₅, S₄, S₃, S₁, hR1], by simp +decide [S₅, S₄, S₃, S₁, hR2]⟩
  have h₆ := blockGadget_run (!r) S₅ (J + 16) J Z (by simp +decide [S₅])
    (by simp +decide [S₅, S₄, S₃, hJ]) hr₅ (z 23 (by omega)) z0
  set S₆ := update (update S₅ kAT ((edgeFrames (gadgetEdges (!r) (J + 16) J)).reverse ++ S₅ kAT))
    kIDX (encodeNat (J + 16 + 7)) with hS₆
  have h₇ := clear_run kJ S₆
  have hfin : update S₆ kJ [] = update (update S kAT ((edgeFrames (blockEdges (!r) J)).reverse ++
      S kAT)) kIDX (encodeNat (J + 23)) := by
    have hlist : (edgeFrames (gadgetEdges (!r) (J + 16) J)).reverse ++
        ((edgeFrames (gadgetEdges (!r) (J + 9) J)).reverse ++
        ((edgeFrames (gadgetEdges (!r) (J + 2) J)).reverse ++ A₃)) =
        (edgeFrames (blockEdges (!r) J)).reverse ++ S kAT := by
      simp only [hA₃, blockEdges, edgeFrames_append, List.reverse_append, List.append_assoc]
      simp [edgeFrames, edgeFrame]
    funext k
    by_cases hk1 : k = kAT
    · subst hk1
      simp +decide [S₆, S₅, S₄, S₃, ← hlist]
    by_cases hk2 : k = kIDX
    · subst hk2; simp +decide [S₆]
    by_cases hk3 : k = kJ
    · subst hk3; simp +decide [S₆, S₅, S₄, S₃, S₁, hJ0]
    simp [S₆, S₅, S₄, S₃, S₁, Function.update_apply, hk1, hk2, hk3]
  rw [hfin] at h₇
  have l1 : (S kIDX).length ≤ Z := by rw [hI]; exact z0
  have l7 : (S₆ kJ).length ≤ Z := by
    rw [show S₆ kJ = encodeNat J by simp +decide [S₆, S₅, S₄, S₃, hJ]]; exact z0
  refine Works.mono (B := 2 * (S kIDX).length + 2 + (14 * Z + 13 + (14 * Z + 13 +
    (120 * Z + 120 + (120 * Z + 120 + (120 * Z + 120 + ((S₆ kJ).length + 1))))))) ?_
    (by omega)
  unfold blockEdgeBody
  exact bind_some h₁ (bind_some h₂ (bind_some h₃ (bind_some h₄ (bind_some h₅
    (bind_some h₆ h₇)))))


/-- **One step of the branch loop**: on a fuel bit, the next triple branch.

Source: derived here. -/
noncomputable def blockEdgeStep (r : Bool) : Program K Bool :=
  bind (pop kEF) fun o => if o.isSome then bind (blockEdgeBody r) (fun _ => pure true)
    else pure false

/-- **The branch loop.** With `k` fuel bits from index `J`, the loop appends the edges of the
triple branches with junctions `J`, `J + 23`, …, `J + 23 (k - 1)`.

Source: derived here. -/
theorem blockEdges_run (r : Bool) (Z : ℕ) : ∀ (k J : ℕ) (S : Store K),
    S kEF = List.replicate k true → S kIDX = encodeNat J → GadgetReady S → S kJ = [] →
    (encodeNat (J + 23 * k)).length ≤ Z →
    Works (iterate (blockEdgeStep r)) ((k + 1) * (400 * Z + 402)) S
      (some ((), update (update (update S kAT ((edgeFrames ((List.range k).flatMap
        fun j => blockEdges (!r) (J + 23 * j))).reverse ++ S kAT)) kIDX (encodeNat (J + 23 * k)))
        kEF [])) := by
  intro k
  induction k with
  | zero =>
    intro J S hF hI hr hJ0 hZ
    have h₁ := pop_run kEF S
    rw [hF] at h₁
    have hst : update (update (update S kAT ((edgeFrames ((List.range 0).flatMap
        fun j => blockEdges (!r) (J + 23 * j))).reverse ++ S kAT)) kIDX
        (encodeNat (J + 23 * 0))) kEF [] = update S kEF ([] : List Bool).tail := by
      funext k
      fin_cases k <;> simp +decide [edgeFrames, hI]
    rw [hst]
    have h₂ := pure_run (Γ := fun _ : K => Bool) false (update S kEF ([] : List Bool).tail)
    have hstep : Works (blockEdgeStep r) (1 + 1) S
        (some (false, update S kEF ([] : List Bool).tail)) := by
      unfold blockEdgeStep
      exact bind_some (q := fun o => if o.isSome then bind (blockEdgeBody r)
        (fun _ => pure true) else pure false) h₁ (by simpa using h₂)
    exact (repeat_stop hstep).mono (by nlinarith)
  | succ k ih =>
    intro J S hF hI hr hJ0 hZ
    have h₁ := pop_run kEF S
    rw [hF] at h₁
    simp only [List.replicate_succ, List.head?_cons, List.tail_cons] at h₁
    set S₁ := update S kEF (List.replicate k true) with hS₁
    obtain ⟨⟨hEW, hPW, hP, hT0⟩, hRR, hR1, hR2⟩ := hr
    have hZ23 : (encodeNat (J + 23)).length ≤ Z := (length_encodeNat_mono (by omega)).trans hZ
    have h₂ := blockEdgeBody_run r S₁ J Z (by simp +decide [S₁, hI])
      ⟨⟨by simp +decide [S₁, hEW], by simp +decide [S₁, hPW], by simp +decide [S₁, hP],
        by simp +decide [S₁, hT0]⟩, by simp +decide [S₁, hRR], by simp +decide [S₁, hR1],
        by simp +decide [S₁, hR2]⟩ (by simp +decide [S₁, hJ0]) hZ23
    set S₂ := update (update S₁ kAT ((edgeFrames (blockEdges (!r) J)).reverse ++ S₁ kAT)) kIDX
      (encodeNat (J + 23)) with hS₂
    have h₃ := ih (J + 23) S₂ (by simp +decide [S₂, S₁]) (by simp +decide [S₂])
      ⟨⟨by simp +decide [S₂, S₁, hEW], by simp +decide [S₂, S₁, hPW],
        by simp +decide [S₂, S₁, hP], by simp +decide [S₂, S₁, hT0]⟩,
        by simp +decide [S₂, S₁, hRR], by simp +decide [S₂, S₁, hR1],
        by simp +decide [S₂, S₁, hR2]⟩ (by simp +decide [S₂, S₁, hJ0])
        (by rw [show J + 23 + 23 * k = J + 23 * (k + 1) by ring]; exact hZ)
    have hfin : update (update (update S₂ kAT ((edgeFrames ((List.range k).flatMap
        fun j => blockEdges (!r) (J + 23 + 23 * j))).reverse ++ S₂ kAT)) kIDX
        (encodeNat (J + 23 + 23 * k))) kEF [] =
        update (update (update S kAT ((edgeFrames ((List.range (k + 1)).flatMap
        fun j => blockEdges (!r) (J + 23 * j))).reverse ++ S kAT)) kIDX
        (encodeNat (J + 23 * (k + 1)))) kEF [] := by
      have e1 : (List.range (k + 1)).flatMap (fun j => blockEdges (!r) (J + 23 * j)) =
          blockEdges (!r) J ++ (List.range k).flatMap
            (fun j => blockEdges (!r) (J + 23 + 23 * j)) := by
        rw [range_succ_flatMap]
        congr 1
        congr 1
        funext j
        congr 1
        ring
      rw [e1, edgeFrames_append, List.reverse_append, List.append_assoc,
        show J + 23 + 23 * k = J + 23 * (k + 1) by ring]
      funext k'
      fin_cases k' <;> simp +decide [S₂, S₁]
    rw [hfin] at h₃
    have h₄ := pure_run (Γ := fun _ : K => Bool) true S₂
    have hstep : Works (blockEdgeStep r) (1 + (400 * Z + 400 + 1)) S (some (true, S₂)) := by
      unfold blockEdgeStep
      exact bind_some (q := fun o => if o.isSome then bind (blockEdgeBody r)
        (fun _ => pure true) else pure false) h₁ (by simpa using bind_some h₂ h₄)
    exact (repeat_more hstep h₃).mono (by nlinarith)


/-! ### One tree -/

-- The labels word of both trees.
abbrev kLW : K := kR
-- The word of the current tree.
abbrev kTW : K := kQR
-- The output accumulator.
abbrev kAO : K := kNB

/-- **The edge part of a tree**: the anchor edge, the left gadgets and the triple branches.

Source: derived here. -/
noncomputable def treeEdges (r : Bool) : Program K Unit :=
  bind edgeZero fun _ =>
  bind (copy kN3 kEF kT0) fun _ =>
  bind (iterate (leftEdgeStep r)) fun _ =>
  bind (copy kM kEF kT0) fun _ =>
  iterate (blockEdgeStep r)

/-- **One tree, framed onto the output accumulator.** Start the index at `1`, write the framed
labels word and the edges on the tree accumulator, then frame the tree word onto `kAO`.

Source: derived here. -/
noncomputable def treeProg (r : Bool) : Program K Unit :=
  bind (pushWord kIDX [true]) fun _ =>
  bind (copy kLW kEW kT0) fun _ =>
  bind (frame kEW kAT) fun _ =>
  bind (treeEdges r) fun _ =>
  bind (clear kIDX) fun _ =>
  bind (move kAT kTW) fun _ =>
  frame kTW kAO

/-- **The stacks of a tree start empty.**

Source: derived here. -/
def TreeReady (S : Store K) : Prop :=
  GadgetReady S ∧ S kIDX = [] ∧ S kAT = [] ∧ S kJ = [] ∧ S kEF = [] ∧ S kTW = []

theorem edgeSeq_eq (r : Bool) (n m : ℕ) :
    edgeSeq r n m = [(1, 0)] ++ (List.range n).flatMap (fun s => gadgetEdges r (2 + 7 * s) 0) ++
      (List.range m).flatMap (fun j => blockEdges (!r) (2 + 7 * n + 23 * j)) := by
  unfold edgeSeq
  congr 2
  funext j
  congr 1
  ring

theorem treeEdges_run (r : Bool) (S : Store K) (A : List Bool) (n m Z : ℕ)
    (hr : GadgetReady S) (hJ : S kJ = []) (hEF : S kEF = [])
    (hN3 : S kN3 = List.replicate n true) (hM : S kM = List.replicate m true)
    (hZ : (encodeNat (2 + 7 * n + 23 * m)).length ≤ Z) :
    Works (treeEdges r) (14 * Z + 13 + (2 * n + 2 + ((n + 1) * (120 * Z + 122) +
      (2 * m + 2 + (m + 1) * (400 * Z + 402))))) (update (update S kAT A) kIDX (encodeNat 1))
      (some ((), update (update S kAT ((edgeFrames (edgeSeq r n m)).reverse ++ A)) kIDX
        (encodeNat (2 + 7 * n + 23 * m)))) := by
  obtain ⟨⟨hEW, hPW, hP, hT0⟩, hRR, hR1, hR2⟩ := hr
  have z1 : (encodeNat 1).length ≤ Z := (length_encodeNat_mono (by omega)).trans hZ
  have h₁ := edgeZero_step S A 1 Z ⟨hEW, hPW, hP, hT0⟩ z1
  set S₁ := update (update S kAT ((edgeFrame 1 0).reverse ++ A)) kIDX (encodeNat (1 + 1))
    with hS₁
  have h₂ := copy_run kN3 kEF kT0 (by decide) (by decide) (by decide) S₁
    (by simp +decide [S₁, hT0])
  set S₂ := update S₁ kEF (S₁ kN3 ++ S₁ kEF) with hS₂
  have h₃ := leftEdges_run r Z n 2 S₂ (by simp +decide [S₂, S₁, hN3, hEF])
    (by simp +decide [S₂, S₁])
    ⟨⟨by simp +decide [S₂, S₁, hEW], by simp +decide [S₂, S₁, hPW], by simp +decide [S₂, S₁, hP],
      by simp +decide [S₂, S₁, hT0]⟩, by simp +decide [S₂, S₁, hRR], by simp +decide [S₂, S₁, hR1],
      by simp +decide [S₂, S₁, hR2]⟩ ((length_encodeNat_mono (by omega)).trans hZ)
  set S₃ := update (update (update S₂ kAT ((edgeFrames ((List.range n).flatMap
    fun s => gadgetEdges r (2 + 7 * s) 0)).reverse ++ S₂ kAT)) kIDX (encodeNat (2 + 7 * n)))
    kEF [] with hS₃
  have h₄ := copy_run kM kEF kT0 (by decide) (by decide) (by decide) S₃
    (by simp +decide [S₃, S₂, S₁, hT0])
  set S₄ := update S₃ kEF (S₃ kM ++ S₃ kEF) with hS₄
  have h₅ := blockEdges_run r Z m (2 + 7 * n) S₄ (by simp +decide [S₄, S₃, S₂, S₁, hM])
    (by simp +decide [S₄, S₃])
    ⟨⟨by simp +decide [S₄, S₃, S₂, S₁, hEW], by simp +decide [S₄, S₃, S₂, S₁, hPW],
      by simp +decide [S₄, S₃, S₂, S₁, hP], by simp +decide [S₄, S₃, S₂, S₁, hT0]⟩,
      by simp +decide [S₄, S₃, S₂, S₁, hRR], by simp +decide [S₄, S₃, S₂, S₁, hR1],
      by simp +decide [S₄, S₃, S₂, S₁, hR2]⟩ (by simp +decide [S₄, S₃, S₂, S₁, hJ]) hZ
  have hfin : update (update (update S₄ kAT ((edgeFrames ((List.range m).flatMap
      fun j => blockEdges (!r) (2 + 7 * n + 23 * j))).reverse ++ S₄ kAT)) kIDX
      (encodeNat (2 + 7 * n + 23 * m))) kEF [] =
      update (update S kAT ((edgeFrames (edgeSeq r n m)).reverse ++ A)) kIDX
        (encodeNat (2 + 7 * n + 23 * m)) := by
    have hl : (edgeFrames ((List.range m).flatMap
        fun j => blockEdges (!r) (2 + 7 * n + 23 * j))).reverse ++
        ((edgeFrames ((List.range n).flatMap fun s => gadgetEdges r (2 + 7 * s) 0)).reverse ++
        ((edgeFrame 1 0).reverse ++ A)) = (edgeFrames (edgeSeq r n m)).reverse ++ A := by
      rw [edgeSeq_eq, edgeFrames_append, edgeFrames_append]
      simp [edgeFrames, edgeFrame, List.reverse_append, List.append_assoc]
    funext k
    by_cases hk1 : k = kAT
    · subst hk1; simp +decide [S₄, S₃, S₂, S₁, ← hl]
    by_cases hk2 : k = kIDX
    · subst hk2; simp +decide
    by_cases hk3 : k = kEF
    · subst hk3; simp +decide [hEF]
    simp [S₄, S₃, S₂, S₁, Function.update_apply, hk1, hk2, hk3]
  rw [hfin] at h₅
  have l2 : (S₁ kN3).length = n := by simp +decide [S₁, hN3]
  have l4 : (S₃ kM).length = m := by simp +decide [S₃, S₂, S₁, hM]
  refine Works.mono (B := 14 * Z + 13 + (2 * (S₁ kN3).length + 2 + ((n + 1) * (120 * Z + 122) +
    (2 * (S₃ kM).length + 2 + (m + 1) * (400 * Z + 402))))) ?_ (by omega)
  unfold treeEdges
  exact bind_some h₁ (bind_some h₂ (bind_some h₃ (bind_some h₄ h₅)))


/-- **The step bound of one tree.**

Source: derived here. -/
def treeBound (lw tw n m Z : ℕ) : ℕ :=
  1 + (2 * lw + 2 + (lw + 1 + ((14 * Z + 13 + (2 * n + 2 + ((n + 1) * (120 * Z + 122) +
    (2 * m + 2 + (m + 1) * (400 * Z + 402))))) + (Z + 1 + (tw + 1 + (tw + 1))))))

/-- **A tree program prepends the frame of its tree's code.** From empty tree stacks with the
labels word on `kLW`, `treeProg r` prepends to `kAO` the reversed frame of the code of the tree
with these labels and the edges `edgeSeq r n m`, and changes no other stack.

Source: derived here. -/
theorem treeProg_run (r : Bool) (S : Store K) (labels : List ℕ) (n m Z : ℕ)
    (hr : TreeReady S) (hLW : S kLW = natFrames labels)
    (hN3 : S kN3 = List.replicate n true) (hM : S kM = List.replicate m true)
    (hZ : (encodeNat (2 + 7 * n + 23 * m)).length ≤ Z) :
    Works (treeProg r) (treeBound (natFrames labels).length
      (treeWord labels (edgeSeq r n m)).length n m Z) S
      (some ((), update S kAO ((delimit (treeWord labels (edgeSeq r n m))).reverse ++
        S kAO))) := by
  obtain ⟨⟨⟨hEW, hPW, hP, hT0⟩, hRR, hR1, hR2⟩, hIDX, hAT, hJ, hEF, hTW⟩ := hr
  have h₁ := pushWord_run kIDX [true] S
  set S₁ := update S kIDX ([true] ++ S kIDX) with hS₁
  have h₂ := copy_run kLW kEW kT0 (by decide) (by decide) (by decide) S₁
    (by simp +decide [S₁, hT0])
  set S₂ := update S₁ kEW (S₁ kLW ++ S₁ kEW) with hS₂
  have h₃ := frame_run kEW kAT (by decide) S₂
  set S₃ := setTwo S₂ kEW kAT [] ((delimit (S₂ kEW)).reverse ++ S₂ kAT) with hS₃
  have hself : update (update S₃ kAT ((delimit (natFrames labels)).reverse)) kIDX
      (encodeNat 1) = S₃ := by
    funext k
    fin_cases k <;> simp +decide [S₃, S₂, S₁, setTwo, hIDX, hAT, hEW, hLW]
  have h₄ := treeEdges_run r S₃ ((delimit (natFrames labels)).reverse) n m Z
    ⟨⟨by simp +decide [S₃, S₂, S₁, setTwo], by simp +decide [S₃, S₂, S₁, setTwo, hPW],
      by simp +decide [S₃, S₂, S₁, setTwo, hP], by simp +decide [S₃, S₂, S₁, setTwo, hT0]⟩,
      by simp +decide [S₃, S₂, S₁, setTwo, hRR], by simp +decide [S₃, S₂, S₁, setTwo, hR1],
      by simp +decide [S₃, S₂, S₁, setTwo, hR2]⟩ (by simp +decide [S₃, S₂, S₁, setTwo, hJ])
    (by simp +decide [S₃, S₂, S₁, setTwo, hEF]) (by simp +decide [S₃, S₂, S₁, setTwo, hN3])
    (by simp +decide [S₃, S₂, S₁, setTwo, hM]) hZ
  rw [hself] at h₄
  set S₄ := update (update S₃ kAT ((edgeFrames (edgeSeq r n m)).reverse ++
    (delimit (natFrames labels)).reverse)) kIDX (encodeNat (2 + 7 * n + 23 * m)) with hS₄
  have h₅ := clear_run kIDX S₄
  have h₆ := move_run kAT kTW (by decide) (update S₄ kIDX [])
  set S₆ := setTwo (update S₄ kIDX []) kAT kTW [] (((update S₄ kIDX []) kAT).reverse ++
    (update S₄ kIDX []) kTW) with hS₆
  have h₇ := frame_run kTW kAO (by decide) S₆
  have hTW6 : S₆ kTW = treeWord labels (edgeSeq r n m) := by
    simp +decide [S₆, S₄, S₃, S₂, S₁, setTwo, hTW, treeWord, List.reverse_append]
  have hfin : setTwo S₆ kTW kAO [] ((delimit (S₆ kTW)).reverse ++ S₆ kAO) =
      update S kAO ((delimit (treeWord labels (edgeSeq r n m))).reverse ++ S kAO) := by
    rw [hTW6]
    funext k
    fin_cases k <;> simp +decide [S₆, S₄, S₃, S₂, S₁, setTwo, hIDX, hAT, hEW, hTW]
  rw [hfin] at h₇
  have l2 : (S₁ kLW).length = (natFrames labels).length := by simp +decide [S₁, hLW]
  have l3 : (S₂ kEW).length = (natFrames labels).length := by simp +decide [S₂, S₁, hLW, hEW]
  have l5 : (S₄ kIDX).length ≤ Z := by
    rw [show S₄ kIDX = encodeNat (2 + 7 * n + 23 * m) by simp +decide [S₄]]; exact hZ
  have l6 : ((update S₄ kIDX []) kAT).length = (treeWord labels (edgeSeq r n m)).length := by
    simp +decide [S₄, treeWord, List.length_append]; omega
  refine Works.mono (B := 1 + (2 * (S₁ kLW).length + 2 + ((S₂ kEW).length + 1 +
    ((14 * Z + 13 + (2 * n + 2 + ((n + 1) * (120 * Z + 122) +
    (2 * m + 2 + (m + 1) * (400 * Z + 402))))) + ((S₄ kIDX).length + 1 +
    (((update S₄ kIDX []) kAT).length + 1 + ((S₆ kTW).length + 1))))))) ?_
    (by unfold treeBound; rw [hTW6]; omega)
  unfold treeProg
  exact bind_some h₁ (bind_some h₂ (bind_some h₃ (bind_some h₄ (bind_some h₅
    (bind_some h₆ h₇)))))


/-! ### The labels -/

-- The label accumulator.
abbrev kAL : K := kTB
-- The label counter of the left gadgets.
abbrev kLAB : K := kE0
-- The word copied into a label frame.
abbrev kW : K := kE1
-- The fuel of the label loops.
abbrev kFU : K := kC0
-- The marker counter.
abbrev kMK : K := kE2
-- The binary `m + 1`.
abbrev kM1 : K := kC1
-- The current canonical entry.
abbrev kE : K := kC2
-- The unary entry.
abbrev kUE : K := kQR
-- Four times the unary entry.
abbrev kU4 : K := kX
-- The label counter of a branch gadget.
abbrev kB : K := kT5

/-- **Emit the label on `c`** and advance it.

Source: derived here. -/
noncomputable def labelLeafAt (c : K) : Program K Unit :=
  bind (copy c kW kT0) fun _ => bind (frame kW kAL) fun _ => bump c kT0

/-- **Emit the labels of a gadget** from the label on `c`: three internal zero labels and the
four leaf labels.

Source: derived here. -/
noncomputable def gadgetLabelsAt (c : K) : Program K Unit :=
  bind (pushWord kAL [false, false, false]) fun _ =>
  bind (labelLeafAt c) fun _ =>
  bind (labelLeafAt c) fun _ =>
  bind (labelLeafAt c) fun _ =>
  labelLeafAt c

theorem labelLeaf_step (c : K) (hc1 : c ≠ kW) (hc2 : c ≠ kAL) (hc3 : c ≠ kT0) (S : Store K)
    (A : List Bool) (v Z : ℕ) (hW : S kW = []) (hT0 : S kT0 = [])
    (hvZ : (encodeNat v).length ≤ Z) :
    Works (labelLeafAt c) (5 * Z + 5) (update (update S kAL A) c (encodeNat v))
      (some ((), update (update S kAL ((delimit (encodeNat v)).reverse ++ A)) c
        (encodeNat (v + 1)))) := by
  set S₀ := update (update S kAL A) c (encodeNat v) with hS₀
  have h₁ := copy_run c kW kT0 hc1 hc3 (by decide) S₀
    (by simp +decide [S₀, hc3.symm, hT0])
  set S₁ := update S₀ kW (S₀ c ++ S₀ kW) with hS₁
  have h₂ := frame_run kW kAL (by decide) S₁
  set S₂ := setTwo S₁ kW kAL [] ((delimit (S₁ kW)).reverse ++ S₁ kAL) with hS₂
  have h₃ := bump_run c kT0 hc3 S₂
    (by simp +decide [S₂, S₁, S₀, setTwo, Function.update_apply, hc3.symm, hT0])
  have e1 : S₀ c = encodeNat v := by simp +decide [S₀]
  have e2 : S₁ kW = encodeNat v := by
    simp +decide [S₁, S₀, hc1.symm, hW]
  have e3 : S₂ c = encodeNat v := by
    simp +decide [S₂, S₁, S₀, setTwo, Function.update_apply, hc1, hc2]
  rw [e3, BinarySucc.incBits_encodeNat] at h₃
  have hfin : update S₂ c (encodeNat (v + 1)) =
      update (update S kAL ((delimit (encodeNat v)).reverse ++ A)) c (encodeNat (v + 1)) := by
    funext k
    by_cases hk : k = c
    · subst hk; simp
    by_cases hk2 : k = kAL
    · subst hk2
      simp +decide [S₂, S₁, S₀, setTwo, hc2.symm, hc1.symm, hW]
    by_cases hk3 : k = kW
    · subst hk3; simp +decide [S₂, S₁, S₀, setTwo, Function.update_apply, hW, hk]
    simp +decide [S₂, S₁, S₀, setTwo, Function.update_apply, hk, hk2, hk3]
  rw [hfin] at h₃
  refine Works.mono (B := 2 * (S₀ c).length + 2 + ((S₁ kW).length + 1 +
    (2 * (encodeNat v).length + 2))) ?_ (by rw [e1, e2]; omega)
  unfold labelLeafAt
  exact bind_some h₁ (bind_some h₂ h₃)

theorem natFrames_gadgetLabels (v : ℕ) (A : List Bool) :
    (delimit (encodeNat (v + 3))).reverse ++ ((delimit (encodeNat (v + 2))).reverse ++
      ((delimit (encodeNat (v + 1))).reverse ++ ((delimit (encodeNat v)).reverse ++
        ([false, false, false] ++ A)))) = (natFrames (gadgetLabels v)).reverse ++ A := by
  simp [natFrames, gadgetLabels, List.reverse_append]
  rfl

theorem gadgetLabels_step (c : K) (hc1 : c ≠ kW) (hc2 : c ≠ kAL) (hc3 : c ≠ kT0) (S : Store K)
    (A : List Bool) (v Z : ℕ) (hW : S kW = []) (hT0 : S kT0 = [])
    (hZ : (encodeNat (v + 3)).length ≤ Z) :
    Works (gadgetLabelsAt c) (21 * Z + 21) (update (update S kAL A) c (encodeNat v))
      (some ((), update (update S kAL ((natFrames (gadgetLabels v)).reverse ++ A)) c
        (encodeNat (v + 4)))) := by
  have z : ∀ t, t ≤ 3 → (encodeNat (v + t)).length ≤ Z := fun t ht =>
    (length_encodeNat_mono (by omega)).trans hZ
  have h₀ := pushWord_run kAL [false, false, false] (update (update S kAL A) c (encodeNat v))
  have e0 : update (update (update S kAL A) c (encodeNat v)) kAL
      ([false, false, false] ++ (update (update S kAL A) c (encodeNat v)) kAL) =
      update (update S kAL ([false, false, false] ++ A)) c (encodeNat v) := by
    funext k
    by_cases hk : k = kAL
    · subst hk; simp +decide [hc2.symm]
    by_cases hk2 : k = c
    · subst hk2; simp +decide [Function.update_apply, hk]
    simp [Function.update_apply, hk, hk2]
  rw [e0] at h₀
  have h₁ := labelLeaf_step c hc1 hc2 hc3 S ([false, false, false] ++ A) v Z hW hT0 (z 0 (by omega))
  have h₂ := labelLeaf_step c hc1 hc2 hc3 S
    ((delimit (encodeNat v)).reverse ++ ([false, false, false] ++ A)) (v + 1) Z hW hT0
    (z 1 (by omega))
  have h₃ := labelLeaf_step c hc1 hc2 hc3 S ((delimit (encodeNat (v + 1))).reverse ++
    ((delimit (encodeNat v)).reverse ++ ([false, false, false] ++ A))) (v + 1 + 1) Z hW hT0
    (z 2 (by omega))
  have h₄ := labelLeaf_step c hc1 hc2 hc3 S ((delimit (encodeNat (v + 1 + 1))).reverse ++
    ((delimit (encodeNat (v + 1))).reverse ++
    ((delimit (encodeNat v)).reverse ++ ([false, false, false] ++ A)))) (v + 1 + 1 + 1) Z hW hT0
    (z 3 (by omega))
  rw [show v + 1 + 1 + 1 + 1 = v + 4 by ring, show v + 1 + 1 + 1 = v + 3 by ring,
    show v + 1 + 1 = v + 2 by ring, natFrames_gadgetLabels] at h₄
  refine Works.mono (B := 1 + (5 * Z + 5 + (5 * Z + 5 + (5 * Z + 5 + (5 * Z + 5))))) ?_
    (by omega)
  unfold gadgetLabelsAt
  exact bind_some h₀ (bind_some h₁ (bind_some h₂ (bind_some h₃ h₄)))


theorem natFrames_append (a b : List ℕ) : natFrames (a ++ b) = natFrames a ++ natFrames b := by
  simp [natFrames, List.flatMap_append]

/-- **One step of the left-label loop**: on a fuel bit, the labels of the next left gadget.

Source: derived here. -/
noncomputable def leftLabelStep : Program K Bool :=
  bind (pop kFU) fun o => if o.isSome then bind (gadgetLabelsAt kLAB) (fun _ => pure true)
    else pure false

/-- **The left-label loop.** With `k` fuel bits from the label `b`, the loop appends the labels
of `k` gadgets whose leaves carry `b`, …, `b + 4k - 1`.

Source: derived here. -/
theorem leftLabels_run (Z : ℕ) : ∀ (k b : ℕ) (S : Store K),
    S kFU = List.replicate k true → S kLAB = encodeNat b → S kW = [] → S kT0 = [] →
    (encodeNat (b + 4 * k + 3)).length ≤ Z →
    Works (iterate leftLabelStep) ((k + 1) * (21 * Z + 23)) S
      (some ((), update (update (update S kAL ((natFrames ((List.range k).flatMap
        fun s => gadgetLabels (b + 4 * s))).reverse ++ S kAL)) kLAB (encodeNat (b + 4 * k)))
        kFU [])) := by
  intro k
  induction k with
  | zero =>
    intro b S hF hL hW hT0 hZ
    have h₁ := pop_run kFU S
    rw [hF] at h₁
    have hst : update (update (update S kAL ((natFrames ((List.range 0).flatMap
        fun s => gadgetLabels (b + 4 * s))).reverse ++ S kAL)) kLAB (encodeNat (b + 4 * 0)))
        kFU [] = update S kFU ([] : List Bool).tail := by
      funext k
      fin_cases k <;> simp +decide [natFrames, hL]
    rw [hst]
    have h₂ := pure_run (Γ := fun _ : K => Bool) false (update S kFU ([] : List Bool).tail)
    have hstep : Works leftLabelStep (1 + 1) S
        (some (false, update S kFU ([] : List Bool).tail)) := by
      unfold leftLabelStep
      exact bind_some (q := fun o => if o.isSome then bind (gadgetLabelsAt kLAB)
        (fun _ => pure true) else pure false) h₁ (by simpa using h₂)
    exact (repeat_stop hstep).mono (by nlinarith)
  | succ k ih =>
    intro b S hF hL hW hT0 hZ
    have h₁ := pop_run kFU S
    rw [hF] at h₁
    simp only [List.replicate_succ, List.head?_cons, List.tail_cons] at h₁
    set S₁ := update S kFU (List.replicate k true) with hS₁
    have hself : update (update S₁ kAL (S kAL)) kLAB (encodeNat b) = S₁ := by
      funext k'
      fin_cases k' <;> simp +decide [S₁, hL]
    have h₂ := gadgetLabels_step kLAB (by decide) (by decide) (by decide) S₁ (S kAL) b Z
      (by simp +decide [S₁, hW]) (by simp +decide [S₁, hT0])
      ((length_encodeNat_mono (by omega)).trans hZ)
    rw [hself] at h₂
    set S₂ := update (update S₁ kAL ((natFrames (gadgetLabels b)).reverse ++ S kAL)) kLAB
      (encodeNat (b + 4)) with hS₂
    have h₃ := ih (b + 4) S₂ (by simp +decide [S₂, S₁]) (by simp +decide [S₂])
      (by simp +decide [S₂, S₁, hW]) (by simp +decide [S₂, S₁, hT0])
      (by rw [show b + 4 + 4 * k + 3 = b + 4 * (k + 1) + 3 by ring]; exact hZ)
    have hfin : update (update (update S₂ kAL ((natFrames ((List.range k).flatMap
        fun s => gadgetLabels (b + 4 + 4 * s))).reverse ++ S₂ kAL)) kLAB
        (encodeNat (b + 4 + 4 * k))) kFU [] =
        update (update (update S kAL ((natFrames ((List.range (k + 1)).flatMap
        fun s => gadgetLabels (b + 4 * s))).reverse ++ S kAL)) kLAB
        (encodeNat (b + 4 * (k + 1)))) kFU [] := by
      have e1 : (List.range (k + 1)).flatMap (fun s => gadgetLabels (b + 4 * s)) =
          gadgetLabels b ++ (List.range k).flatMap (fun s => gadgetLabels (b + 4 + 4 * s)) := by
        rw [range_succ_flatMap]
        congr 1
        congr 1
        funext s
        congr 1
        ring
      rw [e1, natFrames_append, List.reverse_append, List.append_assoc,
        show b + 4 + 4 * k = b + 4 * (k + 1) by ring]
      funext k'
      fin_cases k' <;> simp +decide [S₂, S₁]
    rw [hfin] at h₃
    have h₄ := pure_run (Γ := fun _ : K => Bool) true S₂
    have hstep : Works leftLabelStep (1 + (21 * Z + 21 + 1)) S (some (true, S₂)) := by
      unfold leftLabelStep
      exact bind_some (q := fun o => if o.isSome then bind (gadgetLabelsAt kLAB)
        (fun _ => pure true) else pure false) h₁ (by simpa using bind_some h₂ h₄)
    exact (repeat_more hstep h₃).mono (by nlinarith)


/-- **The stacks of an entry's unary copy**: the canonical entry, its unary copy, the unary `n`
as fuel, and four scratch stacks.

Source: derived here. -/
def entryStacks : Fin 7 ↪ K := ⟨![kE, kUE, kN3, kT1, kT2, kT3, kT4], by decide⟩

/-- **Four times an entry in unary.** Read the next canonical entry `e` from the table copy and
put `4e` in unary on `kU4`, with the unary `n` as the fuel of the conversion.

Source: derived here. -/
noncomputable def entryUnary : Program K Unit :=
  bind (splitFrame kTC kE kT0) fun _ =>
  bind (indexedUnaryCopy entryStacks) fun _ =>
  bind (copy kUE kU4 kT0) fun _ =>
  bind (copy kUE kU4 kT0) fun _ =>
  bind (copy kUE kU4 kT0) fun _ =>
  bind (copy kUE kU4 kT0) fun _ =>
  bind (clear kUE) fun _ =>
  clear kE

/-- **The labels of an entry's gadget**: the leaves carry `m + 1 + 4e`, …, `m + 4 + 4e`.

Source: derived here. -/
noncomputable def entryGadget : Program K Unit :=
  bind entryUnary fun _ =>
  bind (copy kM1 kB kT0) fun _ =>
  bind (countIntoBinary kU4 kB kT0) fun _ =>
  bind (gadgetLabelsAt kB) fun _ =>
  clear kB

/-- **The scratch of an entry is empty.**

Source: derived here. -/
def EntryScratch (S : Store K) : Prop :=
  S kE = [] ∧ S kUE = [] ∧ S kU4 = [] ∧ S kB = [] ∧ S kW = [] ∧ S kT0 = [] ∧ S kT1 = [] ∧
    S kT2 = [] ∧ S kT3 = [] ∧ S kT4 = []

theorem entryUnary_run (S : Store K) (e n Z : ℕ) (rest : List Bool)
    (hTC : S kTC = delimit (encodeNat e) ++ rest) (he : e ≤ n)
    (hN3 : S kN3 = List.replicate n true) (hs : EntryScratch S) (hTZ : (S kTC).length ≤ Z)
    (hnZ : n ≤ Z) (heZ : (encodeNat e).length ≤ Z) :
    Works entryUnary (Z + 2 + ((Z + 1) * (5 * Z + 8) + 4 * Z + 4) + 8 * Z + 8 + 2 * Z + 2)
      S (some ((), update (update S kTC rest) kU4 (List.replicate (4 * e) true))) := by
  obtain ⟨hE, hUE, hU4, hB, hW, hT0, hT1, hT2, hT3, hT4⟩ := hs
  have h₁ := splitFrame_run kTC kE kT0 (by decide) (by decide) (by decide) S hT0
  rw [hTC, undelimit_delimit] at h₁
  simp only [Option.map_some] at h₁
  set S₁ := setTwo S kTC kE rest (encodeNat e ++ S kE) with hS₁
  have h₂ := indexedUnaryCopy_run entryStacks S₁ e
    (by simp +decide [entryStacks, S₁, setTwo, hE]) (by simp +decide [entryStacks, S₁, setTwo, hT1])
    (by simp +decide [entryStacks, S₁, setTwo, hT2]) (by simp +decide [entryStacks, S₁, setTwo,
        hT3])
    (by simp +decide [entryStacks, S₁, setTwo, hT4])
  have hL : (S₁ (entryStacks 2)).length = n := by
    simp +decide [entryStacks, S₁, setTwo, hN3]
  have hN : (S₁ (entryStacks 0)).length = (encodeNat e).length := by
    simp +decide [entryStacks, S₁, setTwo, hE]
  simp only [hL, hN] at h₂
  rw [ite_eq_left he] at h₂
  have hk1 : entryStacks 1 = kUE := rfl
  rw [hk1] at h₂
  set S₂ := update S₁ kUE (List.replicate e true ++ S₁ kUE) with hS₂
  have hU2 : S₂ kUE = List.replicate e true := by simp +decide [S₂, S₁, setTwo, hUE]
  have c1 := copy_run kUE kU4 kT0 (by decide) (by decide) (by decide) S₂
    (by simp +decide [S₂, S₁, setTwo, hT0])
  set S₃ := update S₂ kU4 (S₂ kUE ++ S₂ kU4) with hS₃
  have c2 := copy_run kUE kU4 kT0 (by decide) (by decide) (by decide) S₃
    (by simp +decide [S₃, S₂, S₁, setTwo, hT0])
  set S₄ := update S₃ kU4 (S₃ kUE ++ S₃ kU4) with hS₄
  have c3 := copy_run kUE kU4 kT0 (by decide) (by decide) (by decide) S₄
    (by simp +decide [S₄, S₃, S₂, S₁, setTwo, hT0])
  set S₅ := update S₄ kU4 (S₄ kUE ++ S₄ kU4) with hS₅
  have c4 := copy_run kUE kU4 kT0 (by decide) (by decide) (by decide) S₅
    (by simp +decide [S₅, S₄, S₃, S₂, S₁, setTwo, hT0])
  set S₆ := update S₅ kU4 (S₅ kUE ++ S₅ kU4) with hS₆
  have c5 := clear_run kUE S₆
  have c6 := clear_run kE (update S₆ kUE [])
  have hfin : update (update S₆ kUE []) kE [] =
      update (update S kTC rest) kU4 (List.replicate (4 * e) true) := by
    have h4 : List.replicate e true ++ (List.replicate e true ++ (List.replicate e true ++
        (List.replicate e true ++ []))) = List.replicate (4 * e) true := by
      simp only [List.append_nil, List.replicate_append_replicate]
      congr 1; omega
    have h4' : e + (e + (e + e)) = 4 * e := by omega
    funext k
    fin_cases k <;> simp +decide [S₆, S₅, S₄, S₃, S₂, S₁, setTwo, hE, hUE, hU4, h4']
  rw [hfin] at c6
  have l1 : (S₂ kUE).length = e := by rw [hU2]; simp
  have l3 : (S₃ kUE).length = e := by simp +decide [S₃, hU2]
  have l4 : (S₄ kUE).length = e := by simp +decide [S₄, S₃, hU2]
  have l5 : (S₅ kUE).length = e := by simp +decide [S₅, S₄, S₃, hU2]
  have l6 : (S₆ kUE).length = e := by simp +decide [S₆, S₅, S₄, S₃, hU2]
  have l7 : ((update S₆ kUE []) kE).length = (encodeNat e).length := by
    simp +decide [S₆, S₅, S₄, S₃, S₂, S₁, setTwo, hE]
  have hL2 : (n + 1) * (3 * (encodeNat e).length + 2 * n + 8) ≤ (Z + 1) * (5 * Z + 8) :=
    Nat.mul_le_mul (by omega) (by omega)
  refine Works.mono (B := (delimit (encodeNat e) ++ rest).length + 2 +
    ((n + 1) * (3 * (encodeNat e).length + 2 * n + 8) +
    3 * n + (encodeNat e).length + 4 + (2 * (S₂ kUE).length + 2 + (2 * (S₃ kUE).length + 2 +
    (2 * (S₄ kUE).length + 2 + (2 * (S₅ kUE).length + 2 + ((S₆ kUE).length + 1 +
    (((update S₆ kUE []) kE).length + 1)))))))) ?_ (by rw [l1, l3, l4, l5, l6, l7, ← hTC]; omega)
  unfold entryUnary
  exact bind_some h₁ (bind_some h₂ (bind_some c1 (bind_some c2 (bind_some c3 (bind_some c4
    (bind_some c5 c6))))))


/-- **The step bound of one entry's gadget labels.**

Source: derived here. -/
def entryBound (Z : ℕ) : ℕ :=
  Z + 2 + ((Z + 1) * (5 * Z + 8) + 4 * Z + 4) + 8 * Z + 8 + 2 * Z + 2 + (2 * Z + 2 +
    ((4 * Z + 1) * (2 * (4 * Z + Z) + 4) + (21 * Z + 21 + (Z + 1))))

/-- **The labels of one entry's gadget.** With the next canonical entry `e` on the table copy,
`entryGadget` appends the labels of the gadget whose leaves carry `m + 1 + 4e`, …, and consumes
the entry's frame.

Source: derived here. -/
theorem entryGadget_run (S : Store K) (e n m Z : ℕ) (rest : List Bool)
    (hTC : S kTC = delimit (encodeNat e) ++ rest) (he : e ≤ n)
    (hN3 : S kN3 = List.replicate n true) (hM1 : S kM1 = encodeNat (m + 1))
    (hs : EntryScratch S) (hTZ : (S kTC).length ≤ Z) (hnZ : n ≤ Z)
    (hZ : (encodeNat (m + 1 + 4 * e + 4)).length ≤ Z) :
    Works entryGadget (entryBound Z) S
      (some ((), update (update S kAL ((natFrames (gadgetLabels (m + 1 + 4 * e))).reverse ++
        S kAL)) kTC rest)) := by
  have heZ : (encodeNat e).length ≤ Z := (length_encodeNat_mono (by omega)).trans hZ
  have hmZ : (encodeNat (m + 1)).length ≤ Z := (length_encodeNat_mono (by omega)).trans hZ
  have h₁ := entryUnary_run S e n Z rest hTC he hN3 hs hTZ hnZ heZ
  obtain ⟨hE, hUE, hU4, hB, hW, hT0, hT1, hT2, hT3, hT4⟩ := hs
  set S₁ := update (update S kTC rest) kU4 (List.replicate (4 * e) true) with hS₁
  have h₂ := copy_run kM1 kB kT0 (by decide) (by decide) (by decide) S₁
    (by simp +decide [S₁, hT0])
  set S₂ := update S₁ kB (S₁ kM1 ++ S₁ kB) with hS₂
  have h₃ := countIntoBinary_run kU4 kB kT0 (by decide) (by decide) (by decide) S₂ (m + 1)
    (by simp +decide [S₂, S₁, hM1, hB]) (by simp +decide [S₂, S₁, hT0])
  have hU : (S₂ kU4).length = 4 * e := by simp +decide [S₂, S₁]
  rw [hU] at h₃
  set S₃ := setTwo S₂ kU4 kB [] (encodeNat (m + 1 + 4 * e)) with hS₃
  have hself : update (update S₃ kAL (S kAL)) kB (encodeNat (m + 1 + 4 * e)) = S₃ := by
    funext k
    fin_cases k <;> simp +decide [S₃, S₂, S₁, setTwo]
  have h₄ := gadgetLabels_step kB (by decide) (by decide) (by decide) S₃ (S kAL) (m + 1 + 4 * e) Z
    (by simp +decide [S₃, S₂, S₁, setTwo, hW]) (by simp +decide [S₃, S₂, S₁, setTwo, hT0])
    ((length_encodeNat_mono (by omega)).trans hZ)
  rw [hself] at h₄
  set S₄ := update (update S₃ kAL ((natFrames (gadgetLabels (m + 1 + 4 * e))).reverse ++ S kAL))
    kB (encodeNat (m + 1 + 4 * e + 4)) with hS₄
  have h₅ := clear_run kB S₄
  have hfin : update S₄ kB [] = update (update S kAL ((natFrames (gadgetLabels (m + 1 + 4 *
      e))).reverse
      ++ S kAL)) kTC rest := by
    funext k
    fin_cases k <;> simp +decide [S₄, S₃, S₂, S₁, setTwo, hU4, hB]
  rw [hfin] at h₅
  have l2 : (S₁ kM1).length ≤ Z := by
    rw [show S₁ kM1 = encodeNat (m + 1) by simp +decide [S₁, hM1]]; exact hmZ
  have l2' : (S₂ kB).length ≤ Z := by
    rw [show S₂ kB = encodeNat (m + 1) by simp +decide [S₂, S₁, hM1, hB]]; exact hmZ
  have l5 : (S₄ kB).length ≤ Z := by
    rw [show S₄ kB = encodeNat (m + 1 + 4 * e + 4) by simp +decide [S₄]]; exact hZ
  have hc : (4 * e + 1) * (2 * (4 * e + (S₂ kB).length) + 4) ≤ (4 * Z + 1) * (2 * (4 * Z + Z) + 4)
      :=
    Nat.mul_le_mul (by omega) (by omega)
  refine Works.mono (B := Z + 2 + ((Z + 1) * (5 * Z + 8) + 4 * Z + 4) + 8 * Z + 8 + 2 * Z + 2 +
    (2 * (S₁ kM1).length + 2 + ((4 * e + 1) * (2 * (4 * e + (S₂ kB).length) + 4) +
    (21 * Z + 21 + ((S₄ kB).length + 1))))) ?_ (by unfold entryBound; omega)
  unfold entryGadget
  exact bind_some h₁ (bind_some h₂ (bind_some h₃ (bind_some h₄ h₅)))


/-- **The labels of one triple branch**: the junction, the marker and the three gadgets.

Source: derived here. -/
noncomputable def blockLabelBody : Program K Unit :=
  bind (pushWord kAL [false]) fun _ =>
  bind (labelLeafAt kMK) fun _ =>
  bind entryGadget fun _ =>
  bind entryGadget fun _ =>
  entryGadget

theorem blockLabelBody_run (S : Store K) (e₀ e₁ e₂ j n m Z : ℕ) (rest : List Bool)
    (hTC : S kTC = natFrames [e₀, e₁, e₂] ++ rest) (he₀ : e₀ ≤ n) (he₁ : e₁ ≤ n) (he₂ : e₂ ≤ n)
    (hN3 : S kN3 = List.replicate n true) (hM1 : S kM1 = encodeNat (m + 1))
    (hMK : S kMK = encodeNat (j + 1)) (hs : EntryScratch S) (hTZ : (S kTC).length ≤ Z)
    (hnZ : n ≤ Z) (hjZ : (encodeNat (j + 1)).length ≤ Z)
    (hZ : (encodeNat (m + 1 + 4 * n + 4)).length ≤ Z) :
    Works blockLabelBody (1 + (5 * Z + 5 + (entryBound Z + (entryBound Z + entryBound Z)))) S
      (some ((), update (update (update S kAL ((natFrames ([0, j + 1] ++
        [e₀, e₁, e₂].flatMap fun e => gadgetLabels (m + 1 + 4 * e))).reverse ++ S kAL)) kMK
        (encodeNat (j + 1 + 1))) kTC rest)) := by
  obtain ⟨hE, hUE, hU4, hB, hW, hT0, hT1, hT2, hT3, hT4⟩ := hs
  have hz : ∀ e, e ≤ n → (encodeNat (m + 1 + 4 * e + 4)).length ≤ Z := fun e he =>
    (length_encodeNat_mono (by omega)).trans hZ
  have h₀ := pushWord_run kAL [false] S
  have hself : update S kAL ([false] ++ S kAL) =
      update (update S kAL ([false] ++ S kAL)) kMK (encodeNat (j + 1)) := by
    funext k
    fin_cases k <;> simp +decide [hMK]
  rw [hself] at h₀
  have h₁ := labelLeaf_step kMK (by decide) (by decide) (by decide) S ([false] ++ S kAL) (j + 1) Z
    hW hT0 hjZ
  set S₁ := update (update S kAL ((delimit (encodeNat (j + 1))).reverse ++ ([false] ++ S kAL)))
    kMK (encodeNat (j + 1 + 1)) with hS₁
  have hT₁ : S₁ kTC = delimit (encodeNat e₀) ++ (natFrames [e₁, e₂] ++ rest) := by
    simp +decide [S₁, hTC, natFrames]
  have hs₁ : EntryScratch S₁ := ⟨by simp +decide [S₁, hE], by simp +decide [S₁, hUE],
    by simp +decide [S₁, hU4], by simp +decide [S₁, hB], by simp +decide [S₁, hW],
    by simp +decide [S₁, hT0], by simp +decide [S₁, hT1], by simp +decide [S₁, hT2],
    by simp +decide [S₁, hT3], by simp +decide [S₁, hT4]⟩
  have h₂ := entryGadget_run S₁ e₀ n m Z (natFrames [e₁, e₂] ++ rest) hT₁ he₀
    (by simp +decide [S₁, hN3]) (by simp +decide [S₁, hM1]) hs₁
    (by rw [show S₁ kTC = S kTC by simp +decide [S₁]]; exact hTZ) hnZ (hz e₀ he₀)
  set S₂ := update (update S₁ kAL ((natFrames (gadgetLabels (m + 1 + 4 * e₀))).reverse ++
    S₁ kAL)) kTC (natFrames [e₁, e₂] ++ rest) with hS₂
  have hT₂ : S₂ kTC = delimit (encodeNat e₁) ++ (natFrames [e₂] ++ rest) := by
    simp +decide [S₂, natFrames]
  have hs₂ : EntryScratch S₂ := ⟨by simp +decide [S₂, S₁, hE], by simp +decide [S₂, S₁, hUE],
    by simp +decide [S₂, S₁, hU4], by simp +decide [S₂, S₁, hB], by simp +decide [S₂, S₁, hW],
    by simp +decide [S₂, S₁, hT0], by simp +decide [S₂, S₁, hT1], by simp +decide [S₂, S₁, hT2],
    by simp +decide [S₂, S₁, hT3], by simp +decide [S₂, S₁, hT4]⟩
  have hl2 : (S₂ kTC).length ≤ Z := by
    have : (S kTC).length = (natFrames [e₀] ++ (natFrames [e₁, e₂] ++ rest)).length := by
      rw [hTC]; simp [natFrames]
    simp +decide only [S₂, Function.update_self]
    rw [List.length_append] at this
    simp only [List.length_append] at this ⊢
    omega
  have h₃ := entryGadget_run S₂ e₁ n m Z (natFrames [e₂] ++ rest) hT₂ he₁
    (by simp +decide [S₂, S₁, hN3]) (by simp +decide [S₂, S₁, hM1]) hs₂ hl2 hnZ (hz e₁ he₁)
  set S₃ := update (update S₂ kAL ((natFrames (gadgetLabels (m + 1 + 4 * e₁))).reverse ++
    S₂ kAL)) kTC (natFrames [e₂] ++ rest) with hS₃
  have hT₃ : S₃ kTC = delimit (encodeNat e₂) ++ rest := by simp +decide [S₃, natFrames]
  have hs₃ : EntryScratch S₃ := ⟨by simp +decide [S₃, S₂, S₁, hE],
    by simp +decide [S₃, S₂, S₁, hUE], by simp +decide [S₃, S₂, S₁, hU4],
    by simp +decide [S₃, S₂, S₁, hB], by simp +decide [S₃, S₂, S₁, hW],
    by simp +decide [S₃, S₂, S₁, hT0], by simp +decide [S₃, S₂, S₁, hT1],
    by simp +decide [S₃, S₂, S₁, hT2], by simp +decide [S₃, S₂, S₁, hT3],
    by simp +decide [S₃, S₂, S₁, hT4]⟩
  have hl3 : (S₃ kTC).length ≤ Z := by
    have : (S₂ kTC).length = (natFrames [e₁] ++ (natFrames [e₂] ++ rest)).length := by
      rw [hT₂]; simp [natFrames]
    simp +decide only [S₃, Function.update_self]
    simp only [List.length_append] at this ⊢
    omega
  have h₄ := entryGadget_run S₃ e₂ n m Z rest hT₃ he₂
    (by simp +decide [S₃, S₂, S₁, hN3]) (by simp +decide [S₃, S₂, S₁, hM1]) hs₃ hl3 hnZ
    (hz e₂ he₂)
  have hfin : update (update S₃ kAL ((natFrames (gadgetLabels (m + 1 + 4 * e₂))).reverse ++
      S₃ kAL)) kTC rest = update (update (update S kAL ((natFrames ([0, j + 1] ++
        [e₀, e₁, e₂].flatMap fun e => gadgetLabels (m + 1 + 4 * e))).reverse ++ S kAL)) kMK
        (encodeNat (j + 1 + 1))) kTC rest := by
    have hl : (natFrames (gadgetLabels (m + 1 + 4 * e₂))).reverse ++
        ((natFrames (gadgetLabels (m + 1 + 4 * e₁))).reverse ++
        ((natFrames (gadgetLabels (m + 1 + 4 * e₀))).reverse ++
        ((delimit (encodeNat (j + 1))).reverse ++ ([false] ++ S kAL)))) =
        (natFrames ([0, j + 1] ++ [e₀, e₁, e₂].flatMap fun e => gadgetLabels (m + 1 + 4 *
            e))).reverse
          ++ S kAL := by
      have h0 : encodeNat 0 = [] := rfl
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, natFrames_append,
        List.reverse_append, List.append_assoc]
      simp [natFrames, delimit, h0]
    funext k
    by_cases hk1 : k = kAL
    · subst hk1
      rw [Function.update_of_ne (by decide), Function.update_self, Function.update_of_ne (by
          decide),
        Function.update_of_ne (by decide), Function.update_self, ← hl]
      simp +decide [S₃, S₂, S₁]
    by_cases hk2 : k = kTC
    · subst hk2; simp +decide
    by_cases hk3 : k = kMK
    · subst hk3; simp +decide [S₃, S₂, S₁]
    simp [S₃, S₂, S₁, Function.update_apply, hk1, hk2, hk3]
  rw [hfin] at h₄
  unfold blockLabelBody
  exact bind_some h₀ (bind_some h₁ (bind_some h₂ (bind_some h₃ h₄)))


/-- **One step of the branch-label loop**: on a fuel bit, the labels of the next branch.

Source: derived here. -/
noncomputable def blockLabelStep : Program K Bool :=
  bind (pop kFU) fun o => if o.isSome then bind blockLabelBody (fun _ => pure true)
    else pure false

/-- **The step bound of one branch's labels.**

Source: derived here. -/
def blockLabelBound (Z : ℕ) : ℕ :=
  1 + (1 + (5 * Z + 5 + (entryBound Z + (entryBound Z + entryBound Z))) + 1)

/-- **The branch-label loop.** With one fuel bit per row and the canonical entries of the rows
on the table copy, the loop appends `blockLabels m j rows` and consumes the table copy.

Source: derived here. -/
theorem blockLabels_run (n m Z : ℕ) : ∀ (rows : List (List ℕ)) (j : ℕ) (S : Store K),
    (∀ r ∈ rows, r.length = 3 ∧ ∀ e ∈ r, e ≤ n) →
    S kFU = List.replicate rows.length true → S kTC = natFrames rows.flatten →
    S kMK = encodeNat (j + 1) → S kN3 = List.replicate n true → S kM1 = encodeNat (m + 1) →
    EntryScratch S → (S kTC).length ≤ Z → n ≤ Z →
    (encodeNat (j + 1 + rows.length)).length ≤ Z → (encodeNat (m + 1 + 4 * n + 4)).length ≤ Z →
    Works (iterate blockLabelStep) ((rows.length + 1) * blockLabelBound Z) S
      (some ((), update (update (update (update S kAL ((natFrames (blockLabels m j rows)).reverse
        ++ S kAL)) kMK (encodeNat (j + 1 + rows.length))) kTC []) kFU [])) := by
  intro rows
  induction rows with
  | nil =>
    intro j S _ hF hTC hMK _ _ _ _ _ _ _
    have h₁ := pop_run kFU S
    rw [hF] at h₁
    have hst : update (update (update (update S kAL ((natFrames (blockLabels m j [])).reverse ++
        S kAL)) kMK (encodeNat (j + 1 + ([] : List (List ℕ)).length))) kTC []) kFU [] =
        update S kFU ([] : List Bool).tail := by
      have : S kTC = [] := by rw [hTC]; rfl
      funext k
      fin_cases k <;> simp +decide [blockLabels, natFrames, hMK, this]
    rw [hst]
    have h₂ := pure_run (Γ := fun _ : K => Bool) false (update S kFU ([] : List Bool).tail)
    have hstep : Works blockLabelStep (1 + 1) S
        (some (false, update S kFU ([] : List Bool).tail)) := by
      unfold blockLabelStep
      exact bind_some (q := fun o => if o.isSome then bind blockLabelBody
        (fun _ => pure true) else pure false) h₁ (by simpa using h₂)
    exact (repeat_stop hstep).mono (by unfold blockLabelBound; nlinarith)
  | cons r rs ih =>
    intro j S hrows hF hTC hMK hN3 hM1 hs hTZ hnZ hjZ hZ
    obtain ⟨hr3, hre⟩ := hrows r (List.mem_cons_self ..)
    match r, hr3, hre with
    | [e₀, e₁, e₂], _, hre =>
    have h₁ := pop_run kFU S
    rw [hF] at h₁
    simp only [List.length_cons, List.replicate_succ, List.head?_cons, List.tail_cons] at h₁
    set S₁ := update S kFU (List.replicate rs.length true) with hS₁
    obtain ⟨hE, hUE, hU4, hB, hW, hT0, hT1, hT2, hT3, hT4⟩ := hs
    have h₂ := blockLabelBody_run S₁ e₀ e₁ e₂ j n m Z (natFrames rs.flatten)
      (by simp +decide [S₁, hTC, natFrames]) (hre e₀ (by simp)) (hre e₁ (by simp))
      (hre e₂ (by simp)) (by simp +decide [S₁, hN3]) (by simp +decide [S₁, hM1])
      (by simp +decide [S₁, hMK])
      ⟨by simp +decide [S₁, hE], by simp +decide [S₁, hUE], by simp +decide [S₁, hU4],
        by simp +decide [S₁, hB], by simp +decide [S₁, hW], by simp +decide [S₁, hT0],
        by simp +decide [S₁, hT1], by simp +decide [S₁, hT2], by simp +decide [S₁, hT3],
        by simp +decide [S₁, hT4]⟩
      (by rw [show S₁ kTC = S kTC by simp +decide [S₁]]; exact hTZ) hnZ
      ((length_encodeNat_mono (by simp only [List.length_cons]; omega)).trans hjZ) hZ
    set S₂ := update (update (update S₁ kAL ((natFrames ([0, j + 1] ++
      [e₀, e₁, e₂].flatMap fun e => gadgetLabels (m + 1 + 4 * e))).reverse ++ S₁ kAL)) kMK
      (encodeNat (j + 1 + 1))) kTC (natFrames rs.flatten) with hS₂
    have hl2 : (S₂ kTC).length ≤ Z := by
      have : (S kTC).length = (natFrames [e₀, e₁, e₂] ++ natFrames rs.flatten).length := by
        rw [hTC]; simp [natFrames]
      rw [show S₂ kTC = natFrames rs.flatten by simp +decide [S₂]]
      simp only [List.length_append] at this
      omega
    have h₃ := ih (j + 1) S₂ (fun r' hr' => hrows r' (List.mem_cons_of_mem _ hr'))
      (by simp +decide [S₂, S₁]) (by simp +decide [S₂]) (by simp +decide [S₂])
      (by simp +decide [S₂, S₁, hN3]) (by simp +decide [S₂, S₁, hM1])
      ⟨by simp +decide [S₂, S₁, hE], by simp +decide [S₂, S₁, hUE], by simp +decide [S₂, S₁, hU4],
        by simp +decide [S₂, S₁, hB], by simp +decide [S₂, S₁, hW], by simp +decide [S₂, S₁, hT0],
        by simp +decide [S₂, S₁, hT1], by simp +decide [S₂, S₁, hT2], by simp +decide [S₂, S₁, hT3],
        by simp +decide [S₂, S₁, hT4]⟩ hl2 hnZ
      (by rw [show j + 1 + 1 + rs.length = j + 1 + (rs.length + 1) by ring]; simpa using hjZ) hZ
    have hfin : update (update (update (update S₂ kAL ((natFrames (blockLabels m (j + 1)
        rs)).reverse
        ++ S₂ kAL)) kMK (encodeNat (j + 1 + 1 + rs.length))) kTC []) kFU [] =
        update (update (update (update S kAL ((natFrames (blockLabels m j ([e₀, e₁, e₂] ::
            rs))).reverse
        ++ S kAL)) kMK (encodeNat (j + 1 + ([e₀, e₁, e₂] :: rs).length))) kTC []) kFU [] := by
      have hl : (natFrames (blockLabels m (j + 1) rs)).reverse ++ ((natFrames ([0, j + 1] ++
          [e₀, e₁, e₂].flatMap fun e => gadgetLabels (m + 1 + 4 * e))).reverse ++ S kAL) =
          (natFrames (blockLabels m j ([e₀, e₁, e₂] :: rs))).reverse ++ S kAL := by
        simp only [blockLabels, natFrames_append, List.reverse_append, List.append_assoc]
      rw [show j + 1 + 1 + rs.length = j + 1 + ([e₀, e₁, e₂] :: rs).length by
        simp only [List.length_cons]; ring]
      funext k
      by_cases hk1 : k = kAL
      · subst hk1
        simp +decide only [Function.update_self, Function.update_of_ne, ne_eq]
        rw [← hl]
        simp +decide [S₂, S₁]
      fin_cases k <;> simp +decide [S₂, S₁] at hk1 ⊢
    rw [hfin] at h₃
    have h₄ := pure_run (Γ := fun _ : K => Bool) true S₂
    have hstep : Works blockLabelStep (1 + ((1 + (5 * Z + 5 + (entryBound Z + (entryBound Z +
        entryBound Z)))) + 1)) S (some (true, S₂)) := by
      unfold blockLabelStep
      exact bind_some (q := fun o => if o.isSome then bind blockLabelBody
        (fun _ => pure true) else pure false) h₁ (by simpa using bind_some h₂ h₄)
    have hb : 1 + ((1 + (5 * Z + 5 + (entryBound Z + (entryBound Z + entryBound Z)))) + 1) +
        (rs.length + 1) * blockLabelBound Z ≤ (([e₀, e₁, e₂] :: rs).length + 1) *
          blockLabelBound Z := by
      unfold blockLabelBound; simp only [List.length_cons]; nlinarith
    exact (repeat_more hstep h₃).mono hb


/-! ### The labels word -/

/-- **The labels of the hub, the anchor and the left gadgets.**

Source: derived here. -/
noncomputable def labelsA : Program K Unit :=
  bind (pushWord kAL [false, false]) fun _ =>
  bind (copy kM kUE kT0) fun _ =>
  bind (pushWord kUE [true]) fun _ =>
  bind (countIntoBinary kUE kLAB kT0) fun _ =>
  bind (copy kN3 kFU kT0) fun _ =>
  bind (iterate leftLabelStep) fun _ =>
  clear kLAB

/-- **The labels of the branches, and the labels word in reading order on `kLW`.**

Source: derived here. -/
noncomputable def labelsB : Program K Unit :=
  bind (pushWord kMK [true]) fun _ =>
  bind (copy kM kUE kT0) fun _ =>
  bind (pushWord kUE [true]) fun _ =>
  bind (countIntoBinary kUE kM1 kT0) fun _ =>
  bind (copy kT kTC kT0) fun _ =>
  bind (copy kM kFU kT0) fun _ =>
  bind (iterate blockLabelStep) fun _ =>
  bind (clear kMK) fun _ =>
  bind (clear kM1) fun _ =>
  move kAL kLW

theorem labelsA_run (q Z : ℕ) (rows : List (List ℕ)) (_hnZ : 3 * q ≤ Z)
    (hZ : (encodeNat (rows.length + 1 + 4 * (3 * q) + 3)).length ≤ Z) :
    Works labelsA (1 + (2 * rows.length + 2 + (1 + ((rows.length + 1 + 1) *
      (2 * (rows.length + 1 + 0) + 4) + (2 * (3 * q) + 2 + ((3 * q + 1) * (21 * Z + 23) +
      (Z + 1))))))) (inputStore q rows)
      (some ((), update (inputStore q rows) kAL (natFrames ([0, 0] ++ (List.range (3 * q)).flatMap
        fun s => gadgetLabels (rows.length + 1 + 4 * s))).reverse)) := by
  set S := inputStore q rows with hS
  have h₁ := pushWord_run kAL [false, false] S
  set S₁ := update S kAL ([false, false] ++ S kAL) with hS₁
  have h₂ := copy_run kM kUE kT0 (by decide) (by decide) (by decide) S₁
    (by simp +decide [S₁, S, inputStore])
  set S₂ := update S₁ kUE (S₁ kM ++ S₁ kUE) with hS₂
  have h₃ := pushWord_run kUE [true] S₂
  set S₃ := update S₂ kUE ([true] ++ S₂ kUE) with hS₃
  have h₄ := countIntoBinary_run kUE kLAB kT0 (by decide) (by decide) (by decide) S₃ 0
    (by simp +decide [S₃, S₂, S₁, S, inputStore]) (by simp +decide [S₃, S₂, S₁, S, inputStore])
  have hU3 : (S₃ kUE).length = rows.length + 1 := by
    simp +decide [S₃, S₂, S₁, S, inputStore]
  have hM1 : (S₁ kM).length = rows.length := by simp +decide [S₁, S, inputStore]
  rw [hU3] at h₄
  set S₄ := setTwo S₃ kUE kLAB [] (encodeNat (0 + (rows.length + 1))) with hS₄
  have h₅ := copy_run kN3 kFU kT0 (by decide) (by decide) (by decide) S₄
    (by simp +decide [S₄, S₃, S₂, S₁, S, inputStore, setTwo])
  set S₅ := update S₄ kFU (S₄ kN3 ++ S₄ kFU) with hS₅
  have h₆ := leftLabels_run Z (3 * q) (rows.length + 1) S₅
    (by simp +decide [S₅, S₄, S₃, S₂, S₁, S, inputStore, setTwo])
    (by simp +decide [S₅, S₄, setTwo])
    (by simp +decide [S₅, S₄, S₃, S₂, S₁, S, inputStore, setTwo])
    (by simp +decide [S₅, S₄, S₃, S₂, S₁, S, inputStore, setTwo]) hZ
  set S₆ := update (update (update S₅ kAL ((natFrames ((List.range (3 * q)).flatMap
    fun s => gadgetLabels (rows.length + 1 + 4 * s))).reverse ++ S₅ kAL)) kLAB
    (encodeNat (rows.length + 1 + 4 * (3 * q)))) kFU [] with hS₆
  have h₇ := clear_run kLAB S₆
  have hfin : update S₆ kLAB [] = update S kAL (natFrames ([0, 0] ++ (List.range (3 * q)).flatMap
      fun s => gadgetLabels (rows.length + 1 + 4 * s))).reverse := by
    have h0 : encodeNat 0 = [] := rfl
    funext k
    fin_cases k <;> simp +decide [S₆, S₅, S₄, S₃, S₂, S₁, S, inputStore, setTwo,
      natFrames, h0, delimit]
  rw [hfin] at h₇
  have hN : (S₄ kN3).length = 3 * q := by simp +decide [S₄, S₃, S₂, S₁, S, inputStore, setTwo]
  have hL : (S₆ kLAB).length ≤ Z := by
    rw [show S₆ kLAB = encodeNat (rows.length + 1 + 4 * (3 * q)) by simp +decide [S₆]]
    exact (length_encodeNat_mono (by omega)).trans hZ
  have hS3 : (S₃ kLAB).length = 0 := by simp +decide [S₃, S₂, S₁, S, inputStore]
  refine Works.mono (B := 1 + (2 * (S₁ kM).length + 2 + (1 + ((rows.length + 1 + 1) *
    (2 * (rows.length + 1 + (S₃ kLAB).length) + 4) + (2 * (S₄ kN3).length + 2 +
    ((3 * q + 1) * (21 * Z + 23) + ((S₆ kLAB).length + 1))))))) ?_
    (by rw [hM1, hS3, hN]; omega)
  unfold labelsA
  exact bind_some h₁ (bind_some h₂ (bind_some h₃ (bind_some h₄ (bind_some h₅ (bind_some h₆ h₇)))))


theorem labelsB_run (q Z : ℕ) (rows : List (List ℕ)) (A : List Bool)
    (hrows : ∀ r ∈ rows, r.length = 3 ∧ ∀ e ∈ r, e ≤ 3 * q) (hnZ : 3 * q ≤ Z)
    (hTZ : (natFrames rows.flatten).length ≤ Z)
    (hZ : (encodeNat (rows.length + 1 + 4 * (3 * q) + 4)).length ≤ Z) :
    Works labelsB (1 + (2 * rows.length + 2 + (1 + ((rows.length + 1 + 1) *
      (2 * (rows.length + 1 + 0) + 4) + (2 * Z + 2 + (2 * rows.length + 2 +
      ((rows.length + 1) * blockLabelBound Z + (Z + 1 + (Z + 1 +
      ((natFrames (blockLabels rows.length 0 rows)).length + A.length + 1))))))))))
      (update (inputStore q rows) kAL A)
      (some ((), update (inputStore q rows) kLW
        ((natFrames (blockLabels rows.length 0 rows)).reverse ++ A).reverse)) := by
  set S := update (inputStore q rows) kAL A with hS
  have h₁ := pushWord_run kMK [true] S
  set S₁ := update S kMK ([true] ++ S kMK) with hS₁
  have h₂ := copy_run kM kUE kT0 (by decide) (by decide) (by decide) S₁
    (by simp +decide [S₁, S, inputStore])
  set S₂ := update S₁ kUE (S₁ kM ++ S₁ kUE) with hS₂
  have h₃ := pushWord_run kUE [true] S₂
  set S₃ := update S₂ kUE ([true] ++ S₂ kUE) with hS₃
  have h₄ := countIntoBinary_run kUE kM1 kT0 (by decide) (by decide) (by decide) S₃ 0
    (by simp +decide [S₃, S₂, S₁, S, inputStore]) (by simp +decide [S₃, S₂, S₁, S, inputStore])
  have hU3 : (S₃ kUE).length = rows.length + 1 := by simp +decide [S₃, S₂, S₁, S, inputStore]
  have hM1 : (S₁ kM).length = rows.length := by simp +decide [S₁, S, inputStore]
  rw [hU3] at h₄
  set S₄ := setTwo S₃ kUE kM1 [] (encodeNat (0 + (rows.length + 1))) with hS₄
  have h₅ := copy_run kT kTC kT0 (by decide) (by decide) (by decide) S₄
    (by simp +decide [S₄, S₃, S₂, S₁, S, inputStore, setTwo])
  set S₅ := update S₄ kTC (S₄ kT ++ S₄ kTC) with hS₅
  have h₆ := copy_run kM kFU kT0 (by decide) (by decide) (by decide) S₅
    (by simp +decide [S₅, S₄, S₃, S₂, S₁, S, inputStore, setTwo])
  set S₆ := update S₅ kFU (S₅ kM ++ S₅ kFU) with hS₆
  have hTC6 : S₆ kTC = natFrames rows.flatten := by
    simp +decide [S₆, S₅, S₄, S₃, S₂, S₁, S, inputStore, setTwo]
  have h₇ := blockLabels_run (3 * q) rows.length Z rows 0 S₆ hrows
    (by simp +decide [S₆, S₅, S₄, S₃, S₂, S₁, S, inputStore, setTwo]) hTC6
    (by simp +decide [S₆, S₅, S₄, S₃, S₂, S₁, S, inputStore, setTwo])
    (by simp +decide [S₆, S₅, S₄, S₃, S₂, S₁, S, inputStore, setTwo])
    (by simp +decide [S₆, S₅, S₄, S₃, S₂, S₁, S, inputStore, setTwo])
    ⟨by simp +decide [S₆, S₅, S₄, S₃, S₂, S₁, S, inputStore, setTwo],
      by simp +decide [S₆, S₅, S₄, S₃, S₂, S₁, S, inputStore, setTwo],
      by simp +decide [S₆, S₅, S₄, S₃, S₂, S₁, S, inputStore, setTwo],
      by simp +decide [S₆, S₅, S₄, S₃, S₂, S₁, S, inputStore, setTwo],
      by simp +decide [S₆, S₅, S₄, S₃, S₂, S₁, S, inputStore, setTwo],
      by simp +decide [S₆, S₅, S₄, S₃, S₂, S₁, S, inputStore, setTwo],
      by simp +decide [S₆, S₅, S₄, S₃, S₂, S₁, S, inputStore, setTwo],
      by simp +decide [S₆, S₅, S₄, S₃, S₂, S₁, S, inputStore, setTwo],
      by simp +decide [S₆, S₅, S₄, S₃, S₂, S₁, S, inputStore, setTwo],
      by simp +decide [S₆, S₅, S₄, S₃, S₂, S₁, S, inputStore, setTwo]⟩
    (by rw [hTC6]; exact hTZ) hnZ ((length_encodeNat_mono (by omega)).trans hZ) hZ
  set S₇ := update (update (update (update S₆ kAL ((natFrames (blockLabels rows.length 0
      rows)).reverse
    ++ S₆ kAL)) kMK (encodeNat (0 + 1 + rows.length))) kTC []) kFU [] with hS₇
  have h₈ := clear_run kMK S₇
  have h₉ := clear_run kM1 (update S₇ kMK [])
  have h₁₀ := move_run kAL kLW (by decide) (update (update S₇ kMK []) kM1 [])
  have hfin : setTwo (update (update S₇ kMK []) kM1 []) kAL kLW []
      (((update (update S₇ kMK []) kM1 []) kAL).reverse ++ (update (update S₇ kMK []) kM1 []) kLW) =
      update (inputStore q rows) kLW ((natFrames (blockLabels rows.length 0 rows)).reverse ++
        A).reverse := by
    funext k
    fin_cases k <;> simp +decide [S₇, S₆, S₅, S₄, S₃, S₂, S₁, S, inputStore, setTwo]
  rw [hfin] at h₁₀
  have l7 : (S₇ kMK).length ≤ Z := by
    rw [show S₇ kMK = encodeNat (0 + 1 + rows.length) by simp +decide [S₇]]
    exact (length_encodeNat_mono (by omega)).trans hZ
  have l8 : ((update S₇ kMK []) kM1).length ≤ Z := by
    rw [show (update S₇ kMK []) kM1 = encodeNat (0 + (rows.length + 1)) by
      simp +decide [S₇, S₆, S₅, S₄, setTwo]]
    exact (length_encodeNat_mono (by omega)).trans hZ
  have l9 : ((update (update S₇ kMK []) kM1 []) kAL).length =
      (natFrames (blockLabels rows.length 0 rows)).length + A.length := by
    simp +decide [S₇, S₆, S₅, S₄, S₃, S₂, S₁, S, setTwo]
  have l5 : (S₄ kT).length ≤ Z := by
    rw [show S₄ kT = natFrames rows.flatten by
      simp +decide [S₄, S₃, S₂, S₁, S, inputStore, setTwo]]; exact hTZ
  have l6 : (S₅ kM).length = rows.length := by
    simp +decide [S₅, S₄, S₃, S₂, S₁, S, inputStore, setTwo]
  have hS3 : (S₃ kM1).length = 0 := by simp +decide [S₃, S₂, S₁, S, inputStore]
  refine Works.mono (B := 1 + (2 * (S₁ kM).length + 2 + (1 + ((rows.length + 1 + 1) *
    (2 * (rows.length + 1 + (S₃ kM1).length) + 4) + (2 * (S₄ kT).length + 2 +
    (2 * (S₅ kM).length + 2 + ((rows.length + 1) * blockLabelBound Z +
    ((S₇ kMK).length + 1 + (((update S₇ kMK []) kM1).length + 1 +
    (((update (update S₇ kMK []) kM1 []) kAL).length + 1)))))))))) ?_
    (by rw [hM1, hS3, l6, l9]; omega)
  unfold labelsB
  exact bind_some h₁ (bind_some h₂ (bind_some h₃ (bind_some h₄ (bind_some h₅ (bind_some h₆
    (bind_some h₇ (bind_some h₈ (bind_some h₉ h₁₀))))))))


/-! ### The threshold -/

/-- **Append `k` copies of the word on `a` to `b`.**

Source: derived here. -/
noncomputable def copyN (a b : K) : ℕ → Program K Unit
  | 0 => pure ()
  | k + 1 => bind (copy a b kT0) fun _ => copyN a b k

theorem copyN_run (a b : K) (hab : a ≠ b) (ha : a ≠ kT0) (hb : b ≠ kT0) :
    ∀ (k : ℕ) (S : Store K), S kT0 = [] →
      Works (copyN a b k) (k * (2 * (S a).length + 2) + 1) S
        (some ((), update S b ((List.replicate k (S a)).flatten ++ S b))) := by
  intro k
  induction k with
  | zero =>
    intro S _
    have h := pure_run (Γ := fun _ : K => Bool) () S
    simp only [List.replicate_zero, List.flatten_nil, List.nil_append, Function.update_eq_self]
    exact h.mono (by omega)
  | succ k ih =>
    intro S hT0
    have h₁ := copy_run a b kT0 hab ha hb S hT0
    have h₂ := ih (update S b (S a ++ S b)) (by simp [hb.symm, hT0])
    have ea : (update S b (S a ++ S b)) a = S a := by simp [hab]
    rw [ea] at h₂
    have hfin : update (update S b (S a ++ S b)) b ((List.replicate k (S a)).flatten ++
        (update S b (S a ++ S b)) b) =
        update S b ((List.replicate (k + 1) (S a)).flatten ++ S b) := by
      rw [Function.update_idem, Function.update_self, List.replicate_succ', List.flatten_append]
      simp
    rw [hfin] at h₂
    refine Works.mono (B := 2 * (S a).length + 2 + (k * (2 * (S a).length + 2) + 1)) ?_ (by
        ring_nf; omega)
    exact bind_some h₁ h₂

/-- **One step of the subtraction loop**: drop a bit of `kT1` for each bit of `kT2`.

Source: derived here. -/
noncomputable def subStep : Program K Bool :=
  bind (pop kT2) fun o => if o.isSome then bind (pop kT1) (fun _ => pure true) else pure false

theorem sub_run : ∀ (b a : ℕ) (S : Store K), b ≤ a → S kT1 = List.replicate a true →
    S kT2 = List.replicate b true →
    Works (iterate subStep) ((b + 1) * 4) S
      (some ((), update (update S kT1 (List.replicate (a - b) true)) kT2 [])) := by
  intro b
  induction b with
  | zero =>
    intro a S _ h1 h2
    have h₁ := pop_run kT2 S
    rw [h2] at h₁
    have hst : update (update S kT1 (List.replicate (a - 0) true)) kT2 [] =
        update S kT2 ([] : List Bool).tail := by
      funext k
      fin_cases k <;> simp +decide [h1]
    rw [hst]
    have h₂ := pure_run (Γ := fun _ : K => Bool) false (update S kT2 ([] : List Bool).tail)
    have hstep : Works subStep (1 + 1) S (some (false, update S kT2 ([] : List Bool).tail)) := by
      unfold subStep
      exact bind_some (q := fun o => if o.isSome then bind (pop kT1) (fun _ => pure true)
        else pure false) h₁ (by simpa using h₂)
    exact (repeat_stop hstep).mono (by omega)
  | succ b ih =>
    intro a S hba h1 h2
    have h₁ := pop_run kT2 S
    rw [h2] at h₁
    simp only [List.replicate_succ, List.head?_cons, List.tail_cons] at h₁
    set S₁ := update S kT2 (List.replicate b true) with hS₁
    have h₂ := pop_run kT1 S₁
    have e1 : S₁ kT1 = List.replicate a true := by simp +decide [S₁, h1]
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    rw [e1] at h₂
    simp only [List.replicate_succ, List.head?_cons, List.tail_cons] at h₂
    set S₂ := update S₁ kT1 (List.replicate a' true) with hS₂
    have h₃ := ih a' S₂ (by omega) (by simp +decide [S₂]) (by simp +decide [S₂, S₁])
    have hfin : update (update S₂ kT1 (List.replicate (a' - b) true)) kT2 [] =
        update (update S kT1 (List.replicate (a' + 1 - (b + 1)) true)) kT2 [] := by
      rw [show a' + 1 - (b + 1) = a' - b by omega]
      funext k
      fin_cases k <;> simp +decide [S₂, S₁]
    rw [hfin] at h₃
    have h₄ := pure_run (Γ := fun _ : K => Bool) true S₂
    have hstep : Works subStep (1 + (1 + 1)) S (some (true, S₂)) := by
      unfold subStep
      have h₅ := bind_some (q := fun _ : Option Bool => (pure true : Program K Bool)) h₂ h₄
      exact bind_some (q := fun o => if o.isSome then bind (pop kT1) (fun _ => pure true)
        else pure false) h₁ (by simpa using h₅)
    exact (repeat_more hstep h₃).mono (by nlinarith)

-- The binary threshold.
abbrev kTN : K := kE1

/-- **The threshold field** `2 (2 (3m - n) + q)` with `n = 3q`, computed as `12 (m - q) + 2q` in
unary from the unary counts and written in binary, reversed, onto the output accumulator.

Source: derived here. -/
noncomputable def thresholdProg : Program K Unit :=
  bind (copy kM kT1 kT0) fun _ =>
  bind (copy kU kT2 kT0) fun _ =>
  bind (iterate subStep) fun _ =>
  bind (copyN kT1 kT4 12) fun _ =>
  bind (copyN kU kT4 2) fun _ =>
  bind (countIntoBinary kT4 kTN kT0) fun _ =>
  bind (move kTN kAO) fun _ =>
  clear kT1

/-- **The threshold program writes the threshold field.** With `q ≤ m`, `thresholdProg` prepends
the reversed binary word of `2 (2 (3m - 3q) + q)` to the output accumulator and changes no other
stack.

Source: derived here. -/
theorem thresholdProg_run (S : Store K) (q m : ℕ) (hqm : q ≤ m)
    (hM : S kM = List.replicate m true) (hU : S kU = List.replicate q true)
    (hT0 : S kT0 = []) (hT1 : S kT1 = []) (hT2 : S kT2 = []) (hT4 : S kT4 = [])
    (hTN : S kTN = []) :
    Works thresholdProg (2 * m + 2 + (2 * q + 2 + ((q + 1) * 4 + (12 * (2 * (m - q) + 2) + 1 +
      (2 * (2 * q + 2) + 1 + ((12 * m + 1) * (2 * (12 * m) + 4) +
      ((encodeNat (2 * (2 * (3 * m - 3 * q) + q))).length + 1 + (m + 1)))))))) S
      (some ((), update S kAO ((encodeNat (2 * (2 * (3 * m - 3 * q) + q))).reverse ++
        S kAO))) := by
  have h₁ := copy_run kM kT1 kT0 (by decide) (by decide) (by decide) S hT0
  set S₁ := update S kT1 (S kM ++ S kT1) with hS₁
  have h₂ := copy_run kU kT2 kT0 (by decide) (by decide) (by decide) S₁ (by simp +decide [S₁, hT0])
  set S₂ := update S₁ kT2 (S₁ kU ++ S₁ kT2) with hS₂
  have h₃ := sub_run q m S₂ hqm (by simp +decide [S₂, S₁, hM, hT1])
    (by simp +decide [S₂, S₁, hU, hT2])
  set S₃ := update (update S₂ kT1 (List.replicate (m - q) true)) kT2 [] with hS₃
  have h₄ := copyN_run kT1 kT4 (by decide) (by decide) (by decide) 12 S₃
    (by simp +decide [S₃, S₂, S₁, hT0])
  have e3 : S₃ kT1 = List.replicate (m - q) true := by simp +decide [S₃]
  rw [e3] at h₄
  set S₄ := update S₃ kT4 ((List.replicate 12 (List.replicate (m - q) true)).flatten ++ S₃ kT4)
    with hS₄
  have h₅ := copyN_run kU kT4 (by decide) (by decide) (by decide) 2 S₄
    (by simp +decide [S₄, S₃, S₂, S₁, hT0])
  have e4 : S₄ kU = List.replicate q true := by simp +decide [S₄, S₃, S₂, S₁, hU]
  rw [e4] at h₅
  set S₅ := update S₄ kT4 ((List.replicate 2 (List.replicate q true)).flatten ++ S₄ kT4) with hS₅
  have h₆ := countIntoBinary_run kT4 kTN kT0 (by decide) (by decide) (by decide) S₅ 0
    (by simp +decide [S₅, S₄, S₃, S₂, S₁, hTN]) (by simp +decide [S₅, S₄, S₃, S₂, S₁, hT0])
  have hl5 : (S₅ kT4).length = 2 * (2 * (3 * m - 3 * q) + q) := by
    simp +decide [S₅, S₄, S₃, S₂, S₁, hT4]
    omega
  rw [hl5, Nat.zero_add] at h₆
  set S₆ := setTwo S₅ kT4 kTN [] (encodeNat (2 * (2 * (3 * m - 3 * q) + q))) with hS₆
  have h₇ := move_run kTN kAO (by decide) S₆
  set S₇ := setTwo S₆ kTN kAO [] ((S₆ kTN).reverse ++ S₆ kAO) with hS₇
  have h₈ := clear_run kT1 S₇
  have hfin : update S₇ kT1 [] = update S kAO ((encodeNat (2 * (2 * (3 * m - 3 * q) + q))).reverse
      ++ S kAO) := by
    funext k
    fin_cases k <;> simp +decide [S₇, S₆, S₅, S₄, S₃, S₂, S₁, setTwo, hT1, hT2, hT4, hTN]
  rw [hfin] at h₈
  have l1 : (S kM).length = m := by rw [hM]; simp
  have l2 : (S₁ kU).length = q := by simp +decide [S₁, hU]
  have l6 : (S₆ kTN).length = (encodeNat (2 * (2 * (3 * m - 3 * q) + q))).length := by
    simp +decide [S₆, setTwo]
  have l7 : (S₇ kT1).length = m - q := by simp +decide [S₇, S₆, S₅, S₄, S₃, setTwo]
  have hc : (2 * (2 * (3 * m - 3 * q) + q) + 1) * (2 * (2 * (2 * (3 * m - 3 * q) + q) +
      (S₅ kTN).length) + 4) ≤ (12 * m + 1) * (2 * (12 * m) + 4) := by
    have : (S₅ kTN).length = 0 := by simp +decide [S₅, S₄, S₃, S₂, S₁, hTN]
    rw [this]
    exact Nat.mul_le_mul (by omega) (by omega)
  refine Works.mono (B := 2 * (S kM).length + 2 + (2 * (S₁ kU).length + 2 + ((q + 1) * 4 +
    (12 * (2 * (m - q) + 2) + 1 + (2 * (2 * q + 2) + 1 + ((2 * (2 * (3 * m - 3 * q) + q) + 1) *
    (2 * (2 * (2 * (3 * m - 3 * q) + q) + (S₅ kTN).length) + 4) +
    ((S₆ kTN).length + 1 + ((S₇ kT1).length + 1)))))))) ?_
    (by rw [l1, l2, l6, l7]; simp only [List.length_replicate] at *; omega)
  unfold thresholdProg
  simp only [List.length_replicate] at h₄ h₅
  exact bind_some h₁ (bind_some h₂ (bind_some h₃ (bind_some h₄ (bind_some h₅ (bind_some h₆
    (bind_some h₇ h₈))))))


/-! ### The whole positive output -/

/-- **The positive emitter**: the labels word, the two trees and the threshold field, all onto
the output accumulator in reverse.

Source: derived here. -/
noncomputable def emitPos : Program K Unit :=
  bind labelsA fun _ =>
  bind labelsB fun _ =>
  bind (clear kAO) fun _ =>
  bind (treeProg false) fun _ =>
  bind (treeProg true) fun _ =>
  bind (pushWord kAO [false, false, true]) fun _ =>
  thresholdProg

/-- **The step bound of the labels of the hub, the anchor and the left gadgets.**

Source: derived here. -/
def labelsABound (q m Z : ℕ) : ℕ :=
  1 + (2 * m + 2 + (1 + ((m + 1 + 1) * (2 * (m + 1 + 0) + 4) + (2 * (3 * q) + 2 +
    ((3 * q + 1) * (21 * Z + 23) + (Z + 1))))))

/-- **The step bound of the branch labels.**

Source: derived here. -/
def labelsBBound (m Z lb la : ℕ) : ℕ :=
  1 + (2 * m + 2 + (1 + ((m + 1 + 1) * (2 * (m + 1 + 0) + 4) + (2 * Z + 2 + (2 * m + 2 +
    ((m + 1) * blockLabelBound Z + (Z + 1 + (Z + 1 + (lb + la + 1)))))))))

/-- **The step bound of the threshold field.**

Source: derived here. -/
def thresholdBound (q m tl : ℕ) : ℕ :=
  2 * m + 2 + (2 * q + 2 + ((q + 1) * 4 + (12 * (2 * (m - q) + 2) + 1 +
    (2 * (2 * q + 2) + 1 + ((12 * m + 1) * (2 * (12 * m) + 4) + (tl + 1 + (m + 1)))))))

/-- **The step bound of the positive emitter.**

Source: derived here. -/
def emitBound (q m Z lw tw₀ tw₁ lb : ℕ) : ℕ :=
  labelsABound q m Z + labelsBBound m Z lb lw + (Z + 1) + treeBound lw tw₀ (3 * q) m Z +
    treeBound lw tw₁ (3 * q) m Z + 1 + thresholdBound q m Z

/-- **The positive emitter writes the positive output.** From the store of an accepted read of
`(q, rows)` with `q ≤ m`, `emitPos` leaves the reverse of `outWord (3q) rows q` on the output
accumulator.

Source: derived here. -/
theorem emitPos_run (q Z : ℕ) (rows : List (List ℕ))
    (hrows : ∀ r ∈ rows, r.length = 3 ∧ ∀ e ∈ r, e ≤ 3 * q) (hqm : q ≤ rows.length)
    (hnZ : 3 * q ≤ Z) (hTZ : (natFrames rows.flatten).length ≤ Z)
    (hZ : (encodeNat (2 + 7 * (3 * q) + 23 * rows.length)).length ≤ Z)
    (hZ' : (encodeNat (rows.length + 1 + 4 * (3 * q) + 4)).length ≤ Z) :
    Works emitPos (emitBound q rows.length Z (natFrames (labelSeq (3 * q) rows)).length
      (treeWord (labelSeq (3 * q) rows) (edgeSeq false (3 * q) rows.length)).length
      (treeWord (labelSeq (3 * q) rows) (edgeSeq true (3 * q) rows.length)).length
      (natFrames (blockLabels rows.length 0 rows)).length) (inputStore q rows)
      (some ((), update (update (inputStore q rows) kLW (natFrames (labelSeq (3 * q) rows))) kAO
        (outWord (3 * q) rows q).reverse)) := by
  set L := labelSeq (3 * q) rows with hL
  have h₁ : Works labelsA (labelsABound q rows.length Z) (inputStore q rows) _ :=
    labelsA_run q Z rows hnZ ((length_encodeNat_mono (by omega)).trans hZ')
  set A := (natFrames ([0, 0] ++ (List.range (3 * q)).flatMap
    fun s => gadgetLabels (rows.length + 1 + 4 * s))).reverse with hA
  have h₂ : Works labelsB (labelsBBound rows.length Z
      (natFrames (blockLabels rows.length 0 rows)).length A.length) _ _ :=
    labelsB_run q Z rows A hrows hnZ hTZ hZ'
  have hLW : ((natFrames (blockLabels rows.length 0 rows)).reverse ++ A).reverse =
      natFrames L := by
    rw [hA, hL, labelSeq, natFrames_append, natFrames_append]
    simp [List.reverse_append, natFrames]
  rw [hLW] at h₂
  have hAlen : (natFrames (blockLabels rows.length 0 rows)).length + A.length =
      (natFrames L).length := by
    rw [← hLW]; simp only [List.length_reverse, List.length_append]
  set S₂ := update (inputStore q rows) kLW (natFrames L) with hS₂
  have h₃ := clear_run kAO S₂
  set S₃ := update S₂ kAO [] with hS₃
  have hr₃ : TreeReady S₃ := by
    refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp +decide [S₃, S₂, inputStore]
  have h₄ := treeProg_run false S₃ L (3 * q) rows.length Z hr₃ (by simp +decide [S₃, S₂])
    (by simp +decide [S₃, S₂, inputStore]) (by simp +decide [S₃, S₂, inputStore]) hZ
  set S₄ := update S₃ kAO ((delimit (treeWord L (edgeSeq false (3 * q) rows.length))).reverse ++
    S₃ kAO) with hS₄
  have hr₄ : TreeReady S₄ := by
    refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp +decide [S₄, S₃, S₂, inputStore]
  have h₅ := treeProg_run true S₄ L (3 * q) rows.length Z hr₄ (by simp +decide [S₄, S₃, S₂])
    (by simp +decide [S₄, S₃, S₂, inputStore]) (by simp +decide [S₄, S₃, S₂, inputStore]) hZ
  set S₅ := update S₄ kAO ((delimit (treeWord L (edgeSeq true (3 * q) rows.length))).reverse ++
    S₄ kAO) with hS₅
  have h₆ := pushWord_run kAO [false, false, true] S₅
  set S₆ := update S₅ kAO ([false, false, true] ++ S₅ kAO) with hS₆
  have h₇ : Works thresholdProg (thresholdBound q rows.length
      (encodeNat (2 * (2 * (3 * rows.length - 3 * q) + q))).length) S₆ _ :=
    thresholdProg_run S₆ q rows.length hqm (by simp +decide [S₆, S₅, S₄, S₃, S₂, inputStore])
    (by simp +decide [S₆, S₅, S₄, S₃, S₂, inputStore])
    (by simp +decide [S₆, S₅, S₄, S₃, S₂, inputStore])
    (by simp +decide [S₆, S₅, S₄, S₃, S₂, inputStore])
    (by simp +decide [S₆, S₅, S₄, S₃, S₂, inputStore])
    (by simp +decide [S₆, S₅, S₄, S₃, S₂, inputStore])
    (by simp +decide [S₆, S₅, S₄, S₃, S₂, inputStore])
  have hfin : update S₆ kAO ((encodeNat (2 * (2 * (3 * rows.length - 3 * q) + q))).reverse ++
      S₆ kAO) = update (update (inputStore q rows) kLW (natFrames L)) kAO
        (outWord (3 * q) rows q).reverse := by
    have hw : (encodeNat (2 * (2 * (3 * rows.length - 3 * q) + q))).reverse ++ S₆ kAO =
        (outWord (3 * q) rows q).reverse := by
      simp +decide [S₆, S₅, S₄, S₃, outWord, hL, List.reverse_append, delimit]
    rw [hw]
    funext k
    fin_cases k <;> simp +decide [S₆, S₅, S₄, S₃, S₂]
  rw [hfin] at h₇
  have lAO : (S₂ kAO).length ≤ Z := by
    rw [show S₂ kAO = encodeNat (3 * q) by simp +decide [S₂, inputStore]]
    exact (length_encodeNat_mono (by omega)).trans hZ
  have lt : (encodeNat (2 * (2 * (3 * rows.length - 3 * q) + q))).length ≤ Z :=
    (length_encodeNat_mono (by omega)).trans hZ
  have hth : thresholdBound q rows.length
      (encodeNat (2 * (2 * (3 * rows.length - 3 * q) + q))).length ≤
      thresholdBound q rows.length Z := by
    unfold thresholdBound; omega
  have hlb : labelsBBound rows.length Z (natFrames (blockLabels rows.length 0 rows)).length
      A.length = labelsBBound rows.length Z (natFrames (blockLabels rows.length 0 rows)).length
      ((natFrames L).length - (natFrames (blockLabels rows.length 0 rows)).length) := by
    congr 1; omega
  refine Works.mono (B := labelsABound q rows.length Z + (labelsBBound rows.length Z
    (natFrames (blockLabels rows.length 0 rows)).length A.length + ((S₂ kAO).length + 1 +
    (treeBound (natFrames L).length (treeWord L (edgeSeq false (3 * q) rows.length)).length
      (3 * q) rows.length Z + (treeBound (natFrames L).length
      (treeWord L (edgeSeq true (3 * q) rows.length)).length (3 * q) rows.length Z +
    (1 + thresholdBound q rows.length
      (encodeNat (2 * (2 * (3 * rows.length - 3 * q) + q))).length)))))) ?_ ?_
  · unfold emitPos
    exact bind_some h₁ (bind_some h₂ (bind_some h₃ (bind_some h₄ (bind_some h₅
      (bind_some h₆ h₇)))))
  · unfold emitBound labelsBBound
    unfold labelsBBound at hlb
    omega

end WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker.Emit

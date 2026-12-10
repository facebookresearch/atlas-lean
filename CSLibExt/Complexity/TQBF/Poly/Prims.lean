/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.TQBF.Poly.Rep
public import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify

/-!
# Primitive maps computed through raw encodings

Finite-state scans of raw encodings (`StreamScan.scan`) give `PolyRep` for the basic maps:
selection `cond`, hence the Boolean connectives; the list constructors, `List.headD`,
`List.tail`, `List.isEmpty` and `++`; the successor on natural numbers; and the bit list
`encodeNat n` of a natural number $n$. Each is registered for `fun_prop` in compositional form.
-/

@[expose] public section

namespace Cslib.Complexity.TQBF.Poly

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

/-! ### Splitting off the first frame -/

/-- **One step of splitting off the first frame.** The state is `some false` before a marker bit
of the first frame (a true marker announces a payload bit, a false marker ends the frame),
`some true` before a payload bit, and `none` after the frame. Payload bits are copied when `l` is
true and bits after the frame when `r` is true. -/
def fstep (l r : Bool) : Option Bool → Bool → Option Bool × Bits
  | none, b => (none, if r then [b] else [])
  | some false, b => (if b then some true else none, [])
  | some true, b => (some false, if l then [b] else [])

theorem scan_fstep_none (l r : Bool) (w : Bits) :
    scan (fstep l r) (fun _ => []) none w = if r then w else [] := by
  induction w with
  | nil => cases r <;> rfl
  | cons b w ih =>
    change (if r then [b] else []) ++ scan (fstep l r) (fun _ => []) none w = _
    rw [ih]
    cases r <;> rfl

theorem scan_fstep_delimit (l r : Bool) (p w : Bits) :
    scan (fstep l r) (fun _ => []) (some false) (delimit p ++ w) =
      (if l then p else []) ++ (if r then w else []) := by
  induction p with
  | nil =>
    change [] ++ scan (fstep l r) (fun _ => []) none w = _
    rw [scan_fstep_none]
    cases l <;> rfl
  | cons b p ih =>
    change [] ++ ((if l then [b] else []) ++
      scan (fstep l r) (fun _ => []) (some false) (delimit p ++ w)) = _
    rw [ih]
    cases l <;> simp

/-- **Splitting off the first frame, with a default.** The scan that behaves as `fstep l r` from
its initial state `some false`, except that on the empty input it outputs `d`. -/
def fscanStep (l r : Bool) : Option (Option Bool) → Bool → Option (Option Bool) × Bits
  | none, b => (some (fstep l r (some false) b).1, (fstep l r (some false) b).2)
  | some q, b => (some (fstep l r q b).1, (fstep l r q b).2)

/-- **The first-frame split as a function.** `fscan l r d` outputs `d` on the empty input and
otherwise the selected parts of the first frame and the rest. -/
def fscan (l r : Bool) (d : Bits) : Bits → Bits :=
  scan (fscanStep l r) (fun q => if q.isNone then d else []) none

theorem isPolyTime_fscan (l r : Bool) (d : Bits) : IsPolyTime (fscan l r d) := polyScan _ _ _

theorem scan_fscanStep_some (l r : Bool) (d : Bits) (q : Option Bool) (w : Bits) :
    scan (fscanStep l r) (fun q => if q.isNone then d else []) (some q) w =
      scan (fstep l r) (fun _ => []) q w := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    simp only [scan, fscanStep]
    rw [ih]

@[simp] theorem fscan_nil (l r : Bool) (d : Bits) : fscan l r d [] = d := rfl

theorem fscan_delimit (l r : Bool) (d p w : Bits) :
    fscan l r d (delimit p ++ w) = (if l then p else []) ++ (if r then w else []) := by
  rw [← scan_fstep_delimit l r p w]
  cases p with
  | nil =>
    simp only [fscan, delimit, List.cons_append, List.nil_append, scan, fscanStep]
    rw [scan_fscanStep_some]
  | cons b p =>
    simp only [fscan, delimit, List.cons_append, scan, fscanStep]
    rw [scan_fscanStep_some]

/-! ### Selection and Boolean connectives -/

/-- **The selection scan.** On the encoding of a triple $(c, x, y)$ it skips the three bits of
the Boolean $c$ and then keeps the first frame (the encoding of $x$) if $c$ is true, and the rest
(the encoding of $y$) otherwise. -/
def condStep : Fin 4 ⊕ (Bool × Option Bool) → Bool → (Fin 4 ⊕ (Bool × Option Bool)) × Bits
  | .inl 0, _ => (.inl 1, [])
  | .inl 1, c => (if c then .inl 3 else .inl 2, [])
  | .inl 2, _ => (.inr (false, some false), [])
  | .inl 3, _ => (.inr (true, some false), [])
  | .inr (c, q), b => (.inr (c, (fstep c (!c) q b).1), (fstep c (!c) q b).2)

theorem scan_condStep_inr (c : Bool) (q : Option Bool) (w : Bits) :
    scan condStep (fun _ => []) (.inr (c, q)) w = scan (fstep c (!c)) (fun _ => []) q w := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    simp only [scan, condStep]
    rw [ih]

theorem polyRep_condBase : PolyRep (fun t : Bool × β × β => cond t.1 t.2.1 t.2.2) := by
  refine ⟨scan condStep (fun _ => []) (.inl 0), polyScan _ _ _, fun t => ?_⟩
  rcases t with ⟨c, x, y⟩
  change scan condStep (fun _ => []) (Sum.inl 0)
    (true :: c :: false :: (delimit (bitEncode x) ++ bitEncode y)) = _
  cases c
  · simp only [scan, condStep, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    rw [scan_condStep_inr, scan_fstep_delimit]
    simp
  · simp only [scan, condStep, ↓reduceIte, List.nil_append]
    rw [scan_condStep_inr, scan_fstep_delimit]
    simp

@[fun_prop]
theorem polyRep_cond {c : α → Bool} {f g : α → β} (hc : PolyRep c) (hf : PolyRep f)
    (hg : PolyRep g) : PolyRep (fun a => cond (c a) (f a) (g a)) :=
  polyRep_comp (polyRep_condBase (β := β)) (polyRep_pair hc (polyRep_pair hf hg))

@[fun_prop]
theorem polyRep_not {f : α → Bool} (hf : PolyRep f) : PolyRep (fun a => !f a) :=
  polyRep_of_eq (polyRep_cond hf (polyRep_const false) (polyRep_const true))
    (fun a => by cases f a <;> rfl)

@[fun_prop]
theorem polyRep_and {f g : α → Bool} (hf : PolyRep f) (hg : PolyRep g) :
    PolyRep (fun a => f a && g a) :=
  polyRep_of_eq (polyRep_cond hf hg (polyRep_const false)) (fun a => by cases f a <;> rfl)

@[fun_prop]
theorem polyRep_or {f g : α → Bool} (hf : PolyRep f) (hg : PolyRep g) :
    PolyRep (fun a => f a || g a) :=
  polyRep_of_eq (polyRep_cond hf (polyRep_const true) hg) (fun a => by cases f a <;> rfl)

@[fun_prop]
theorem polyRep_xor {f g : α → Bool} (hf : PolyRep f) (hg : PolyRep g) :
    PolyRep (fun a => xor (f a) (g a)) :=
  polyRep_of_eq (polyRep_cond hf (polyRep_not hg) hg) (fun a => by cases f a <;> simp)

@[fun_prop]
theorem polyRep_beq {f g : α → Bool} (hf : PolyRep f) (hg : PolyRep g) :
    PolyRep (fun a => f a == g a) :=
  polyRep_of_eq (polyRep_cond hf hg (polyRep_not hg))
    (fun a => by cases f a <;> cases g a <;> rfl)

/-! ### Lists -/

theorem encode_cons' (a : α) (l : List α) :
    bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l := rfl

theorem encode_append' (l₁ l₂ : List α) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  induction l₁ with
  | nil => rfl
  | cons a l ih => rw [List.cons_append, encode_cons', encode_cons', ih, List.append_assoc]

@[fun_prop]
theorem polyRep_cons {f : α → β} {g : α → List β} (hf : PolyRep f) (hg : PolyRep g) :
    PolyRep (fun a => f a :: g a) := by
  have base : PolyRep (fun p : β × List β => p.1 :: p.2) :=
    ⟨fun s => s, isPolyTime_id', fun _ => rfl⟩
  exact polyRep_comp base (polyRep_pair hf hg)

@[fun_prop]
theorem polyRep_append {f g : α → List β} (hf : PolyRep f) (hg : PolyRep g) :
    PolyRep (fun a => f a ++ g a) := by
  have base : PolyRep (fun p : List β × List β => p.1 ++ p.2) :=
    ⟨fscan true true [], isPolyTime_fscan _ _ _, fun p => by
      rcases p with ⟨l₁, l₂⟩
      change fscan true true [] (delimit (bitEncode l₁) ++ bitEncode l₂) = _
      rw [fscan_delimit, encode_append']
      rfl⟩
  exact polyRep_comp base (polyRep_pair hf hg)

@[fun_prop]
theorem polyRep_tail {f : α → List β} (hf : PolyRep f) : PolyRep (fun a => (f a).tail) := by
  have base : PolyRep (fun l : List β => l.tail) :=
    ⟨fscan false true [], isPolyTime_fscan _ _ _, fun l => by
      cases l with
      | nil => rfl
      | cons b l =>
        rw [encode_cons', fscan_delimit]
        rfl⟩
  exact polyRep_comp base hf

@[fun_prop]
theorem polyRep_headD {f : α → List β} (hf : PolyRep f) (d : β) :
    PolyRep (fun a => (f a).headD d) := by
  have base : PolyRep (fun l : List β => l.headD d) :=
    ⟨fscan true false (bitEncode d), isPolyTime_fscan _ _ _, fun l => by
      cases l with
      | nil => rfl
      | cons b l =>
        rw [encode_cons', fscan_delimit]
        simp⟩
  exact polyRep_comp base hf

/-- **Emptiness scan.** Outputs `[true]` on the empty input and `[false]` otherwise. -/
def emptyStep (_ : Bool) (_ : Bool) : Bool × Bits := (true, [])

@[fun_prop]
theorem polyRep_isEmpty {f : α → List β} (hf : PolyRep f) :
    PolyRep (fun a => (f a).isEmpty) := by
  have base : PolyRep (fun l : List β => l.isEmpty) := by
    refine ⟨scan emptyStep (fun q => [!q]) false, polyScan _ _ _, fun l => ?_⟩
    have hrest : ∀ w : Bits, scan emptyStep (fun q => [!q]) true w = [false] := by
      intro w
      induction w with
      | nil => rfl
      | cons b w ih =>
        simp only [scan, emptyStep, List.nil_append]
        exact ih
    cases l with
    | nil => rfl
    | cons b l =>
      rw [encode_cons']
      cases h : delimit (bitEncode b) ++ bitEncode l with
      | nil => cases hb : bitEncode b <;> simp [hb, delimit] at h
      | cons x w =>
        simp only [scan, emptyStep, List.nil_append]
        exact hrest w
  exact polyRep_comp base hf

/-! ### Natural numbers -/

theorem encode_nat (n : ℕ) : bitEncode n = Computability.encodeNat n := rfl

/-- **Increment scan.** The state is the carry; a bit $a$ with carry $c$ outputs $a \oplus c$ and
carries $a \wedge c$, and a final carry outputs one more true bit. -/
def incStep (c a : Bool) : Bool × Bits := (a && c, [xor a c])

theorem scan_incStep (c : Bool) (u : Bits) :
    scan incStep (fun c => if c then [true] else []) c u = Cslib.Complexity.Karp.SSVerify.incB c u
    := by
  induction u generalizing c with
  | nil => rfl
  | cons a u ih =>
    simp only [scan, incStep]
    rw [ih]
    rfl

@[fun_prop]
theorem polyRep_succ {f : α → ℕ} (hf : PolyRep f) : PolyRep (fun a => f a + 1) := by
  have base : PolyRep (fun n : ℕ => n + 1) :=
    ⟨scan incStep (fun c => if c then [true] else []) true, polyScan _ _ _, fun n => by
      rw [encode_nat, encode_nat, scan_incStep, Cslib.Complexity.Karp.SSVerify.incB_encodeNat]
      rfl⟩
  exact polyRep_comp base hf

/-- **Bit-list scan.** Writes each bit $b$ as the encoding $1 b 0$ of the one-element frame. -/
def bitsStep (_ : Unit) (b : Bool) : Unit × Bits := ((), [true, b, false])

theorem polyRep_encodeNat : PolyRep (fun n : ℕ => Computability.encodeNat n) := by
  refine ⟨scan bitsStep (fun _ => []) (), polyScan _ _ _, fun n => ?_⟩
  change scan bitsStep (fun _ => []) () (Computability.encodeNat n) =
    bitEncode (Computability.encodeNat n)
  generalize Computability.encodeNat n = u
  induction u with
  | nil => rfl
  | cons b u ih =>
    simp only [scan, bitsStep]
    rw [ih]
    rfl

example : PolyRep (fun p : (ℕ × Bool) × List ℕ =>
    (cond p.1.2 (p.1.1 + 1) (p.2.headD 0), p.2.tail ++ [p.1.1], !p.1.2 && p.2.isEmpty)) := by
  fun_prop

end Cslib.Complexity.TQBF.Poly

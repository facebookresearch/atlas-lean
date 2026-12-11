/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/color.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Finset.Insert

/-!
# The four colours, colour sums and edge traces

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`color.v`).

The four colours `c0, c1, c2, c3` are the two-bit vectors of `0, 1, 2, 3`; colour sum is bitwise
exclusive or, which makes `Color` the Klein four-group. A *colour sequence* (`Colseq`) is either
the list of colours along a ring of faces (a perimeter colouring) or its *edge trace*: the list of
sums of cyclically consecutive colours. The six permutations of the nonzero colours (`EdgePerm`)
act on traces; `etail` normalises a trace modulo these permutations.

## Main definitions

* `Color`, `Color.addc` (also `+`), `Color.cbit0`, `Color.cbit1`, `Color.ccons`.
* `EdgePerm`, `EdgePerm.permc`, `EdgePerm.inv`.
* `Colseq`, `trace`, `ptrace`, `ctrace`, `sumt`, `untrace`, `urtrace`, `permt`.
* `ttail`, `evenTail`, `evenTrace`, `etracePerm`, `etrace`, `etail`, `eptrace`.

## Main statements

* `etail_permt`: the normalised tail of a trace is invariant under edge permutations.
* `eptrace_inj`: the normalised partial trace of a colouring is invariant under injective
  recolourings.
* `trace_rot`, `trace_rev`, `trace_untrace`, `untrace_trace`: traces commute with rotation and
  reversal, and `untrace` inverts `trace`.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- The four colours of Gonthier's development (`Color0`..`Color3` there); `cᵢ` stands for the
two-bit binary expansion of `i`. -/
inductive Color where
  /-- The colour `0 = 00₂`. -/
  | c0
  /-- The colour `1 = 01₂`. -/
  | c1
  /-- The colour `2 = 10₂`. -/
  | c2
  /-- The colour `3 = 11₂`. -/
  | c3
  deriving DecidableEq, Repr, Inhabited

namespace Color

/-- The four colours, enumerated as `{c0, c1, c2, c3}`. -/
instance : Fintype Color where
  elems := {c0, c1, c2, c3}
  complete x := by cases x <;> simp

/-- Colour sum, bitwise exclusive or: `cᵢ + cⱼ = c_{i xor j}`. -/
def addc : Color → Color → Color
  | c0, c0 => c0 | c0, c1 => c1 | c0, c2 => c2 | c0, c3 => c3
  | c1, c0 => c1 | c1, c1 => c0 | c1, c2 => c3 | c1, c3 => c2
  | c2, c0 => c2 | c2, c1 => c3 | c2, c2 => c0 | c2, c3 => c1
  | c3, c0 => c3 | c3, c1 => c2 | c3, c2 => c1 | c3, c3 => c0

/-- The zero colour is `c0`. -/
instance : Zero Color := ⟨c0⟩

/-- Colour sum is `addc`. -/
instance : Add Color := ⟨addc⟩

theorem zero_def : (0 : Color) = c0 := rfl

@[simp] theorem c0_eq_zero : c0 = 0 := rfl

theorem add_def (a b : Color) : a + b = addc a b := rfl

/-- Every colour is its own opposite: `-a = a`. -/
instance : Neg Color := ⟨id⟩

/-- The colours form the Klein four-group under `addc`, with `-a = a`. -/
instance : AddCommGroup Color where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  neg_add_cancel := by decide
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem add_self (a : Color) : a + a = 0 := by revert a; decide

@[simp] theorem neg_eq (a : Color) : -a = a := rfl

@[simp] theorem add_add_cancel_left (a b : Color) : a + (a + b) = b := by revert a b; decide

@[simp] theorem add_add_cancel_right (a b : Color) : a + b + b = a := by revert a b; decide

theorem add_eq_zero_iff_eq (a b : Color) : a + b = 0 ↔ a = b := by revert a b; decide

theorem add_add_add_cancel_left (c a b : Color) : c + a + (c + b) = a + b := by
  revert c a b; decide

theorem add_add_add_cancel_mid (a b c : Color) : a + b + (c + b) = c + a := by
  revert a b c; decide

/-- The lower bit of a colour: `true` exactly for `c1` and `c3`. -/
def cbit0 : Color → Bool
  | c0 => false | c1 => true | c2 => false | c3 => true

/-- The higher bit of a colour: `true` exactly for `c2` and `c3`. -/
def cbit1 : Color → Bool
  | c0 => false | c1 => false | c2 => true | c3 => true

/-- The colour with bits `b₁ b₀`, i.e. `c_{2 b₁ + b₀}`. -/
def ccons : Bool → Bool → Color
  | false, false => c0
  | false, true => c1
  | true, false => c2
  | true, true => c3

@[simp] theorem ccons_cbits (c : Color) : ccons (cbit1 c) (cbit0 c) = c := by cases c <;> rfl

@[simp] theorem cbit1_ccons (b₁ b₀ : Bool) : cbit1 (ccons b₁ b₀) = b₁ := by
  cases b₁ <;> cases b₀ <;> rfl

@[simp] theorem cbit0_ccons (b₁ b₀ : Bool) : cbit0 (ccons b₁ b₀) = b₀ := by
  cases b₁ <;> cases b₀ <;> rfl

theorem cbit1_add (a b : Color) : cbit1 (a + b) = (cbit1 a ^^ cbit1 b) := by revert a b; decide

theorem cbit0_add (a b : Color) : cbit0 (a + b) = (cbit0 a ^^ cbit0 b) := by revert a b; decide

end Color

open Color

/-- The six permutations of the colours that fix `c0`; `eIJK` sends `c1, c2, c3` to `cI, cJ, cK`
(Gonthier's `EpermIJK`). -/
inductive EdgePerm where
  /-- The identity. -/
  | e123
  /-- Swap `c2` and `c3`. -/
  | e132
  /-- Swap `c1` and `c2`. -/
  | e213
  /-- The cycle `c1 ↦ c2 ↦ c3 ↦ c1`. -/
  | e231
  /-- The cycle `c1 ↦ c3 ↦ c2 ↦ c1`. -/
  | e312
  /-- Swap `c1` and `c3`. -/
  | e321
  deriving DecidableEq, Repr, Inhabited

namespace EdgePerm

/-- The six edge permutations. -/
instance : Fintype EdgePerm where
  elems := {e123, e132, e213, e231, e312, e321}
  complete x := by cases x <;> simp

/-- The colour map of an edge permutation: `eIJK` sends `c0, c1, c2, c3` to `c0, cI, cJ, cK`. -/
def permc : EdgePerm → Color → Color
  | e123, c => c
  | e132, c0 => c0 | e132, c1 => c1 | e132, c2 => c3 | e132, c3 => c2
  | e213, c0 => c0 | e213, c1 => c2 | e213, c2 => c1 | e213, c3 => c3
  | e231, c0 => c0 | e231, c1 => c2 | e231, c2 => c3 | e231, c3 => c1
  | e312, c0 => c0 | e312, c1 => c3 | e312, c2 => c1 | e312, c3 => c2
  | e321, c0 => c0 | e321, c1 => c3 | e321, c2 => c2 | e321, c3 => c1

/-- An edge permutation acts on colours by `permc`. -/
instance : CoeFun EdgePerm (fun _ => Color → Color) := ⟨permc⟩

/-- The inverse edge permutation: `inv g` is `g` except that the two 3-cycles are exchanged. -/
def inv : EdgePerm → EdgePerm
  | e312 => e231
  | e231 => e312
  | g => g

@[simp] theorem inv_inv (g : EdgePerm) : g.inv.inv = g := by cases g <;> rfl

@[simp] theorem inv_permc (g : EdgePerm) (c : Color) : g.inv (g c) = c := by
  revert g c; decide

@[simp] theorem permc_inv (g : EdgePerm) (c : Color) : g (g.inv c) = c := by
  revert g c; decide

theorem permc_injective (g : EdgePerm) : Function.Injective (g : Color → Color) :=
  Function.LeftInverse.injective (inv_permc g)

theorem permc_add (g : EdgePerm) (a b : Color) : g (a + b) = g a + g b := by
  revert g a b; decide

@[simp] theorem permc_zero (g : EdgePerm) : g 0 = 0 := by revert g; decide

@[simp] theorem permc_c0 (g : EdgePerm) : g c0 = c0 := permc_zero g

@[simp] theorem permc_e123 (c : Color) : e123 c = c := rfl

@[simp] theorem permc_eq_zero (g : EdgePerm) (c : Color) : g c = c0 ↔ c = c0 := by
  revert g c; decide

/-- Every injective colour map fixing `c0` is an edge permutation (Gonthier's
`color_inj_permc`). -/
theorem exists_eq_permc (f : Color → Color) (hf : Function.Injective f) (h0 : f c0 = c0) :
    ∃ g : EdgePerm, ∀ c, f c = g c := by
  have h01 := hf.ne (show c0 ≠ c1 by decide)
  have h02 := hf.ne (show c0 ≠ c2 by decide)
  have h03 := hf.ne (show c0 ≠ c3 by decide)
  have h12 := hf.ne (show c1 ≠ c2 by decide)
  have h13 := hf.ne (show c1 ≠ c3 by decide)
  have h23 := hf.ne (show c2 ≠ c3 by decide)
  rw [h0] at h01 h02 h03
  have key : ∀ a b d : Color, c0 ≠ a → c0 ≠ b → c0 ≠ d → a ≠ b → a ≠ d → b ≠ d →
      ∃ g : EdgePerm, g c1 = a ∧ g c2 = b ∧ g c3 = d := by decide
  obtain ⟨g, g1, g2, g3⟩ := key _ _ _ h01 h02 h03 h12 h13 h23
  exact ⟨g, fun c => by
    cases c
    exacts [h0.trans (permc_c0 g).symm, g1.symm, g2.symm, g3.symm]⟩

/-- Any two edge permutations compose to an edge permutation. -/
theorem exists_comp (g h : EdgePerm) : ∃ k : EdgePerm, ∀ c, k c = g (h c) := by
  revert g h; decide

/-- The colours other than a nonzero `c` are `c0`, `e312 c` and `e231 c` (Gonthier's
`other_colors`). -/
theorem other_colors (c : Color) (hc : c ≠ c0) (d : Color) :
    d = c0 ∨ d = c ∨ d = e312 c ∨ d = e231 c := by
  revert c d; decide

end EdgePerm

open EdgePerm

/-! ### Colour sequences and traces -/

/-- Gonthier's `pairmap f x [y₁, …, yₙ] = [f x y₁, f y₁ y₂, …, f yₙ₋₁ yₙ]`. -/
def pairmap {α β : Type*} (f : α → α → β) : α → List α → List β
  | _, [] => []
  | x, y :: s => f x y :: pairmap f y s

/-- Gonthier's (mathcomp's) `scanl f x [y₁, …, yₙ] = [z₁, …, zₙ]` with `z₀ = x` and
`zᵢ = f zᵢ₋₁ yᵢ`; unlike `List.scanl`, the seed is not included. -/
def scanl {α β : Type*} (f : β → α → β) : β → List α → List β
  | _, [] => []
  | x, y :: s => f x y :: scanl f (f x y) s

/-- mathcomp's `belast x [y₁, …, yₙ] = [x, y₁, …, yₙ₋₁]` (and `[]` for `n = 0`). -/
def belast {α : Type*} : α → List α → List α
  | _, [] => []
  | x, y :: s => x :: belast y s

/-- Colour sequences: perimeter colourings or edge traces (Gonthier's `colseq`). -/
abbrev Colseq := List Color

/-- The first colour of a sequence, `c0` for the empty sequence. -/
def headColor (l : Colseq) : Color := l.headD c0

/-- A trace is *proper* when its first colour is not `c0`. -/
def properTrace (et : Colseq) : Bool := headColor et != c0

/-- The partial (linear) trace `[x₀ + x₁, …, xₙ₋₂ + xₙ₋₁]` of `[x₀, …, xₙ₋₁]`. -/
def ptrace : Colseq → Colseq
  | [] => []
  | c :: l => pairmap (· + ·) c l

/-- Apply an edge permutation to every colour of a sequence. -/
def permt (g : EdgePerm) (l : Colseq) : Colseq := l.map g

/-- The sum of all colours of a sequence. -/
def sumt (l : Colseq) : Color := l.foldr (· + ·) c0

/-- Complete a partial trace with its last colour: `ctrace t = t ++ [sumt t]`. -/
def ctrace (et : Colseq) : Colseq := et ++ [sumt et]

/-- The (cyclic) trace `[x₀ + x₁, …, xₙ₋₂ + xₙ₋₁, xₙ₋₁ + x₀]` of a perimeter colouring
`[x₀, …, xₙ₋₁]`, as `ctrace (ptrace l)`. -/
def trace : Colseq → Colseq
  | [] => []
  | c :: l => ctrace (ptrace (c :: l))

/-- The right-rotated trace `pairmap (+) (last l) l` (it equals `rotateRight (trace l) 1`). -/
def urtrace (l : Colseq) : Colseq := pairmap (· + ·) (l.getLastD c0) l

/-- The colouring with first colour `c` and trace `et` (partial sums of `et`). -/
def untrace (c : Color) (et : Colseq) : Colseq := scanl (· + ·) c (belast c0 et)

/-- The even edge permutation sending a nonzero colour `c` to `c1`. -/
def edgeRot : Color → EdgePerm
  | c0 => e123 | c1 => e123 | c2 => e312 | c3 => e231

/-- The seminormalised tail of a trace `c :: t`: `permt (edgeRot c) t` when `c ≠ c0`, and the
failure value `[c0]` otherwise. -/
def ttail (et : Colseq) : Colseq :=
  if properTrace et then
    match et with
    | c :: et' => permt (edgeRot c) et'
    | [] => []
  else [c0]

/-- A sequence is an *even tail* when `c2` occurs before `c3` (or neither occurs). -/
def evenTail : Colseq → Bool :=
  List.foldr (fun c b => match c with | c0 => b | c1 => b | c2 => true | c3 => false) true

/-- A trace is even when its seminormalised tail is an even tail. -/
def evenTrace (et : Colseq) : Bool := evenTail (ttail et)

/-- The permutation of `c2, c3` making a trace even. -/
def etracePerm (et : Colseq) : EdgePerm := if evenTrace et then e123 else e132

/-- The even version `permt (etracePerm et) et` of a trace. -/
def etrace (et : Colseq) : Colseq := permt (etracePerm et) et

/-- The normalised even tail of a trace. -/
def etail (et : Colseq) : Colseq := permt (etracePerm et) (ttail et)

/-- The standardised tail of the partial trace of a perimeter colouring. -/
def eptrace (l : Colseq) : Colseq := etail (ptrace l)

/-- The number of colours in a sequence whose higher bit is set. -/
def countCbit1 : Colseq → ℕ := List.foldr (fun c n => (cbit1 c).toNat + n) 0

/-! ### Basic list lemmas -/

theorem pairmap_eq_zipWith {α β : Type*} (f : α → α → β) (x : α) (l : List α) :
    pairmap f x l = List.zipWith f (x :: l) l := by
  induction l generalizing x with
  | nil => rfl
  | cons y s ih => simp [pairmap, ih]

theorem length_pairmap {α β : Type*} (f : α → α → β) (x : α) (l : List α) :
    (pairmap f x l).length = l.length := by
  induction l generalizing x with
  | nil => rfl
  | cons y s ih => simp [pairmap, ih]

theorem pairmap_append_singleton {α β : Type*} (f : α → α → β) (x : α) (l : List α) (z : α) :
    pairmap f x (l ++ [z]) = pairmap f x l ++ [f ((x :: l).getLast (by simp)) z] := by
  induction l generalizing x with
  | nil => rfl
  | cons y s ih => simp [pairmap, ih]

theorem pairmap_map {α β γ : Type*} (f : β → β → γ) (g : α → β) (x : α) (l : List α) :
    pairmap f (g x) (l.map g) = pairmap (fun a b => f (g a) (g b)) x l := by
  induction l generalizing x with
  | nil => rfl
  | cons y s ih => simp [pairmap, ih]

theorem map_pairmap {α β γ : Type*} (f : α → α → β) (g : β → γ) (x : α) (l : List α) :
    (pairmap f x l).map g = pairmap (fun a b => g (f a b)) x l := by
  induction l generalizing x with
  | nil => rfl
  | cons y s ih => simp [pairmap, ih]

/-! ### Trace permutation and normalisation -/

@[simp] theorem permt_nil (g : EdgePerm) : permt g [] = [] := rfl

@[simp] theorem permt_cons (g : EdgePerm) (c : Color) (l : Colseq) :
    permt g (c :: l) = g c :: permt g l := rfl

theorem permt_append (g : EdgePerm) (l l' : Colseq) :
    permt g (l ++ l') = permt g l ++ permt g l' := List.map_append

@[simp] theorem permt_id (et : Colseq) : permt e123 et = et := by
  induction et with
  | nil => rfl
  | cons c et ih => exact congrArg (c :: ·) ih

theorem permt_permt (g h : EdgePerm) (et : Colseq) :
    permt g (permt h et) = et.map (fun c => g (h c)) := by
  simp [permt, Function.comp_def]

theorem etrace_id (et : Colseq) : permt e132 (permt e132 et) = et := by
  rw [permt_permt]
  conv_rhs => rw [← List.map_id et]
  exact List.map_congr_left (fun c _ => by cases c <;> rfl)

theorem mem_c0_permt (g : EdgePerm) (et : Colseq) : c0 ∈ permt g et ↔ c0 ∈ et := by
  simp only [permt, List.mem_map]
  constructor
  · rintro ⟨c, hc, h⟩
    rwa [(permc_eq_zero g c).1 h] at hc
  · exact fun h => ⟨c0, h, permc_c0 g⟩

theorem properTrace_permt (g : EdgePerm) (et : Colseq) :
    properTrace (permt g et) = properTrace et := by
  cases et with
  | nil => rfl
  | cons c et => cases g <;> cases c <;> rfl

theorem mem_c0_ttail (et : Colseq) :
    c0 ∈ ttail et ↔ properTrace et = false ∨ c0 ∈ et := by
  rcases et with _ | ⟨c, et⟩
  · simp [ttail, properTrace, headColor]
  · cases c <;> simp [ttail, properTrace, headColor, mem_c0_permt, -c0_eq_zero]

/-- Swapping `c2` and `c3` either flips evenness, or fixes a sequence without `c2` and `c3`
(which is then even). -/
theorem evenTail_permt_e132 (t : Colseq) :
    evenTail (permt e132 t) = !evenTail t ∨ (permt e132 t = t ∧ evenTail t = true) := by
  induction t with
  | nil => right; exact ⟨rfl, rfl⟩
  | cons c t ih =>
    cases c with
    | c0 =>
      rcases ih with h | ⟨h₁, h₂⟩
      · exact Or.inl h
      · exact Or.inr ⟨congrArg (c0 :: ·) h₁, h₂⟩
    | c1 =>
      rcases ih with h | ⟨h₁, h₂⟩
      · exact Or.inl h
      · exact Or.inr ⟨congrArg (c1 :: ·) h₁, h₂⟩
    | c2 => left; rfl
    | c3 => left; rfl

/-- The normalisation `permt (if evenTail t then e123 else e132) t` of a tail. -/
private def normTail (t : Colseq) : Colseq := permt (if evenTail t then e123 else e132) t

private theorem normTail_permt_e132 (t : Colseq) : normTail (permt e132 t) = normTail t := by
  rcases evenTail_permt_e132 t with h | ⟨h, -⟩
  · unfold normTail
    rw [h]
    cases evenTail t <;> simp [etrace_id]
  · rw [h]

private theorem evenTail_normTail (t : Colseq) : evenTail (normTail t) = true := by
  unfold normTail
  cases ht : evenTail t
  · rcases evenTail_permt_e132 t with h | ⟨-, h⟩
    · simpa [ht] using h
    · simp [ht] at h
  · simpa using ht

private theorem etail_eq_normTail (et : Colseq) : etail et = normTail (ttail et) := rfl

theorem even_etail (et : Colseq) : evenTail (etail et) = true := evenTail_normTail _

private theorem edgeRot_comm_e132 (p : EdgePerm) (hp : p = e123 ∨ p = e132) (e c : Color) :
    edgeRot (p e) (p c) = p (edgeRot e c) := by
  rcases hp with rfl | rfl <;> revert e c <;> decide

theorem etracePerm_eq (et : Colseq) : etracePerm et = e123 ∨ etracePerm et = e132 := by
  unfold etracePerm; split <;> simp

theorem ttail_etrace (et : Colseq) : ttail (etrace et) = etail et := by
  have hp := etracePerm_eq et
  unfold etrace etail
  generalize etracePerm et = p at hp ⊢
  rcases et with _ | ⟨e, et⟩
  · rcases hp with rfl | rfl <;> rfl
  · have h := properTrace_permt p (e :: et)
    simp only [permt_cons] at h
    simp only [ttail, permt_cons, h]
    split
    · simp only [permt_permt]
      exact List.map_congr_left (fun c _ => edgeRot_comm_e132 p hp e c)
    · rcases hp with rfl | rfl <;> rfl

theorem etail_perm (et : Colseq) (h : properTrace et = true) :
    ∃ g : EdgePerm, permt g et = c1 :: etail et := by
  rw [← ttail_etrace]
  have hp := etracePerm_eq et
  unfold etrace
  generalize etracePerm et = p at hp ⊢
  rcases et with _ | ⟨e, et⟩
  · simp [properTrace, headColor] at h
  · have he : e ≠ c0 := by simpa [properTrace, headColor] using h
    have hpe : properTrace (p e :: permt p et) = true := by
      have := properTrace_permt p (e :: et)
      simp only [permt_cons] at this
      rw [this, h]
    obtain ⟨g, hg⟩ := EdgePerm.exists_comp (edgeRot (p e)) p
    refine ⟨g, ?_⟩
    simp only [permt_cons, ttail, hpe, ite_true, permt_permt, List.cons.injEq]
    refine ⟨?_, List.map_congr_left (fun c _ => hg c)⟩
    rw [hg]
    have hpe' : p e ≠ c0 := fun h' => he ((permc_eq_zero p e).1 h')
    generalize p e = d at hpe' ⊢
    revert d; decide

private theorem edgeRot_permt_cases (g : EdgePerm) (e : Color) (he : e ≠ c0) :
    (∀ c, edgeRot (g e) (g c) = edgeRot e c) ∨
      (∀ c, edgeRot (g e) (g c) = e132 (edgeRot e c)) := by
  revert g e; decide

private theorem ttail_permt (g : EdgePerm) (et : Colseq) :
    ttail (permt g et) = ttail et ∨ ttail (permt g et) = permt e132 (ttail et) := by
  rcases et with _ | ⟨e, et⟩
  · exact Or.inl rfl
  · have h := properTrace_permt g (e :: et)
    simp only [permt_cons] at h
    simp only [ttail, permt_cons, h]
    split
    · rename_i hpr
      have he : e ≠ c0 := by simpa [properTrace, headColor] using hpr
      rcases edgeRot_permt_cases g e he with hk | hk
      · exact Or.inl (by rw [permt_permt]; exact List.map_congr_left (fun c _ => hk c))
      · exact Or.inr (by rw [permt_permt, permt_permt]; exact List.map_congr_left (fun c _ => hk c))
    · exact Or.inl rfl

theorem etail_permt (g : EdgePerm) (et : Colseq) : etail (permt g et) = etail et := by
  rw [etail_eq_normTail, etail_eq_normTail]
  rcases ttail_permt g et with h | h <;> rw [h]
  exact normTail_permt_e132 _

theorem exists_permt_comp (g g' : EdgePerm) (et : Colseq) :
    ∃ h : EdgePerm, permt h et = permt g (permt g' et) := by
  obtain ⟨h, hh⟩ := EdgePerm.exists_comp g g'
  exact ⟨h, by rw [permt_permt]; exact List.map_congr_left (fun c _ => hh c)⟩

/-! ### Perimeter-trace equations -/

theorem ptrace_addc (c : Color) (l : Colseq) : ptrace (l.map (c + ·)) = ptrace l := by
  cases l with
  | nil => rfl
  | cons d l => simp only [List.map_cons, ptrace, pairmap_map, add_add_add_cancel_left]

theorem ptrace_permt (g : EdgePerm) (l : Colseq) : ptrace (permt g l) = permt g (ptrace l) := by
  cases l with
  | nil => rfl
  | cons d l =>
    rw [permt_cons]
    simp only [ptrace, permt, pairmap_map, map_pairmap, permc_add]

theorem eptrace_inj (l : Colseq) (f : Color → Color) (hf : Function.Injective f) :
    eptrace (l.map f) = eptrace l := by
  unfold eptrace
  rw [← ptrace_addc (f c0), List.map_map]
  obtain ⟨g, hg⟩ := exists_eq_permc ((f c0 + ·) ∘ f) ((add_right_injective _).comp hf)
    (by simp)
  rw [show l.map ((f c0 + ·) ∘ f) = permt g l from List.map_congr_left (fun c _ => hg c),
    ptrace_permt, etail_permt]

/-! ### The trace completion -/

theorem sumt_eq_sum (l : Colseq) : sumt l = l.sum := rfl

@[simp] theorem sumt_nil : sumt [] = 0 := rfl

@[simp] theorem sumt_cons (c : Color) (l : Colseq) : sumt (c :: l) = c + sumt l := rfl

theorem sumt_append (l l' : Colseq) : sumt (l ++ l') = sumt l + sumt l' := by
  induction l with
  | nil => simp
  | cons c l ih => simp [ih, add_assoc]

@[simp] theorem sumt_ctrace (et : Colseq) : sumt (ctrace et) = c0 := by
  simp [ctrace, sumt_append]

theorem mem_c0_ctrace (et : Colseq) : c0 ∈ ctrace et ↔ sumt et = c0 ∨ c0 ∈ et := by
  simp [ctrace, eq_comm, or_comm]

theorem properTrace_ctrace (et : Colseq) : properTrace (ctrace et) = properTrace et := by
  cases et <;> rfl

theorem sumt_permt (g : EdgePerm) (et : Colseq) : sumt (permt g et) = g (sumt et) := by
  induction et with
  | nil => simp [sumt, permt]
  | cons c et ih => rw [permt_cons, sumt_cons, sumt_cons, ih, permc_add]

theorem ctrace_permt (g : EdgePerm) (et : Colseq) : ctrace (permt g et) = permt g (ctrace et) := by
  simp [ctrace, permt_append, sumt_permt]

private theorem evenTail_append_sum (L : Colseq) (x : Color) (hx : cbit1 x = false) :
    evenTail (L ++ [x + sumt L]) = evenTail L := by
  induction L generalizing x with
  | nil => revert x; decide
  | cons y L ih =>
    have hs : x + sumt (y :: L) = (x + y) + sumt L := by rw [sumt_cons, add_assoc]
    rw [List.cons_append, hs]
    cases y with
    | c0 => exact ih _ (by rw [cbit1_add, hx]; rfl)
    | c1 => exact ih _ (by rw [cbit1_add, hx]; rfl)
    | c2 => rfl
    | c3 => rfl

theorem evenTrace_ctrace (et : Colseq) : evenTrace (ctrace et) = evenTrace et := by
  rcases et with _ | ⟨e, et⟩
  · rfl
  · unfold evenTrace
    have hp := properTrace_ctrace (e :: et)
    simp only [ctrace, List.cons_append] at hp ⊢
    simp only [ttail, hp]
    split
    · rename_i hpr
      have he : e ≠ c0 := by simpa [properTrace, headColor] using hpr
      rw [permt_append, permt_cons, permt_nil, sumt_cons, permc_add, ← sumt_permt]
      have h1 : edgeRot e e = c1 := by cases e <;> first | rfl | exact absurd rfl he
      rw [h1]
      exact evenTail_append_sum _ _ rfl
    · rfl

theorem ctrace_injective : Function.Injective ctrace := fun _ _ h =>
  List.append_inj_left' h rfl

/-! ### The full (cyclic) trace -/

theorem trace_permt (g : EdgePerm) (l : Colseq) : trace (permt g l) = permt g (trace l) := by
  cases l with
  | nil => rfl
  | cons c l =>
    rw [permt_cons, trace, trace, ← permt_cons, ptrace_permt, ctrace_permt]

@[simp] theorem length_trace (l : Colseq) : (trace l).length = l.length := by
  cases l with
  | nil => rfl
  | cons c l => simp [trace, ctrace, ptrace, length_pairmap]

theorem pairmap_scanl (x : Color) (l : Colseq) : pairmap (· + ·) x (scanl (· + ·) x l) = l := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => simp [scanl, pairmap, ih]

theorem scanl_pairmap (x : Color) (l : Colseq) : scanl (· + ·) x (pairmap (· + ·) x l) = l := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => simp [scanl, pairmap, ih]

theorem belast_append_getLast {α : Type*} (x : α) (s : List α) :
    belast x s ++ [(x :: s).getLast (List.cons_ne_nil _ _)] = x :: s := by
  induction s generalizing x with
  | nil => rfl
  | cons y s ih => simp only [belast, List.cons_append, ih y, List.getLast_cons_cons]

theorem belast_append_singleton {α : Type*} (x : α) (P : List α) (s : α) :
    belast x (P ++ [s]) = x :: P := by
  induction P generalizing x with
  | nil => rfl
  | cons p P ih => simp [belast, ih]

theorem sumt_pairmap (c : Color) (l : Colseq) :
    sumt (pairmap (· + ·) c l) = (c :: l).getLast (List.cons_ne_nil _ _) + c := by
  induction l generalizing c with
  | nil => simp [pairmap, sumt]
  | cons d l ih =>
    rw [pairmap, sumt_cons, ih, List.getLast_cons_cons, add_add_add_cancel_mid]

theorem trace_cons (c : Color) (l : Colseq) : trace (c :: l) = pairmap (· + ·) c (l ++ [c]) := by
  rw [trace, ptrace, ctrace, pairmap_append_singleton, sumt_pairmap]

theorem trace_untrace (c : Color) (et : Colseq) (h : sumt et = c0) :
    trace (untrace c et) = et := by
  rcases et with _ | ⟨e, et⟩
  · rfl
  · have hl := belast_append_getLast e et
    set L := (e :: et).getLast (List.cons_ne_nil _ _)
    have hs : sumt (belast e et) = L := by
      rw [← hl, sumt_append] at h
      exact (add_eq_zero_iff_eq _ _).1 (by simpa using h)
    rw [untrace, belast, scanl, show c + c0 = c from add_zero c]
    rw [trace, ptrace, pairmap_scanl, ctrace, hs, hl]

@[simp] theorem sumt_trace (l : Colseq) : sumt (trace l) = c0 := by
  cases l with
  | nil => rfl
  | cons c l => exact sumt_ctrace _

theorem untrace_trace (c : Color) (l : Colseq) : untrace c (trace (c :: l)) = c :: l := by
  rw [trace, ctrace, untrace, belast_append_singleton]
  simp only [scanl, ptrace]
  rw [show c + c0 = c from add_zero c, scanl_pairmap]

theorem trace_addc (c : Color) (l : Colseq) : trace (l.map (c + ·)) = trace l := by
  cases l with
  | nil => rfl
  | cons d l =>
    have h := ptrace_addc c (d :: l)
    simp only [List.map_cons] at h ⊢
    rw [trace, h, trace]

/-- Two colourings with the same trace differ by a constant colour. -/
theorem exists_map_add_of_trace_eq {l₁ l₂ : Colseq} (h : trace l₁ = trace l₂) :
    ∃ c : Color, l₁.map (c + ·) = l₂ := by
  rcases l₁ with _ | ⟨a, l₁⟩ <;> rcases l₂ with _ | ⟨b, l₂⟩
  · exact ⟨0, rfl⟩
  · simpa using congrArg List.length h
  · simpa using congrArg List.length h
  · refine ⟨b + a, ?_⟩
    have hm : (a :: l₁).map (b + a + ·) = b :: l₁.map (b + a + ·) := by
      simp [Color.add_add_cancel_right]
    rw [hm, ← untrace_trace b, ← hm, trace_addc, h, untrace_trace]

private theorem pairmap_append_eq_zipWith (x c : Color) (l : Colseq) :
    pairmap (· + ·) x (l ++ [c]) = List.zipWith (· + ·) (x :: l) (l ++ [c]) := by
  induction l generalizing x with
  | nil => rfl
  | cons d l ih => simp [pairmap, ih]

/-- The trace is the list of sums of cyclically consecutive colours. -/
theorem trace_eq_zipWith (l : Colseq) : trace l = List.zipWith (· + ·) l (l.rotate 1) := by
  cases l with
  | nil => rfl
  | cons c l => rw [trace_cons, pairmap_append_eq_zipWith, List.rotate_cons_succ, List.rotate_zero]

theorem trace_rot (n : ℕ) (l : Colseq) : trace (l.rotate n) = (trace l).rotate n := by
  rw [trace_eq_zipWith, trace_eq_zipWith, List.zipWith_rotate_distrib _ _ _ _ (by simp),
    List.rotate_rotate, List.rotate_rotate, Nat.add_comm]

theorem trace_rcons (c : Color) (l : Colseq) :
    trace (l ++ [c]) = match trace (c :: l) with
      | e :: et => et ++ [e]
      | [] => l := by
  rw [show l ++ [c] = (c :: l).rotate 1 by rw [List.rotate_cons_succ, List.rotate_zero],
    trace_rot]
  cases h : trace (c :: l) with
  | nil => simp [trace, ctrace] at h
  | cons e et => rw [List.rotate_cons_succ, List.rotate_zero]

theorem urtrace_trace (l : Colseq) : urtrace (l.rotate 1) = trace l := by
  cases l with
  | nil => rfl
  | cons c l =>
    rw [List.rotate_cons_succ, List.rotate_zero, trace_cons, urtrace]
    congr 1
    simp

theorem urtrace_rot (l : Colseq) : urtrace (l.rotate 1) = (urtrace l).rotate 1 := by
  rcases l with _ | ⟨a, l⟩
  · rfl
  · set m := (a :: l).rotate l.length
    have hm : m.rotate 1 = a :: l := by
      rw [List.rotate_rotate]; exact List.rotate_length _
    conv_rhs => rw [← hm]
    rw [urtrace_trace, urtrace_trace, ← trace_rot, hm]

theorem trace_rev (l : Colseq) : trace l.reverse = ((trace l).reverse).rotate 1 := by
  rcases l with _ | ⟨a, l⟩
  · rfl
  rcases l with _ | ⟨b, l⟩
  · simp [trace_cons, pairmap]
  have hrot : ((a :: b :: l).rotate 1).reverse.rotate 1 = (a :: b :: l).reverse := by
    rw [List.reverse_rotate, List.rotate_rotate, List.length_cons, List.length_cons,
      Nat.mod_eq_of_lt (by omega : 1 < l.length + 1 + 1)]
    rw [show l.length + 1 + 1 - 1 + 1 = (a :: b :: l).reverse.length by simp]
    exact List.rotate_length _
  rw [trace_eq_zipWith, trace_eq_zipWith, List.reverse_zipWith (by simp),
    List.zipWith_rotate_distrib _ _ _ _ (by simp), hrot, List.zipWith_comm]
  simp only [add_comm]

end MetaMathlibExt.FourColor

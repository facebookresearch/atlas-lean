/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Synchronous collisions in a random mapping

Iterate one uniform endofunction from two fixed distinct labels. Their forward orbits can
intersect without the labels ever meeting at the same time. Let $H$ denote such a same-time
collision, $K$ the size of the union of the orbits and $r$ the length of the eventual
cycle of the first seed. This module counts the joint atoms of $(H,K,r)$. In particular,
$\Pr(H)\sim\sqrt{\pi/2}\,\log(n)/(4\sqrt n)$, and conditionally on $H$ the scaled span
$K/\sqrt n$ has the chi limit with three degrees of freedom.

Reserve both seeds and expose the two trails of fresh labels in order. The first endpoint
can be a repeat or the second seed. If the latter, the two starts differ in time by the
length of the first trail; the cycle period must divide that length. Otherwise the first
trail has its own cycle. The second trail must enter the first at an index congruent to
its own length modulo the cycle period. Unexposed labels have unrestricted images. Among
$A$ consecutive indices the count in a single residue class differs from $A/r$ by at most
one. Summing the phase counts for joint span $k$ gives $k(k-1)H_k/2+O(k^2)$, where $H_k$
is the harmonic number. The falling factorial supplies the Gaussian factor on the birthday
scale; domination controls the whole tail as well as each finite span window.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*,
[§21.2, printed p. 484](https://www.math.cmu.edu/~af1p/Book.pdf#page=494), for the uniform
mapping and the cycle-with-in-trees model only. The phase law and limits are derived here.
The private two-trail encoding adapts `MathlibExt/Probability/RandomMappingTwoOrbits.lean`
(#49694). The synchronous phase condition and its enumeration are separate.
-/

noncomputable section
open Finset Function Filter Topology MeasureTheory
namespace MathlibExt.Probability.RandomMappingSynchronousCollision

private abbrev V (n : ℕ) := Fin n

/-- **Forward orbit.** List the first $n$ iterates, starting at time zero. On $n$
labels they already contain every later value.

Source: forward exploration derived here for Frieze–Karoński,
[§21.2, p. 484](https://www.math.cmu.edu/~af1p/Book.pdf#page=494). -/
private def orbit {n} (f : Fin n → Fin n) (x : Fin n) := (range n).image (fun j ↦ f^[j] x)

/-- **Every iterate is visible in the finite orbit.** After a repetition the same
map is followed, so the exposed trajectory acquires no new labels.

Source: derived here for the
[§21.2 mapping model, p. 484](https://www.math.cmu.edu/~af1p/Book.pdf#page=494)
of Frieze–Karoński. -/
private lemma mem_orbit {n} (f : Fin n → Fin n) (x v : Fin n) :
    v ∈ orbit f x ↔ ∃ j : ℕ, f^[j] x = v := by
  constructor
  · rintro h
    obtain ⟨j, _, e⟩ := mem_image.mp h
    exact ⟨j, e⟩
  · rintro ⟨j, rfl⟩
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases h : j < n
      · exact mem_image.mpr ⟨j, mem_range.mpr h, rfl⟩
      obtain ⟨i, k, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (n + 1) ↦
          f^[t.val] x) (by simp)
      have cut (i k : Fin (n + 1)) (lt : i < k) (e : f^[i.val] x = f^[k.val] x) :
          f^[j] x ∈ orbit f x := by
        have le := k.isLt
        have m : j = (j - k.val) + k.val := by
          omega
        have z : f^[j] x = f^[j - k.val + i.val] x := by
          conv_lhs => rw [m, iterate_add_apply]
          rw [iterate_add_apply, e]
        rw [z]
        apply ih
        omega
      rcases lt_or_gt_of_ne ne with lt | lt
      · exact cut _ _ lt eq
      · exact cut _ _ lt eq.symm

/-- **Joint exposed span.** Count distinct labels seen in either forward orbit,
including the two starting labels, rather than all vertices in their basins.

Source: derived here for Frieze–Karoński
[§21.2, p. 484](https://www.math.cmu.edu/~af1p/Book.pdf#page=494). -/
@[expose] public def span {n} (f : Fin n → Fin n) (x y : Fin n) :=
  ((range n).image (fun j ↦ f^[j] x) ∪ (range n).image (fun j ↦ f^[j] y)).card

/-! ## Encoding the two exposed trails -/

private abbrev Slots (a b : ℕ) := Fin (a + 1) ⊕ Fin (b + 1)

private abbrev Free {n} (x y : V n) := {z : V n // z ≠ x ∧ z ≠ y}

private abbrev Labels {n} (x y : V n) (a b : ℕ) := (Fin a ⊕ Fin b) ↪ Free x y

-- Slot zero on each side is its reserved seed. All other slots use a single injection
-- into the complement of both seeds.

private def label {n a b} {x y : V n} (ne : x ≠ y) (e : Labels x y a b) : Slots a b ↪ V n := by
  let l : Fin (a + 1) → V n := Fin.cases x (fun i : Fin a ↦ (e (.inl i)).val)
  let r : Fin (b + 1) → V n := Fin.cases y (fun i : Fin b ↦ (e (.inr i)).val)
  refine ⟨Sum.elim l r, ?_⟩
  rintro (i | i) (j | j) h
  all_goals induction i using Fin.cases
  all_goals induction j using Fin.cases
  all_goals simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Fin.succ_ne_zero,
      Fin.succ_inj] at h ⊢
  all_goals first | exact (ne h).elim | exact (ne h.symm).elim | exact
      ((e _).2.1 h).elim | exact ((e _).2.2 h).elim | exact ((e _).2.1 h.symm).elim | exact
      ((e _).2.2 h.symm).elim | have z := e.injective (Subtype.ext h)
  all_goals simp_all

private def firstEnd {a b} : Option (Fin (a + 1)) → Slots a b := Option.elim' (.inr 0) Sum.inl

-- Each trail advances one position at a time and has one terminal target.

private def next {a b} (c : Option (Fin (a + 1))) (d : Slots a b) : Slots a b → Slots a b :=
  Sum.elim (Fin.lastCases (firstEnd c) (fun i : Fin a ↦ .inl i.succ)) (Fin.lastCases d
      (fun i : Fin b ↦ .inr i.succ))

private def img {U W} [Fintype U] (e : U ↪ W) := univ.map e

private lemma inside {U W} [Fintype U] (e : U ↪ W) (u) : e u ∈ img e :=
    mem_map_of_mem _ (mem_univ _)

private def idx {U W} [Fintype U] (e : U ↪ W) (v) (h : v ∈ img e) := (mem_map.mp h).choose

private lemma back {U W} [Fintype U] (e : U ↪ W) {v} (h : v ∈ img e) : e (idx e v h) = v :=
    (mem_map.mp h).choose_spec.2

private abbrev Rest {a b n} {x y : V n} (ne : x ≠ y) (e : Labels x y a b) :=
    {v : V n // v ∉ img (label ne e)} → V n

private abbrev Code {n} {x y : V n} (ne : x ≠ y) (a b : ℕ) :=
    (e : Labels x y a b) × (Option (Fin (a + 1)) × Slots a b × Rest ne e)

private def draw {n a b} {x y : V n} {ne : x ≠ y} (z : Code ne a b) (v : V n) :=
  let E := label ne z.1
  if h : v ∈ img E then E (next z.2.1 z.2.2.1 (idx E v h)) else z.2.2.2 ⟨v, h⟩

private lemma draw_in {n a b} {x y : V n} {ne : x ≠ y} (z : Code ne a b) (i : Slots a b) :
    draw z (label ne z.1 i) = label ne z.1 (next z.2.1 z.2.2.1 i) := by
  unfold draw
  rw [dite_eq_left (inside _ _)]
  have h : idx (label ne z.1) _ (inside _ i) = i := (label ne z.1).injective (back ..)
  rw [h]

private lemma read_left {n a b} {x y : V n} {ne : x ≠ y} (z : Code ne a b) (i : Fin (a + 1)) :
    (draw z)^[i.val] x = label ne z.1 (.inl i) := by
  induction i using Fin.induction with
  | zero =>
    rfl
  | succ i ih =>
    rw [Fin.val_succ, iterate_succ_apply']
    rw [show (draw z)^[i.val] x = label ne z.1 (.inl i.castSucc) from ih, draw_in]
    simp [next]

private lemma read_right {n a b} {x y : V n} {ne : x ≠ y} (z : Code ne a b) (i : Fin (b + 1)) :
    (draw z)^[i.val] y = label ne z.1 (.inr i) := by
  induction i using Fin.induction with
  | zero =>
    rfl
  | succ i ih =>
    rw [Fin.val_succ, iterate_succ_apply']
    rw [show (draw z)^[i.val] y = label ne z.1 (.inr i.castSucc) from ih, draw_in]
    simp [next]

private lemma trace {n a b} {x y : V n} {ne : x ≠ y} (z : Code ne a b) (j : ℕ) (i : Slots a b) :
    (draw z)^[j] (label ne z.1 i) = label ne z.1 ((next z.2.1 z.2.2.1)^[j] i) := by
  induction j with
  | zero =>
    rfl
  | succ j ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih, draw_in]

private lemma union_code {n a b} {x y : V n} {ne : x ≠ y} (z : Code ne a b) :
    orbit (draw z) x ∪ orbit (draw z) y = img (label ne z.1) := by
  let E := label ne z.1
  have tx : E (.inl 0) = x := rfl
  have ty : E (.inr 0) = y := rfl
  ext v
  rw [mem_union]
  constructor
  · rintro (p | p)
    · obtain ⟨j, rfl⟩ := (mem_orbit ..).mp p
      change (draw z)^[j] (label ne z.1 (.inl 0)) ∈ _
      rw [trace]
      exact inside _ _
    · obtain ⟨j, rfl⟩ := (mem_orbit ..).mp p
      change (draw z)^[j] (label ne z.1 (.inr 0)) ∈ _
      rw [trace]
      exact inside _ _
  · intro p
    obtain ⟨i, _, rfl⟩ := mem_map.mp p
    cases i with
    | inl s =>
      exact Or.inl ((mem_orbit ..).mpr ⟨s.val, read_left z s⟩)
    | inr s =>
      exact Or.inr ((mem_orbit ..).mpr ⟨s.val, read_right z s⟩)

private lemma span_code {n a b} {x y : V n} {ne : x ≠ y} (z : Code ne a b) :
    span (draw z) x y = a + b + 2 := by
  change (orbit (draw z) x ∪ orbit (draw z) y).card = _
  rw [union_code, img, card_map, card_univ, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]
  omega

private lemma left_end {n a b} {x y : V n} {ne : x ≠ y} (z : Code ne a b) :
    (draw z)^[a + 1] x = label ne z.1 (firstEnd z.2.1) := by
  rw [iterate_succ_apply', show (draw z)^[a] x = _ from read_left z (Fin.last a), draw_in]
  simp [next]

private lemma right_end {n a b} {x y : V n} {ne : x ≠ y} (z : Code ne a b) :
    (draw z)^[b + 1] y = label ne z.1 z.2.2.1 := by
  rw [iterate_succ_apply', show (draw z)^[b] y = _ from read_right z (Fin.last b), draw_in]
  simp [next]

private def fresh {n} (f : V n → V n) (x y : V n) (j : ℕ) :=
    f^[j + 1] x ≠ y ∧ ∀ i ≤ j, f^[j + 1] x ≠ f^[i] x

private lemma fresh_lt {n a b} {x y : V n} {ne : x ≠ y} (z : Code ne a b) {j : ℕ} (lt : j < a) :
    fresh (draw z) x y j := by
  let E := label ne z.1
  let v : Fin (a + 1) := ⟨j + 1, by omega⟩
  have h := read_left z v
  change (draw z)^[j + 1] x = E (.inl v) at h
  constructor
  · intro eq
    have bad : E (.inl v) = E (.inr 0) := h.symm.trans eq
    cases E.injective bad
  · intro i hi eq
    have old := read_left z (⟨i, by omega⟩ : Fin (a + 1))
    have e := E.injective ((h.symm.trans eq).trans old)
    have t := congrArg Fin.val (Sum.inl.inj e)
    change j + 1 = i at t
    omega

private lemma stop_at {n a b} {x y : V n} {ne : x ≠ y} (z : Code ne a b) :
    ¬ fresh (draw z) x y a := by
  rintro ⟨no, distinct⟩
  have e := left_end z
  cases c : z.2.1 with
  | none =>
    rw [c] at e
    exact no e
  | some i =>
    rw [c] at e
    exact distinct i.val (by have := i.isLt; omega) (e.trans (read_left z i).symm)

private lemma draw_inj {n a b} {x y : V n} {ne : x ≠ y} :
    Injective (draw (n := n) (a := a) (b := b) (ne := ne)) := by
  rintro ⟨e, c, d, p⟩ ⟨e', c', d', p'⟩ eq
  let z := (⟨e, c, d, p⟩ : Code ne a b)
  let t := (⟨e', c', d', p'⟩ : Code ne a b)
  change draw z = draw t at eq
  have lab (s : Slots a b) : label ne e s = label ne e' s := by
    cases s with
    | inl i =>
      exact (read_left z i).symm.trans ((congrArg (fun f : V n → V n ↦
          f^[i.val] x) eq).trans (read_left t i))
    | inr i =>
      exact (read_right z i).symm.trans ((congrArg (fun f : V n → V n ↦
          f^[i.val] y) eq).trans (read_right t i))
  have ee : e = e' := by
    apply Embedding.ext
    rintro (i | i)
    · exact Subtype.ext (lab (.inl i.succ))
    · exact Subtype.ext (lab (.inr i.succ))
  subst e'
  have e₁ := (label ne e).injective ((left_end z).symm.trans ((congrArg (fun f : V n → V n ↦ f^[a +
      1] x) eq).trans (left_end t)))
  change firstEnd (b := b) c = firstEnd c' at e₁
  have cc : c = c' := by
    cases c <;> cases c' <;> simp_all [firstEnd]
  have dd := (label ne e).injective ((right_end z).symm.trans ((congrArg (fun f : V n → V n ↦ f^[b +
      1] y) eq).trans (right_end t)))
  change d = d' at dd
  subst d'
  subst c'
  suffices p = p' by
    subst p'
    rfl
  funext v
  have h := congrFun eq v.val
  change draw _ _ = draw _ _ at h
  simpa only [draw, v.2, dite_false, z, t] using h

private lemma free_card {n} {x y : V n} (ne : x ≠ y) : Fintype.card (Free x y) = n - 2 := by
  let s : Finset (V n) := {x, y}
  let e : Free x y ≃ (sᶜ : Finset (V n)) := Equiv.subtypeEquivRight (fun j ↦ by simp [s])
  rw [Fintype.card_congr e, Fintype.card_coe, card_compl, Fintype.card_fin, card_pair ne]

private lemma labels_card {n a b} {x y : V n} (ne : x ≠ y) :
    Fintype.card (Labels x y a b) = (n - 2).descFactorial (a + b) := by
  rw [Fintype.card_embedding_eq, free_card ne, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

private lemma rest_card {n a b} {x y : V n} (ne : x ≠ y) (e : Labels x y a b) :
    Fintype.card (Rest ne e) = n ^ (n - (a + b + 2)) := by
  let s := img (label ne e)
  let t : {j : V n // j ∉ s} ≃ (sᶜ : Finset (V n)) :=
      Equiv.subtypeEquivRight (fun _ ↦ mem_compl.symm)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_congr t, Fintype.card_coe, card_compl,
    Fintype.card_fin]
  simp [s, img, Fintype.card_sum]
  congr 2
  omega

private lemma type_counts {n a b} {x y : V n} (ne : x ≠ y) :
    Fintype.card (Code ne a b) = (n - 2).descFactorial (a + b) * ((a + 2) * (a + b + 2) *
        n ^ (n - (a + b + 2))) := by
  classical
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_sum,
    Fintype.card_fin, rest_card]
  simp only [sum_const, card_univ, nsmul_eq_mul, labels_card ne]
  congr 1
  ring

private abbrev Layer {n} {x y : V n} (ne : x ≠ y) (t : ℕ) :=
    (i : Fin (t + 1)) × Code ne i.val (t - i.val)

private def layerDraw {n t} {x y : V n} {ne : x ≠ y} (w : Layer ne t) := draw w.2

private lemma layer_span {n t} {x y : V n} {ne : x ≠ y} (w : Layer ne t) :
    span (layerDraw w) x y = t + 2 := by
  obtain ⟨i, z⟩ := w
  rw [layerDraw, span_code]
  have := i.isLt
  omega

private lemma layer_inj {n t} {x y : V n} (ne : x ≠ y) :
    Injective (layerDraw (t := t) (ne := ne)) := by
  rintro ⟨i, z⟩ ⟨j, w⟩ h
  change draw z = draw w at h
  have eq : i = j := by
    rcases lt_trichotomy i j with lt | eq | lt
    · have a := fresh_lt w lt
      rw [← h] at a
      exact (stop_at z a).elim
    · exact eq
    · have a := fresh_lt z lt
      rw [h] at a
      exact (stop_at w a).elim
  subst j
  rw [draw_inj h]

private abbrev Book {n} {x y : V n} (ne : x ≠ y) := (t : Fin (n - 1)) × Layer ne t.val

private def render {n} {x y : V n} {ne : x ≠ y} (w : Book ne) := layerDraw w.2

private lemma render_inj {n} {x y : V n} (ne : x ≠ y) : Injective (render (ne := ne)) := by
  rintro ⟨t, v⟩ ⟨s, w⟩ e
  have eq := congrArg (fun f ↦ span f x y) e
  change span (layerDraw v) x y = span (layerDraw w) x y at eq
  rw [layer_span, layer_span] at eq
  have h : t = s := Fin.ext (by omega)
  subst s
  change layerDraw v = layerDraw w at e
  rw [layer_inj ne e]

private lemma sum_left (t : ℕ) : ∑ j ∈ range (t + 1), (j + 2 : ℝ) = (t + 1 : ℝ) * (t + 4) / 2 := by
  induction t with
  | zero =>
    norm_num
  | succ t ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private def term (n t : ℕ) : ℝ := ((n - 2).descFactorial t : ℝ) / (n : ℝ) ^ (t + 2)

private def mass (n t : ℕ) := term n t * (t + 2 : ℝ) * (t + 1) * (t + 4) / 2

private def q (n t : ℕ) : ℝ := ((n - 2).descFactorial t : ℝ) / (n : ℝ) ^ t

private def tail (n t : ℕ) := q n t * (1 + t * (t + 3 : ℝ) / (2 * n))

private lemma term_q (n t : ℕ) : term n t = q n t / (n : ℝ) ^ 2 := by
  unfold term q
  rw [pow_add, div_div]

private lemma tail_diff {n t : ℕ} (ht : t + 2 ≤ n) : tail n t - tail n (t + 1) = mass n t := by
  have nz : (n : ℝ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by omega)
  have step : q n (t + 1) = q n t * (1 - (t + 2 : ℝ) / n) := by
    unfold q
    rw [pow_succ, Nat.descFactorial_succ, show n - 2 - t = n - (t + 2) by omega]
    push_cast [Nat.cast_sub ht]
    field_simp
  unfold tail mass
  rw [step, term_q]
  push_cast
  field_simp
  ring

private lemma tail_end {n} (hn : 2 ≤ n) : tail n (n - 1) = 0 := by
  have z : (n - 2).descFactorial (n - 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
  simp [tail, q, z]

private lemma sum_mass {n t} (hn : 2 ≤ n) (ht : t ≤ n - 1) :
    ∑ j ∈ range (n - 1 - t), mass n (t + j) = tail n t := by
  generalize e : n - 1 - t = k
  induction k generalizing t with
  | zero =>
    have h : t = n - 1 := by
      omega
    rw [h]
    simp [tail_end hn]
  | succ k ih =>
    rw [sum_range_succ']
    simp only [add_zero]
    rw [sum_congr rfl (fun j _ ↦ congrArg (mass n) (show t + (j + 1) = t + 1 + j by omega)),
      ih (t := t + 1) (by omega) (by omega)]
    linarith only [tail_diff (n := n) (t := t) (by omega)]

private lemma layer_card {n t} {x y : V n} (ne : x ≠ y) (fit : t + 2 ≤ n) :
    (Fintype.card (Layer ne t) : ℝ) = mass n t * (n : ℝ) ^ n := by
  classical
  let N := ((n - 2).descFactorial t : ℝ) * (n : ℝ) ^ (n - (t + 2))
  have Npow : N = term n t * (n : ℝ) ^ n := by
    unfold term N
    conv_rhs => rw [show (n : ℝ) ^ n = (n : ℝ) ^ (t + 2) * (n : ℝ) ^ (n - (t +
        2)) by rw [← pow_add]; congr 1; omega]
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast (show n ≠ 0 by omega)]
  have eq (j : Fin (t + 1)) : j.val + (t - j.val) = t := by
    have := j.isLt
    omega
  rw [Fintype.card_sigma, Nat.cast_sum]
  have row (j : Fin (t + 1)) : (Fintype.card (Code ne j.val (t - j.val)) : ℝ) = (j.val + 2 : ℝ) *
      (t + 2) * N := by
    rw [type_counts ne, eq]
    unfold N
    push_cast
    ring
  simp_rw [row]
  rw [← sum_mul, ← sum_mul, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (j + 2 : ℝ)), sum_left, Npow]
  unfold mass
  ring

private lemma onto {n} {x y : V n} (ne : x ≠ y) (hn : 2 ≤ n) : Surjective (render (ne := ne)) := by
  apply ((Fintype.bijective_iff_injective_and_card _).mpr ⟨render_inj ne, ?_⟩).2
  apply Nat.cast_injective (R := ℝ)
  rw [Fintype.card_sigma, Nat.cast_sum, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have row (t : Fin (n - 1)) := layer_card ne (t := t.val) (by have := t.isLt; omega)
  simp_rw [row]
  rw [← sum_mul, Fin.sum_univ_eq_sum_range (mass n)]
  have tot := sum_mass hn (t := 0) (by omega)
  have one : tail n 0 = 1 := by
    simp [tail, q]
  rw [Nat.sub_zero, one] at tot
  simp only [zero_add] at tot
  rw [tot, one_mul]

/-- **Uniform mapping probability.** Every one of the $n^n$ functions on the labeled
set has the same weight; both explorations use that one function throughout.

Source: Frieze–Karoński [§21.2, p. 484](https://www.math.cmu.edu/~af1p/Book.pdf#page=494)
for the uniform mapping model. -/
@[expose] public def probability {n : ℕ} (P : (Fin n → Fin n) → Prop) :=
    (Nat.card {f : Fin n → Fin n // P f} : ℝ) / (n : ℝ) ^ n

private lemma expect {n} (P : (V n → V n) → Prop) [DecidablePred P] :
    probability P = (∑ f, if P f then (1 : ℝ) else 0) / (n : ℝ) ^ n := by
  unfold probability
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

/-- **Same-time collision.** Both labels are iterated by the same map for the same number of steps.

Source: defined here for the uniform endofunction of Frieze–Karoński
[§21.2, p. 484](https://www.math.cmu.edu/~af1p/Book.pdf#page=494). -/
@[expose] public def collide {V : Type*} (f : V → V) (x y : V) := ∃ t : ℕ, f^[t] x = f^[t] y

/-- **Eventual cycle period.** After $n$ steps a map on $n$ labels is on a cycle;
we take the actual minimal return time there, not the length of the entire orbit.

Source: the cycle-with-in-trees description of Frieze–Karoński
[§21.2, p. 484](https://www.math.cmu.edu/~af1p/Book.pdf#page=494). -/
@[expose] public def period {n} (f : Fin n → Fin n) (x : Fin n) := minimalPeriod f (f^[n] x)

private lemma periodic_after {n} (f : Fin n → Fin n) (x : Fin n) : f^[n] x ∈ periodicPts f := by
  obtain ⟨i, j, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (n + 1) ↦ f^[t.val] x) (by simp)
  have finish (i j : Fin (n + 1)) (lt : i < j) (h : f^[i.val] x = f^[j.val] x) :
      f^[n] x ∈ periodicPts f := by
    have il : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
    have ret : IsPeriodicPt f (j.val - i.val) (f^[n] x) := by
      change f^[j.val - i.val] (f^[n] x) = f^[n] x
      rw [← iterate_add_apply, show j.val - i.val + n = (n - i.val) + j.val by omega,
        iterate_add_apply, ← h, ← iterate_add_apply, Nat.sub_add_cancel il]
    exact mk_mem_periodicPts (Nat.sub_pos_of_lt lt) ret
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact finish i j lt eq
  · exact finish j i lt eq.symm

/-- **Finite synchronous collision test.** On $n$ labels equality at any common time is
already visible after $n$ steps. Both trajectories are then periodic; equality later on
cannot identify distinct points on their cycles.

Source: derived here from eventual periodicity in a finite mapping. -/
public theorem collide_iff {n} (f : Fin n → Fin n) (x y : Fin n) :
    collide f x y ↔ f^[n] x = f^[n] y := by
  constructor
  · rintro ⟨t, e⟩
    obtain ⟨a, ap, A⟩ := periodic_after f x
    obtain ⟨b, bp, B⟩ := periodic_after f y
    let k := a * b * (t + 1)
    have lt : t ≤ k := by
      unfold k
      nlinarith only [Nat.mul_pos ap bp, Nat.mul_le_mul_right (t + 1) (show 1 ≤ a * b from
          Nat.mul_pos ap bp)]
    have z : f^[k] (f^[n] x) = f^[k] (f^[n] y) := by
      rw [← iterate_add_apply, ← iterate_add_apply, show k + n = (k + n - t) + t by omega,
        iterate_add_apply f _ t x, iterate_add_apply f _ t y, e]
    have aa : a ∣ k := ⟨b * (t + 1), mul_assoc ..⟩
    have bb : b ∣ k := ⟨a * (t + 1), by dsimp [k]; ring⟩
    exact ((A.trans_dvd aa).eq.symm.trans z).trans (B.trans_dvd bb).eq
  · intro e
    exact ⟨n, e⟩

/-! ## Return times and closing endpoints -/

private lemma sync_phase {V} (f : V → V) {x y : V} {B i h r : ℕ}
    (enter : f^[B] y = f^[i] x) (cyc : minimalPeriod f (f^[h] x) = r) (pos : 0 < r) :
    collide f x y ↔ Nat.ModEq r B i := by
  let z := f^[h] x
  have phase (a b : ℕ) : f^[a] z = f^[b] z ↔ Nat.ModEq r a b := by
    have e (a : ℕ) : f^[a % r] z = f^[a] z := by
      rw [← cyc]
      exact iterate_mod_minimalPeriod_eq
    constructor
    · intro g
      apply iterate_injOn_Iio_minimalPeriod (f := f) (x := z) (show a % r < minimalPeriod f z from
          (Nat.mod_lt _ pos).trans_eq cyc.symm) (show b % r < minimalPeriod f z from
          (Nat.mod_lt _ pos).trans_eq cyc.symm)
      exact (e a).trans (g.trans (e b).symm)
    · intro g
      rw [← e a, ← e b, g]
  have atT (t : ℕ) : f^[t + h + B] x = f^[t + h + B] y ↔ f^[t + B] z = f^[t + i] z := by
    rw [iterate_add_apply f (t + h) B y, enter]
    dsimp [z]
    simp only [← iterate_add_apply]
    rw [show t + h + B = t + B + h by omega, show t + h + i = t + i + h by omega]
  constructor
  · rintro ⟨t, eq⟩
    have add : f^[t + h + B] x = f^[t + h + B] y := by
      rw [show t + h + B = h + B + t by omega, iterate_add_apply f (h + B) t x,
        iterate_add_apply f (h + B) t y, eq]
    exact Nat.ModEq.add_left_cancel' t ((phase ..).mp ((atT t).mp add))
  · intro g
    exact ⟨0 + h + B, (atT 0).mpr ((phase ..).mpr (g.add_left 0))⟩

private lemma lasso {V} (f : V → V) (x : V) {k h : ℕ} (lt : h < k)
    (inj : Injective (fun i : Fin k ↦ f^[i.val] x)) (close : f^[k] x = f^[h] x)
    {n : ℕ} (hn : h ≤ n) : minimalPeriod f (f^[n] x) = k - h := by
  let z := f^[h] x
  let r := k - h
  have rp : 0 < r := by
    dsimp [r]
    omega
  have ret : IsPeriodicPt f r z := by
    change f^[r] (f^[h] x) = _
    rw [← iterate_add_apply, Nat.sub_add_cancel lt.le]
    exact close
  have le := ret.minimalPeriod_le rp
  have mp := ret.minimalPeriod_pos rp
  have cyc : minimalPeriod f z = r := by
    apply le.antisymm
    by_contra! bad
    have eq := iterate_minimalPeriod (f := f) (x := z)
    change f^[minimalPeriod f z] (f^[h] x) = f^[h] x at eq
    rw [← iterate_add_apply] at eq
    have e := inj (a₁ := ⟨minimalPeriod f z + h, by dsimp [r] at bad; omega⟩) (a₂ := ⟨h, lt⟩) eq
    have v := congrArg Fin.val e
    change minimalPeriod f z + h = h at v
    omega
  rw [show n = (n - h) + h by omega, iterate_add_apply,
    minimalPeriod_apply_iterate (mk_mem_periodicPts rp ret)]
  exact cyc

private def lengthPos {a b} (d : Slots a b) := (finSumFinEquiv d).val

private def valid {a b} (c : Option (Fin (a + 1))) (d : Slots a b) (r : ℕ) := match c, d with
  | none, d =>
    r = (a + 1 + (b + 1)) - lengthPos d ∧ r ∣ a + 1
  | some h, .inl i =>
    r = a + 1 - h.val ∧ Nat.ModEq r (b + 1) i.val
  | some _, .inr _ =>
    False

private instance instDecidableValid {a b} (c : Option (Fin (a + 1))) (d : Slots a b) (r) :
    Decidable (valid c d r) := by
  cases c <;> cases d <;> unfold valid <;> infer_instance

private lemma code_fit {n a b} {x y : V n} {ne : x ≠ y} (z : Code ne a b) :
    a + 1 + (b + 1) ≤ n := by
  have h := Fintype.card_le_of_injective _ (label ne z.1).injective
  simpa only [Slots, Fintype.card_sum, Fintype.card_fin] using h

private lemma code_phase {n a b} {x y : V n} {ne : x ≠ y} (z : Code ne a b) (r) :
    collide (draw z) x y ∧ period (draw z) x = r ↔ valid z.2.1 z.2.2.1 r := by
  let f := draw z
  let L := label ne z.1
  have fit := code_fit z
  have inj : Injective (fun i : Fin (a + 1) ↦ f^[i.val] x) := by
    intro i j e
    exact Sum.inl.inj (L.injective ((read_left z i).symm.trans (e.trans (read_left z j))))
  cases C : z.2.1 with
  | some j =>
    have close : f^[a + 1] x = f^[j.val] x :=
        (left_end z).trans (by rw [C]; exact (read_left z j).symm)
    have pe := lasso f x j.isLt inj close (n := n) (by have l := j.isLt; omega)
    change period f x = _ at pe
    cases D : z.2.2.1 with
    | inl i =>
      have en : f^[b + 1] y = f^[i.val] x :=
          (right_end z).trans (by rw [D]; exact (read_left z i).symm)
      have ph := sync_phase f en (h := n) pe (by have l := j.isLt; omega)
      simp only [valid]
      change collide f x y ∧ period f x = r ↔ _
      rw [ph, pe]
      constructor <;> rintro ⟨u, v⟩ <;> subst r <;> first | exact ⟨rfl, u⟩ | exact ⟨v, rfl⟩
    | inr i =>
      apply iff_false_intro
      intro h
      obtain ⟨⟨t, e⟩, _⟩ := h
      have left (k) : ∀ v : Fin (a + 1), ∃ u : Fin (a + 1), f^[k] (L (.inl v)) = L (.inl u) := by
        induction k with
        | zero =>
          exact fun v ↦ ⟨v, rfl⟩
        | succ k ih =>
          intro v
          obtain ⟨u, h⟩ := ih v
          rw [iterate_succ_apply', h]
          dsimp only [f, L]
          rw [draw_in]
          induction u using Fin.lastCases <;> simp [next, firstEnd, C]
      have right (k) : ∀ v : Fin (b + 1), ∃ u : Fin (b + 1), f^[k] (L (.inr v)) = L (.inr u) := by
        induction k with
        | zero =>
          exact fun v ↦ ⟨v, rfl⟩
        | succ k ih =>
          intro v
          obtain ⟨u, h⟩ := ih v
          rw [iterate_succ_apply', h]
          dsimp only [f, L]
          rw [draw_in]
          induction u using Fin.lastCases <;> simp [next, D]
      obtain ⟨u, hu⟩ := left t 0
      obtain ⟨v, hv⟩ := right t 0
      cases L.injective (hu.symm.trans (e.trans hv))
  | none =>
    let E : Fin (a + 1) ⊕ Fin (b + 1) ≃ Fin (a + 1 + (b + 1)) := finSumFinEquiv
    have xy : f^[a + 1] x = y := (left_end z).trans (by rw [C]; rfl)
    have lab (u : Slots a b) : f^[(E u).val] x = L u := by
      cases u with
      | inl i =>
        exact read_left z i
      | inr i =>
        change f^[a + 1 + i.val] x = _
        rw [Nat.add_comm, iterate_add_apply, xy]
        exact read_right z i
    have both : Injective (fun i : Fin (a + 1 + (b + 1)) ↦ f^[i.val] x) := by
      intro i j h
      have e (v : Fin (a + 1 + (b + 1))) : f^[v.val] x = L (E.symm v) := by
        simpa using lab (E.symm v)
      exact E.symm.injective (L.injective ((e i).symm.trans (h.trans (e j))))
    let index := (E z.2.2.1).val
    have lt : index < a + 1 + (b + 1) := (E z.2.2.1).isLt
    have close : f^[a + 1 + (b + 1)] x = f^[index] x := by
      rw [Nat.add_comm, iterate_add_apply, xy]
      exact (right_end z).trans (lab _).symm
    have pe := lasso f x lt both close (n := n) (by omega)
    change period f x = _ at pe
    have z0 : f^[0] y = f^[a + 1] x := xy.symm
    have ph := sync_phase f z0 (h := n) pe (by omega)
    change collide f x y ∧ period f x = r ↔ r = _ ∧ r ∣ a + 1
    rw [ph, pe]
    rw [Nat.ModEq.comm, Nat.modEq_zero_iff_dvd]
    change _ ∧ a + 1 + (b + 1) - index = r ↔ r = a + 1 + (b + 1) - index ∧ _
    constructor <;> rintro ⟨u, v⟩ <;> subst r <;> first | exact ⟨rfl, u⟩ | exact ⟨v, rfl⟩

/-! ## Counting phase-compatible histories -/

private def res (a b r : ℕ) := ((range a).filter (fun i ↦ b % r = i % r)).card

private def choices (a b r : ℕ) := (if 0 < r ∧ r ≤ a + b ∧ r ∣ a then 1 else 0) + (if 0 < r ∧ r ≤
    a then res a b r else 0)

private def coeff (k r : ℕ) := ∑ j ∈ range (k - 1), choices (j + 1) (k - (j + 1)) r

private def allC (k : ℕ) := ∑ j ∈ range k, coeff k (j + 1)

private lemma count_offset (A : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ i : Fin A, if P (A - i.val) then 1 else 0) = ∑ j ∈ range A, if P (j + 1) then 1 else 0 := by
  rw [← Equiv.sum_comp (Fin.revPerm (n := A)) (fun i : Fin A ↦ if P (A - i.val) then 1 else 0)]
  simp only [Fin.revPerm_apply, Fin.val_rev]
  have e (i : Fin A) : A - (A - (i.val + 1)) = i.val + 1 := by
    have h := i.isLt
    omega
  simp_rw [e]
  exact Fin.sum_univ_eq_sum_range (fun j ↦ if P (j + 1) then (1 : ℕ) else 0) A

private lemma one_offset (A r : ℕ) (P : Prop) [Decidable P] :
    (∑ i : Fin A, if r = A - i.val ∧ P then 1 else 0) = if 0 < r ∧ r ≤ A ∧
    P then (1 : ℕ) else 0 := by
  rw [count_offset A (fun j ↦ r = j ∧ P)]
  by_cases ok : 0 < r ∧ r ≤ A ∧ P
  · rw [ite_eq_left ok, sum_eq_single (r - 1)]
    · rw [ite_eq_left ⟨by omega, ok.2.2⟩]
    · intro b _ hb
      exact ite_eq_right (fun h ↦ hb (by omega))
    · intro not
      exact (not (mem_range.mpr (by omega))).elim
  · rw [ite_eq_right ok]
    apply sum_eq_zero
    intro j hj
    apply ite_eq_right
    intro h
    have b := mem_range.mp hj
    exact ok ⟨by omega, by omega, h.2⟩

private lemma tally {a b} (r : ℕ) : (∑ c : Option (Fin (a + 1)), ∑ d : Slots a b,
    if valid c d r then 1 else 0) = choices (a + 1) (b + 1) r := by
  rw [Fintype.sum_option]
  congr 1
  · let E : Slots a b ≃ Fin (a + 1 + (b + 1)) := finSumFinEquiv
    have cv (d : Slots a b) : valid none d r ↔ r = a + 1 + (b + 1) - (E d).val ∧ r ∣ a + 1 := by
      cases d <;> rfl
    simp_rw [cv]
    rw [E.sum_comp (fun i ↦ if r = a + 1 + (b + 1) - i.val ∧ r ∣ a + 1 then (1 : ℕ) else 0),
      one_offset]
  · simp_rw [Fintype.sum_sum_type]
    have row (j : Fin (a + 1)) : (∑ i : Fin (a + 1),
        if valid (some j) (Sum.inl i : Slots a b) r then 1 else 0) = if r = a +
        1 - j.val then res (a + 1) (b + 1) r else 0 := by
      by_cases eq : r = a + 1 - j.val
      · simp only [valid, eq_self, eq, true_and, ite_true]
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.ModEq (a + 1 - j.val) (b +
          1) i then 1 else 0)]
        simp only [res, card_filter, Nat.ModEq]
        rfl
      · simp [valid, eq]
    simp_rw [row]
    have zero (j : Fin (a + 1)) : (∑ i : Fin (b + 1), if valid (some j) (.inr i) r then 1 else 0) =
        0 := by
      simp [valid]
    simp_rw [zero, add_zero]
    have e (j : Fin (a + 1)) : (if r = a + 1 - j.val then res (a + 1) (b + 1) r else 0) = (if r =
        a + 1 - j.val ∧ True then 1 else 0) * res (a + 1) (b + 1) r := by
      split_ifs <;> simp_all
    simp_rw [e, ← sum_mul, one_offset]
    simp only [and_true]
    split_ifs <;> simp

private lemma type_joint {n a b} {x y : V n} (ne : x ≠ y) (r : ℕ) :
    (∑ z : Code ne a b, if valid z.2.1 z.2.2.1 r then 1 else 0) = (n - 2).descFactorial (a + b) *
    n ^ (n - (a + b + 2)) * choices (a + 1) (b + 1) r := by
  rw [Fintype.sum_sigma]
  simp_rw [Fintype.sum_prod_type]
  have row (e : Labels x y a b) (c : Option (Fin (a + 1))) (d : Slots a b) :
      (∑ _ : Rest ne e, if valid c d r then (1 : ℕ) else 0) = n ^ (n - (a + b + 2)) *
      (if valid c d r then 1 else 0) := by
    simp only [sum_const, nsmul_eq_mul, card_univ, rest_card, Nat.cast_id]
  simp_rw [row, ← mul_sum, tally r]
  rw [sum_const, card_univ, nsmul_eq_mul, labels_card ne]
  simp only [Nat.cast_id]
  ring

private lemma layer_joint {n t} {x y : V n} (ne : x ≠ y) (r : ℕ) :
    (∑ z : Layer ne t, if valid z.2.2.1 z.2.2.2.1 r then 1 else 0) = (n - 2).descFactorial t *
    n ^ (n - (t + 2)) * coeff (t + 2) r := by
  rw [Fintype.sum_sigma]
  simp_rw [type_joint]
  have ee (i : Fin (t + 1)) : i.val + (t - i.val) = t := by
    have h := i.isLt
    omega
  simp_rw [ee, ← mul_sum]
  congr 1
  unfold coeff
  rw [show t + 2 - 1 = t + 1 by omega, ← Fin.sum_univ_eq_sum_range (fun j ↦ choices (j + 1) (t +
    2 - (j + 1)) r)]
  apply sum_congr rfl
  intro i _
  congr 1
  have h := i.isLt
  omega

private lemma period_bounds {n a b} {x y : V n} {ne : x ≠ y} (z : Code ne a b) {r}
    (h : valid z.2.1 z.2.2.1 r) : 0 < r ∧ r ≤ a + b + 2 := by
  cases c : z.2.1 <;> cases d : z.2.2.1 <;> simp only [c, d, valid] at h
  · rename_i i
    have t := (finSumFinEquiv (Sum.inl (β := Fin (b + 1)) i : Slots a b)).isLt
    unfold lengthPos at h
    omega
  · rename_i i
    have t := (finSumFinEquiv (Sum.inr (α := Fin (a + 1)) i : Slots a b)).isLt
    unfold lengthPos at h
    omega
  · rename_i j i
    have := j.isLt
    omega
open scoped Classical in
private lemma layer_sum {n t} {x y : V n} (ne : x ≠ y) (F : ℕ → Bool) :
    (∑ w : Layer ne t, if collide (layerDraw w) x y ∧ F (period (layerDraw w) x) =
        true then (1 : ℝ) else 0) = ((n - 2).descFactorial t :
        ℝ) * n ^ (n - (t + 2)) * (∑ r ∈ range (t + 2), if F (r + 1) then (coeff (t + 2) (r +
        1) : ℝ) else 0) := by
  classical
  have row (w : Layer ne t) : (if collide (layerDraw w) x y ∧ F (period (layerDraw w) x) =
      true then (1 : ℝ) else 0) = ∑ r ∈ range (t + 2), if F (r + 1) = true ∧
      valid w.2.2.1 w.2.2.2.1 (r + 1) then 1 else 0 := by
    simp_rw [← code_phase]
    change (if collide (draw w.2) x y ∧ _ then (1 : ℝ) else 0) = _
    by_cases co : collide (draw w.2) x y
    · have h := period_bounds w.2 ((code_phase w.2 _).mp ⟨co, rfl⟩)
      have sz := w.1.isLt
      let R := period (draw w.2) x
      have le : R - 1 ∈ range (t + 2) := mem_range.mpr (by dsimp [R]; omega)
      rw [sum_eq_single (R - 1)]
      · simp only [co, true_and]
        rw [show R - 1 + 1 = R by dsimp [R]; omega]
        simp [R, layerDraw]
        rfl
      · intro i hi ne
        rw [ite_eq_right (fun eq ↦ ne (by have z : R = i + 1 := eq.2.2; omega))]
      · intro no
        exact (no le).elim
    · simp [co, layerDraw]
  simp_rw [row]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro i _
  cases e : F (i + 1) with
  | false =>
    simp
  | true =>
    simp only [eq_self, true_and, ite_true]
    have v := congrArg (Nat.cast (R := ℝ)) (layer_joint (t := t) ne (i + 1))
    push_cast at v
    exact v

private lemma spectrum_sync {n} {x y : V n} (ne : x ≠ y) (hn : 2 ≤ n) (S F : ℕ → Bool) :
    probability (fun f ↦ S (span f x y) = true ∧ collide f x y ∧ F (period f x) = true) =
    ∑ t ∈ range (n - 1), if S (t + 2) then term n t * (∑ r ∈ range (t + 2), if F (r +
    1) then (coeff (t + 2) (r + 1) : ℝ) else 0) else 0 := by
  classical
  let E := Equiv.ofBijective (render (ne := ne)) ⟨render_inj ne, onto ne hn⟩
  let N := (n : ℝ) ^ n
  have nz : N ≠ 0 := by
    dsimp [N]
    positivity
  rw [expect]
  apply (div_eq_iff nz).mpr
  rw [← Equiv.sum_comp E, Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range (fun t ↦ if S (t +
    2) then term n t * (∑ r ∈ range (t + 2), if F (r + 1) then (coeff (t + 2) (r +
    1) : ℝ) else 0) else 0), sum_mul]
  apply sum_congr rfl
  intro t _
  change (∑ z : Layer ne t.val, if S (span (layerDraw z) x y) = true ∧ _ then (1 : ℝ) else 0) = _
  simp_rw [layer_span]
  cases h : S (t.val + 2) with
  | false =>
    simp
  | true =>
    simp only [eq_self, true_and, ite_true]
    change (∑ w : Layer ne t.val, if collide (layerDraw w) x y ∧ F (period (layerDraw w) x) =
        true then (1 : ℝ) else 0) = _
    rw [layer_sum ne F]
    unfold term N
    have np : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [show (n : ℝ) ^ n = (n : ℝ) ^ (n - (t.val + 2)) * n ^ (t.val +
      2) by rw [← pow_add]; congr 1; have l := t.isLt; omega]
    field_simp

/-! ## The harmonic contribution of the cycle period -/

private lemma res_add (a b : ℕ) {r : ℕ} (rp : 0 < r) : res (r + a) b r = 1 + res a b r := by
  unfold res
  rw [card_filter, sum_range_add, card_filter]
  simp_rw [Nat.add_mod_left]
  congr 1
  rw [sum_eq_single (b % r)]
  · simp
  · intro j hj ne
    have lt := mem_range.mp hj
    rw [Nat.mod_eq_of_lt lt, ite_eq_right ne.symm]
  · intro h
    exact (h (mem_range.mpr (Nat.mod_lt _ rp))).elim

private lemma res_small (b : ℕ) {r a : ℕ} (lt : a < r) : res a b r ≤ 1 := by
  have h : (range a).filter (fun i ↦ b % r = i % r) ⊆ {b % r} := by
    intro i hi
    obtain ⟨l, eq⟩ := mem_filter.mp hi
    rw [Nat.mod_eq_of_lt ((mem_range.mp l).trans lt)] at eq
    exact mem_singleton.mpr eq.symm
  exact (card_le_card h).trans_eq (card_singleton _)

private lemma res_error (a b : ℕ) {r : ℕ} (rp : 0 < r) : |(res a b r : ℝ) - (a : ℝ) / r| ≤ 1 := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    rcases lt_or_ge a r with lt | le
    · have h : (res a b r : ℝ) ≤ 1 := by
        exact_mod_cast res_small b lt
      have v := (div_lt_one (Nat.cast_pos.mpr rp : (0 : ℝ) < r)).mpr (Nat.cast_lt.mpr lt)
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (res a b r), show (0 : ℝ) ≤ a /
          (r : ℝ) by positivity]
    · have h := ih (a - r) (by omega)
      rw [show res a b r = res (r + (a - r)) b r by rw [Nat.add_sub_of_le le], res_add _ _ rp,
        Nat.cast_add, Nat.cast_one]
      have z : 1 + (res (a - r) b r : ℝ) - (a : ℝ) / r = res (a - r) b r - (a - r : ℕ) / r := by
        rw [Nat.cast_sub le]
        have p : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr rp.ne'
        field_simp
        ring
      rw [z]
      exact h

private lemma row_error {A B r : ℕ} (rp : 0 < r) : |(choices A B r : ℝ) - (A : ℝ) / r| ≤ 2 := by
  have p : (0 : ℝ) < r := Nat.cast_pos.mpr rp
  unfold choices
  push_cast
  by_cases le : r ≤ A
  · simp only [ite_eq_left (⟨rp, le⟩ : 0 < r ∧ r ≤ A)]
    have z := res_error A B rp
    rw [abs_le] at z ⊢
    split_ifs <;> constructor <;> linarith only [z.1, z.2]
  · rw [ite_eq_right (by tauto : ¬(0 < r ∧ r ≤ A))]
    have lt := (div_lt_one p).mpr (Nat.cast_lt.mpr (Nat.lt_of_not_ge le) : (A : ℝ) < r)
    rw [abs_le]
    split_ifs <;> constructor <;> linarith [show 0 ≤ (A : ℝ) / r by positivity]

private lemma tri_sum (k : ℕ) : (∑ i ∈ range k, (i + 1 : ℝ)) = k * (k + 1) / 2 := by
  induction k with
  | zero =>
    norm_num
  | succ k ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private lemma coefficient_bd {k : ℕ} (hk : 1 ≤ k) :
    |(allC k : ℝ) - (k : ℝ) * (k - 1) / 2 * (harmonic k : ℝ)| ≤ 2 * (k : ℝ) ^ 2 := by
  have h (j r : ℕ) := row_error (A := j + 1) (B := k - (j + 1)) (r := r + 1) (by omega)
  let z (j r : ℕ) := (choices (j + 1) (k - (j + 1)) (r + 1) : ℝ) - (j + 1 : ℝ) / (r + 1)
  have sr (j : ℕ) : |∑ r ∈ range k, z j r| ≤ (k : ℝ) * 2 := by
    apply (abs_sum_le_sum_abs ..).trans
    have v (r : ℕ) : |z j r| ≤ 2 := by simpa only [Nat.cast_add, Nat.cast_one, z] using h j r
    apply (sum_le_sum (g := fun _ ↦ (2 : ℝ)) (fun r _ ↦ v r)).trans_eq
    simp
  have all := (abs_sum_le_sum_abs (fun j ↦ ∑ r ∈ range k, z j r) (range (k - 1))).trans (sum_le_sum
      (fun j (_ : j ∈ range (k - 1)) ↦ sr j))
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_sub hk, Nat.cast_one] at all
  have H : (∑ r ∈ range k, ((r : ℝ) + 1)⁻¹) = (harmonic k : ℝ) := by
    simp [harmonic]
  have eq : (∑ j ∈ range (k - 1), ∑ r ∈ range k, z j r) = (allC k : ℝ) - (k : ℝ) * (k - 1) / 2 *
      (harmonic k : ℝ) := by
    simp_rw [z, sum_sub_distrib, div_eq_mul_inv, ← mul_sum, H]
    rw [← sum_mul, tri_sum, Nat.cast_sub hk, Nat.cast_one]
    simp only [allC, coeff, Nat.cast_sum]
    rw [sum_comm]
    ring
  rw [eq] at all
  exact all.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) k])

private lemma coef_upper {k n : ℕ} (hk : 1 ≤ k) (kn : k ≤ n) :
    (allC k : ℝ) ≤ (k : ℝ) ^ 2 * (3 + Real.log n) := by
  have a := (abs_le.mp (coefficient_bd hk)).2
  have b := harmonic_le_one_add_log k
  have l := Real.log_le_log (Nat.cast_pos.mpr hk) (Nat.cast_le.mpr kn)
  have pos : 0 ≤ (harmonic k : ℝ) := by
    rw [harmonic]
    push_cast
    positivity
  have c := mul_le_mul_of_nonneg_left (show (harmonic k : ℝ) ≤ 1 +
      Real.log n by linarith) (sq_nonneg (k : ℝ))
  nlinarith only [a, c, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) pos,
      mul_nonneg (sq_nonneg (k : ℝ)) pos]

/-! ## Gaussian estimates on the birthday scale -/

private def D (n k : ℕ) : ℝ := (n.descFactorial k : ℝ) / (n : ℝ) ^ k

private lemma D0 (n) : D n 0 = 1 := by
  simp [D]

private lemma Dpos (n k) : 0 ≤ D n k := by
  unfold D
  positivity

private lemma Dsucc {n} (k) : D n (k + 1) = D n k * (n - k : ℕ) / n := by
  unfold D
  rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
  ring

private lemma Dhi {n k} (h : n < k) : D n k = 0 := by
  rw [D, (Nat.descFactorial_eq_zero_iff_lt.mpr h)]
  simp

private lemma Dprod (n k : ℕ) : D n k = ∏ i ∈ range k, ((n - i : ℕ) : ℝ) / n := by
  by_cases np : 0 < n
  · induction k with
    | zero =>
      simp [D0]
    | succ k ih =>
      rw [Dsucc, ih, prod_range_succ, mul_div_assoc]
  · obtain rfl : n = 0 := by
      omega
    cases k with
    | zero =>
      simp [D0]
    | succ k =>
      simp [D]

private lemma tri (k : ℕ) : (∑ i ∈ range k, (i : ℝ)) = k * (k - 1) / 2 := by
  induction k with
  | zero =>
    norm_num
  | succ k ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private lemma upperD {n} (np : 0 < n) {k} (le : k ≤ n) :
    D n k ≤ Real.exp (-(k : ℝ) * (k - 1) / (2 * n)) := by
  rw [Dprod]
  have row (i) (h : i ∈ range k) : ((n - i : ℕ) : ℝ) / n ≤ Real.exp (-(i : ℝ) / n) := by
    have l := mem_range.mp h
    rw [Nat.cast_sub (by omega : i ≤ n)]
    have p : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr np.ne'
    have e : ((n : ℝ) - i) / n = -(i : ℝ) / n + 1 := by
      field_simp
      ring
    rw [e]
    exact Real.add_one_le_exp _
  apply (prod_le_prod₀ (fun _ _ ↦ by positivity) row).trans_eq
  rw [← Real.exp_sum, ← sum_div, sum_neg_distrib, tri]
  congr 1
  ring

private lemma logD {n k : ℕ} (small : k < n) :
    -(k : ℝ) * (k - 1) / (2 * ((n : ℝ) - k)) ≤ Real.log (D n k) ∧ Real.log (D n k) ≤ -(k : ℝ) *
    (k - 1) / (2 * n) := by
  have np : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have kp : (k : ℝ) < n := Nat.cast_lt.mpr small
  have row (i) (h : i ∈ range k) : -(i : ℝ) / (n - k : ℝ) ≤ Real.log (((n - i : ℕ) : ℝ) / n) ∧
      Real.log (((n - i : ℕ) : ℝ) / n) ≤ -(i : ℝ) / n := by
    have l := mem_range.mp h
    have lp : (i : ℝ) < k := Nat.cast_lt.mpr l
    rw [Nat.cast_sub (by omega : i ≤ n)]
    have pos : 0 < (n : ℝ) - i := by
      linarith
    have v := Real.one_sub_inv_le_log_of_pos (div_pos pos np)
    have w := Real.log_le_sub_one_of_pos (div_pos pos np)
    constructor
    · apply le_trans _ v
      rw [inv_div, one_sub_div pos.ne', div_le_div_iff₀ (by linarith) pos]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sub_nonneg.mpr lp.le)]
    · apply w.trans
      rw [div_sub_one np.ne']
      apply le_of_eq
      ring
  have nz (i) (h : i ∈ range k) : ((n - i : ℕ) : ℝ) / n ≠ 0 := by
    have l := mem_range.mp h
    apply ne_of_gt
    apply div_pos _ np
    exact_mod_cast (show 0 < n - i by omega)
  rw [Dprod, Real.log_prod nz]
  have a := sum_le_sum (fun i h ↦ (row i h).1)
  have b := sum_le_sum (fun i h ↦ (row i h).2)
  rw [← sum_div, sum_neg_distrib, tri] at a b
  have e (f : ℝ) : -((k : ℝ) * (k - 1) / 2) / f = -(k : ℝ) * (k - 1) / (2 * f) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [e] at a b
  exact ⟨a, b⟩

private def scale (n : ℕ) := Real.sqrt n

private lemma scale_inf : Tendsto scale atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

private lemma scale_sq (n : ℕ) : scale n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)

private lemma ratio0 {k : ℕ → ℕ} {x : ℝ} (h : Tendsto (fun n ↦ (k n : ℝ) / scale n) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 0) := by
  have e := h.mul (tendsto_inv_atTop_zero.comp scale_inf)
  rw [mul_zero] at e
  apply e.congr
  intro n
  change _ / scale n * (scale n)⁻¹ = _
  rw [← scale_sq n]
  ring

private lemma ratio2 {k : ℕ → ℕ} {x : ℝ} (h : Tendsto (fun n ↦ (k n : ℝ) / scale n) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ ↦ (k n : ℝ) * (k n - 1 : ℝ) / n) atTop (𝓝 (x ^ 2)) := by
  have a := h.sub (tendsto_inv_atTop_zero.comp scale_inf)
  rw [sub_zero] at a
  have e := h.mul a
  rw [← sq] at e
  apply e.congr
  intro n
  change _ / scale n * (_ / scale n - (scale n)⁻¹) = _
  rw [← scale_sq n]
  ring

private lemma little {k : ℕ → ℕ} {x : ℝ} (h : Tendsto (fun n ↦ (k n : ℝ) / scale n) atTop (𝓝 x)) :
    ∀ᶠ n in atTop, k n < n := by
  filter_upwards [(tendsto_order.mp (ratio0 h)).2 1 zero_lt_one, eventually_ge_atTop 1] with n a hn
  have np : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_lt_one np] at a
  exact_mod_cast a

private lemma Dlim {k : ℕ → ℕ} {x : ℝ} (h : Tendsto (fun n ↦ (k n : ℝ) / scale n) atTop (𝓝 x)) :
    Tendsto (fun n ↦ D n (k n)) atTop (𝓝 (Real.exp (-x ^ 2 / 2))) := by
  have v := (ratio2 h).neg.div_const 2
  have d := (tendsto_const_nhds (x := (1 : ℝ))).sub (ratio0 h)
  have lo := v.div d (by norm_num)
  norm_num only [sub_zero, div_one] at lo
  have logLim : Tendsto (fun n ↦ Real.log (D n (k n))) atTop (𝓝 (-x ^ 2 / 2)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo v _ _ <;>
        filter_upwards [little h] with n l <;> have np : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    · apply le_trans _ (logD l).1
      apply le_of_eq
      change (-(_ / (n : ℝ)) / 2) / (1 - (k n : ℝ) / n) = _
      rw [show (1 : ℝ) - (k n : ℝ) / n = (n - k n) / n by field_simp]
      field_simp
    · apply (logD l).2.trans
      apply le_of_eq
      ring
  apply (Real.continuous_exp.continuousAt.tendsto.comp logLim).congr'
  filter_upwards [little h] with n l
  apply Real.exp_log
  unfold D
  exact div_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr l.le)) (pow_pos (Nat.cast_pos.mpr
      (by omega)) _)

private def grid (s x : ℝ) := ⌊s * x⌋₊

private lemma integral_step (s : ℝ) (pos : 0 < s) (M : ℕ) (f : ℕ → ℝ) (cut : ∀ j, M ≤ j → f j = 0) :
    (∫ y in Set.Ici (0 : ℝ), f (grid s y)) = (∑ j ∈ range M, f j) / s := by
  let I (j : ℕ) := Set.Ico ((j : ℝ) / s) ((j + 1 : ℝ) / s)
  let F (j : ℕ) := (I j).indicator (fun _ : ℝ ↦ f j)
  let μ := volume.restrict (Set.Ici (0 : ℝ))
  have char (y : ℝ) (hy : 0 ≤ y) (j : ℕ) : y ∈ I j ↔ grid s y = j := by
    rw [grid, Nat.floor_eq_iff (mul_nonneg pos.le hy)]
    dsimp [I]
    rw [Set.mem_Ico, div_le_iff₀ pos, lt_div_iff₀ pos, mul_comm s y]
  have eq : (fun y : ℝ ↦ f (grid s y)) =ᵐ[μ] (fun y ↦ ∑ j ∈ range M, F j y) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with y hy
    have row (j : ℕ) : F j y = if j = grid s y then f j else 0 := by
      simp [F, Set.indicator_apply, char y hy, eq_comm]
    simp_rw [row]
    by_cases h : grid s y < M
    · simp [mem_range, h]
    · simp [mem_range, h, cut _ (Nat.le_of_not_gt h)]
  have subset (j : ℕ) : I j ⊆ Set.Ici (0 : ℝ) :=
      fun _ h ↦ (div_nonneg (Nat.cast_nonneg _) pos.le).trans h.1
  have int (j : ℕ) : Integrable (F j) μ := by
    apply Integrable.integrableOn
    apply (integrableOn_const ?_).integrable_indicator measurableSet_Ico
    exact measure_Ico_lt_top.ne
  have val (j : ℕ) : (∫ y, F j y ∂μ) = f j / s := by
    have le : (j : ℝ) / s ≤ (j + 1 : ℝ) / s := by
      gcongr
      linarith
    dsimp only [F, μ]
    rw [integral_indicator_const _ measurableSet_Ico, measureReal_def,
      Measure.restrict_apply measurableSet_Ico, Set.inter_eq_left.mpr (subset j), Real.volume_Ico,
      ENNReal.toReal_ofReal (sub_nonneg.mpr le), smul_eq_mul]
    ring
  rw [integral_congr_ae eq, integral_finsetSum _ (fun j _ ↦ int j), sum_congr rfl (fun j _ ↦ val j),
    sum_div]


private lemma gridlim (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun n ↦ ((grid (scale n) x + 1 : ℕ) : ℝ) / scale n) atTop (𝓝 x) := by
  have up := (tendsto_const_nhds (x := x)).add (tendsto_const_nhds.div_atTop (a :=
      (1 : ℝ)) scale_inf)
  rw [add_zero] at up
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up _ _ <;>
      filter_upwards [scale_inf.eventually_gt_atTop 0] with n hn
  · rw [le_div_iff₀ hn]
    push_cast
    exact (mul_comm x (scale n)) ▸ (Nat.lt_floor_add_one (scale n * x)).le
  · change _ ≤ x + 1 / scale n
    rw [div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
    push_cast
    apply add_le_add_left
    simpa only [grid, mul_comm x (scale n)] using Nat.floor_le (mul_nonneg hn.le hx)

private def K (n : ℕ) (x : ℝ) := grid (scale n) x + 2

private lemma Klim {x : ℝ} (hx : 0 ≤ x) : Tendsto (fun n ↦ (K n x : ℝ) / scale n) atTop (𝓝 x) := by
  have h := (gridlim x hx).add (tendsto_const_nhds.div_atTop (a := (1 : ℝ)) scale_inf)
  rw [add_zero] at h
  apply h.congr
  intro n
  unfold K
  push_cast
  ring

private lemma Kpos (n) (x) : 0 < (K n x : ℝ) := Nat.cast_pos.mpr (by unfold K; omega)

private lemma loglim {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n ↦ Real.log (K n x) / Real.log n) atTop (𝓝 (1 / 2 : ℝ)) := by
  have L := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have c := (Real.continuousAt_log hx.ne').tendsto.comp (Klim hx.le)
  have h := (c.div_atTop L).add (tendsto_const_nhds (x := (1 / 2 : ℝ)))
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have np : 1 < (n : ℝ) := by
    exact_mod_cast (show 1 < n by omega)
  simp only [Function.comp_apply, scale]
  rw [Real.log_div (Kpos n x).ne' (Real.sqrt_pos.mpr (by linarith)).ne',
    Real.log_sqrt (by positivity)]
  field_simp [(Real.log_pos np).ne']
  ring

private lemma Hlim {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n ↦ (harmonic (K n x) : ℝ) / Real.log n) atTop (𝓝 (1 / 2 : ℝ)) := by
  have L := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have up := (tendsto_const_nhds.div_atTop (a := (1 : ℝ)) L).add (loglim hx)
  rw [zero_add] at up
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (loglim hx) up _ _ <;>
      filter_upwards [eventually_ge_atTop 2] with n hn <;> have lp : 0 < Real.log n :=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  · apply div_le_div_of_nonneg_right _ lp.le
    apply (Real.log_le_log (Kpos n x) (by push_cast; linarith : (K n x : ℝ) ≤ (K n x +
        1 : ℕ))).trans (log_add_one_le_harmonic _)
  · simp only [Function.comp_apply]
    rw [← add_div]
    exact div_le_div_of_nonneg_right (harmonic_le_one_add_log _) lp.le

private lemma coeflim {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ (allC (K n x) : ℝ) / n / Real.log n) atTop (𝓝 (x ^ 2 / 4)) := by
  let k := fun n ↦ K n x
  have h := Klim hx.le
  have base := ((ratio2 h).div_const 2).mul (Hlim hx)
  have L := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have u := (((h.pow 2).const_mul 2).div_atTop L)
  have C := base.add (tendsto_of_tendsto_of_tendsto_of_le_of_le' (f := fun n : ℕ ↦
      ((allC (k n) : ℝ) - (k n : ℝ) * (k n - 1) / 2 * (harmonic (k n) : ℝ)) / n / Real.log n) (g :=
      fun n ↦ -(2 * ((k n : ℝ) / scale n) ^ 2 / Real.log n)) (h :=
      fun n ↦ 2 * ((k n : ℝ) / scale n) ^ 2 / Real.log n) (by simpa only [k, neg_zero,
      Function.comp_apply] using u.neg) (by simpa only [k, Function.comp_apply] using u) (by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have np : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have lp := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast (show 1 < n by omega))
    have b := (abs_le.mp (coefficient_bd (k := k n) (by unfold k K; omega))).1
    rw [div_pow, scale_sq, ← mul_div_assoc, ← neg_div, ← neg_div]
    gcongr) (by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have np : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have lp := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast (show 1 < n by omega))
    have b := (abs_le.mp (coefficient_bd (k := k n) (by unfold k K; omega))).2
    rw [div_pow, scale_sq, ← mul_div_assoc]
    gcongr))
  rw [add_zero] at C
  rw [show x ^ 2 / 4 = x ^ 2 / 2 * (1 / 2 : ℝ) by ring]
  apply C.congr
  intro n
  dsimp [k]
  ring

private def shape (x : ℝ) := x ^ 2 * Real.exp (-x ^ 2 / 2) / 4

private def height (n k : ℕ) := D n k * ((allC k : ℝ) / n / Real.log n)

private lemma shape_lim {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n ↦ height n (K n x)) atTop (𝓝 (shape x)) := by
  unfold height shape
  convert (Dlim (Klim hx.le)).mul (coeflim hx) using 2
  ring

private def bound (x : ℝ) := 8 * (x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) + 32 * Real.exp (-(1 /
    2 : ℝ) * x ^ 2)

private lemma height_bound {n : ℕ} {x : ℝ} (np : 1 ≤ scale n) (lp : 1 ≤ Real.log n) (hx : 0 ≤ x) :
    ‖height n (K n x)‖≤bound x := by
  let k := K n x
  have nn : (0 : ℝ) < n := by
    by_contra! h
    have e : n = 0 := Nat.cast_eq_zero.mp (le_antisymm h (Nat.cast_nonneg _))
    subst n
    norm_num [scale] at np
  have sp : 0 < scale n := by
    linarith
  have lo : scale n * x ≤ (k : ℝ) - 1 := by
    dsimp [k, K, grid]
    push_cast
    linarith [Nat.lt_floor_add_one (scale n * x)]
  have hi : (k : ℝ) ≤ scale n * x + 2 := by
    dsimp [k, K, grid]
    push_cast
    linarith [Nat.floor_le (mul_nonneg sp.le hx)]
  have kp : 1 ≤ k := by
    unfold k K
    omega
  change ‖D n k * ((allC k : ℝ) / n / Real.log n)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Dpos ..) (by positivity))]
  by_cases fit : k ≤ n
  · have sq := (sq_le_sq₀ (mul_nonneg sp.le hx) (by linarith [mul_nonneg sp.le hx])).mpr lo
    rw [mul_pow, scale_sq] at sq
    have ex : D n k ≤ Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
      apply (upperD (Nat.cast_pos.mp nn) fit).trans
      apply Real.exp_monotone
      rw [div_le_iff₀ (by positivity)]
      nlinarith [show (1 : ℝ) ≤ k by exact_mod_cast kp]
    have e : (k : ℝ) ^ 2 / n ≤ (x + 2) ^ 2 := by
      rw [← scale_sq n, ← div_pow]
      apply (sq_le_sq₀ (by positivity) (by positivity)).mpr
      rw [div_le_iff₀ sp]
      nlinarith
    have c := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (coef_upper kp fit) nn.le)
        (by linarith : 0 ≤ Real.log n)
    have z : (k : ℝ) ^ 2 * (3 + Real.log n) / n / Real.log n ≤ (k : ℝ) ^ 2 / n * 4 := by
      rw [div_le_iff₀ (by linarith)]
      field_simp
      nlinarith [mul_nonneg (sq_nonneg (k : ℝ)) (sub_nonneg.mpr lp)]
    have finalC : (allC k : ℝ) / n / Real.log n ≤ 8 * x ^ 2 + 32 := by
      nlinarith only [c, z, e, sq_nonneg (x - 2)]
    exact (mul_le_mul ex finalC (by positivity) (Real.exp_pos _).le).trans_eq
        (by unfold bound; ring)
  · rw [Dhi (Nat.lt_of_not_ge fit), zero_mul]
    unfold bound
    positivity

private lemma bound_int : Integrable bound volume := by
  have half : (0 : ℝ) < 1 / 2 := by norm_num
  have h := integrable_rpow_mul_exp_neg_mul_sq half (s := 2) (by norm_num)
  simp only [Real.rpow_two] at h
  exact (h.const_mul 8).add ((integrable_exp_neg_mul_sq half).const_mul 32)

private lemma term_rel {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    term n t = D n (t + 2) / ((n : ℝ) * (n - 1)) := by
  unfold term D
  have fact : n.descFactorial (t + 2) = n * (n - 1) * (n - 2).descFactorial t := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 2 + m = m + 1 + 1 by omega, Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ]
    simp [mul_assoc]
  rw [fact]
  push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
  have np : 1 < (n : ℝ) := by
    exact_mod_cast (show 1 < n by omega)
  field_simp [sub_ne_zero.mpr np.ne']

/-! ## Integrating the joint law, with or without a span cutoff -/

private def included (s : Option ℝ) (x : ℝ) : Bool := match s with
  | none =>
    true
  | some b =>
    decide (x ≤ b)

private def event {n} (x y : Fin n) (s : Option ℝ) :=
    probability (fun f ↦ included s ((span f x y : ℝ) / scale n) = true ∧ collide f x y)

private def curve (n : ℕ) (s : Option ℝ) (x : ℝ) :=
    if included s ((K n x : ℝ) / scale n) then height n (K n x) else 0

private def area (s : Option ℝ) := ∫ x in Set.Ioi (0 : ℝ), if included s x then shape x else 0

private lemma window (s : Option ℝ) :
    Tendsto (fun n ↦ ∫ x in Set.Ici (0 : ℝ), curve n s x) atTop (𝓝 (area s)) := by
  let μ := volume.restrict (Set.Ici (0 : ℝ))
  have pos : ∀ᵐ x ∂μ, 0 < x := by
    rw [ae_restrict_iff' measurableSet_Ici]
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x h l
    exact lt_of_le_of_ne l h.symm
  have meas (n : ℕ) : AEStronglyMeasurable (curve n s) μ :=
      ((measurable_of_countable (fun k : ℕ ↦ if included s ((k + 2 : ℕ) /
      scale n) then height n (k + 2) else 0)).comp
      ((measurable_const.mul measurable_id).nat_floor)).aestronglyMeasurable
  have dom : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖curve n s x‖≤bound x := by
    filter_upwards [scale_inf.eventually_ge_atTop 1, (Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1] with n hn hl
    filter_upwards [pos] with x hx
    unfold curve
    split <;> first | exact height_bound hn hl hx.le | rw [norm_zero]
    unfold bound
    positivity
  have lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦
      curve n s x) atTop (𝓝 (if included s x then shape x else 0)) := by
    cases s with
    | none =>
      filter_upwards [pos] with x hx
      exact shape_lim hx
    | some b =>
      have ne : ∀ᵐ x ∂μ, x ≠ b := ae_restrict_of_ae (Measure.ae_ne volume b)
      filter_upwards [pos, ne] with x hx h
      rcases lt_or_gt_of_ne h with l | g
      · simp only [included, decide_eq_true_eq, ite_eq_left l.le]
        apply (shape_lim hx).congr'
        filter_upwards [(tendsto_order.mp (Klim hx.le)).2 b l] with n hn
        simp [curve, included, hn.le]
      · simp only [included, decide_eq_true_eq, ite_eq_right (not_le.mpr g)]
        apply tendsto_const_nhds.congr'
        filter_upwards [(tendsto_order.mp (Klim hx.le)).1 b g] with n hn
        simp [curve, included, not_le.mpr hn]
  have ans := tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall meas) dom bound_int.integrableOn lim
  convert ans using 2
  unfold area
  exact integral_Ici_eq_integral_Ioi.symm

private lemma area_eq {n} {x y : Fin n} (ne : x ≠ y) (hn : 2 ≤ n) (s : Option ℝ) :
    event x y s * scale n / Real.log n = (n : ℝ) / (n - 1) * (∫ z in Set.Ici (0 : ℝ),
        curve n s z) := by
  let g (t : ℕ) := if included s ((t + 2 : ℕ) / scale n) then height n (t + 2) else 0
  have cut (j : ℕ) (hj : n - 1 ≤ j) : g j = 0 := by
    dsimp [g, height]
    rw [Dhi (show n < j + 2 by omega), zero_mul, ite_self]
  have a := integral_step (scale n) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))) (n - 1) g cut
  change (∫ z in Set.Ici (0 : ℝ), curve n s z) = _ at a
  rw [a]
  have spec := spectrum_sync ne hn (fun k ↦ included s ((k : ℝ) / scale n)) (fun _ ↦ true)
  simp only [eq_self, and_true, ite_true, ← Nat.cast_sum] at spec
  change event x y s = _ at spec
  rw [spec, ← mul_div_assoc, sum_mul, div_mul_eq_mul_div, mul_sum, sum_div, sum_div, sum_div]
  apply sum_congr rfl
  intro t _
  dsimp only [g]
  split_ifs
  · unfold height
    rw [term_rel hn]
    unfold allC
    have sp : scale n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
    have np : 1 < (n : ℝ) := by
      exact_mod_cast (show 1 < n by omega)
    field_simp [(Real.log_pos np).ne', sp, sub_ne_zero.mpr np.ne']
    ring_nf
    rw [scale_sq]
  · ring

private lemma integral_val : area none = Real.sqrt (Real.pi / 2) / 4 := by
  unfold area included shape
  simp only [eq_self, ite_true, integral_div]
  congr 1
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := 1 /
      2) (by norm_num) (by norm_num) (by norm_num)
  simp only [Real.rpow_two] at h
  simp_rw [show ∀ x : ℝ, -x ^ 2 / 2 = -(1 / 2 : ℝ) * x ^ 2 by intro x; ring]
  rw [h, show (2 + 1 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  rw [show - (2 + 1 : ℝ) / 2 = -(1 / 2 + 1) by norm_num, Real.rpow_neg (by norm_num),
    Real.rpow_add_one (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1),
    Real.sqrt_one, Real.sqrt_div Real.pi_pos.le]
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  field_simp
  linear_combination h2

private lemma scaled {x y : (n : ℕ) → Fin (n + 2)} (ne : ∀ n, x n ≠ y n) (s : Option ℝ) :
    Tendsto (fun n ↦ event (x n) (y n) s * scale (n + 2) / Real.log (n + 2 : ℕ)) atTop
    (𝓝 (area s)) := by
  have L : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have rat := ((tendsto_const_nhds (x := (1 : ℝ))).div (tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (a := (1 : ℝ)) L)) (by norm_num : (1 : ℝ) - 0 ≠ 0))
  have rat1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / (n - 1)) atTop (𝓝 1) := by
    norm_num at rat
    apply rat.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    have np : 1 < (n : ℝ) := by
      exact_mod_cast (show 1 < n by omega)
    change 1 / (1 - (n : ℝ)⁻¹) = _
    rw [show 1 - (n : ℝ)⁻¹ = (n - 1) / n by field_simp]
    field_simp
  have ans := (rat1.mul (window s)).comp (tendsto_add_atTop_nat 2)
  rw [one_mul] at ans
  apply ans.congr
  intro n
  exact (area_eq (ne n) (by omega) s).symm

/-! ## Finite joint law and limiting probabilities -/

private lemma divisible_count (m : ℕ) {r : ℕ} (rp : 0 < r) :
    (∑ j ∈ range m, if r ∣ j + 1 then 1 else 0) = m / r := by
  rw [← card_filter]
  symm
  rw [← card_range (m / r)]
  apply card_bij (fun j _ ↦ (j + 1) * r - 1)
  · intro j hj
    have l := mem_range.mp hj
    have p : 0 < (j + 1) * r := Nat.mul_pos (by omega) rp
    have e := (Nat.le_div_iff_mul_le rp).mp (show j + 1 ≤ m / r by omega)
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel p]
    exact dvd_mul_left _ _
  · intro i _ j _ h
    have a : 0 < (i + 1) * r := Nat.mul_pos (by omega) rp
    have b : 0 < (j + 1) * r := Nat.mul_pos (by omega) rp
    have g := Nat.eq_of_mul_eq_mul_right rp (show (i + 1) * r = (j + 1) * r by omega)
    omega
  · intro i hi
    obtain ⟨l, u, d⟩ := mem_filter.mp hi
    have pos : 0 < u := by
      by_contra! h
      have e : u = 0 := by
        omega
      simp [e] at d
    refine ⟨u - 1, mem_range.mpr ?_, ?_⟩
    · have h := (Nat.le_div_iff_mul_le rp).mpr (show u * r ≤ m by
        rw [mul_comm, ← d]
        exact mem_range.mp l)
      omega
    · rw [Nat.sub_add_cancel pos, mul_comm, ← d]
      omega

/-- **Phase-compatible closing choices.** For a joint span $k \ge 2$ and a cycle period
$1 \le r \le k$,
there are $\lfloor(k-1)/r\rfloor$ compatible positions of the second seed on the first orbit.
If the first orbit closes after $a$ labels without hitting the second seed, its entry can be
any index $i < a$ congruent to $k-a$ modulo $r$, provided the cycle fits in the first orbit.

Source: derived here by tracking the phases of the two exposed trails. -/
@[expose] public def phaseCount (k r : ℕ) := (k - 1) / r + ∑ j ∈ range (k - 1),
  if r ≤ j + 1 then ((range (j + 1)).filter (fun i ↦ (k - (j + 1)) % r = i % r)).card else 0

private lemma coeff_eq {k r} (rp : 0 < r) (rk : r ≤ k) : coeff k r = phaseCount k r := by
  unfold coeff phaseCount choices
  rw [sum_add_distrib, ← divisible_count _ rp]
  congr 1 <;> apply sum_congr rfl <;> intro j hj <;> have l := mem_range.mp hj <;> have eq :
      j + 1 + (k - (j + 1)) = k := by
    omega
  · simp only [eq, rp, rk, true_and]
  · simp only [rp, true_and, res]

/-- **Joint span and period law for synchronous collision.** Fix distinct seeds in a uniform
map on $n$ labels. For $2 \le k \le n$ and $1 \le r \le k$, the probability of collision
with union size $k$ and first-seed cycle period $r$ is $(n-2)_{k-2}\,c(k,r)/n^k$,
where the factorial is falling and $c(k,r)$ is the phase-compatible closing count.

Source: derived here for the uniform mapping of Frieze–Karoński
[§21.2, p. 484](https://www.math.cmu.edu/~af1p/Book.pdf#page=494). -/
public theorem joint_atom {n k r : ℕ} {x y : Fin n} (ne : x ≠ y) (hk : 2 ≤ k) (kn : k ≤
    n) (rp : 0 < r) (rk : r ≤ k) :
    probability (fun f ↦ span f x y = k ∧ collide f x y ∧ period f x = r) =
        ((n - 2).descFactorial (k - 2) : ℝ) / (n : ℝ) ^ k * phaseCount k r := by
  have h := spectrum_sync ne (by omega) (fun j ↦ decide (j = k)) (fun j ↦ decide (j = r))
  simp only [decide_eq_true_eq] at h
  rw [h, sum_eq_single (k - 2)]
  · rw [Nat.sub_add_cancel hk, ite_eq_left rfl, sum_eq_single (r - 1), Nat.sub_add_cancel rp,
        ite_eq_left rfl, coeff_eq rp rk]
    · unfold term
      rw [Nat.sub_add_cancel hk]
    · intro j _ ne
      rw [ite_eq_right (by omega : ¬ j + 1 = r)]
    · intro not
      exact (not (mem_range.mpr (by omega))).elim
  · intro j _ ne
    rw [ite_eq_right (by omega : ¬ j + 2 = k)]
  · intro not
    exact (not (mem_range.mpr (by omega))).elim

/-- **The leading probability of synchronous collision.** For two distinct labels in a uniform
mapping on $N=n+2$ labels, the probability times $\sqrt N/\log N$ tends to $\sqrt{\pi/2}/4$.
In particular a same-time collision is rare, unlike an intersection at possibly different times.

Source: derived here from the joint count, harmonic bounds and the Gaussian integral. -/
public theorem collision_limit (x y : (n : ℕ) → Fin (n + 2)) (ne : ∀ n, x n ≠ y n) :
    Tendsto (fun n ↦ probability (fun f ↦ collide f (x n) (y n)) * Real.sqrt (n + 2 : ℕ) /
      Real.log (n + 2 : ℕ)) atTop (𝓝 (Real.sqrt (Real.pi / 2) / 4)) := by
  simpa only [event, included, scale, eq_self, true_and, integral_val] using scaled ne none

/-- **Conditional span converges to the chi law with three degrees of freedom.** Given a
synchronous collision of two distinct seeds on $N$ labels, the probability that their orbit
union has at most $s\sqrt N$ labels tends to zero for $s \le 0$. For $s>0$ it tends to
the integral of $\sqrt{2/\pi}\,z^2 e^{-z^2/2}$ over $(0,s]$.

Source: derived here by retaining the span cutoff in the Gaussian limit. -/
public theorem conditional_span (x y : (n : ℕ) → Fin (n + 2)) (ne : ∀ n, x n ≠ y n) (s : ℝ) :
    Tendsto (fun n ↦ probability (fun f ↦ (span f (x n) (y n) : ℝ) / Real.sqrt (n + 2 : ℕ) ≤ s ∧
        collide f (x n) (y n)) /
      probability (fun f ↦ collide f (x n) (y n))) atTop
      (𝓝 (∫ z in Set.Ioc (0 : ℝ) s, Real.sqrt (2 / Real.pi) * z ^ 2 * Real.exp (-z ^ 2 / 2))) := by
  have pos := Real.sqrt_pos.mpr (show 0 < Real.pi / 2 by positivity)
  have rat := (scaled ne (some s)).div (scaled ne none) (by rw [integral_val]; positivity)
  have eq : area (some s) / area none = (∫ z in Set.Ioc (0 : ℝ) s, Real.sqrt (2 / Real.pi) * z ^ 2 *
      Real.exp (-z ^ 2 / 2)) := by
    rw [integral_val, area]
    simp only [included, decide_eq_true_eq]
    let μ := volume.restrict (Set.Ioi (0 : ℝ))
    have f : (fun z : ℝ ↦ if z ≤ s then shape z else 0) = (Set.Iic s).indicator shape := by
      funext z
      simp [Set.indicator_apply]
    rw [f, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Set.Iic_inter_Ioi, ← integral_div]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro z _
    unfold shape
    rw [show (2 : ℝ) / Real.pi = (Real.pi / 2)⁻¹ by ring, Real.sqrt_inv]
    field_simp
  rw [eq] at rat
  apply rat.congr
  intro n
  have np : 1 < ((n + 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 < n + 2 by omega)
  have sp := Real.sqrt_pos.mpr (show 0 < ((n + 2 : ℕ) : ℝ) by positivity)
  simp only [Pi.div_apply, event, included, scale, true_and]
  rw [div_div_div_cancel_right₀ (Real.log_pos np).ne', mul_div_mul_right _ _ sp.ne']
  simp

end MathlibExt.Probability.RandomMappingSynchronousCollision
end

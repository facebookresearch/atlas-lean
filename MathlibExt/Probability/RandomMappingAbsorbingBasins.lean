/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.TotalProgeny
public import Mathlib.Data.Fintype.Powerset
import MathlibExt.Probability.BinomialPoissonLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Basins of absorbing labels in a uniform random mapping

Fix a nonempty target set $R$ of size $r$ in a uniform endofunction on $n$ labels.
A label is in the basin if some forward iterate belongs to $R$. The targets are
included at time zero; we do not condition the sampled function to fix them.

For a specified basin $S$ of size $t$, the map is encoded without loss by a
forest on $S$ rooted at $R$, the original images of the $r$ targets (anywhere), and
an unrestricted map on the complement. These coordinates are conditionally uniform
and independent. Counting the choices of $S$ gives the exact basin-size law, including
the probability $r/n$ of complete absorption. To count forests, first count maps reaching
all their targets. Releasing a single target loses a fraction $1/r$ of those maps,
by symmetry of the first target reached from its freely chosen outgoing image.

For fixed $r$, the basin size has the limiting point masses of the total progeny of
$r$ Poisson(1) Galton–Watson trees. This uses the exact binomial-coefficient law,
not an independence assumption about the finite map. When $r/n$ tends to $0<p<1$,
the *missed* size instead has an integer-valued limit: its mass at $q$ is
$p\exp(-(1-p)q)((1-p)q)^q/q!$. To control its mean, mark one missed vertex and follow
its distinct forward labels until the first repeat. Counting these traces gives a
convergent series with a geometric bound and limiting mean $(1-p)/p^2$. Tightness
then turns pointwise convergence of the masses into a normalized law.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*, Cambridge University Press,
2015, [DOI](https://doi.org/10.1017/CBO9781316339831), [§21.2, Lemma 21.4, printed pp.
482–483](https://www.math.cmu.edu/~af1p/Book.pdf#page=492) (not read; unverified), for the uniform
endofunction and the fixed-root forest count, and [§21.2, Theorem 21.10, printed pp.
487–488](https://www.math.cmu.edu/~af1p/Book.pdf#page=497) (not read; unverified), whose (21.4) for
target weights specializes, for $t>r$ and uniform weights, to the exact basin-size law; the section,
theorem, equation and page numbers are not verified against this edition. At $t=r$ the probability
used here is $(1-r/n)^{n-r}$. The conditional law, the two limiting regimes and the mean formula are
derived here. -/

noncomputable section
open Finset Equiv Function Filter Topology MeasureTheory
namespace MathlibExt.Probability.RandomMappingAbsorbingBasins

open scoped Classical in
/-- **Basin of the target labels.** A vertex is captured on its first visit to the
set. Time zero counts; the targets' original outgoing arcs need not be loops.

Source: the uniform endofunction model is Frieze–Karoński, *Introduction to Random Graphs*,
Cambridge University Press, 2015, [§21.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=492) (not
read; unverified); the basin law is derived here. -/
public def basin {V} [Fintype V] (R : Finset V) (f : V → V) :=
  univ.filter (fun x ↦ ∃ k : ℕ, f^[k] x ∈ R)

private inductive Route {V : Type*} (R : Finset V) (f : V → V) : V → V → Prop where
  | stop {v} : v ∈ R → Route R f v v
  | step {v z} : v ∉ R → Route R f (f v) z → Route R f v z

private lemma terminal {V R f} {x z : V} (h : Route R f x z) : z ∈ R := by
  induction h with
  | stop hx =>
    exact hx
  | step _ _ ih =>
    exact ih

private lemma unique_end {V R f} {x z w : V} (a : Route R f x z) (b : Route R f x w) : z = w := by
  induction a with
  | stop h =>
    cases b with
    | stop =>
      rfl
    | step t =>
      contradiction
  | step h _ ih =>
    cases b with
         | stop t =>
           contradiction
         | step _ s =>
           exact ih s

private lemma mem_basin {V} [Fintype V] (R : Finset V) (f : V → V) (x : V) :
    x ∈ basin R f ↔ ∃ z, Route R f x z := by
  classical
  simp only [basin, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨k, h⟩
    induction k generalizing x with
    | zero =>
      exact ⟨x, .stop h⟩
    | succ k ih =>
      by_cases b : x ∈ R
      · exact ⟨x, .stop b⟩
      · obtain ⟨z, hz⟩ := ih (f x) (by simpa only [iterate_succ_apply] using h)
        exact ⟨z, .step b hz⟩
  · rintro ⟨z, h⟩
    induction h with
    | stop h =>
      exact ⟨0, h⟩
    | step _ _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, by simpa only [iterate_succ_apply] using hk⟩

private abbrev All {V} (R : Finset V) (f : V → V) := ∀ x, ∃ z, Route R f x z

private lemma route_map {V W} {R : Finset V} {S : Finset W} {f g} (e : V → W) (pres : ∀ x, e x ∈ S ↔
    x ∈ R) (comm : ∀ x, x ∉ R → e (f x) = g (e x)) {x z} (path :
    Route R f x z) : Route S g (e x) (e z) := by
  induction path with
  | stop h =>
    exact .stop ((pres _).mpr h)
  | step h _ ih =>
    exact .step (mt (pres _).mp h) (comm _ h ▸ ih)

private lemma route_iter {V R f} {x z : V} (p : Route R f x z) : ∃ k : ℕ, f^[k] x ∈ R := by
  induction p with
  | stop h =>
    exact ⟨0, h⟩
  | step _ _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, by simpa only [iterate_succ_apply] using hk⟩

private lemma change_targets {V} [DecidableEq V] (R : Finset V) (a : V) (fresh : a ∉ R) (f : V →
    V) : All R f ↔ All (insert a R) f ∧ ¬ Route (insert a R) f (f a) a := by
  classical
  let S := insert a R
  have trunc {x z} (p : Route R f x z) : ∃ w, Route S f x w := by
    induction p with
    | stop h =>
      exact ⟨_, .stop (mem_insert_of_mem h)⟩
    | @step v z hn _ ih =>
      by_cases e : v = a
      · subst v
        exact ⟨_, .stop (mem_insert_self ..)⟩
      · obtain ⟨w, hw⟩ := ih
        exact ⟨w, .step (by simp [S, e, hn]) hw⟩
  constructor
  · intro all
    refine ⟨fun x ↦ (all x).elim (fun _ p ↦ trunc p), ?_⟩
    intro loop
    have hits (y : V) : ∃ k : ℕ, f^[k] y ∈ R := route_iter (all y).choose_spec
    let D (y : V) := Nat.find (hits y)
    have drop (y) (hy : y ∉ R) : D (f y) < D y := by
      have spec : f^[D y] y ∈ R := Nat.find_spec (hits y)
      cases e : D y with
      | zero =>
        rw [e] at spec
        exact (hy spec).elim
      | succ t =>
        rw [e, iterate_succ_apply] at spec
        exact Nat.lt_succ_of_le (Nat.find_min' _ spec)
    have decrease {v t} (w : Route S f v t) : D t ≤ D v := by
      induction w with
      | stop =>
        rfl
      | step h _ ih =>
        exact ih.trans (drop _ (fun hy ↦ h (mem_insert_of_mem hy))).le
    exact (not_le_of_gt (drop a fresh)) (decrease loop)
  · rintro ⟨all, good⟩
    obtain ⟨t, pt⟩ := all (f a)
    have lift {x y} (p : Route S f x y) (endOK : y ≠ a) : Route R f x y := by
      induction p with
      | stop h =>
        exact .stop ((mem_insert.mp h).resolve_left endOK)
      | step h _ ih =>
        exact .step (fun hy ↦ h (mem_insert_of_mem hy)) (ih endOK)
    have fromA := Route.step fresh (lift pt (fun eq ↦ good (eq ▸ pt)))
    have extend {x y} (q : Route S f x y) : ∃ z, Route R f x z := by
      induction q with
      | @stop y h =>
        rcases mem_insert.mp h with e | e
        · subst y
          exact ⟨t, fromA⟩
        · exact ⟨y, .stop e⟩
      | step h _ ih =>
        obtain ⟨z, hz⟩ := ih
        exact ⟨z, .step (fun hy ↦ h (mem_insert_of_mem hy)) hz⟩
    exact fun v ↦ extend (all v).choose_spec

open scoped Classical in
private def counts {V} [Fintype V] [DecidableEq V] (R : Finset V) :=
    (univ.filter (fun f : V → V ↦ All R f)).card
-- Swap two possible first targets, transporting the forest while keeping the
-- domain index of the distinguished outgoing target edge fixed.

private lemma count_step {V} [Fintype V] [DecidableEq V] (R : Finset V) (a : V) (fresh : a ∉ R) :
    counts R * (R.card + 1) = counts (insert a R) * R.card := by
  classical
  let S := insert a R
  have ha : a ∈ S := mem_insert_self ..
  let dest (f : V → V) := if h : All S f then (h (f a)).choose else a
  have endp (f : V → V) (h : All S f) : Route S f (f a) (dest f) := by
    simpa only [dest, dite_eq_left h] using (h (f a)).choose_spec
  let U := univ.filter (fun f : V → V ↦ All S f)
  let B (j : V) := (U.filter (fun f ↦ dest f = j)).card
  have same (j : V) (hj : j ∈ S) : B a = B j := by
    let e := Equiv.swap a j
    have pres (x) : e x ∈ S ↔ x ∈ S := by
      by_cases b : x = a <;> by_cases c : x = j <;> simp [e, Equiv.swap_apply_def, b, c, hj, ha]
    let F (f : V → V) (x : V) := if x ∈ S then e (f x) else e (f (e x))
    have inv : Involutive F := by
      intro f
      funext x
      by_cases h : x ∈ S <;> simp [F, h, pres, e]
    have rm (f : V → V) {x z} (p : Route S f x z) : Route S (F f) (e x) (e z) :=
        route_map e pres (fun v hv ↦ by simp [F, pres, hv, e]) p
    have fw (f : V → V) (h : All S f) : All S (F f) := by
      intro y
      obtain ⟨x, rfl⟩ := e.surjective y
      exact ⟨_, rm f (h x).choose_spec⟩
    have all (f : V → V) : All S (F f) ↔ All S f := ⟨fun h ↦ inv f ▸ fw (F f) h, fw f⟩
    have endF (f : V → V) (h : All S f) : dest (F f) = e (dest f) := by
      apply unique_end (endp _ (fw f h))
      have he := rm f (endp f h)
      simpa [F, ha] using he
    unfold B U
    rw [filter_filter, filter_filter, card_filter, card_filter, ← Equiv.sum_comp (inv.toPerm F)
      (fun f ↦ if All S f ∧ dest f = j then 1 else 0)]
    apply sum_congr rfl
    intro f _
    change _ = (if All S (F f) ∧ dest (F f) = j then 1 else 0)
    by_cases h : All S f
    · have cmp := e.injective.eq_iff (a := dest f) (b := a)
      rw [show e a = j from Equiv.swap_apply_left .., ← endF f h] at cmp
      split_ifs <;> tauto
    · simp only [h, mt (all f).mp h, false_and, ite_false]
  have sum : (∑ j ∈ S, B j) = counts S := by
    unfold B
    rw [sum_card_fiberwise_eq_card_filter]
    have eq : U.filter (fun f ↦ dest f ∈ S) = U :=
        filter_eq_self.mpr (fun f hf ↦ terminal (endp f (mem_filter.mp hf).2))
    rw [eq]
    rfl
  rw [sum_congr rfl (g := fun _ ↦ B a) (fun j hj ↦ (same j hj).symm), sum_const,
    nsmul_eq_mul] at sum
  have sz : S.card = R.card + 1 := card_insert_of_notMem fresh
  rw [sz] at sum
  have eq : U.filter (fun f ↦ dest f ≠ a) = univ.filter (fun f : V → V ↦ All R f) := by
    ext f
    simp only [U, mem_filter, mem_univ, true_and, change_targets R a fresh]
    apply and_congr_right
    intro h
    exact not_congr ⟨fun e ↦ by have z := endp f h; simpa only [e] using z, fun p ↦
        unique_end (endp f h) p⟩
  have ct := card_filter_add_card_filter_not (s := U) (p := fun f ↦ dest f = a)
  rw [eq] at ct
  have cR : (univ.filter (fun f : V → V ↦ All R f)).card = counts R := rfl
  have cS : U.card = counts S := rfl
  rw [cR, cS] at ct
  change B a + counts R = counts S at ct
  nlinarith only [sum, ct, congrArg (·*(R.card + 1)) ct]

private lemma count_all {V} [Fintype V] [DecidableEq V] (R : Finset V) :
    counts R * Fintype.card V = R.card * (Fintype.card V) ^ (Fintype.card V) := by
  classical
  generalize eq : Fintype.card V - R.card = k
  induction k using Nat.strong_induction_on generalizing R with
  | ind k ih =>
    by_cases full : R = univ
    · subst R
      have yes (f : V → V) : All univ f := fun x ↦ ⟨x, .stop (mem_univ _)⟩
      unfold counts
      rw [filter_true_of_mem (fun f _ ↦ yes f), card_univ, card_univ, Fintype.card_fun, mul_comm]
    obtain ⟨a, ha⟩ : ∃ a, a ∉ R := by
      by_contra! h
      exact full (eq_univ_of_forall h)
    have sz := card_insert_of_notMem ha
    have le := card_le_univ (insert a R)
    rw [sz] at le
    have z := ih (Fintype.card V - (R.card + 1)) (by omega) (insert a R) (by rw [sz])
    rw [sz] at z
    have st := count_step R a ha
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < R.card + 1)
    calc
      _ = (counts R * (R.card + 1)) * Fintype.card V := by
        ring
      _ = (counts (insert a R) * Fintype.card V) * R.card := by
        rw [st]
        ring
      _ = _ := by
        rw [z]
        ring

private lemma pull {V W} {R : Finset V} {S : Finset W} {f g} (e : V → W) (pres : ∀ x, e x ∈ S ↔
    x ∈ R) (comm : ∀ x, x ∉ R → e (f x) = g (e x)) {v z} (p :
    Route S g v z) : ∀ x, e x = v → ∃ t, Route R f x t ∧ e t = z := by
  induction p with
  | stop h =>
    rintro x rfl
    exact ⟨x, .stop ((pres _).mp h), rfl⟩
  | step h _ ih =>
    rintro x rfl
    have out := mt (pres x).mpr h
    obtain ⟨t, q, eq⟩ := ih (f x) (comm x out)
    exact ⟨t, .step out q, eq⟩

private abbrev Forest {V} (R : Finset V) := {g : V → V // (∀ x ∈ R, g x = x) ∧ All R g}

private def freeze {V} [DecidableEq V] (R : Finset V) (f : V → V) :=
    fun x ↦ if x ∈ R then x else f x

private lemma modify {V} {R : Finset V} {f g : V → V} (eq : ∀ x, x ∉ R → f x = g x) :
    All R f → All R g := fun h x ↦ ⟨_, route_map id (fun _ ↦ Iff.rfl) eq (h x).choose_spec⟩

private def freezeEq {V} [DecidableEq V] (R : Finset V) :
    {f : V → V // All R f} ≃ Forest R × (R → V) where
  toFun f := (⟨freeze R f.val, fun x h ↦ by simp [freeze, h], modify (fun x h ↦ by simp [freeze,
      h]) f.2⟩, fun x ↦ f.val x)
  invFun z := ⟨fun x ↦ if h : x ∈ R then z.2 ⟨x, h⟩ else z.1.val x, modify (fun x h ↦
      by simp [h]) z.1.2.2⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    by_cases h : x ∈ R <;> simp [freeze, h]
  right_inv := by
    rintro ⟨g, b⟩
    apply Prod.ext
    · apply Subtype.ext
      funext x
      by_cases h : x ∈ R <;> simp [freeze, h, g.2.1]
    · funext x
      simp [x.2]

private lemma forest_law {V} [Fintype V] (R : Finset V) (pos : 0 < Fintype.card V) :
    (Nat.card (Forest R) : ℝ) * (Fintype.card V : ℝ) = (R.card : ℝ) * (Fintype.card V : ℝ) ^
    (Fintype.card V - R.card) := by
  classical
  have count : Nat.card {f : V → V // All R f} = counts R := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  rw [Nat.card_congr (freezeEq R), Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := V),
    Nat.card_eq_fintype_card (α := R), Fintype.card_coe] at count
  have z := count_all R
  rw [← count] at z
  have e : ((Nat.card (Forest R) : ℝ) * (Fintype.card V : ℝ) ^ R.card) * (Fintype.card V : ℝ) =
      (R.card : ℝ) * (Fintype.card V : ℝ) ^ (Fintype.card V) := by
    exact_mod_cast z
  have pow : (Fintype.card V : ℝ) ^ (Fintype.card V) = (Fintype.card V : ℝ) ^
      (Fintype.card V - R.card) * (Fintype.card V : ℝ) ^ R.card := by
    rw [← pow_add, Nat.sub_add_cancel (card_le_univ R)]
  apply (mul_left_inj' (pow_ne_zero R.card (Nat.cast_ne_zero.mpr pos.ne') :
      (Fintype.card V : ℝ) ^ R.card ≠ 0)).mp
  rw [pow] at e
  linear_combination e

private def onSet {V} [DecidableEq V] (R S : Finset V) := S.attach.filter (fun x ↦ x.val ∈ R)

private lemma mem_on {V} [DecidableEq V] (R S : Finset V) (x : S) : x ∈ onSet R S ↔ x.val ∈ R := by
  simp [onSet]

private lemma card_on {V} [DecidableEq V] {R S : Finset V} (sub : R ⊆ S) :
    (onSet R S).card = R.card := by
  apply card_bij (fun x _ ↦ x.val)
  · intro x h
    exact (mem_on ..).mp h
  · intro x _ y _
    exact Subtype.ext
  · intro y h
    exact ⟨⟨y, sub h⟩, (mem_on ..).mpr h, rfl⟩

private abbrev Code {V} [Fintype V] [DecidableEq V] (R S : Finset V) :=
    Forest (onSet R S) × (R → V) × ((Sᶜ : Finset V) → (Sᶜ : Finset V))

private def draw {V} [Fintype V] [DecidableEq V] {R S : Finset V} (z : Code R S) (x : V) := if h :
    x ∈ R then z.2.1 ⟨x, h⟩ else if i :
    x ∈ S then (z.1.val ⟨x, i⟩).val else (z.2.2 ⟨x, mem_compl.mpr i⟩).val

private lemma basin_draw {V} [Fintype V] [DecidableEq V] {R S : Finset V} (sub : R ⊆ S)
    (z : Code R S) : basin R (draw z) = S := by
  ext x
  rw [mem_basin]
  constructor
  · rintro ⟨t, h⟩
    induction h with
    | stop h =>
      exact sub h
    | @step v t hn _ ih =>
      by_contra hv
      have b := (z.2.2 ⟨v, mem_compl.mpr hv⟩).2
      exact (mem_compl.mp b) (by simpa [draw, hn, hv] using ih)
  · intro hx
    let v : S := ⟨x, hx⟩
    obtain ⟨t, h⟩ := z.1.2.2 v
    exact ⟨_, route_map Subtype.val (fun i ↦ (mem_on R S i).symm) (fun i hi ↦ by simp [draw, i.2,
        mt (mem_on ..).mpr hi]) h⟩

private lemma root_subset {V} [Fintype V] (R : Finset V) (f : V → V) : R ⊆ basin R f :=
    fun x h ↦ (mem_basin ..).mpr ⟨x, .stop h⟩

private lemma forward {V} [Fintype V] {R : Finset V} (f : V → V) (x : V) (h : x ∉ R) :
    f x ∈ basin R f ↔ x ∈ basin R f := by
  rw [mem_basin, mem_basin]
  constructor
  · rintro ⟨t, q⟩
    exact ⟨t, .step h q⟩
  · rintro ⟨t, q⟩
    cases q with
    | stop e =>
      contradiction
    | step _ e =>
      exact ⟨t, e⟩
-- Read a map with a specified basin into the three independent coordinates.

private def split {V} [Fintype V] [DecidableEq V] {R S : Finset V} (sub : R ⊆ S) (f : {f : V → V //
    basin R f = S}) : Code R S := by
  have cl (x) (hx : x ∉ R) : f.val x ∈ S ↔ x ∈ S := by
    simpa only [f.2] using forward f.val x hx
  let g (x : S) : S := if h : x.val ∈ R then x else ⟨f.val x, (cl x h).mpr x.2⟩
  have comm (x : S) (h : x ∉ onSet R S) : (g x).val = f.val x := by
    simp [g, mt (mem_on ..).mpr h]
  have all (x : S) : ∃ z, Route (onSet R S) g x z := by
    have b := (mem_basin R f.val x).mp (by rw [f.2]; exact x.2)
    obtain ⟨z, h⟩ := b
    obtain ⟨t, q, _⟩ := pull Subtype.val (fun x ↦ (mem_on ..).symm) comm h x rfl
    exact ⟨t, q⟩
  exact (⟨g, fun x h ↦ by simp [g, (mem_on ..).mp h], all⟩, fun x ↦ f.val x, fun x ↦ ⟨f.val x,
      mem_compl.mpr (mt (cl x (fun h ↦ (mem_compl.mp x.2) (sub h))).mp (mem_compl.mp x.2))⟩)

private def splitEquiv {V} [Fintype V] [DecidableEq V] {R S : Finset V} (sub : R ⊆ S) :
    {f : V → V // basin R f = S} ≃ Code R S where
  toFun := split sub
  invFun z := ⟨draw z, basin_draw sub z⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    by_cases h : x ∈ R <;> by_cases c : x ∈ S <;> simp [draw, split, h, c]
  right_inv := by
    rintro ⟨g, b, c⟩
    apply Prod.ext
    · apply Subtype.ext
      funext x
      apply Subtype.ext
      by_cases h : x.val ∈ R
      · simpa [split, draw, h] using (g.2.1 x ((mem_on ..).mpr h)).symm
      · simp [split, draw, h]
    · apply Prod.ext
      · funext x
        simp [split, draw]
      · funext x
        apply Subtype.ext
        have h : x.val ∉ S := mem_compl.mp x.2
        have b : x.val ∉ R := fun w ↦ h (sub w)
        simp [split, draw, h, b]

/-- **Uniform finite law.** Count a predicate on the specified sample space and divide
by its size. In particular a uniform endofunction on $n$ labels has weight $n^{-n}$.

Source: the mapping model is Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University
Press, 2015, [§21.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=492) (not read; unverified). -/
public def uniform {V : Type*} [Finite V] (P : V → Prop) :=
  (Nat.card {v : V // P v} : ℝ) / (@Fintype.card V (Fintype.ofFinite V) : ℝ)

private lemma uniform_card {V : Type*} [Finite V] (P : V → Prop) :
    uniform P = (Nat.card {v : V // P v} : ℝ) / (Nat.card V : ℝ) := by
  let _ := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card (α := V)]
  rfl

private lemma card_map {V} [Fintype V] :
    Nat.card (V → V) = (Fintype.card V) ^ (Fintype.card V) := by
  rw [Nat.card_fun, Nat.card_eq_fintype_card]

private lemma pr_sum {V} [Fintype V] (P : V → Prop) [DecidablePred P] :
    uniform P = (∑ v, if P v then 1 else 0) / (Fintype.card V : ℝ) := by
  classical
  simp only [uniform_card]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

private lemma eq_pr {V} [Finite V] {P Q : V → Prop} (h : ∀ x, P x ↔ Q x) :
    uniform P = uniform Q := by
  congr 1
  exact funext (fun x ↦ propext (h x))

private lemma spec {V} [Fintype V] {R S : Finset V} (sub : R ⊆ S) (hs : S.Nonempty) :
    uniform (fun f : V → V ↦ basin R f = S) = (R.card : ℝ) / S.card * ((S.card : ℝ) /
    (Fintype.card V : ℝ)) ^ (S.card - R.card) * (((Fintype.card V - S.card : ℕ) : ℝ) /
    (Fintype.card V : ℝ)) ^ (Fintype.card V - S.card) := by
  classical
  let n := Fintype.card V
  let t := S.card
  let r := R.card
  let q := n - t
  have sr : r ≤ t := card_le_card sub
  have tn : t ≤ n := card_le_univ S
  have ht : (0 : ℝ) < t := by
    exact_mod_cast card_pos.mpr hs
  have hn : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le (card_pos.mpr hs) tn)
  have f := forest_law (onSet R S) (by simpa using card_pos.mpr hs)
  rw [Fintype.card_coe, card_on sub] at f
  have c := Nat.card_congr (splitEquiv sub)
  change _ = Nat.card (Forest (onSet R S) × (R → V) × ((Sᶜ : Finset V) → (Sᶜ : Finset V))) at c
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := V),
    Nat.card_eq_fintype_card (α := R), Nat.card_eq_fintype_card (α := ↥(Sᶜ : Finset V)),
    Fintype.card_coe, card_compl] at c
  simp only [uniform_card]
  rw [card_map, c]
  push_cast
  change _ / (n : ℝ) ^ n = (r : ℝ) / t * ((t : ℝ) / n) ^ (t - r) * ((q : ℝ) / n) ^ q
  have ff : (Nat.card (Forest (onSet R S)) : ℝ) * t = (r : ℝ) * (t : ℝ) ^ (t - r) := f
  have power : (n : ℝ) ^ n = (n : ℝ) ^ r * ((n : ℝ) ^ (t - r) * (n : ℝ) ^ q) := by
    rw [← pow_add, ← pow_add]
    congr 1
    dsimp only [q]
    omega
  rw [power, div_pow, div_pow]
  change (Nat.card (Forest (onSet R S)) : ℝ) * ((n : ℝ) ^ r * (q : ℝ) ^ q) / _ = _
  field_simp
  linear_combination ff

private lemma add_sets {V} [Fintype V] [DecidableEq V] (R : Finset V) (k : ℕ) (P : Finset V →
    ℝ) (h : ∀ S ∈ (Rᶜ : Finset _).powersetCard k, uniform (fun f : V → V ↦ basin R f = R∪S) =
    P S) : uniform (fun f : V → V ↦ (basin R f).card = R.card + k) = ∑ S ∈ (Rᶜ :
    Finset _).powersetCard k, P S := by
  classical
  let T := (Rᶜ : Finset _).powersetCard k
  rw [← sum_congr rfl h]
  simp_rw [pr_sum]
  rw [← sum_div, sum_comm]
  congr 1
  apply sum_congr rfl
  intro f _
  let B := basin R f
  have sub : R ⊆ B := root_subset ..
  have bij (S : Finset V) (hs : S ∈ T) : B = R∪S ↔ S = B \ R := by
    have no := (mem_powersetCard.mp hs).1
    constructor
    · intro e
      rw [e]
      ext x
      by_cases h : x ∈ R
      · have q : x ∉ S := fun hx ↦ (mem_compl.mp (no hx)) h
        simp [q, h]
      · simp [h]
    · rintro rfl
      exact (union_sdiff_of_subset sub).symm
  have row (S : Finset V) (hs : S ∈ T) :
      (if basin R f = R∪S then (1 : ℝ) else 0) = (if S = B \ R then 1 else 0) := by
    split_ifs <;> first | rfl | (have z := bij S hs; tauto)
  rw [sum_congr rfl row]
  have inside : B \ R ⊆ Rᶜ := fun x hx ↦ mem_compl.mpr (mem_sdiff.mp hx).2
  have sz := card_sdiff_of_subset sub
  by_cases e : B.card = R.card + k
  · have hk : (B \ R).card = k := by
      omega
    simp [e, show B \ R ∈ T from mem_powersetCard.mpr ⟨inside, hk⟩, ← show B = basin R f from rfl,
      T]
  · have hk : (B \ R).card ≠ k := by
      have l := card_le_card sub
      omega
    simp [e, ← show B = basin R f from rfl, T, mem_powersetCard, inside, hk]

/-- **Exact basin-size law.** Choose the extra $t-r$ captured labels. The non-targets
on this side feed a forest with the given roots; missed labels map among themselves.

Source: Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University Press, 2015, [§21.2,
Theorem 21.10, (21.4), printed pp. 487–488](https://www.math.cmu.edu/~af1p/Book.pdf#page=497) (not
read; unverified), specialized to uniform weights for $t>r$; at $t=r$ the probability is
$(1-r/n)^{n-r}$. The proof here uses the rooted-forest count of [Lemma
21.4](https://www.math.cmu.edu/~af1p/Book.pdf#page=492) (not read; unverified). -/
public theorem size_law {n t : ℕ} (R : Finset (Fin n)) (hr : R.Nonempty) (lo : R.card ≤ t) :
    uniform (fun f : Fin n → Fin n ↦ (basin R f).card = t) =
      (R.card : ℝ) / t * ((n - R.card).choose (t - R.card) : ℝ) *
        ((t : ℝ) / n) ^ (t - R.card) * (((n - t : ℕ) : ℝ) / n) ^ (n - t) := by
  classical
  let k := t - R.card
  let mass := (R.card : ℝ) / t * ((t : ℝ) / n) ^ k * (((n - t : ℕ) : ℝ) / n) ^ (n - t)
  have eq : R.card + k = t := by
    dsimp [k]
    omega
  have row (S : Finset (Fin n)) (hs : S ∈ (Rᶜ : Finset _).powersetCard k) :
      uniform (fun f : Fin n → Fin n ↦ basin R f = R∪S) = mass := by
    have z := spec (R := R) (S := R∪S) subset_union_left (hr.mono subset_union_left)
    have dis : Disjoint R S := Finset.disjoint_left.mpr (fun x hx hsx ↦
        (mem_compl.mp ((mem_powersetCard.mp hs).1 hsx)) hx)
    have sz : (R∪S).card = t := by
      rw [card_union_of_disjoint dis, (mem_powersetCard.mp hs).2, eq]
    simpa only [sz, Fintype.card_fin] using z
  have e := add_sets R k (fun _ ↦ mass) row
  rw [eq, sum_const, nsmul_eq_mul, card_powersetCard, card_compl, Fintype.card_fin] at e
  rw [e]
  dsimp [k, mass]
  ring

/-- **Uncaptured population.** These vertices never hit the target set. A missed
vertex may feed an unmarked cycle without itself being periodic.

Source: derived here for Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University
Press, 2015, [§21.2 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=492) (not read; unverified).
-/
@[expose] public def missed {V} [Fintype V] (R : Finset V) (f : V → V) :=
  Fintype.card V - (basin R f).card

private lemma missed_eq {n q} (R : Finset (Fin n)) (qn : q ≤ n) :
    uniform (fun f : Fin n → Fin n ↦ missed R f = q) = uniform (fun f : Fin n → Fin n ↦
    (basin R f).card = n - q) := by
  apply eq_pr
  intro f
  have le : (basin R f).card ≤ n := by
    simpa using card_le_univ (basin R f)
  simp only [missed, Fintype.card_fin]
  omega

private lemma miss_law {n q} (R : Finset (Fin n)) (hr : R.Nonempty) (fit : q ≤ n - R.card) :
    uniform (fun f : Fin n → Fin n ↦ missed R f = q) = (R.card : ℝ) / ((n - q : ℕ) : ℝ) *
    ((n - R.card).choose q : ℝ) * ((q : ℝ) / n) ^ q * (((n - q : ℕ) : ℝ) /
    n) ^ (n - R.card - q) := by
  have rn : R.card ≤ n := by
    simpa using card_le_univ R
  rw [missed_eq R (by omega), size_law R hr (by omega), show n - (n - q) = q by omega,
    show n - q - R.card = n - R.card - q by omega, Nat.choose_symm fit]
  ring

/-- **Complete absorption.** The probability that every label reaches a target is
exactly the target density. Target images themselves are unrestricted.

Source: an application of Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University
Press, 2015, [§21.2, Lemma 21.4](https://www.math.cmu.edu/~af1p/Book.pdf#page=492) (not read;
unverified). -/
public theorem complete_absorption {n} (R : Finset (Fin n)) (hr : R.Nonempty) :
    uniform (fun f : Fin n → Fin n ↦ missed R f = 0) = (R.card : ℝ) / n := by
  have hn : 0 < n := lt_of_lt_of_le (card_pos.mpr hr) (by simpa using card_le_univ R)
  simpa [hn.ne'] using miss_law (q := 0) R hr (by omega)

private def bin (M j : ℕ) (x : ℝ) := (M.choose j : ℝ) * x ^ j * (1 - x) ^ (M - j)

private lemma poisson_est {M : ℕ → ℕ} {a : ℝ} (ha : 0 ≤ a) (ratio : Tendsto (fun n ↦ (M n : ℝ) /
    n) atTop (𝓝 a)) (x j : ℕ) : Tendsto (fun n : ℕ ↦ bin (M n) j ((x : ℝ) / n)) atTop (𝓝 (Real.exp
    (-(a * x)) * (a * x) ^ j / j.factorial)) := by
  let p (n : ℕ) : Set.Icc (0 : ℝ) 1 :=
      ⟨min 1 ((x : ℝ) / n), le_min zero_le_one (by positivity), min_le_left ..⟩
  have peq : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = (x : ℝ) / n := by
    filter_upwards [eventually_ge_atTop x, eventually_gt_atTop 0] with n hx hn
    exact min_eq_right ((div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hx))
  have zero := tendsto_const_div_atTop_nhds_zero_nat (x : ℝ)
  have p0 : Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0) := zero.congr' (peq.mono (fun _ h ↦ h.symm))
  have rate := ratio.mul_const (x : ℝ)
  let lam : NNReal := ⟨a * x, mul_nonneg ha (Nat.cast_nonneg _)⟩
  have prod : Tendsto (fun n ↦ (M n : ℝ) * (p n : ℝ)) atTop (𝓝 (lam : ℝ)) := by
    apply rate.congr'
    filter_upwards [peq] with n hn
    rw [hn]
    ring
  have z := ProbabilityTheory.tendsto_binomial_real_singleton_poisson (r := lam) p0 prod j
  rw [ProbabilityTheory.poissonMeasure_real_singleton] at z
  apply z.congr'
  filter_upwards [peq] with n hn
  rw [ProbabilityTheory.binomial_real_singleton, hn]
  rfl

/-- **Fixed-target Borel–Tanner limit.** Keeping $r$ targets, the mass at each
$t\ge r$ tends to the Poisson(1) total-progeny mass for $r$ ancestors. This is a
limit of finite basin probabilities, not an assumption of independent offspring.

Source: the limit is derived here from the exact basin law for the mapping model of Frieze–Karoński,
*Introduction to Random Graphs*, Cambridge University Press, 2015,
[§21.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=492) (not read; unverified). -/
public theorem fixed_targets {r t : ℕ} (r0 : 0 < r) (rt : r ≤ t) (R : (n : ℕ) → Finset (Fin n))
    (hr : ∀ᶠ n in atTop, (R n).card = r) :
    Tendsto (fun n ↦ uniform (fun f : Fin n → Fin n ↦ (basin (R n) f).card = t)) atTop
      (𝓝 ((r : ℝ) / t * (Real.exp (-(t : ℝ)) * (t : ℝ) ^ (t - r) / (t - r).factorial))) := by
  have den : Tendsto (fun n : ℕ ↦ ((n - r : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat
        (r : ℝ))
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop r, eventually_gt_atTop 0] with n hn hp
    rw [Nat.cast_sub hn]
    field_simp
  have z := (poisson_est zero_le_one den t (t - r)).const_mul ((r : ℝ) / t)
  simp only [one_mul] at z
  apply z.congr'
  filter_upwards [hr, eventually_ge_atTop t, eventually_gt_atTop 0] with n e hi hn
  have ne := card_pos.mp (by omega : 0 < (R n).card)
  rw [size_law _ ne (by omega), e]
  unfold bin
  rw [show n - r - (t - r) = n - t by omega, Nat.cast_sub hi]
  have nz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have b : 1 - (t : ℝ) / n = ((n : ℝ) - t) / n := by
    field_simp
  rw [b]
  ring

/-- **Identification with Poisson total progeny.** The limiting mass agrees with
the first-hitting weight of the exploration walk, rather than merely sharing a
formula with the single-ancestor Borel distribution.

Source: the walk identity is the Galton–Watson `TotalProgeny` result. Its connection to the model of
Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University Press, 2015,
[§21.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=492) (not read; unverified) is derived here. -/
public theorem progeny_limit {r t : ℕ} (r0 : 0 < r) (rt : r ≤ t) (R : (n : ℕ) → Finset (Fin n))
    (hr : ∀ᶠ n in atTop, (R n).card = r) :
    Tendsto (fun n ↦ uniform (fun f : Fin n → Fin n ↦ (basin (R n) f).card = t)) atTop
      (𝓝 (MathlibExt.Probability.GaltonWatson.hittingWeight
        (fun j ↦ (ProbabilityTheory.poissonMeasure 1).real {j}) r t)) := by
  have eq := MathlibExt.Probability.GaltonWatson.natCast_mul_hittingWeight_poisson 1 rt
  norm_num only [NNReal.coe_one, one_mul] at eq
  convert fixed_targets r0 rt R hr using 2
  have h : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp at eq ⊢
  linear_combination eq

private lemma density_data {R : (n : ℕ) → Finset (Fin n)} {p : ℝ} (hp : 0 < p) (p1 : p < 1)
    (dens : Tendsto (fun n ↦ ((R n).card : ℝ) / n) atTop (𝓝 p)) :
    Tendsto (fun n ↦ ((n - (R n).card : ℕ) : ℝ) / n) atTop (𝓝 (1 - p)) ∧ Tendsto (fun n ↦
    n - (R n).card) atTop atTop ∧ ∀ᶠ n in atTop, (R n).Nonempty := by
  have nr (n) : (R n).card ≤ n := by
    simpa using card_le_univ (R n)
  have den : Tendsto (fun n ↦ ((n - (R n).card : ℕ) : ℝ) / n) atTop (𝓝 (1 - p)) := by
    apply ((tendsto_const_nhds (x := (1 : ℝ))).sub dens).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Nat.cast_sub (nr n)]
    field_simp
  have inf := den.pos_mul_atTop (by linarith : 0 < 1 - p) (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨den, tendsto_atTop.mpr (fun l ↦ ?_), ?_⟩
  · filter_upwards [inf.eventually_ge_atTop (l : ℝ), eventually_gt_atTop 0] with n h hn
    change _ / _ * (n : ℝ) ≥ _ at h
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')] at h
    exact_mod_cast h
  · filter_upwards [dens.eventually_const_lt hp] with n h
    apply card_pos.mp
    by_contra! z
    rw [Nat.le_zero.mp z, Nat.cast_zero, zero_div] at h
    exact (lt_irrefl _ h)

/-- **Positive-density missed-size law.** When target density tends to $p$ strictly
between zero and one, the missed set stays on the integer scale. At zero the mass
is $p$, with the convention $0^0=1$.

Source: derived here from Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University
Press, 2015, [§21.2 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=492) (not read; unverified)
and forest count. -/
public theorem dense_targets {R : (n : ℕ) → Finset (Fin n)} {p : ℝ} (hp : 0 < p) (p1 : p < 1)
    (dens : Tendsto (fun n ↦ ((R n).card : ℝ) / n) atTop (𝓝 p)) (q : ℕ) :
    Tendsto (fun n ↦ uniform (fun f : Fin n → Fin n ↦ missed (R n) f = q)) atTop
      (𝓝 (p * Real.exp (-((1 - p) * q)) * ((1 - p) * q) ^ q / q.factorial)) := by
  obtain ⟨den, inf, ne⟩ := density_data hp p1 dens
  have z := poisson_est (by linarith : 0 ≤ 1 - p) den q q
  have nn : Tendsto (fun n : ℕ ↦ 1 - (q : ℝ) / n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat
        (q : ℝ))
  have h := (dens.div nn one_ne_zero).mul z
  rw [div_one, ← mul_div_assoc, ← mul_assoc] at h
  apply h.congr'
  filter_upwards [inf.eventually_ge_atTop q, ne, eventually_gt_atTop q] with n fit non hn
  rw [miss_law _ non fit, Nat.cast_sub hn.le]
  unfold bin
  have nn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have a : 1 - (q : ℝ) / n = ((n : ℝ) - q) / n := by
    field_simp
  dsimp only [Pi.div_apply]
  rw [a]
  field_simp

/-- **Parent maps of the captured forest.** These maps live on the specified basin,
fix every target there, and eventually take every vertex to a target.

Source: Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University Press, 2015, [§21.2,
Lemma 21.4](https://www.math.cmu.edu/~af1p/Book.pdf#page=492) (not read; unverified) counts
precisely these fixed-root forests. -/
public abbrev BasinForest {V} (R S : Finset V) :=
    {g : S → S // (∀ x : S, x.val ∈ R → g x = x) ∧ ∀ x : S, ∃ k : ℕ, (g^[k] x).val ∈ R}

private def forestEq {V} [DecidableEq V] (R S : Finset V) :
    Forest (onSet R S) ≃ BasinForest R S := Equiv.subtypeEquivRight (fun g ↦ by
  constructor
  · rintro ⟨fix, all⟩
    refine ⟨fun x h ↦ fix x ((mem_on ..).mpr h), fun x ↦ ?_⟩
    obtain ⟨k, h⟩ := route_iter (all x).choose_spec
    exact ⟨k, (mem_on ..).mp h⟩
  · rintro ⟨fix, all⟩
    refine ⟨fun x h ↦ fix x ((mem_on ..).mp h), fun x ↦ ?_⟩
    apply (mem_basin ..).mp
    obtain ⟨k, h⟩ := all x
    classical exact mem_filter.mpr ⟨mem_univ _, ⟨k, (mem_on ..).mpr h⟩⟩)

/-- **Coordinates on a specified basin.** Record the forest with target images
frozen, the original target images in the entire label set, and the endofunction
on all missed labels. Every triple is possible exactly once.

Source: Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University Press, 2015, [proof
of Theorem 21.10, (21.5), printed p. 488](https://www.math.cmu.edu/~af1p/Book.pdf#page=498) (not
read; unverified), splits the same event into interior and exterior factors; this explicit bijection
is derived here. -/
public def coordinates {V} [Fintype V] [DecidableEq V] {R S : Finset V} (sub : R ⊆ S) :
    {f : V → V // basin R f = S} ≃
      BasinForest R S × (R → V) × ((Sᶜ : Finset V) → (Sᶜ : Finset V)) :=
  (splitEquiv sub).trans ((forestEq R S).prodCongr (Equiv.refl _))

/-- **The three restrictions are the original images.** Inside the basin only
outgoing edges from targets are replaced by loops in the forest. The second
coordinate remembers even target images outside the basin.

Source: derived here for Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University
Press, 2015, [§21.2 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=492) (not read; unverified).
-/
public theorem coordinate_values {V} [Fintype V] [DecidableEq V] {R S : Finset V} (sub : R ⊆ S)
    (f : {f : V → V // basin R f = S}) :
    (∀ x : S, ((coordinates sub f).1.val x).val = if x.val ∈ R then x.val else f.val x) ∧
      (∀ x : R, (coordinates sub f).2.1 x = f.val x) ∧
      ∀ x : (Sᶜ : Finset V), ((coordinates sub f).2.2 x).val = f.val x := by
  refine ⟨fun x ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  by_cases h : x.val ∈ R <;> simp [coordinates, splitEquiv, split, forestEq, h]

private lemma uniform_equiv {A B : Type*} [Finite A] [Finite B] (e : A ≃ B) (P : B → Prop) :
    uniform (fun x ↦ P (e x)) = uniform P := by
  simp only [uniform_card]
  rw [Nat.card_congr e, Nat.card_congr (e.subtypeEquiv (fun _ ↦ Iff.rfl))]

private lemma uniform_prod {A B : Type*} [Finite A] [Finite B] (P : A → Prop) (Q : B → Prop) :
    uniform (fun z : A × B ↦ P z.1 ∧ Q z.2) = uniform P * uniform Q := by
  let e : {z : A × B // P z.1 ∧ Q z.2} ≃ {a : A // P a} × {b : B // Q b} :=
      ⟨fun z ↦ (⟨_, z.2.1⟩, ⟨_, z.2.2⟩), fun z ↦ ⟨(_, _), z.1.2, z.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  simp only [uniform_card]
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod]
  push_cast
  ring

/-- **Conditional independence on a specified basin.** Under the uniform law on
maps with this basin, the forest, free target images and missed endofunction are
independent and uniform on their respective spaces. Predicates on all three are arbitrary.

Source: derived here from the basin decomposition, not a conditional-law claim of Frieze–Karoński,
*Introduction to Random Graphs*, Cambridge University Press, 2015,
[§21.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=492) (not read; unverified). -/
public theorem conditional_law {V} [Fintype V] [DecidableEq V] {R S : Finset V} (sub : R ⊆ S)
    (P : BasinForest R S → Prop) (Q : (R → V) → Prop)
    (H : ((Sᶜ : Finset V) → (Sᶜ : Finset V)) → Prop) :
    uniform (fun f : {f : V → V // basin R f = S} ↦
      let z := coordinates sub f
      P z.1 ∧ Q z.2.1 ∧ H z.2.2) = uniform P * (uniform Q * uniform H) := by
  apply (uniform_equiv (coordinates sub) (fun z ↦ P z.1 ∧ Q z.2.1 ∧ H z.2.2)).trans
  apply (uniform_prod P (fun z : (R → V) × ((Sᶜ : Finset V) → (Sᶜ : Finset V)) ↦ Q z.1 ∧
      H z.2)).trans
  rw [uniform_prod Q H]

private abbrev V (n : ℕ) := Fin n

private abbrev Env {n} (R : Finset (V n)) (k : ℕ) := Fin (k + 1) ↪ (Rᶜ : Finset (V n))

private def lab {n k} {R : Finset (V n)} (e : Env R k) : Fin (k + 1) ↪ V n :=
    e.trans (Embedding.subtype _)

private def img {n k} {R : Finset (V n)} (e : Env R k) := univ.map (lab e)

private lemma inside {n k} {R : Finset (V n)} (e : Env R k) (i) : lab e i ∈ img e :=
    mem_map_of_mem _ (mem_univ _)

private def idx {n k} {R : Finset (V n)} (e : Env R k) (v) (h : v ∈ img e) := (mem_map.mp h).choose

private lemma back {n k} {R : Finset (V n)} (e : Env R k) {v} (h : v ∈ img e) :
    lab e (idx e v h) = v := (mem_map.mp h).choose_spec.2

private abbrev Tail {n k} {R : Finset (V n)} (e : Env R k) := ((img e)ᶜ : Finset (V n)) → V n

private abbrev Trace {n} (R : Finset (V n)) (k : ℕ) := (e : Env R k) × Fin (k + 1) × Tail e

private def nxt {k} (j : Fin (k + 1)) : Fin (k + 1) → Fin (k + 1) :=
    Fin.lastCases j (fun i : Fin k ↦ i.succ)

private def raw {n k} {R : Finset (V n)} (z : Trace R k) (v : V n) := if h :
    v ∈ img z.1 then lab z.1 (nxt z.2.1 (idx z.1 v h)) else z.2.2 ⟨v, mem_compl.mpr h⟩

private lemma edge {n k} {R : Finset (V n)} (z : Trace R k) (i) :
    raw z (lab z.1 i) = lab z.1 (nxt z.2.1 i) := by
  unfold raw
  rw [dite_eq_left (inside ..)]
  have h : idx z.1 _ (inside z.1 i) = i := (lab z.1).injective (back ..)
  rw [h]

private def start {n k} {R : Finset (V n)} (z : Trace R k) := lab z.1 0

private lemma follow {n k} {R : Finset (V n)} (z : Trace R k) (i : Fin (k + 1)) :
    (raw z)^[i.val] (start z) = lab z.1 i := by
  induction i using Fin.induction with
  | zero =>
    rfl
  | succ i ih =>
    rw [Fin.val_succ, iterate_succ_apply', show (raw z)^[i.val] (start z) = lab z.1 i.castSucc from
      ih, edge]
    simp [nxt]

private lemma closing {n k} {R : Finset (V n)} (z : Trace R k) :
    (raw z)^[k + 1] (start z) = lab z.1 z.2.1 := by
  rw [iterate_succ_apply', show (raw z)^[k] (start z) = lab z.1 (Fin.last k) from
    follow z (Fin.last k), edge]
  simp [nxt]

private lemma missing {n k} {R : Finset (V n)} (z : Trace R k) : start z ∉ basin R (raw z) := by
  classical
  have bound (j : ℕ) : ∃ i, (raw z)^[j] (start z) = lab z.1 i := by
    induction j with
    | zero =>
      exact ⟨0, rfl⟩
    | succ j ih =>
      obtain ⟨i, h⟩ := ih
      exact ⟨_, by rw [iterate_succ_apply', h, edge]⟩
  simp only [basin, mem_filter, mem_univ, true_and, not_exists]
  intro j
  obtain ⟨i, h⟩ := bound j
  rw [h]
  exact mem_compl.mp (z.1 i).2

private def coll {n} (f : V n → V n) (x : V n) (l : ℕ) := ∃ i < l, f^[i] x = f^[l] x

private lemma coll_pos {n} (f : V n → V n) (x : V n) : ∃ l, coll f x l := by
  obtain ⟨i, j, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n + 1) ↦
      f^[i.val] x) (by simp)
  rcases lt_or_gt_of_ne ne with h | h
  · exact ⟨_, i.val, h, eq⟩
  · exact ⟨_, j.val, h, eq.symm⟩
open scoped Classical in
private def length {n} (f : V n → V n) (x : V n) := Nat.find (coll_pos f x)

private lemma first_length {n k} {R : Finset (V n)} (z : Trace R k) :
    length (raw z) (start z) = k + 1 := by
  classical
  apply le_antisymm (Nat.find_min' (coll_pos (raw z) (start z)) ⟨z.2.1.val, z.2.1.isLt,
      (follow z z.2.1).trans (closing z).symm⟩)
  by_contra! bad
  obtain ⟨i, il, eq⟩ := Nat.find_spec (coll_pos (raw z) (start z))
  let l := length (raw z) (start z)
  change i < l at il
  change _ = (raw z)^[l] _ at eq
  have hl : l < k + 1 := bad
  have hi : i < k + 1 := il.trans hl
  rw [show (raw z)^[i] (start z) = _ from follow z ⟨i, hi⟩, show (raw z)^[l] (start z) = _ from
    follow z ⟨l, hl⟩] at eq
  exact il.ne (congrArg Fin.val ((lab _).injective eq))

private abbrev Book {n} (R : Finset (V n)) := (k : Fin (n - R.card)) × Trace R k.val

private abbrev Marked {n} (R : Finset (V n)) := {v : (V n → V n) × V n // v.2 ∉ basin R v.1}

private def readTrace {n} {R : Finset (V n)} (b : Book R) : Marked R :=
    ⟨(raw b.2, start b.2), missing b.2⟩

private lemma trace_inj {n k} {R : Finset (V n)} {z w : Trace R k} (f : raw z =
    raw w) (v : start z = start w) : z = w := by
  have e : z.1 = w.1 := by
    apply Embedding.ext
    intro i
    apply Subtype.ext
    change lab z.1 i = lab w.1 i
    rw [← follow z, ← follow w, f, v]
  rcases z with ⟨a, j, g⟩
  rcases w with ⟨b, i, h⟩
  change a = b at e
  subst b
  have id := closing (⟨a, j, g⟩ : Trace R k)
  rw [f, v, closing] at id
  change lab a i = lab a j at id
  obtain rfl := (lab a).injective id
  congr 2
  funext x
  have hx := mem_compl.mp x.2
  simpa [raw, hx] using congrFun f x.val

private lemma book_inj {n} (R : Finset (V n)) : Injective (readTrace (R := R)) := by
  rintro ⟨k, z⟩ ⟨j, w⟩ eq
  have f := congrArg (fun a : Marked R ↦ a.val.1) eq
  change raw z = raw w at f
  have v := congrArg (fun a : Marked R ↦ a.val.2) eq
  change start z = start w at v
  have l := first_length z
  rw [f, v, first_length] at l
  obtain rfl : k = j := Fin.ext (by omega)
  rw [trace_inj f v]
-- Recover the code from a missed vertex by stopping at the first repetition.

private lemma book_onto {n} (R : Finset (V n)) : Surjective (readTrace (R := R)) := by
  classical
  rintro ⟨⟨f, v⟩, hv⟩
  let x : {w // w ∉ basin R f} := ⟨v, hv⟩
  let L := length f x.val
  have ne (v : ℕ) : f^[v] x.val ∉ R := fun h ↦ x.2 (mem_filter.mpr ⟨mem_univ _, ⟨v, h⟩⟩)
  obtain ⟨j, hj, eq⟩ := Nat.find_spec (coll_pos f x.val)
  change j < L at hj
  change f^[j] x.val = f^[L] x.val at eq
  obtain ⟨k, hk⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  let vals (i : Fin (k + 1)) : (Rᶜ : Finset (V n)) := ⟨f^[i.val] x.val, mem_compl.mpr (ne _)⟩
  have inj : Injective vals := by
    intro a b same
    have s := congrArg Subtype.val same
    change f^[a.val] x.val = f^[b.val] x.val at s
    by_contra ab
    rcases lt_or_gt_of_ne ab with h | h
    · exact Nat.find_min (coll_pos f x.val) (show b.val < L by rw [hk]; exact b.isLt) ⟨a.val, h, s⟩
    · exact Nat.find_min (coll_pos f x.val) (show a.val < L by rw [hk]; exact a.isLt) ⟨b.val, h,
          s.symm⟩
  let e : Env R k := ⟨vals, inj⟩
  have small := Fintype.card_le_of_embedding e
  rw [Fintype.card_coe, card_compl, Fintype.card_fin, Fintype.card_fin] at small
  let z : Trace R k := ⟨e, ⟨j, by omega⟩, fun x ↦ f x⟩
  have next (i : Fin (k + 1)) : lab e (nxt z.2.1 i) = f (lab e i) := by
    induction i using Fin.lastCases with
        | last =>
          simpa [nxt, lab, z, e, vals, hk, iterate_succ_apply'] using eq
        | cast i =>
          simp [nxt, lab, e, vals, iterate_succ_apply']
  have g : raw z = f := by
    funext v
    by_cases h : v ∈ img e
    · have w := back e h
      change raw z v = f v
      rw [← w, edge]
      apply next
    · simp [raw, z, h]
  refine ⟨⟨⟨k, by omega⟩, z⟩, ?_⟩
  apply Subtype.ext
  exact Prod.ext g rfl

private lemma trace_card {n k} (R : Finset (V n)) :
    Fintype.card (Trace R k) = (n - R.card).descFactorial (k + 1) * ((k + 1) * n ^ (n - (k +
    1))) := by
  classical
  have env : Fintype.card (Env R k) = (n - R.card).descFactorial (k + 1) := by
    rw [Fintype.card_embedding_eq, Fintype.card_coe, card_compl, Fintype.card_fin, Fintype.card_fin]
  have tail (e : Env R k) : Fintype.card (Tail e) = n ^ (n - (k + 1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, card_compl, Fintype.card_fin]
    simp [img]
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_prod, Fintype.card_fin, tail]
  rw [sum_const, card_univ, nsmul_eq_mul, env]
  rfl

private lemma mark_card {n} (R : Finset (V n)) : Nat.card (Marked R) = ∑ f :
    V n → V n, missed R f := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro f _
  change (∑ v : V n, if v ∉ basin R f then 1 else 0) = _
  rw [← card_filter]
  have e : univ.filter (fun x ↦ x ∉ basin R f) = (basin R f)ᶜ := by
    ext
    simp
  rw [e, card_compl]
  rfl

/-- **Mean missed population.** The expectation is over actual maps, not a sample of
weak components. A named vertex that never hits a target eventually repeats a label.

Source: derived here from the uniform mapping model of Frieze–Karoński, *Introduction to Random
Graphs*, Cambridge University Press, 2015, [§21.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=492)
(not read; unverified). -/
public def meanMissed {n : ℕ} (R : Finset (Fin n)) : ℝ :=
    (∑ f : Fin n → Fin n, (missed R f : ℝ)) / (n : ℝ) ^ n

private def D (n m j : ℕ) : ℝ := (m.descFactorial j : ℝ) / (n : ℝ) ^ j

private lemma mean_sum {n} (R : Finset (V n)) (hn : 0 < n) :
    meanMissed R = ∑ j ∈ range (n - R.card + 1), (j : ℝ) * D n (n - R.card) j := by
  classical
  let m := n - R.card
  let e := Equiv.ofBijective (readTrace (R := R)) ⟨book_inj R, book_onto R⟩
  have ct := (Nat.card_congr e).symm
  change Nat.card (Marked R) = Nat.card (Book R) at ct
  rw [mark_card, Nat.card_eq_fintype_card, Fintype.card_sigma] at ct
  have row (j : Fin m) : Fintype.card (Trace R j.val) = m.descFactorial (j.val + 1) * ((j.val + 1) *
      n ^ (n - (j.val + 1))) := trace_card R
  rw [sum_congr rfl (fun j _ ↦ row j), Fin.sum_univ_eq_sum_range (fun j ↦ m.descFactorial (j + 1) *
    ((j + 1) * n ^ (n - (j + 1))))] at ct
  unfold meanMissed
  rw [← Nat.cast_sum, ct, Nat.cast_sum, sum_div, sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  apply sum_congr rfl
  intro i hi
  change _ = (↑(i + 1) : ℝ) * D n m (i + 1)
  have le : i + 1 ≤ n := by
    have z := mem_range.mp hi
    omega
  have pow : (n : ℝ) ^ n = (n : ℝ) ^ (n - (i + 1)) * (n : ℝ) ^ (i + 1) := by
    rw [← pow_add, Nat.sub_add_cancel le]
  unfold D
  rw [pow]
  push_cast
  field_simp
-- Extend the finite sum by zeros: there are no injective traces longer than the
-- entire non-target population.

private lemma mean_tsum {n} (R : Finset (V n)) (hn : 0 < n) : meanMissed R = ∑' j :
    ℕ, (j : ℝ) * D n (n - R.card) j := by
  rw [mean_sum R hn, tsum_eq_sum (s := range (n - R.card + 1))]
  intro j hj
  have lt : n - R.card < j := by
    have := mt mem_range.mpr hj
    omega
  simp [D, Nat.descFactorial_eq_zero_iff_lt.mpr lt]

private lemma Dlim {M : ℕ → ℕ} {a : ℝ} (top : Tendsto M atTop atTop) (den : Tendsto (fun n ↦
    (M n : ℝ) / n) atTop (𝓝 a)) (j : ℕ) : Tendsto (fun n ↦ D n (M n) j) atTop (𝓝 (a ^ j)) := by
  induction j with
  | zero =>
    simp [D]
  | succ j ih =>
    have fac := den.sub (tendsto_const_div_atTop_nhds_zero_nat (j : ℝ))
    rw [sub_zero] at fac
    rw [pow_succ]
    apply (ih.mul fac).congr'
    filter_upwards [top.eventually_ge_atTop j, eventually_gt_atTop 0] with n hi hn
    unfold D
    rw [Nat.descFactorial_succ, pow_succ]
    push_cast [Nat.cast_sub hi]
    ring

private lemma Dle (n m j : ℕ) : D n m j ≤ ((m : ℝ) / n) ^ j := by
  rw [div_pow]
  unfold D
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.descFactorial_le_pow m j

/-- **Mean of the dense-target residual.** A uniformly chosen non-target can avoid
the targets only by closing its own forward path. Summing the first-repeat paths
and controlling their geometric tail gives the limit $(1-p)/p^2$.

Source: the mean and its limit are derived here from Frieze–Karoński, *Introduction to Random
Graphs*, Cambridge University Press, 2015, [§21.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=492)
(not read; unverified). -/
public theorem mean_limit {R : (n : ℕ) → Finset (Fin n)} {p : ℝ} (hp : 0 < p) (p1 : p < 1)
    (dens : Tendsto (fun n ↦ ((R n).card : ℝ) / n) atTop (𝓝 p)) :
    Tendsto (fun n ↦ meanMissed (R n)) atTop (𝓝 ((1 - p) / p ^ 2)) := by
  obtain ⟨den, top, _⟩ := density_data hp p1 dens
  let a := 1 - p
  let b := 1 - p / 2
  have ab : a < b := by
    dsimp [a, b]
    linarith
  have bn : ‖b‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [b]; linarith)]
    dsimp [b]
    linarith
  have an : ‖a‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [a]; linarith)]
    dsimp [a]
    linarith
  have sum := (hasSum_coe_mul_geometric_of_norm_lt_one an).tsum_eq
  have bound := (hasSum_coe_mul_geometric_of_norm_lt_one bn).summable
  have lim : Tendsto (fun n ↦ ∑' j : ℕ, (j : ℝ) * D n (n - (R n).card) j) atTop (𝓝 (∑' j : ℕ,
      (j : ℝ) * a ^ j)) := by
    apply tendsto_tsum_of_dominated_convergence (bound := fun j : ℕ ↦ (j : ℝ) *
        b ^ j) bound (fun j ↦ (Dlim top den j).const_mul _) _
    filter_upwards [den.eventually_lt_const ab] with n hn
    intro j
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold D; positivity)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact (Dle ..).trans (pow_le_pow_left₀ (by positivity) hn.le _)
  rw [sum, show 1 - a = p by dsimp [a]; ring] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (mean_tsum (R n) hn).symm

/-- **Bounded first-hit test.** If a target is ever reached, the first visit occurs
in fewer steps than there are labels: a repeated label before that visit would let
us skip an entire cycle. This also makes finite basin events directly decidable.

Source: derived here for Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University
Press, 2015, [§21.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=492) (not read; unverified). -/
public theorem mem_basin_iff {V} [Fintype V] (R : Finset V) (f : V → V) (x : V) :
    x ∈ basin R f ↔ ∃ j : Fin (Fintype.card V), f^[j.val] x ∈ R := by
  classical
  simp only [basin, mem_filter, mem_univ, true_and]
  constructor
  · intro hits
    let l := Nat.find hits
    have h : f^[l] x ∈ R := Nat.find_spec hits
    have inj : Injective (fun j : Fin (l + 1) ↦ f^[j.val] x) := by
      have diff (i j : Fin (l + 1)) (lt : i < j) (eq : f^[i.val] x = f^[j.val] x) : False := by
        have hj := j.isLt
        have hi := i.isLt
        have a : (l - j.val) + i.val < l := by
          change i.val < j.val at lt
          omega
        apply Nat.find_min hits a
        rw [iterate_add_apply, eq, ← iterate_add_apply, show l - j.val + j.val = l by omega]
        exact h
      intro a b eq
      by_contra ab
      rcases lt_or_gt_of_ne ab with h | h
      · exact diff a b h eq
      · exact diff b a h eq.symm
    have le := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_fin] at le
    exact ⟨⟨l, by omega⟩, h⟩
  · rintro ⟨j, h⟩
    exact ⟨j.val, h⟩

/-- **Exact first-repeat sum for the mean.** A simple initial trace of $j$ distinct
missed labels has $j$ choices for its closing image and arbitrary images elsewhere.
The term $j=0$ is zero. This identity counts missed vertices with their multiplicities.

Source: derived here for the uniform maps in Frieze–Karoński, *Introduction to Random Graphs*,
Cambridge University Press, 2015, [§21.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=492) (not
read; unverified). -/
public theorem mean_exact {n : ℕ} (hn : 0 < n) (R : Finset (Fin n)) :
    meanMissed R = ∑ j ∈ range (n - R.card + 1),
      (j : ℝ) * ((n - R.card).descFactorial j : ℝ) / (n : ℝ) ^ j := by
  rw [mean_sum R hn]
  apply sum_congr rfl
  intro j _
  unfold D
  ring

private lemma markov {n} (R : Finset (Fin n)) (b : ℕ) :
    (b : ℝ) * uniform (fun f : Fin n → Fin n ↦ b ≤ missed R f) ≤ meanMissed R := by
  classical
  rw [pr_sum]
  unfold meanMissed
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← mul_div_assoc, mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro f _
  by_cases h : b ≤ missed R f <;> simp [h]

/-- **Tightness of the missed size.** For positive limiting target density, no
probability escapes to an unbounded number of missed labels. This follows from a
uniform eventual bound on the mean, not just convergence of each atom.

Source: derived here from the first-repeat sum for Frieze–Karoński, *Introduction to Random Graphs*,
Cambridge University Press, 2015, [§21.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=492) (not
read; unverified). -/
public theorem missed_tight {R : (n : ℕ) → Finset (Fin n)} {p : ℝ} (hp : 0 < p) (p1 : p < 1)
    (dens : Tendsto (fun n ↦ ((R n).card : ℝ) / n) atTop (𝓝 p)) {ε : ℝ} (pos : 0 < ε) :
    ∃ b : ℕ, ∀ᶠ n in atTop, uniform (fun f : Fin n → Fin n ↦ b ≤ missed (R n) f) < ε := by
  let C := (1 - p) / p ^ 2 + 1
  obtain ⟨b, hb⟩ := exists_nat_gt (C / ε)
  have e := (div_lt_iff₀ pos).mp hb
  refine ⟨b, ?_⟩
  filter_upwards [(mean_limit hp p1 dens).eventually_lt_const (show (1 - p) /
      p ^ 2 < C by dsimp [C]; linarith)] with n hn
  have h := markov (R n) b
  by_contra! bad
  nlinarith only [mul_le_mul_of_nonneg_left bad (Nat.cast_nonneg b), h, hn, e]

private lemma sum_tail {n} (R : Finset (Fin n)) (b : ℕ) :
    (∑ j ∈ range b, uniform (fun f : Fin n → Fin n ↦ missed R f = j)) + uniform (fun f : Fin n →
    Fin n ↦ b ≤ missed R f) = 1 := by
  classical
  simp_rw [pr_sum]
  rw [← sum_div, sum_comm, ← add_div, ← sum_add_distrib]
  have row (f : Fin n → Fin n) : (∑ j ∈ range b, if missed R f = j then (1 : ℝ) else 0) + (if b ≤
      missed R f then 1 else 0) = 1 := by
    by_cases h : missed R f < b <;> simp [mem_range, h, not_lt.mp, not_le.mpr]
  rw [sum_congr rfl (fun f _ ↦ row f), sum_const, card_univ, nsmul_eq_mul, mul_one, div_self]
  have : Nonempty (Fin n → Fin n) := ⟨id⟩
  exact_mod_cast Fintype.card_ne_zero

/-- **Normalization of the residual law.** The dense-target point masses sum to
one, by the finite partition and tightness. Atoms at zero and arbitrarily large
finite sizes are included in the same law.

Source: derived here for Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University
Press, 2015, [§21.2 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=492) (not read; unverified).
-/
public theorem dense_normalized {R : (n : ℕ) → Finset (Fin n)} {p : ℝ} (hp : 0 < p) (p1 : p < 1)
    (dens : Tendsto (fun n ↦ ((R n).card : ℝ) / n) atTop (𝓝 p)) :
    HasSum (fun q : ℕ ↦ p * Real.exp (-((1 - p) * q)) * ((1 - p) * q) ^ q / q.factorial) 1 := by
  let W (q : ℕ) := p * Real.exp (-((1 - p) * q)) * ((1 - p) * q) ^ q / q.factorial
  let S (b : ℕ) := ∑ q ∈ range b, W q
  have pos (q) : 0 ≤ W q := by
    dsimp [W]
    have u := sub_pos.mpr p1
    positivity
  have converge (b) : Tendsto (fun n ↦ ∑ q ∈ range b, uniform (fun f : Fin n → Fin n ↦
      missed (R n) f = q)) atTop (𝓝 (S b)) := tendsto_finsetSum _ (fun q _ ↦
      dense_targets hp p1 dens q)
  have up (b) : S b ≤ 1 := le_of_tendsto (converge b) (Eventually.of_forall (fun n ↦ by
    have z := sum_tail (R n) b
    have nz : 0 ≤ uniform (fun f : Fin n → Fin n ↦ b ≤ missed (R n) f) := by
      simp only [uniform_card]
      positivity
    linarith))
  apply (summable_of_sum_range_le (f := W) pos up).hasSum_iff_tendsto_nat.mpr
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b, hb⟩ := missed_tight hp p1 dens (show 0 < (1 - a) / 2 by linarith)
    have low : (1 + a) / 2 ≤ S b := ge_of_tendsto (converge b)
        (by filter_upwards [hb] with n hn; have z := sum_tail (R n) b; linarith)
    filter_upwards [eventually_ge_atTop b] with k hk
    have z : S b ≤ S k := sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun i _ _ ↦ pos i)
    linarith
  · intro a ha
    exact Eventually.of_forall (fun k ↦ (up k).trans_lt ha)

/-- **A specified basin.** Fix the identities of every captured label, not only their
number. Targets choose arbitrary images in the entire domain; all other choices
must respect this particular division into captured and missed labels.

Source: derived here from Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University
Press, 2015, [§21.2 model and Lemma 21.4](https://www.math.cmu.edu/~af1p/Book.pdf#page=492) (not
read; unverified). -/
public theorem specified_basin {n} {R S : Finset (Fin n)} (sub : R ⊆ S) (hs : S.Nonempty) :
    uniform (fun f : Fin n → Fin n ↦ basin R f = S) =
      (R.card : ℝ) / S.card * ((S.card : ℝ) / n) ^ (S.card - R.card) *
        (((n - S.card : ℕ) : ℝ) / n) ^ (n - S.card) := by
  simpa only [Fintype.card_fin] using spec sub hs

end MathlibExt.Probability.RandomMappingAbsorbingBasins

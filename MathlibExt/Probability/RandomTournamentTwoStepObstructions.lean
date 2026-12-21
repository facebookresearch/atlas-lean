/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Finite.Sum
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Two-step reachability in a random tournament

In a uniformly random labeled tournament, call an ordered pair $(a,b)$ missing when
$a\ne b$ and $b$ cannot be reached from $a$ in one or two steps. Longer paths are
allowed. If $X$ counts missing pairs, write
$\mu_n=(n)_2(3/4)^{n-2}/2$ and $\nu_n=(n)_3(5/8)^{n-3}/4$. Then
$\mathbb E X=\mu_n$ and $\Pr(X>0)=\mu_n-\nu_n+o(\nu_n)$. Conditional on $X\ge2$,
whose probability is asymptotic to $\nu_n$, with probability tending to one the entire
obstruction consists of two pairs sharing a source or sharing a target. The two
directions have equal probabilities by reversal.

A fixed missing pair forces its comparison, and each outside label permits three
of four possible comparison columns. A fork permits five of eight. Splitting a
tournament at its specified labels gives the joint probabilities without assuming
independence of the witnesses. Any three distinct missing pairs are supported on at
most six labels; for each further label a six-bit column check gives at most 36 of
64 choices. This smaller exponential scale makes second-order inclusion-exclusion
sharp even though overlapping pairs are correlated.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*, Cambridge University Press,
2015, DOI 10.1017/CBO9781316339831, Exercise 11.3.4, printed p. 257 (not read; unverified), for the
independent fair orientations only. The exercise and page numbers are not verified against this
edition. The counts, expansion and conditional shape law are derived here. -/

open Finset Function Filter Topology Equiv
namespace MathlibExt.Probability.RandomTournamentTwoStepObstructions

/-- **Labeled tournament.** Loops are absent and exactly one orientation is present
on every pair of distinct labels.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*, Cambridge University Press,
2015, DOI 10.1017/CBO9781316339831, Exercise 11.3.4 (not read; unverified). -/
public structure Tournament (V : Type*) where
  /-- The directed comparison bit. -/
  edge : V → V → Bool
  /-- No loops. -/
  loop : ∀ i, edge i i = false
  /-- Distinct labels have complementary comparison bits. -/
  flip : ∀ i j, i ≠ j → edge i j = !(edge j i)

private lemma extT {V} {a b : Tournament V} (eq : ∀ i j, a.edge i j = b.edge i j) : a = b := by
  cases a
  cases b
  congr
  funext i j
  exact eq i j

private abbrev Bits (n : ℕ) := ((j : Fin n) × Fin j.val) → Bool

/-- **Independent-pair encoding.** The bit indexed by the larger label $j$ and the
smaller $i$ records the arc from $i$ to $j$.

Source: the fair independent orientations of A. Frieze and M. Karoński, *Introduction to Random
Graphs*, Cambridge University Press, 2015, DOI 10.1017/CBO9781316339831, Exercise 11.3.4
(not read; unverified). -/
@[expose] public def ofBits {n} (w : ((j : Fin n) × Fin j.val) → Bool) : Tournament (Fin n) where
  edge i j := if h : i.val < j.val then w ⟨j, ⟨i.val, h⟩⟩ else if h :
      j.val < i.val then !(w ⟨i, ⟨j.val, h⟩⟩) else false
  loop i := by
    simp
  flip i j ne := by
    rcases lt_or_gt_of_ne ne with h | h <;> simp only [Fin.lt_def] at h <;> simp [h, h.asymm]

private def bitsEq (n : ℕ) : Bits n ≃ Tournament (Fin n) where
  toFun := ofBits
  invFun t k := t.edge ⟨k.2.val, k.2.isLt.trans k.1.isLt⟩ k.1
  left_inv w := by
    funext ⟨j, i⟩
    change (if h : i.val < j.val then _ else _) = _
    rw [dite_eq_left i.isLt]
  right_inv t := by
    apply extT
    intro i j
    by_cases h : i.val < j.val
    · simp only [ofBits, dite_eq_left h]
    · by_cases g : j.val < i.val
      · simp only [ofBits, dite_eq_right h, dite_eq_left g]
        exact (t.flip i j (fun e ↦ by subst j; omega)).symm
      · have e : i = j := Fin.ext (by omega)
        subst j
        simp [ofBits, t.loop]

private instance finiteT {V} [Finite V] : Finite (Tournament V) :=
    Finite.of_injective Tournament.edge (fun _ _ h ↦ extT (fun i j ↦ congrFun (congrFun h i) j))

private instance inhabitedT {n} : Nonempty (Tournament (Fin n)) := ⟨ofBits (fun _ ↦ false)⟩

private def before {V W} (f : V ↪ W) (t : Tournament W) : Tournament V where
  edge i j := t.edge (f i) (f j)
  loop i := t.loop (f i)
  flip i j h := t.flip (f i) (f j) (fun e ↦ h (f.injective e))

private def transport {V W} (e : V ≃ W) : Tournament W ≃ Tournament V :=
    ⟨before e.toEmbedding, before e.symm.toEmbedding, fun t ↦ extT (by simp [before]), fun t ↦
    extT (by simp [before])⟩

private def reverse {V} (t : Tournament V) : Tournament V where
  edge i j := t.edge j i
  loop i := t.loop i
  flip i j h := t.flip j i h.symm

private def revEq (V : Type*) : Tournament V ≃ Tournament V :=
    ⟨reverse, reverse, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- **Missing ordered pair.** On distinct labels neither the direct arc from $a$ to $b$
nor any directed path $a\to x\to b$ exists. Longer paths are not excluded.

Source: defined here for the tournament model of A. Frieze and M. Karoński, *Introduction to Random
Graphs*, Cambridge University Press, 2015, DOI 10.1017/CBO9781316339831, Exercise 11.3.4
(not read; unverified). -/
@[expose] public def Missing {V} (t : Tournament V) (a b : V) :=
  a ≠ b ∧ t.edge a b = false ∧ ∀ x, t.edge a x = true → t.edge x b = false

private instance decMiss {V} [Fintype V] [DecidableEq V] (t : Tournament V) (a b : V) :
    Decidable (Missing t a b) := by
  unfold Missing
  infer_instance

/-- **Ordered obstructions.** An ordered pair occurs once; the reverse pair is distinct.

Source: derived here from directed two-step reachability. -/
@[expose] public def obstructions {V} [Fintype V] [DecidableEq V] (t : Tournament V) :=
  univ.filter (fun z : V × V ↦ z.1 ≠ z.2 ∧ t.edge z.1 z.2 = false ∧ ∀ x, t.edge z.1 x = true →
      t.edge x z.2 = false)

private lemma in_obs {V} [Fintype V] [DecidableEq V] {t : Tournament V} {a b : V} :
    (a, b) ∈ obstructions t ↔ Missing t a b := by
  simp [obstructions, Missing]

private lemma cover {V} (t : Tournament V) (a b : V) :
    Missing t a b ↔ t.edge b a = true ∧ ∀ x, t.edge a x = true → t.edge b x = true := by
  constructor
  · rintro ⟨ne, h, m⟩
    refine ⟨by simp [t.flip b a ne.symm, h], fun x ax ↦ ?_⟩
    have xne : x ≠ b := fun eq ↦ by
      subst x
      rw [h] at ax
      contradiction
    rw [t.flip b x xne.symm, m x ax]
    rfl
  · rintro ⟨h, c⟩
    have ne : a ≠ b := fun eq ↦ by
      subst b
      rw [t.loop] at h
      contradiction
    refine ⟨ne, by simp [t.flip a b ne, h], fun x ax ↦ ?_⟩
    have bx := c x ax
    by_cases e : x = b
    · subst x
      exact t.loop _
    · simp [t.flip x b e, bx]

private lemma rev_miss {V} (t : Tournament V) (a b : V) :
    Missing (reverse t) b a ↔ Missing t a b := by
  simp only [Missing, reverse, ne_comm (a := b) (b := a)]
  constructor <;> rintro ⟨ne, ab, h⟩ <;> refine ⟨ne, ab, fun x hx ↦ ?_⟩ <;> specialize h x <;>
      cases e : t.edge a x <;> cases f : t.edge x b <;> simp_all

private def merge {V W : Type*} (s : Tournament V) (t : Tournament W) (f : W → V → Bool) :
    Tournament (V ⊕ W) where
  edge x y := match x, y with
    | .inl a, .inl b =>
      s.edge a b
    | .inr a, .inr b =>
      t.edge a b
    | .inl a, .inr b =>
      f b a
    | .inr a, .inl b =>
      !(f a b)
  loop x := by
    cases x <;> simp [s.loop, t.loop]
  flip x y h := by
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        exact s.flip _ _ (fun e ↦ h (congrArg Sum.inl e))
      | inr b =>
        simp
    | inr a =>
      cases y with
      | inl b =>
        rfl
      | inr b =>
        exact t.flip _ _ (fun e ↦ h (congrArg Sum.inr e))

private def split {V W : Type*} : Tournament (V ⊕ W) ≃ Tournament V × Tournament W × (W → V →
    Bool) where
  toFun t := (before Function.Embedding.inl t, before Function.Embedding.inr t, fun j i ↦
      t.edge (.inl i) (.inr j))
  invFun z := merge z.1 z.2.1 z.2.2
  left_inv t := by
    apply extT
    intro x y
    cases x with
    | inl a =>
      cases y <;> rfl
    | inr a =>
      cases y with
      | inl b =>
        exact (t.flip _ _ (by simp)).symm
      | inr b =>
        rfl
  right_inv := by
    rintro ⟨s, t, f⟩
    rfl

private def liftP {A B} (e : A ↪ B) : (A × A) ↪ (B × B) := e.prodMap e

private def inside {V} (t : Tournament V) (S : Finset (V × V)) := ∀ z ∈ S, Missing t z.1 z.2

private def allowed {V} (S : Finset (V × V)) (f : V → Bool) := ∀ z ∈ S, f z.1 = true → f z.2 = true
-- A prescribed pair must be missing internally; an outside vertex imposes the
-- implication that beating the source cannot allow a two-step return to the target.

private lemma split_event {V W} (s : Tournament V) (t : Tournament W) (f : W → V →
    Bool) (S : Finset (V × V)) : inside (merge s t f) (S.map (liftP Function.Embedding.inl)) ↔
    inside s S ∧ ∀ w, allowed S (f w) := by
  unfold inside allowed
  constructor
  · intro h
    have each (z) (hz : z ∈ S) := (cover _ _ _).mp (h _ (mem_map_of_mem _ hz))
    constructor
    · intro z hz
      apply (cover ..).mpr
      exact ⟨(each z hz).1, fun x ↦ (each z hz).2 (.inl x)⟩
    · intro w z hz
      exact (each z hz).2 (.inr w)
  · rintro ⟨h, fine⟩ z hz
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hz
    apply (cover ..).mpr
    have c := (cover ..).mp (h _ hy)
    refine ⟨c.1, fun x ↦ ?_⟩
    cases x with
    | inl i =>
      exact c.2 i
    | inr i =>
      exact fine i y hy

private lemma trans_event {V W} (e : V ≃ W) (t : Tournament W) (S : Finset (V × V)) :
    inside t (S.map (liftP e.toEmbedding)) ↔ inside (transport e t) S := by
  have each (i j : V) : Missing t (e i) (e j) ↔ Missing (transport e t) i j := by
    rw [cover, cover]
    change _ ↔ t.edge (e j) (e i) = true ∧ ∀ x :
        V, t.edge (e i) (e x) = true → t.edge (e j) (e x) = true
    rw [e.surjective.forall (p := fun x ↦ t.edge (e i) x = true → t.edge (e j) x = true)]
  constructor
  · intro h z hz
    exact (each ..).mp (h _ (mem_map_of_mem _ hz))
  · intro h z hz
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hz
    exact (each ..).mpr (h _ hy)
noncomputable section

private def P {X : Type*} [Finite X] (p : X → Prop) : ℝ := let := Fintype.ofFinite X
(Nat.card {x // p x} : ℝ) / Fintype.card X

private lemma P_eq {X : Type*} [Finite X] (p : X → Prop) :
    P p = (Nat.card {x // p x} : ℝ) / Nat.card X := by
  let := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card (α := X)]
  rfl

private lemma P_equiv {X Y : Type*} [Finite X] [Finite Y] (e : X ≃ Y) {p : X → Prop} {q : Y →
    Prop} (h : ∀ x, p x ↔ q (e x)) : P p = P q := by
  rw [P_eq, P_eq, Nat.card_congr (Equiv.subtypeEquiv e h), Nat.card_congr e]

private lemma P_unit {X : Type*} [Finite X] (p : X → Prop) : 0 ≤ P p ∧ P p ≤ 1 := by
  classical
  let := Fintype.ofFinite X
  rw [P_eq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.mpr (card_filter_le ..)) (by positivity)⟩

private lemma split_count {V W : Type*} [Finite V] [Fintype W] [Nonempty (Tournament W)]
    (S : Finset (V × V)) : P (fun t : Tournament (V ⊕ W) ↦
    inside t (S.map (liftP Function.Embedding.inl))) = P (fun t :
    Tournament V ↦ inside t S) * P (allowed S) ^ Fintype.card W := by
  classical
  let A := {s : Tournament V // inside s S}
  let B := {f : V → Bool // allowed S f}
  let e : {t : Tournament (V ⊕ W) // inside t (S.map (liftP Function.Embedding.inl))} ≃ A ×
      Tournament W × (W → B) := {
    toFun t := by
      let z := split t.val
      have h := (split_event z.1 z.2.1 z.2.2 S).mp (by
        change inside (split.symm (split t.val)) _
        rw [split.symm_apply_apply]
        exact t.2)
      exact (⟨z.1, h.1⟩, z.2.1, fun i ↦ ⟨z.2.2 i, h.2 i⟩)
    invFun z := ⟨merge z.1.val z.2.1 (fun i ↦ (z.2.2 i).val), (split_event ..).mpr ⟨z.1.2, fun i ↦
        (z.2.2 i).2⟩⟩
    left_inv t := Subtype.ext (split.symm_apply_apply _)
    right_inv := by
      rintro ⟨s, t, f⟩
      rfl }
  rw [P_eq, P_eq, P_eq, Nat.card_congr e, Nat.card_congr (split (V := V) (W := W))]
  simp only [Nat.card_prod, Nat.card_fun, Nat.cast_mul, Nat.cast_pow, Nat.card_eq_fintype_card (α :=
    W)]
  change ((Nat.card A : ℝ) * (Nat.card (Tournament W) * (Nat.card B : ℝ) ^ Fintype.card W)) / _ =
      (_ / _) * (_ / _) ^ _
  rw [div_pow]
  have nz : (Nat.card (Tournament W) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  field_simp
  ring

private def prob {n} (S : Finset (Fin n × Fin n)) := P (fun t : Tournament (Fin n) ↦ inside t S)

private def pat {k} (S : Finset (Fin k × Fin k)) := P (allowed S)

private lemma pattern {n k} (e : Fin k ↪ Fin n) (S : Finset (Fin k × Fin k)) :
    prob (S.map (liftP e)) = prob S * pat S ^ (n - k) := by
  classical
  let C := ↥(Set.range e)ᶜ
  let E : Fin k ⊕ C ≃ Fin n := ((Equiv.sumCongr (Equiv.ofInjective e e.injective)
      (Equiv.refl C)).trans (Equiv.sumCompl _))
  have ne : Nonempty (Tournament C) :=
      ⟨before (Function.Embedding.subtype _) (ofBits (fun _ : (j : Fin n) × Fin j.val ↦ false))⟩
  have size : Fintype.card C = n - k := by
    have z := Fintype.card_congr E
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at z
    omega
  let S' := S.map (liftP (Function.Embedding.inl : Fin k ↪ Fin k ⊕ C))
  have maps : S'.map (liftP E.toEmbedding) = S.map (liftP e) := by
    rw [Finset.map_map]
    rfl
  rw [prob, ← maps, P_equiv (transport E) (q := fun t ↦ inside t S') (fun _ ↦ trans_event E _ S'),
    split_count, size]
  rfl

private def bitCount {k} (S : Finset (Fin k × Fin k)) :=
    (univ.filter (fun f : Fin k → Bool ↦ ∀ z ∈ S, f z.1 = true → f z.2 = true)).card

private lemma pat_eq {k} (S : Finset (Fin k × Fin k)) : pat S = (bitCount S : ℝ) / 2 ^ k := by
  rw [pat, P_eq, Nat.card_eq_fintype_card (α := Fin k → Bool), Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  apply congrArg (Nat.cast (R := ℝ))
  unfold bitCount
  let : DecidablePred (allowed S) := fun f ↦ inferInstanceAs (Decidable (∀ z ∈ S, f z.1 = true →
      f z.2 = true))
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

private def baseCount {k} (S : Finset (Fin k × Fin k)) :=
    (univ.filter (fun w : Bits k ↦ ∀ z ∈ S, Missing (ofBits w) z.1 z.2)).card

private lemma prob_eq {k} (S : Finset (Fin k × Fin k)) :
    prob S = (baseCount S : ℝ) / Fintype.card (Bits k) := by
  rw [prob, ← P_equiv (bitsEq k) (p := fun w ↦ ∀ z ∈ S, Missing (ofBits w) z.1 z.2) (q := fun t ↦
    inside t S) (fun _ ↦ Iff.rfl), P_eq, Nat.card_eq_fintype_card (α := Bits k)]
  congr 1
  apply congrArg (Nat.cast (R := ℝ))
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

private def singletonP : Finset (Fin 2 × Fin 2) := {(0, 1)}

private def forkP : Finset (Fin 3 × Fin 3) := {(0, 1), (0, 2)}

private def incomingP : Finset (Fin 3 × Fin 3) := {(1, 0), (2, 0)}

private lemma single_value {n} (e : Fin 2 ↪ Fin n) :
    prob (singletonP.map (liftP e)) = (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ (n - 2) := by
  rw [pattern, prob_eq, pat_eq, show bitCount singletonP = 3 by decide +kernel,
    show baseCount singletonP = 1 by decide +kernel,
    show Fintype.card (Bits 2) = 2 by decide +kernel]
  norm_num

private lemma fork_value {n} (e : Fin 3 ↪ Fin n) :
    prob (forkP.map (liftP e)) = (1 / 4 : ℝ) * (5 / 8 : ℝ) ^ (n - 3) := by
  rw [pattern, prob_eq, pat_eq, show bitCount forkP = 5 by decide +kernel, show baseCount forkP =
    2 by decide +kernel, show Fintype.card (Bits 3) = 8 by decide +kernel]
  norm_num

private lemma incoming_value {n} (e : Fin 3 ↪ Fin n) :
    prob (incomingP.map (liftP e)) = (1 / 4 : ℝ) * (5 / 8 : ℝ) ^ (n - 3) := by
  rw [pattern, prob_eq, pat_eq, show bitCount incomingP = 5 by decide +kernel,
    show baseCount incomingP = 2 by decide +kernel,
    show Fintype.card (Bits 3) = 8 by decide +kernel]
  norm_num

private abbrev Pair (n : ℕ) := Fin n × Fin n

private def vertices {n} (S : Finset (Pair n)) := S.image Prod.fst ∪ S.image Prod.snd

private lemma support6 {n} (hn : 6 ≤ n) (S : Finset (Pair n)) (small : S.card ≤ 3) : ∃ e :
    Fin 6 ↪ Fin n, ∀ z ∈ S, ∃ u : Pair 6, liftP e u = z := by
  classical
  have size : (vertices S).card ≤ 6 := by
    have h := card_union_le (S.image Prod.fst) (S.image Prod.snd)
    have a := card_image_le (f := Prod.fst) (s := S)
    have b := card_image_le (f := Prod.snd) (s := S)
    unfold vertices
    omega
  obtain ⟨T, sub, _, eq⟩ := exists_subsuperset_card_eq (subset_univ (vertices S)) size
      (by simpa using hn : 6 ≤ (univ : Finset (Fin n)).card)
  let E := (Fintype.equivFinOfCardEq (show Fintype.card T = 6 by simpa using eq)).symm
  let e := E.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨e, ?_⟩
  intro z hz
  let a : T := ⟨z.1, sub (mem_union_left _ (mem_image_of_mem _ hz))⟩
  let b : T := ⟨z.2, sub (mem_union_right _ (mem_image_of_mem _ hz))⟩
  refine ⟨(E.symm a, E.symm b), ?_⟩
  change ((E (E.symm a)).val, (E (E.symm b)).val) = _
  simp [a, b]

private def anchor : Pair 6 := (0, 1)

private lemma anchor6 {n} (hn : 6 ≤ n) (S : Finset (Pair n)) (small : S.card ≤ 3) {x : Pair n}
    (hx : x ∈ S) (nx : x.1 ≠ x.2) : ∃ e : Fin 6 ↪ Fin n, liftP e anchor = x ∧ ∀ z ∈ S, ∃ u :
    Pair 6, liftP e u = z := by
  obtain ⟨f, sub⟩ := support6 hn S small
  obtain ⟨⟨a, b⟩, eq⟩ := sub x hx
  have ab : a ≠ b := fun h ↦ nx (by rw [← eq]; change f a = f b; rw [h])
  let g := Function.Embedding.embFinTwo ab
  let g0 := Function.Embedding.embFinTwo (by decide : (0 : Fin 6) ≠ 1)
  obtain ⟨σ, h⟩ := Equiv.Perm.exists_extending_pair g0 g g0.injective g.injective
  have h0 : σ 0 = a := by
    simpa only [g, g0, Embedding.embFinTwo_apply_zero, Embedding.embFinTwo_apply_one] using h 0
  have h1 : σ 1 = b := by
    simpa only [g, g0, Embedding.embFinTwo_apply_zero, Embedding.embFinTwo_apply_one] using h 1
  refine ⟨σ.toEmbedding.trans f, ?_, ?_⟩
  · change (f (σ 0), f (σ 1)) = x
    rw [h0, h1]
    exact eq
  · intro z hz
    obtain ⟨u, hu⟩ := sub z hz
    refine ⟨(σ.symm u.1, σ.symm u.2), ?_⟩
    rcases u with ⟨i, j⟩
    simpa [liftP] using hu

private def mix {n} (a b : Pair n) := a.1 ≠ b.1 ∧ a.2 ≠ b.2

private instance {n} (a b : Pair n) : Decidable (mix a b) := by
  unfold mix
  infer_instance
-- Normalize the first arc to (0,1). Enumerating the remaining endpoints and the
-- 64 possible single columns is independent of the ambient tournament size.

private lemma cert2 : ∀ b : Pair 6, b.1 ≠ b.2 → mix anchor b → bitCount {anchor, b} ≤ 36 := by
  decide +kernel

private lemma fewer_columns {k} {s t : Finset (Pair k)} (sub : s ⊆ t) :
    bitCount t ≤ bitCount s := by
  unfold bitCount
  apply card_le_card
  intro f hf
  exact mem_filter.mpr ⟨mem_univ _, fun z hz ↦ (mem_filter.mp hf).2 z (sub hz)⟩

-- A mixed pair already gives the bound. Only triples for which both new constraints
-- touch the anchor in the same coordinate need a separate truth-table calculation.
private lemma touching_triples : ∀ b c : Pair 6, ¬mix anchor b → ¬mix anchor c →
    b.1 ≠ b.2 → c.1 ≠ c.2 → b ≠ c → anchor ≠ b → anchor ≠ c →
      bitCount {anchor, b, c} ≤ 36 := by decide +kernel

private lemma cert3 (b c : Pair 6) (hb : b.1 ≠ b.2) (hc : c.1 ≠ c.2) (bc : b ≠ c)
    (ab : anchor ≠ b) (ac : anchor ≠ c) : bitCount {anchor, b, c} ≤ 36 := by
  by_cases m : mix anchor b
  · apply (fewer_columns (s := {anchor, b}) (t := {anchor, b, c}) (by simp)).trans
    exact cert2 b hb m
  by_cases k : mix anchor c
  · apply (fewer_columns (s := {anchor, c}) (t := {anchor, b, c}) (by simp)).trans
    exact cert2 c hc k
  exact touching_triples b c m k hb hc bc ab ac

private def err (n : ℕ) : ℝ := (9 / 16 : ℝ) ^ (n - 6)

private lemma reduce_bound {n} (e : Fin 6 ↪ Fin n) {S : Finset (Pair 6)} (h : bitCount S ≤ 36) :
    prob (S.map (liftP e)) ≤ err n := by
  rw [pattern, pat_eq]
  unfold err
  apply (mul_le_of_le_one_left (by positivity) (P_unit _).2).trans
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ (by norm_num : 0 < (2 : ℝ) ^ 6)]
  have e : (bitCount S : ℝ) ≤ 36 := by
    exact_mod_cast h
  linarith

private lemma two_bound {n} (hn : 6 ≤ n) {a b : Pair n} (na : a.1 ≠ a.2) (nb : b.1 ≠ b.2)
    (mixAB : mix a b) : prob {a, b} ≤ err n := by
  obtain ⟨e, ax, sub⟩ := anchor6 hn {a, b} (by have h := card_insert_le a {b}; simp at h; omega)
      (mem_insert_self ..) na
  obtain ⟨u, bu⟩ := sub b (by simp)
  have n : u.1 ≠ u.2 := fun h ↦ nb (by rw [← bu]; change e u.1 = e u.2; rw [h])
  have m : mix anchor u := by
    rw [← ax, ← bu] at mixAB
    exact ⟨fun h ↦ mixAB.1 (congrArg e h), fun h ↦ mixAB.2 (congrArg e h)⟩
  have v := reduce_bound e (cert2 u n m)
  simpa only [map_insert, map_singleton, ax, bu] using v

private lemma three_bound {n} (hn : 6 ≤ n) {a b c : Pair n} (na : a.1 ≠ a.2) (nb : b.1 ≠ b.2)
    (nc : c.1 ≠ c.2) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : prob {a, b, c} ≤ err n := by
  have le : (insert a ({b, c} : Finset (Pair n))).card ≤ 3 := by
    have x := card_insert_le a ({b, c} : Finset (Pair n))
    have y := card_insert_le b {c}
    rw [card_singleton] at y
    omega
  obtain ⟨e, ax, sub⟩ := anchor6 hn {a, b, c} le (mem_insert_self ..) na
  obtain ⟨u, bu⟩ := sub b (by simp)
  obtain ⟨v, cv⟩ := sub c (by simp)
  have off (x : Pair 6) (z : Pair n) (h : liftP e x = z) (nz : z.1 ≠ z.2) : x.1 ≠ x.2 :=
      fun g ↦ nz (by rw [← h]; change e x.1 = e x.2; rw [g])
  have bd := reduce_bound e (cert3 u v (off u b bu nb) (off v c cv nc) (fun h ↦
      bc (bu.symm.trans ((congrArg (liftP e) h).trans cv))) (fun h ↦
      ab (ax.symm.trans ((congrArg (liftP e) h).trans bu))) (fun h ↦
      ac (ax.symm.trans ((congrArg (liftP e) h).trans cv))))
  simpa only [map_insert, map_singleton, ax, bu, cv] using bd

private abbrev T (n : ℕ) := Tournament (Fin n)

private noncomputable instance instFT (n : ℕ) : Fintype (T n) := Fintype.ofFinite _

private def avg {n} (f : T n → ℝ) := (∑ t, f t) / Fintype.card (T n)

private lemma avg_sum {n I} (s : Finset I) (f : I → T n → ℝ) :
    avg (fun t ↦ ∑ i ∈ s, f i t) = ∑ i ∈ s, avg (f i) := by
  unfold avg
  rw [sum_comm, sum_div]

private lemma avg_add {n} (f g : T n → ℝ) : avg (fun t ↦ f t + g t) = avg f + avg g := by
  simp [avg, sum_add_distrib, add_div]

private lemma avg_mul {n} (c : ℝ) (f : T n → ℝ) : avg (fun t ↦ c * f t) = c * avg f := by
  rw [avg, ← mul_sum, mul_div_assoc]
  rfl

private lemma avg_mono {n} {f g : T n → ℝ} (h : ∀ t, f t ≤ g t) : avg f ≤ avg g :=
    div_le_div_of_nonneg_right (sum_le_sum (fun t _ ↦ h t)) (by positivity)
open scoped Classical in
private lemma indicator {n} (f : T n → Prop) [DecidablePred f] :
    avg (fun t ↦ if f t then 1 else 0) = P f := by
  rw [avg, P_eq, Nat.card_eq_fintype_card (α := T n), Nat.card_eq_fintype_card (α := {t // f t}),
    Fintype.card_subtype, card_filter]
  push_cast
  rfl

private lemma occ {n} (S : Finset (Pair n)) (t : T n) : S ⊆ obstructions t ↔ inside t S := by
  constructor <;> intro h z hz
  · exact in_obs.mp (h hz)
  · exact in_obs.mpr (h _ hz)

private def X {n} (t : T n) := (obstructions t).card

private def lead (n : ℕ) : ℝ := (n.descFactorial 2 : ℝ) * (1 / 2) * (3 / 4) ^ (n - 2)

private def nextTerm (n : ℕ) : ℝ := (n.descFactorial 3 : ℝ) * (1 / 4) * (5 / 8) ^ (n - 3)

private lemma single_avg (n : ℕ) : avg (fun t : T n ↦ (X t : ℝ)) = lead n := by
  classical
  have eq (t : T n) : (X t : ℝ) = ∑ e :
      Fin 2 ↪ Fin n, if inside t (singletonP.map (liftP e)) then 1 else 0 := by
    have bij : (univ.filter (fun e : Fin 2 ↪ Fin n ↦ inside t (singletonP.map (liftP e)))).card =
        (obstructions t).card := by
      apply card_bij (fun e _ ↦ (e 0, e 1))
      · intro e h
        apply in_obs.mpr
        exact (mem_filter.mp h).2 _ (mem_map_of_mem _ (mem_singleton_self _))
      · intro e _ f _ h
        apply Function.Embedding.ext
        intro i
        fin_cases i
        · exact congrArg Prod.fst h
        · exact congrArg Prod.snd h
      · intro z h
        let e := Function.Embedding.embFinTwo (in_obs.mp h).1
        refine ⟨e, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · simp only [singletonP, map_singleton, inside, mem_singleton, forall_eq]
          change Missing t (e 0) (e 1)
          simpa only [e, Embedding.embFinTwo_apply_zero, Embedding.embFinTwo_apply_one] using
              in_obs.mp h
        · simp only [e, Embedding.embFinTwo_apply_zero, Embedding.embFinTwo_apply_one]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, bij]
    rfl
  simp_rw [eq]
  rw [avg_sum]
  simp_rw [indicator, ← show ∀ S : Finset (Pair n), prob S = P (fun t ↦ inside t S) from fun _ ↦
    rfl, single_value]
  rw [sum_const, card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul]
  unfold lead
  ring

private def rows {n} (t : T n) := (obstructions t).offDiag.filter (fun z ↦ z.1.1 = z.2.1)

private def cols {n} (t : T n) := (obstructions t).offDiag.filter (fun z ↦ z.1.2 = z.2.2)

private def other {n} (t : T n) := (obstructions t).offDiag.filter (fun z ↦ mix z.1 z.2)

private lemma split_pairs {n} (t : T n) :
    (obstructions t).offDiag.card = (rows t).card + (cols t).card + (other t).card := by
  let s := (obstructions t).offDiag
  have one := card_filter_add_card_filter_not (s := s) (fun z ↦ z.1.1 = z.2.1)
  have two := card_filter_add_card_filter_not (s := s.filter (fun z ↦ z.1.1 ≠ z.2.1)) (fun z ↦
      z.1.2 = z.2.2)
  rw [filter_filter, filter_filter] at two
  have c : s.filter (fun z ↦ z.1.1 ≠ z.2.1 ∧ z.1.2 = z.2.2) = cols t := by
    ext z
    simp only [cols, s, mem_filter, mem_offDiag]
    constructor
    · tauto
    · rintro ⟨⟨a, b, ne⟩, eq⟩
      exact ⟨⟨a, b, ne⟩, fun h ↦ ne (Prod.ext h eq), eq⟩
  rw [c] at two
  change (cols t).card + (other t).card = _ at two
  change (rows t).card + _ = s.card at one
  change s.card = _
  rw [← one, ← two, Nat.add_assoc]

private def triple {V : Type*} {a b c : V} (h : a ≠ b) (g : a ≠ c) (f : b ≠ c) : Fin 3 ↪ V :=
    ⟨![a, b, c], by intro i j eq; fin_cases i <;> fin_cases j <;> simp_all⟩
open scoped Classical in
private lemma row_count {n} (t : T n) :
    (rows t).card = (univ.filter (fun e : Fin 3 ↪ Fin n ↦
    inside t (forkP.map (liftP e)))).card := by
  classical
  symm
  apply card_bij (fun e _ ↦ ((e 0, e 1), (e 0, e 2)))
  · intro e h
    have s := (mem_filter.mp h).2
    have a := s _ (mem_map_of_mem (liftP e) (show (0, 1) ∈ forkP by decide))
    have b := s _ (mem_map_of_mem (liftP e) (show (0, 2) ∈ forkP by decide))
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨in_obs.mpr a, in_obs.mpr b, fun eq ↦
        (by decide : (1 : Fin 3) ≠ 2) (e.injective (congrArg Prod.snd eq))⟩, rfl⟩
  · intro e _ f _ h
    apply Function.Embedding.ext
    intro i
    fin_cases i
    · exact congrArg (Prod.fst ∘ Prod.fst) h
    · exact congrArg (Prod.snd ∘ Prod.fst) h
    · exact congrArg (Prod.snd ∘ Prod.snd) h
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hz
    obtain ⟨mem, eq⟩ := mem_filter.mp hz
    change a = c at eq
    subst c
    obtain ⟨a1, a2, ne⟩ := mem_offDiag.mp mem
    have b1 := in_obs.mp a1
    have b2 := in_obs.mp a2
    let e := triple b1.1 b2.1 (fun h ↦ ne (Prod.ext rfl h))
    refine ⟨e, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    intro z h
    obtain ⟨y, hy, rfl⟩ := mem_map.mp h
    rcases mem_insert.mp hy with rfl | hy
    · exact b1
    · obtain rfl := mem_singleton.mp hy
      exact b2

private lemma row_avg (n : ℕ) : avg (fun t : T n ↦ ((rows t).card : ℝ)) = nextTerm n := by
  classical
  simp_rw [row_count, card_filter, Nat.cast_sum]
  push_cast
  rw [avg_sum]
  simp_rw [indicator, ← show ∀ S : Finset (Pair n), prob S = P (fun t ↦ inside t S) from fun _ ↦
    rfl, fork_value]
  simp only [sum_const, card_univ, Fintype.card_embedding_eq, Fintype.card_fin, nsmul_eq_mul]
  unfold nextTerm
  ring

private def swap2 (n : ℕ) := Equiv.prodComm (Fin n) (Fin n)

private lemma rev_sets {n} (t : T n) :
    (obstructions t).map (swap2 n).toEmbedding = obstructions (reverse t) := by
  ext ⟨a, b⟩
  rw [in_obs, rev_miss]
  simp [swap2, in_obs, Finset.mem_map_equiv]

private lemma rev_rows {n} (t : T n) : (rows (reverse t)).card = (cols t).card := by
  let e := (swap2 n).prodCongr (swap2 n)
  have eq : (cols t).map e.toEmbedding = rows (reverse t) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_map_equiv, cols, rows, mem_filter, mem_offDiag, ← rev_sets]
    change ((a.swap ∈ obstructions t ∧ b.swap ∈ obstructions t ∧ a.swap ≠ b.swap) ∧ a.1 = b.1) ↔ _
    simp [swap2]
  rw [← eq, card_map]

private lemma col_avg (n : ℕ) : avg (fun t : T n ↦ ((cols t).card : ℝ)) = nextTerm n := by
  simp_rw [← rev_rows]
  rw [← row_avg n]
  unfold avg
  congr 1
  exact (revEq _).sum_comp (fun t : T n ↦ ((rows t).card : ℝ))

private lemma P_zero {X : Type*} [Finite X] {p : X → Prop} (h : ∀ x, ¬ p x) : P p = 0 := by
  have : IsEmpty {x // p x} := ⟨fun a ↦ h a.val a.2⟩
  simp [P_eq]

private lemma if_avg {n} (S : Finset (Pair n)) :
    avg (fun t : T n ↦ if S ⊆ obstructions t then 1 else 0) = prob S := by
  classical
  rw [indicator]
  apply P_equiv (Equiv.refl _) (fun x ↦ occ S x)

private lemma other_avg {n} (hn : 6 ≤ n) :
    avg (fun t : T n ↦ ((other t).card : ℝ)) ≤ (n : ℝ) ^ 4 * err n := by
  classical
  let OK (z : Pair n × Pair n) := mix z.1 z.2 ∧ z.1.1 ≠ z.1.2 ∧ z.2.1 ≠ z.2.2
  let U := univ.filter OK
  have row (t : T n) : ((other t).card : ℝ) = ∑ z ∈ U, if {z.1,
      z.2} ⊆ obstructions t then 1 else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext z
    simp only [other, U, OK, mem_filter, mem_univ, true_and, mem_offDiag, insert_subset_iff,
      singleton_subset_iff]
    constructor
    · rintro ⟨⟨a, b, _⟩, m⟩
      exact ⟨⟨m, (in_obs.mp a).1, (in_obs.mp b).1⟩, a, b⟩
    · rintro ⟨⟨m, _, _⟩, a, b⟩
      exact ⟨⟨a, b, fun eq ↦ m.1 (congrArg Prod.fst eq)⟩, m⟩
  simp_rw [row]
  rw [avg_sum]
  simp_rw [if_avg]
  apply (sum_le_sum (g := fun _ ↦ err n) (fun z hz ↦ two_bound hn (mem_filter.mp hz).2.2.1
      (mem_filter.mp hz).2.2.2 (mem_filter.mp hz).2.1)).trans
  rw [sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by unfold err; positivity)
  have le := card_le_univ U
  simp only [Pair, Fintype.card_prod, Fintype.card_fin] at le
  exact_mod_cast (by simpa [pow_succ, mul_assoc] using le : U.card ≤ n ^ 4)

private lemma third_avg {n} (hn : 6 ≤ n) :
    avg (fun t : T n ↦ ((X t).choose 3 : ℝ)) ≤ (n : ℝ) ^ 6 * err n := by
  classical
  let U := (univ : Finset (Pair n)).powersetCard 3
  have row (t : T n) : ((X t).choose 3 : ℝ) = ∑ S ∈ U, if S ⊆ obstructions t then 1 else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, show U.filter (fun S ↦ S ⊆ obstructions t) =
      (obstructions t).powersetCard 3 by ext; simp [U, and_comm], card_powersetCard]
    rfl
  simp_rw [row]
  rw [avg_sum]
  simp_rw [if_avg]
  have col (S) (h : S ∈ U) : prob S ≤ err n := by
    obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := card_eq_three.mp (mem_powersetCard.mp h).2
    by_cases ok : ∀ z ∈ ({a, b, c} : Finset (Pair n)), z.1 ≠ z.2
    · exact three_bound hn (ok _ (by simp)) (ok _ (by simp)) (ok _ (by simp)) ab ac bc
    · rw [prob, P_zero (fun t g ↦ ok (fun z hz ↦ (g z hz).1))]
      unfold err
      positivity
  apply (sum_le_sum col).trans
  rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_prod, Fintype.card_fin]
  apply mul_le_mul_of_nonneg_right _ (by unfold err; positivity)
  have h := Nat.choose_le_pow (n * n) 3
  exact_mod_cast (by simpa [pow_succ, mul_assoc] using h : (n * n).choose 3 ≤ n ^ 6)

private lemma off_count {V : Type*} (s : Finset V) :
    (s.offDiag.card : ℝ) = 2 * (s.card.choose 2 : ℝ) := by
  rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul, Nat.cast_choose_two]
  ring

private lemma second_avg (n : ℕ) : avg (fun t : T n ↦ ((X t).choose 2 : ℝ)) = nextTerm n +
    avg (fun t : T n ↦ ((other t).card : ℝ)) / 2 := by
  have row (t : T n) : 2 * ((X t).choose 2 : ℝ) = ((rows t).card : ℝ) + ((cols t).card : ℝ) +
      ((other t).card : ℝ) := by
    change 2 * ((obstructions t).card.choose 2 : ℝ) = _
    rw [← off_count]
    exact_mod_cast split_pairs t
  have h := congrArg (@avg n) (funext row)
  rw [avg_mul, avg_add, avg_add, row_avg, col_avg] at h
  linarith

private def excess (k : ℕ) : ℝ := (k : ℝ) - (if 0 < k then 1 else 0)

private def double (k : ℕ) : ℝ := if 2 ≤ k then 1 else 0
-- The first two inclusion sums differ from their target only through triples.

private lemma sieve (k : ℕ) : 0 ≤ (k.choose 2 : ℝ) - excess k ∧ (k.choose 2 : ℝ) - excess k ≤ 3 *
    (k.choose 3 : ℝ) ∧ 0 ≤ (k.choose 2 : ℝ) - double k ∧ (k.choose 2 : ℝ) - double k ≤ 3 *
    (k.choose 3 : ℝ) := by
  rcases k with _ | k
  · norm_num [excess, double]
  rcases k with _ | k
  · norm_num [excess, double]
  rcases k with _ | k
  · norm_num [excess, double]
  let m := k + 3
  have l : 3 ≤ m := by
    omega
  have eq := Nat.add_one_mul_choose_eq (m - 1) 2
  have r := Nat.choose_mul_succ_eq (m - 1) 2
  have m0 : m - 1 + 1 = m := by
    omega
  rw [m0] at eq r
  have h : 3 * (m.choose 3 : ℝ) = (m.choose 2 : ℝ) * (m - 2 : ℕ) := by
    exact_mod_cast (by nlinarith only [eq, r] : 3 * m.choose 3 = m.choose 2 * (m - 2))
  have a : 3 * (m.choose 3 : ℝ) ≥ (m.choose 2 : ℝ) := by
    rw [h]
    apply le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast (show 1 ≤ m - 2 by omega))
  change 0 ≤ (m.choose 2 : ℝ) - excess m ∧ _
  simp only [excess, double, ite_eq_left (show 0 < m by omega)]
  have z : 3 ≤ (m : ℝ) := Nat.cast_le.mpr l
  have b : 0 ≤ (m.choose 2 : ℝ) - (m - 1 : ℝ) := by
    rw [Nat.cast_choose_two]
    nlinarith [mul_nonneg (show 0 ≤ (m : ℝ) - 2 by linarith) (show 0 ≤ (m : ℝ) - 1 by linarith)]
  change _ ∧ (m.choose 2 : ℝ) - ((m : ℝ) - 1) ≤ _ ∧ 0 ≤ (m.choose 2 : ℝ) - 1 ∧
      (m.choose 2 : ℝ) - 1 ≤ _
  exact ⟨b, by linarith, by linarith, by linarith⟩

private lemma avg_sub {n} (f g : T n → ℝ) : avg (fun t ↦ f t - g t) = avg f - avg g := by
  simp [avg, sum_sub_distrib, sub_div]

private def failure (n : ℕ) := P (fun t : T n ↦ 0 < X t)

private def many (n : ℕ) := P (fun t : T n ↦ 2 ≤ X t)

private lemma control {n} (hn : 6 ≤ n) :
    |(lead n - failure n) - nextTerm n| ≤ (n : ℝ) ^ 4 * err n + 3 * n ^ 6 * err n ∧
    |many n - nextTerm n| ≤ (n : ℝ) ^ 4 * err n + 3 * n ^ 6 * err n := by
  classical
  have v := third_avg hn
  have o := other_avg hn
  have onon : 0 ≤ avg (fun t : T n ↦ ((other t).card : ℝ)) :=
      div_nonneg (sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have z : 0 ≤ (n : ℝ) ^ 4 * err n := by
    unfold err
    positivity
  have left := avg_mono (n := n) (f := fun _ ↦ 0) (g := fun t ↦ ((X t).choose 2 : ℝ) - excess (X t))
      (fun t ↦ (sieve (X t)).1)
  have right := avg_mono (n := n) (fun t ↦ (sieve (X t)).2.1)
  have l2 := avg_mono (n := n) (f := fun _ ↦ 0) (g := fun t ↦ ((X t).choose 2 : ℝ) - double (X t))
      (fun t ↦ (sieve (X t)).2.2.1)
  have r2 := avg_mono (n := n) (fun t ↦ (sieve (X t)).2.2.2)
  simp only [avg_sub, avg_mul, second_avg] at left right l2 r2
  have ex : avg (fun t : T n ↦ excess (X t)) = lead n - failure n := by
    unfold excess failure
    rw [avg_sub, single_avg, indicator]
  have du : avg (fun t : T n ↦ double (X t)) = many n := indicator (fun t : T n ↦ 2 ≤ X t)
  have zero : avg (fun _ : T n ↦ (0 : ℝ)) = 0 := by
    simp [avg]
  rw [ex] at left right
  rw [du] at l2 r2
  rw [zero] at left l2
  constructor <;> rw [abs_le] <;> constructor <;> linarith

private def star {V : Type*} [DecidableEq V] (s : Finset (V × V)) :=
    ∃ a b c, b ≠ c ∧ s = {(a, b), (a, c)}

private def incoming {V : Type*} [DecidableEq V] (s : Finset (V × V)) :=
    ∃ a b c, b ≠ c ∧ s = {(b, a), (c, a)}

private lemma swap_star {n} (s : Finset (Pair n)) :
    star (s.map (swap2 n).toEmbedding) ↔ incoming s := by
  have inv : (s.map (swap2 n).toEmbedding).map (swap2 n).toEmbedding = s := by
    ext ⟨a, b⟩
    simp [Finset.mem_map_equiv, swap2]
  constructor
  · rintro ⟨a, b, c, ne, e⟩
    refine ⟨a, b, c, ne, ?_⟩
    rw [← inv, e, map_insert, map_singleton]
    rfl
  · rintro ⟨a, b, c, ne, rfl⟩
    exact ⟨a, b, c, ne, by simp [swap2]⟩

private lemma star_size {n} {s : Finset (Pair n)} (h : star s ∨ incoming s) : s.card = 2 := by
  rcases h with ⟨a, b, c, ne, rfl⟩|⟨a, b, c, ne, rfl⟩ <;> rw [card_pair] <;> simp [ne]

private lemma exclusive {n} {s : Finset (Pair n)} (h : star s) : ¬ incoming s := by
  rintro ⟨u, v, w, nw, eq⟩
  obtain ⟨a, b, c, ne, rfl⟩ := h
  have one : (a, b) ∈ ({(v, u), (w, u)} : Finset (Pair n)) := eq ▸ mem_insert_self ..
  have two : (a, c) ∈ ({(v, u), (w, u)} : Finset (Pair n)) := eq ▸ (by simp)
  simp only [mem_insert, mem_singleton, Prod.mk.injEq] at one two
  rcases one with oa | oa <;> rcases two with ob | ob <;> exact ne (oa.2.trans ob.2.symm)

private def shapeP (n : ℕ) := P (fun t : T n ↦ star (obstructions t))

private def dualP (n : ℕ) := P (fun t : T n ↦ incoming (obstructions t))

private def shared (n : ℕ) := P (fun t : T n ↦ star (obstructions t) ∨ incoming (obstructions t))

private lemma symmetry (n) : dualP n = shapeP n :=
    P_equiv (revEq _) (p := fun t : T n ↦ incoming (obstructions t)) (q := fun t ↦
    star (obstructions t)) (fun t ↦ by change _ ↔ star (obstructions (reverse t)); rw [← rev_sets,
    swap_star])

private lemma shared_eq (n) : shared n = 2 * shapeP n := by
  classical
  unfold shared
  erw [← indicator]
  have h (t : T n) : (if star (obstructions t) ∨ incoming (obstructions t) then (1 : ℝ) else 0) =
      (if star (obstructions t) then 1 else 0) + (if incoming (obstructions t) then 1 else 0) := by
    by_cases a : star (obstructions t)
    · simp [a, exclusive a]
    · simp [a]
  simp_rw [h]
  rw [avg_add, indicator, indicator]
  change shapeP n + dualP n = 2 * shapeP n
  rw [symmetry]
  ring

private lemma shared_bd {n} (hn : 6 ≤ n) :
    0 ≤ many n - shared n ∧ many n - shared n ≤ (n : ℝ) ^ 4 * err n + n ^ 6 * err n := by
  classical
  let I (t : T n) := if star (obstructions t) ∨ incoming (obstructions t) then (1 : ℝ) else 0
  have row (t : T n) : 0 ≤ double (X t) - I t ∧ double (X t) - I t ≤ ((other t).card : ℝ) +
      (X t).choose 3 := by
    let s := obstructions t
    by_cases sh : star s ∨ incoming s
    · have e := star_size sh
      change _ ≤ (if 2 ≤ s.card then 1 else 0) - (if star s ∨ incoming s then 1 else 0) ∧ _
      simp only [X, I, double, show (obstructions t) = s from rfl, sh, ite_true, e, le_refl,
        sub_self]
      exact ⟨True.intro, by positivity⟩
    · by_cases low : s.card < 2
      · simp only [double, I, X, show obstructions t = s from rfl, sh, not_le.mpr low,
          ite_false, sub_zero, le_refl, true_and]
        positivity
      · have low' : 2 ≤ s.card := le_of_not_gt low
        have main : 1 ≤ ((other t).card : ℝ) + (X t).choose 3 := by
          rcases eq_or_lt_of_le low' with eq | big
          · obtain ⟨a, b, ab, es⟩ := card_eq_two.mp eq.symm
            have mixAB : mix a b := by
              constructor
              · intro z
                apply sh
                left
                refine ⟨a.1, a.2, b.2, fun g ↦ ab (Prod.ext z g), ?_⟩
                rcases a with ⟨a1, a2⟩
                rcases b with ⟨b1, b2⟩
                simp_all
              · intro z
                apply sh
                right
                refine ⟨a.2, a.1, b.1, fun g ↦ ab (Prod.ext g z), ?_⟩
                rcases a with ⟨a1, a2⟩
                rcases b with ⟨b1, b2⟩
                simp_all
            have pair : (a, b) ∈ other t := mem_filter.mpr ⟨mem_offDiag.mpr ⟨show a ∈ s from
                es ▸ mem_insert_self .., show b ∈ s from es ▸ (by simp), ab⟩, mixAB⟩
            have pos : (1 : ℝ) ≤ (other t).card := by
              exact_mod_cast (card_pos.mpr ⟨_, pair⟩)
            change _ ≤ _ + _
            linarith [Nat.cast_nonneg (α := ℝ) ((X t).choose 3)]
          · have h : 1 ≤ (X t).choose 3 := Nat.choose_pos big
            have z : (1 : ℝ) ≤ (X t).choose 3 := by
              exact_mod_cast h
            linarith [Nat.cast_nonneg (α := ℝ) (other t).card]
        change _ ≤ (if 2 ≤ s.card then 1 else 0) - (if star s ∨ incoming s then 1 else 0) ∧ _
        simp only [X, I, double, show (obstructions t) = s from rfl, sh, ite_false, low', ite_true,
          sub_zero]
        exact ⟨zero_le_one, main⟩
  have l := avg_mono (n := n) (f := fun _ ↦ 0) (fun t ↦ (row t).1)
  have h := avg_mono (n := n) (fun t ↦ (row t).2)
  have d : avg (fun t : T n ↦ double (X t)) = many n := indicator (fun t : T n ↦ 2 ≤ X t)
  have s : avg I = shared n := indicator (fun t : T n ↦
      star (obstructions t) ∨ incoming (obstructions t))
  rw [avg_sub, d, s] at l h
  rw [avg_add] at h
  exact ⟨by simpa [avg] using l, h.trans (add_le_add (other_avg hn) (third_avg hn))⟩

private lemma positive {n} (h : 3 ≤ n) : 0 < nextTerm n := by
  have pos := Nat.descFactorial_pos.mpr h
  unfold nextTerm
  positivity

private lemma negligible (k : ℕ) : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * err n / nextTerm n) atTop
    (𝓝 0) := by
  let c : ℝ := 4 * (5 / 8) ^ 3 / (9 / 16) ^ 6
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one k (by norm_num : 0 ≤ (9 /
      10 : ℝ)) (by norm_num : (9 / 10 : ℝ) < 1)).const_mul c
  rw [mul_zero] at lim
  apply squeeze_zero' _ _ lim <;> filter_upwards [eventually_ge_atTop 6] with n hn
  · unfold err
    exact div_nonneg (by positivity) (positive (by omega)).le
  · have h : (1 : ℝ) ≤ n.descFactorial 3 := by
      exact_mod_cast (Nat.descFactorial_pos.mpr (show 3 ≤ n by omega))
    have a : (9 / 16 : ℝ) ^ (n - 6) * (9 / 16) ^ 6 = (9 / 16) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hn]
    have b : (5 / 8 : ℝ) ^ (n - 3) * (5 / 8) ^ 3 = (5 / 8) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : 3 ≤ n)]
    have goal : (n : ℝ) ^ k * err n / nextTerm n * (n.descFactorial 3 : ℝ) = c * ((n : ℝ) ^ k * (9 /
        10 : ℝ) ^ n) := by
      rw [show (9 / 10 : ℝ) ^ n = ((9 / 16 : ℝ) ^ n) / (5 / 8 : ℝ) ^ n by rw [← div_pow]; norm_num]
      unfold c err nextTerm
      rw [← a, ← b]
      field_simp
    change _ ≤ c * ((n : ℝ) ^ k * (9 / 10 : ℝ) ^ n)
    rw [← goal]
    apply le_mul_of_one_le_right _ h
    apply div_nonneg _ (positive (by omega)).le
    unfold err
    positivity

private lemma normalized {f : ℕ → ℝ} (bound : ∀ n, 6 ≤ n → |f n - nextTerm n| ≤ (n : ℝ) ^ 4 *
    err n + 3 * n ^ 6 * err n) : Tendsto (fun n ↦ f n / nextTerm n) atTop (𝓝 1) := by
  have b := (negligible 4).add ((negligible 6).const_mul 3)
  norm_num only [mul_zero, add_zero] at b
  have d : Tendsto (fun n ↦ |f n / nextTerm n - 1|) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _ ↦ abs_nonneg _)) _ b
    filter_upwards [eventually_ge_atTop 6] with n hn
    have pos := positive (show 3 ≤ n by omega)
    rw [← div_self pos.ne', ← sub_div, abs_div, abs_of_pos pos]
    have z := div_le_div_of_nonneg_right (bound n hn) pos.le
    apply z.trans_eq
    ring
  have neg := d.neg
  rw [neg_zero] at neg
  have v := tendsto_of_tendsto_of_tendsto_of_le_of_le' neg d (Eventually.of_forall (fun n ↦
      neg_abs_le _)) (Eventually.of_forall (fun n ↦ le_abs_self _))
  have h := v.add (tendsto_const_nhds (x := (1 : ℝ)))
  simpa only [zero_add, sub_add_cancel] using h

private lemma gap_lim : Tendsto (fun n ↦ (lead n - failure n) / nextTerm n) atTop (𝓝 1) :=
    normalized (fun _ h ↦ (control h).1)

private lemma multi_lim : Tendsto (fun n ↦ many n / nextTerm n) atTop (𝓝 1) :=
    normalized (fun _ h ↦ (control h).2)

private lemma share_lim : Tendsto (fun n ↦ shared n / nextTerm n) atTop (𝓝 1) := by
  have b := (negligible 4).add (negligible 6)
  rw [add_zero] at b
  have d : Tendsto (fun n ↦ (many n - shared n) / nextTerm n) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ b <;> filter_upwards [eventually_ge_atTop 6] with n hn
    · exact div_nonneg (shared_bd hn).1 (positive (by omega)).le
    · rw [← add_div]
      exact div_le_div_of_nonneg_right (shared_bd hn).2 (positive (by omega)).le
  have h := multi_lim.sub d
  rw [sub_zero] at h
  apply h.congr
  intro n
  ring

private lemma cond_lim : Tendsto (fun n ↦ shared n / many n) atTop (𝓝 1) := by
  have h := share_lim.div multi_lim one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 3] with n hn
  have nz := (positive hn).ne'
  change (shared n / nextTerm n) / (many n / nextTerm n) = _
  field_simp

private lemma next_small : Tendsto (fun n ↦ nextTerm n / lead n) atTop (𝓝 0) := by
  let c : ℝ := (1 / 2) * (3 / 4) ^ 2 / (5 / 8) ^ 3
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one 1 (by norm_num : 0 ≤ (5 /
      6 : ℝ)) (by norm_num : (5 / 6 : ℝ) < 1)).const_mul c
  rw [mul_zero] at lim
  apply squeeze_zero' _ _ lim <;> filter_upwards [eventually_ge_atTop 3] with n hn
  · unfold nextTerm lead
    positivity
  · have d : (n.descFactorial 2 : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
    have a : (5 / 8 : ℝ) ^ (n - 3) * (5 / 8) ^ 3 = (5 / 8) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hn]
    have b : (3 / 4 : ℝ) ^ (n - 2) * (3 / 4) ^ 2 = (3 / 4) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ n)]
    have eq : nextTerm n / lead n = c * ((n - 2 : ℕ) : ℝ) * (5 / 6 : ℝ) ^ n := by
      unfold nextTerm lead c
      rw [show n.descFactorial 3 = (n - 2) * n.descFactorial 2 from Nat.descFactorial_succ ..,
        Nat.cast_mul, show (5 / 6 : ℝ) ^ n = (5 / 8 : ℝ) ^ n / (3 /
        4 : ℝ) ^ n by rw [← div_pow]; norm_num, ← a, ← b]
      field_simp
      norm_num
    rw [eq]
    change _ ≤ c * ((n : ℝ) ^ 1 * (5 / 6 : ℝ) ^ n)
    rw [pow_one, ← mul_assoc]
    have cn : 0 ≤ c := by
      norm_num [c]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        (Nat.sub_le ..)) cn) (by positivity)

private lemma fail_lim : Tendsto (fun n ↦ failure n / lead n) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (gap_lim.mul next_small)
  rw [mul_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 3] with n hn
  have a := positive hn
  have b : 0 < lead n := by
    unfold lead
    have d : 0 < n.descFactorial 2 := Nat.descFactorial_pos.mpr (by omega)
    positivity
  change 1 - (lead n - failure n) / nextTerm n * (nextTerm n / lead n) = _
  field_simp
  ring

private lemma one_way : Tendsto (fun n ↦ shapeP n / many n) atTop (𝓝 (1 / 2 : ℝ)) := by
  have h := cond_lim.div_const 2
  apply h.congr
  intro n
  rw [shared_eq]
  ring

/-- **Uniform labeled tournament probability.** The argument is evaluated on all equally
likely tournament orientations, not on isomorphism classes.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*, Cambridge University Press,
2015, DOI 10.1017/CBO9781316339831, Exercise 11.3.4 (not read; unverified), for the fair model only.
-/
public def probability (n : ℕ) (p : Tournament (Fin n) → Prop) : ℝ := P p

/-- **The bit model agrees with the uniform tournament law.** One fair bit per unordered
pair suffices, with no multiplicity from relabeling or redundant diagonal coordinates.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*, Cambridge University Press,
2015, DOI 10.1017/CBO9781316339831, Exercise 11.3.4 (not read; unverified), for the model only. -/
public theorem probability_bits (n : ℕ) (p : Tournament (Fin n) → Prop) :
    probability n p = (Nat.card {w : ((j : Fin n) × Fin j.val) → Bool // p (ofBits w)} : ℝ) /
      Nat.card (((j : Fin n) × Fin j.val) → Bool) := by
  change P p = _
  rw [← P_equiv (bitsEq n) (q := p) (p := fun w ↦ p (ofBits w)) (fun _ ↦ Iff.rfl), P_eq]

/-- **A missing pair is a covering comparison.** The target beats both the source and
every out-neighbor of the source; conversely this excludes all paths of length at most two.

Source: the direct path interpretation of the obstruction in the model of A. Frieze and M. Karoński,
*Introduction to Random Graphs*, Cambridge University Press, 2015, DOI 10.1017/CBO9781316339831,
Exercise 11.3.4 (not read; unverified). -/
public theorem missing_iff {V} (t : Tournament V) (a b : V) :
    Missing t a b ↔ t.edge b a = true ∧ ∀ x, t.edge a x = true → t.edge b x = true := cover t a b

/-- **Joint probability for a prescribed family of obstructions.** Embed $k$ marked labels
in the tournament. Let $p$ be the probability that all prescribed pairs are missing in
the uniform tournament on the marked labels alone. Let $c$ be the number of binary
columns satisfying every prescribed implication $f(a)\Rightarrow f(b)$. The joint
probability on $n$ labels is $p(c/2^k)^{n-k}$, including zero for an impossible
internal pattern. Comparisons among outside labels are unrestricted.

Source: derived here by splitting the uniform orientation into internal and cross edges. -/
public theorem pattern_probability {n k : ℕ} (e : Fin k ↪ Fin n) (s : Finset (Fin k × Fin k)) :
    probability n (fun t ↦ ∀ z ∈ s, Missing t (e z.1) (e z.2)) =
      probability k (fun t ↦ ∀ z ∈ s, Missing t z.1 z.2) *
        (((univ.filter (fun f : Fin k → Bool ↦ ∀ z ∈ s, f z.1 = true → f z.2 = true)).card : ℝ) /
          2 ^ k) ^ (n - k) := by
  have h := pattern e s
  rw [pat_eq] at h
  change P _ = prob s * ((bitCount s : ℝ) / 2 ^ k) ^ (n - k)
  rw [← h]
  apply P_equiv (Equiv.refl _) (fun t ↦ ?_)
  change _ ↔ inside t (s.map (liftP e))
  constructor
  · intro g z hz
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hz
    exact g v hv
  · intro g z hz
    exact g _ (mem_map_of_mem _ hz)

/-- **One fixed missing ordered pair.** The comparison is forced and each outside
vertex allows exactly three of its four possible orientation patterns.

Source: derived here for the fair tournament of A. Frieze and M. Karoński, *Introduction to Random
Graphs*, Cambridge University Press, 2015, DOI 10.1017/CBO9781316339831, Exercise 11.3.4
(not read; unverified). -/
public theorem single_pair {n} (a b : Fin n) (h : a ≠ b) :
    probability n (fun t ↦ Missing t a b) = (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ (n - 2) := by
  let e := Function.Embedding.embFinTwo h
  rw [← single_value e]
  change P _ = P _
  apply P_equiv (Equiv.refl _) (fun t ↦ ?_)
  simp only [inside, singletonP, map_singleton, mem_singleton, forall_eq]
  change Missing t a b ↔ Missing t (e 0) (e 1)
  rw [Embedding.embFinTwo_apply_zero, Embedding.embFinTwo_apply_one]

/-- **The two fixed forks.** Two different targets missed by the same source, or
two different sources missing the same target, have the same probability. For three
distinct labels each fork has probability $(1/4)(5/8)^{n-3}$: the two required arcs
contribute $1/4$ and each outside vertex admits five of eight comparison columns.

Source: derived here by fixing the three marked labels. -/
public theorem fixed_fork {n} (a b c : Fin n) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    let f := (1 / 4 : ℝ) * (5 / 8 : ℝ) ^ (n - 3)
    probability n (fun t ↦ Missing t a b ∧ Missing t a c) = f ∧
    probability n (fun t ↦ Missing t b a ∧ Missing t c a) = f := by
  let e := triple ab ac bc
  constructor
  · rw [← fork_value e]
    change P _ = P _
    apply P_equiv (Equiv.refl _) (fun t ↦ ?_)
    simp [inside, forkP, liftP, e, triple]
    rfl
  · rw [← incoming_value e]
    change P _ = P _
    apply P_equiv (Equiv.refl _) (fun t ↦ ?_)
    simp [inside, incomingP, liftP, e, triple]
    rfl

/-- **Expected obstruction count.** There are $(n)_2$ ordered pairs. The falling
factorial makes the expression zero at the empty and singleton endpoints.

Source: derived here by summing the fixed-pair law. -/
@[expose] public def expectedCount (n : ℕ) : ℝ :=
    (n.descFactorial 2 : ℝ) * (1 / 2) * (3 / 4) ^ (n - 2)

/-- **Correction from forks.** Each choice of central label and unordered pair of leaves
has two possible directions. This term sums their joint probabilities, without
assuming independence of nearby comparisons.

Source: derived here by classifying overlaps. -/
@[expose] public def forkTerm (n : ℕ) : ℝ := (n.descFactorial 3 : ℝ) * (1 / 4) * (5 / 8) ^ (n - 3)

/-- **First moment under independent orientations.** The average is over all bit tables,
with one bit per unordered pair and with both directions of an obstruction distinguished.

Source: derived here for the uniform model of A. Frieze and M. Karoński, *Introduction to Random
Graphs*, Cambridge University Press, 2015, DOI 10.1017/CBO9781316339831, Exercise 11.3.4
(not read; unverified). -/
public theorem first_moment (n : ℕ) :
    (∑ w : ((j : Fin n) × Fin j.val) → Bool, ((obstructions (ofBits w)).card : ℝ)) /
      Fintype.card (((j : Fin n) × Fin j.val) → Bool) = expectedCount n := by
  rw [← show lead n = expectedCount n from rfl, ← single_avg]
  unfold avg
  rw [Fintype.card_congr (bitsEq n)]
  congr 1
  exact (bitsEq n).sum_comp (fun t ↦ (X t : ℝ))

/-- **Two leading orders of failure of two-step reachability.** A tournament fails
when some ordered pair cannot be joined in one or two steps. Its probability is
asymptotic to the expected number of missing pairs, but the positive difference
between the mean and that probability is asymptotic to the smaller fork term.

Source: derived here by controlling the second and third inclusion sums. -/
public theorem failure_asymptotics :
    let f (n : ℕ) := probability n (fun t ↦ 0 < (obstructions t).card)
    Tendsto (fun n ↦ f n / expectedCount n) atTop (𝓝 1) ∧
    Tendsto (fun n ↦ (expectedCount n - f n) / forkTerm n) atTop (𝓝 1) := ⟨fail_lim, gap_lim⟩

/-- **Two witnesses with a shared endpoint.** For `true`, the entire obstruction set
is two missing pairs with the same source; for `false`, they share the target instead.
The two other labels must differ. No disjoint or additional witness is allowed.

Source: derived here for the conditional obstruction law. -/
public def exactFork {n} (t : Tournament (Fin n)) (out : Bool) : Prop :=
  if out then ∃ a b c, b ≠ c ∧ obstructions t = {(a, b), (a, c)}
  else ∃ a b c, b ≠ c ∧ obstructions t = {(b, a), (c, a)}

/-- **Conditional shape of multiple obstructions.** The probability of at least two
witnesses is asymptotic to the fork term. Given this rare event, exactly two with
one shared endpoint has probability tending to one. Each direction has limiting
conditional probability one half; their probabilities agree even at finite order.

Source: derived here using the uniform tournament of A. Frieze and M. Karoński, *Introduction to
Random Graphs*, Cambridge University Press, 2015, DOI 10.1017/CBO9781316339831, Exercise 11.3.4
(not read; unverified). The error bound counts triples of distinct obstructions, not triples
allowing repetitions. -/
public theorem multiple_obstructions :
    let m (n : ℕ) := probability n (fun t ↦ 2 ≤ (obstructions t).card)
    let s (n : ℕ) (b : Bool) := probability n (fun t ↦ exactFork t b)
    Tendsto (fun n ↦ m n / forkTerm n) atTop (𝓝 1) ∧
    Tendsto (fun n ↦ probability n (fun t ↦ exactFork t true ∨ exactFork t false) / m n)
      atTop (𝓝 1) ∧ (∀ n, s n true = s n false) ∧
    ∀ b, Tendsto (fun n ↦ s n b / m n) atTop (𝓝 (1 / 2 : ℝ)) := by
  dsimp only
  refine ⟨multi_lim, cond_lim, fun n ↦ (symmetry n).symm, ?_⟩
  intro b
  cases b
  · change Tendsto (fun n ↦ dualP n / many n) atTop _
    simpa only [symmetry] using one_way
  · exact one_way

end
end MathlibExt.Probability.RandomTournamentTwoStepObstructions

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import MathlibExt.GroupTheory.HyperbolicGroup
public import MathlibExt.GroupTheory.WordProblemSolvableShared
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Rify

/-!
# Finite presentations and the word problem for hyperbolic groups

A word-hyperbolic group is finitely presented. The four-point inequality gives a shortcut
across each sufficiently long closed word, so the bounded-length relations normally generate
the kernel of the presentation map. The same shortcut splits a long null word into two
shorter ones. Starting with the finite table of short null words, we enumerate these cuts
by length to recognize the identity, then translate words in any other finite marking.
-/

namespace MathlibExt.GroupTheory.HyperbolicGroupWanted

open FreeGroup (mk invRev invRev_length mul_mk inv_mk)

section

variable {G ι : Type*} [Group G] (P : Group.Generators G ι)

-- The corners of the loop are 1, a, a*b, and a*b*c. If both diagonals had length at
-- least 2*k, their sum would violate the four-point bound for the opposite sides.
private theorem short_diagonal {δ : ℝ}
    (hδ : @Metric.IsDeltaHyperbolic G P.normedGroup.toPseudoMetricSpace δ)
    {k : ℕ} (hk : δ + 3 < k) (a b c d : G) (h : a * b * c * d = 1)
    (ha : P.wordLength a ≤ k + 3) (hb : P.wordLength b ≤ k + 3)
    (hc : P.wordLength c ≤ k + 3) (hd : P.wordLength d ≤ k + 3) :
    P.wordLength (a * b) < 2 * k ∨ P.wordLength (b * c) < 2 * k := by
  let _ := P.normedGroup
  have step (x y : G) : dist x (x * y) = (P.wordLength y : ℝ) := by
    rw [dist_eq_norm_inv_mul, inv_mul_cancel_left]
    rfl
  have origin (x : G) : dist 1 x = (P.wordLength x : ℝ) := by simpa using step 1 x
  have diag : dist a (a * b * c) = (P.wordLength (b * c) : ℝ) := by
    rw [mul_assoc, step]
  have four := hδ.four_point 1 a (a * b) (a * b * c)
  simp only [Metric.gromovProduct_eq, origin, diag, step] at four
  rw [eq_inv_of_mul_eq_one_left h, P.wordLength_inv] at four
  by_contra! hlong
  obtain ⟨h₁, h₂⟩ := hlong
  rify at ha hb hc hd h₁ h₂
  rw [min_def] at four
  split at four <;> linarith

-- Peel off three arcs of length k. The fourth contains the remainder modulo four.
private theorem split_quarters {α : Type*} (w : List α) (k : ℕ) (hk : k = w.length / 4) :
    ∃ a b c d : List α, w = a ++ b ++ c ++ d ∧
      a.length = k ∧ b.length = k ∧ c.length = k ∧ k ≤ d.length ∧ d.length ≤ k + 3 := by
  have peel (l : List α) (hl : k ≤ l.length) :
      ∃ x y : List α, l = x ++ y ∧ x.length = k :=
    ⟨_, _, (l.take_append_drop k).symm, by simp [Nat.min_eq_left hl]⟩
  obtain ⟨a, s, rfl, ha⟩ := peel w (by omega)
  simp only [List.length_append] at hk
  obtain ⟨b, t, rfl, hb⟩ := peel s (by omega)
  simp only [List.length_append] at hk
  obtain ⟨c, d, rfl, hc⟩ := peel t (by omega)
  simp only [List.length_append] at hk
  exact ⟨a, b, c, d, by simp [List.append_assoc], ha, hb, hc, by omega, by omega⟩

-- Write the loop as a prefix, an arc, and a suffix. A diagonal from the beginning
-- to the end of the arc is shorter than both the arc and its cyclic complement.
private theorem exists_shortcut {δ : ℝ}
    (hδ : @Metric.IsDeltaHyperbolic G P.normedGroup.toPseudoMetricSpace δ)
    {K : ℕ} (hK : δ + 3 < K) (w : List (ι × Bool)) (hn : 4 * K ≤ w.length)
    (hw : P.wordProd w = 1) :
    ∃ a u b s : List (ι × Bool), w = a ++ u ++ b ∧ s.length < u.length ∧
      s.length < (b ++ a).length ∧ P.wordProd (u ++ invRev s) = 1 ∧
      P.wordProd (s ++ (b ++ a)) = 1 := by
  let k := w.length / 4
  have hk : K ≤ k := by dsimp [k]; omega
  obtain ⟨a, b, c, d, hsplit, ha, hb, hc, hd, hd'⟩ := split_quarters w k rfl
  have hwhole := hw
  rw [hsplit] at hw
  simp only [P.wordProd_append] at hw
  have arc (t : List (ι × Bool)) (ht : t.length ≤ k + 3) :
      P.wordLength (P.wordProd t) ≤ k + 3 := (P.wordLength_wordProd_le t).trans ht
  have diag := short_diagonal P hδ (hK.trans_le (by exact_mod_cast hk)) _ _ _ _ hw
    (arc a (by omega)) (arc b (by omega)) (arc c (by omega)) (arc d hd')
  have cut (x u y : List (ι × Bool)) (hx : w = x ++ u ++ y)
      (hu : 2 * k ≤ u.length) (hv : 2 * k ≤ (y ++ x).length)
      (hdiag : P.wordLength (P.wordProd u) < 2 * k) :
      ∃ a u b s : List (ι × Bool), w = a ++ u ++ b ∧ s.length < u.length ∧
        s.length < (b ++ a).length ∧ P.wordProd (u ++ invRev s) = 1 ∧
        P.wordProd (s ++ (b ++ a)) = 1 := by
    obtain ⟨s, hs, he⟩ := P.exists_isGeodesic (P.wordProd u)
    have hlen : s.length = P.wordLength (P.wordProd u) := he ▸ hs.eq.symm
    have loop : P.wordProd x * P.wordProd u * P.wordProd y = 1 := by
      simpa only [hx, P.wordProd_append] using hwhole
    exact ⟨x, u, y, s, hx, by omega, by omega,
      by rw [P.wordProd_append, P.wordProd_invRev, he, mul_inv_cancel],
      by simpa only [P.wordProd_append, he, mul_assoc] using
          (mul_eq_one_comm.mp (by simpa only [mul_assoc] using loop) :
            (P.wordProd u * P.wordProd y) * P.wordProd x = 1)⟩
  rcases diag with h | h
  · exact cut [] (a ++ b) (c ++ d) (by simpa [List.append_assoc] using hsplit)
      (by simp; omega) (by simp; omega) (by rwa [P.wordProd_append])
  · exact cut a (b ++ c) d (by simpa [List.append_assoc] using hsplit)
      (by simp; omega) (by simp; omega) (by rwa [P.wordProd_append])

private theorem kill_loops {δ : ℝ}
    (hδ : @Metric.IsDeltaHyperbolic G P.normedGroup.toPseudoMetricSpace δ)
    {K : ℕ} (hK : δ + 3 < K) {H : Type*} [Group H] (q : FreeGroup ι →* H)
    (short : ∀ w : List (ι × Bool), w.length < 4 * K → P.wordProd w = 1 → q (mk w) = 1)
    (w : List (ι × Bool)) (hw : P.wordProd w = 1) : q (mk w) = 1 := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_cases hn : n < 4 * K
    · exact short w (by omega) hw
    obtain ⟨a, u, b, s, rfl, hu, hv, hl, hr⟩ := exists_shortcut P hδ hK w (by omega) hw
    simp only [List.length_append] at hlen hv
    have l := ih _ (show (u ++ invRev s).length < n by simp; omega) _ hl rfl
    have r := ih _ (show (s ++ (b ++ a)).length < n by simp; omega) _ hr rfl
    simp only [← mul_mk, ← inv_mk, map_mul, map_inv, mul_assoc] at l r ⊢
    rw [eq_of_mul_inv_eq_one l]
    exact mul_eq_one_comm.mp (by simpa only [mul_assoc] using r :
      (q (mk s) * q (mk b)) * q (mk a) = 1)

end

/-- **Hyperbolic groups are finitely presented** (Gromov, *Hyperbolic groups*, 1987,
Corollary 2.2.A of Rips's theorem 2.2). -/
public theorem isFinitelyPresented_of_isHyperbolic {G : Type*} [Group G]
    (h : Group.IsHyperbolic G) : Group.IsFinitelyPresented G := by
  obtain ⟨ι, _, P, δ, hδ⟩ := h
  obtain ⟨K, hK⟩ := exists_nat_gt (δ + 3)
  let words := {w : List (ι × Bool) | w.length < 4 * K ∧ P.wordProd w = 1}
  let rels := mk '' words
  have hfin : words.Finite := (List.finite_length_lt _ _).subset fun _ hw => hw.1
  apply Group.IsFinitelyPresented.of_surjective P.lift P.lift_surjective
  refine ⟨rels, hfin.image _, le_antisymm (Subgroup.normalClosure_le_normal ?_) ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact hw.2
  · intro x hx
    obtain ⟨w, rfl⟩ := (Quot.mk_surjective x : ∃ w, mk w = x)
    apply PresentedGroup.mk_eq_one_iff.mp
    exact kill_loops P hδ hK (PresentedGroup.mk rels)
      (fun s hs he => PresentedGroup.one_of_mem ⟨s, ⟨hs, he⟩, rfl⟩) w hx

section Decision

variable {ι : Type*}

private abbrev Word (ι : Type*) := List (ι × Bool)

-- All words of length at most the bound, including the empty word at every stage.
private def boundedWords {α : Type*} (letters : List α) : ℕ → List (List α)
  | 0 => [[]]
  | n + 1 => [] :: letters.flatMap fun a => (boundedWords letters n).map (a :: ·)

private theorem mem_boundedWords {α : Type*} (letters : List α) (all : ∀ a, a ∈ letters)
    (n : ℕ) (w : List α) : w ∈ boundedWords letters n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [boundedWords]
  | succ n ih =>
    cases w with
    | nil => simp [boundedWords]
    | cons a w => simp [boundedWords, List.mem_flatMap, List.mem_map, ih, all]

private theorem primrec_boundedWords {α : Type*} [Primcodable α] (letters : List α) :
    Primrec (boundedWords letters) := by
  refine (Primrec.nat_rec₁ (α := List (List α)) [[]] (f := fun _ t =>
    [] :: letters.flatMap fun a => t.map (a :: ·)) ?_).of_eq ?_
  · change Primrec fun p : ℕ × List (List α) =>
      [] :: letters.flatMap fun a => p.2.map (a :: ·)
    refine Primrec.list_cons.comp (.const []) (Primrec.list_flatMap (.const letters) ?_)
    change Primrec fun p : (ℕ × List (List α)) × α => p.1.2.map (p.2 :: ·)
    exact Primrec.list_map (Primrec.snd.comp .fst) <|
      Primrec.list_cons.comp₂ (Primrec.snd.comp₂ .left) .right
  · intro n
    induction n <;> simp [boundedWords, *]

private theorem primrec_product {α β : Type*} [Primcodable α] [Primcodable β] :
    Primrec₂ (List.product : List α → List β → List (α × β)) := by
  change Primrec fun p : List α × List β => p.1.flatMap fun a => p.2.map (a, ·)
  refine Primrec.list_flatMap .fst ?_
  change Primrec fun p : (List α × List β) × α => p.1.2.map (p.2, ·)
  exact Primrec.list_map (Primrec.snd.comp .fst) <|
    Primrec₂.pair.comp₂ (Primrec.snd.comp₂ .left) .right

private abbrev Cut (ι : Type*) := (Word ι × Word ι) × (Word ι × Word ι)

-- A cut is ((prefix, arc), (suffix, connector)). Its two tests are on closed words.
private def boundary (q : Cut ι) := q.1.1 ++ q.1.2 ++ q.2.1
private def leftLoop (q : Cut ι) := q.1.2 ++ invRev q.2.2
private def rightLoop (q : Cut ι) := q.2.2 ++ (q.2.1 ++ q.1.1)

private def fits (q : Cut ι) (known : List (Word ι)) : Prop :=
  q.2.2.length < q.1.2.length ∧ q.2.2.length < (q.2.1 ++ q.1.1).length ∧
  leftLoop q ∈ known ∧ rightLoop q ∈ known

private theorem primrec_fits [Primcodable ι] : PrimrecRel (fits (ι := ι)) := by
  open Primrec in
  have a : Primrec (fun q : Cut ι => q.1.1) := fst.comp fst
  have u : Primrec (fun q : Cut ι => q.1.2) := snd.comp fst
  have b : Primrec (fun q : Cut ι => q.2.1) := fst.comp snd
  have s : Primrec (fun q : Cut ι => q.2.2) := snd.comp snd
  have hInv : Primrec (invRev : Word ι → Word ι) := list_reverse.comp
    (list_map .id ((fst.pair (Primrec.not.comp snd)).comp₂ .right))
  have hmem : PrimrecRel (fun (w : Word ι) (ws : List (Word ι)) => w ∈ ws) :=
    Primrec.eq.exists_mem_list.swap.of_eq fun _ _ => by simp
  exact ((nat_lt.comp (list_length.comp (s.comp fst)) (list_length.comp (u.comp fst))).and
    ((nat_lt.comp (list_length.comp (s.comp fst))
      ((list_length.comp (list_append.comp b a)).comp fst)).and
    ((hmem.comp ((list_append.comp u (hInv.comp s)).comp fst) snd).and
      (hmem.comp ((list_append.comp s (list_append.comp b a)).comp fst) snd))))

private def cutsFrom (ws : List (Word ι)) : List (Cut ι) :=
  let pairs := ws.product ws
  pairs.product pairs

private instance [DecidableEq ι] (q : Cut ι) (known : List (Word ι)) :
    Decidable (fits q known) := by unfold fits; infer_instance

private def extend [DecidableEq ι] (letters : List (ι × Bool)) (bound : ℕ)
    (known : List (Word ι)) : List (Word ι) :=
  known ++ ((cutsFrom (boundedWords letters bound)).filter (fits · known)).map boundary

private def table [DecidableEq ι] (letters : List (ι × Bool))
    (short : List (Word ι)) : ℕ → List (Word ι) :=
  Nat.rec short fun n known => extend letters (n + 1) known

private theorem primrec_table [Primcodable ι] [DecidableEq ι] (letters : List (ι × Bool))
    (short : List (Word ι)) :
    Primrec (table letters short) := by
  classical
  have pairs : Primrec fun ws : List (Word ι) => ws.product ws := primrec_product.comp .id .id
  have cuts : Primrec (cutsFrom (ι := ι)) := primrec_product.comp pairs pairs
  have bd : Primrec (boundary (ι := ι)) := Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.fst.comp .fst) (Primrec.snd.comp .fst))
    (Primrec.fst.comp .snd)
  apply Primrec.nat_rec₁
  change Primrec fun p : ℕ × List (Word ι) => p.2 ++
    ((cutsFrom (boundedWords letters (p.1 + 1))).filter (fits · p.2)).map boundary
  exact Primrec.list_append.comp .snd (Primrec.list_map
    (primrec_fits.listFilter.comp (cuts.comp ((primrec_boundedWords letters).comp
      (Primrec.succ.comp .fst))) .snd) (bd.comp₂ .right))

private theorem memProd {α β : Type*} {x : α} {y : β} {xs : List α} {ys : List β} :
    (x, y) ∈ xs.product ys ↔ x ∈ xs ∧ y ∈ ys := List.mem_product

private theorem mem_extend [DecidableEq ι] (letters : List (ι × Bool))
    (all : ∀ x, x ∈ letters) (n : ℕ) (known : List (Word ι)) (w : Word ι) :
    w ∈ extend letters n known ↔ w ∈ known ∨
      ∃ a u b s : Word ι, a.length ≤ n ∧ u.length ≤ n ∧ b.length ≤ n ∧ s.length ≤ n ∧
        s.length < u.length ∧ s.length < (b ++ a).length ∧
        u ++ invRev s ∈ known ∧ s ++ (b ++ a) ∈ known ∧ a ++ u ++ b = w := by
  simp only [extend, List.mem_append, List.mem_map, List.mem_filter, Prod.exists,
    cutsFrom, memProd, mem_boundedWords letters all, fits, leftLoop, rightLoop, boundary,
    and_assoc]
  congr! 7
  simp [and_assoc]

variable {G : Type*} [Group G] (P : Group.Generators G ι)

private theorem table_sound [DecidableEq ι] (letters : List (ι × Bool)) (all : ∀ x, x ∈ letters)
    (short : List (Word ι)) (base : ∀ w ∈ short, P.wordProd w = 1) (n : ℕ) :
    ∀ w ∈ table letters short n, P.wordProd w = 1 := by
  induction n with
  | zero => exact base
  | succ n ih =>
    intro w hw
    rcases (mem_extend letters all (n + 1) _ w).mp hw with h | h
    · exact ih w h
    · obtain ⟨a, u, b, s, _, _, _, _, _, _, hl, hr, rfl⟩ := h
      have l := ih _ hl
      have r := ih _ hr
      simp only [P.wordProd_append, P.wordProd_invRev] at l r ⊢
      rw [eq_of_mul_inv_eq_one l, mul_assoc]
      exact mul_eq_one_comm.mp (by simpa only [mul_assoc] using r :
        (P.wordProd s * P.wordProd b) * P.wordProd a = 1)

private theorem table_complete [DecidableEq ι] (letters : List (ι × Bool))
    (all : ∀ x, x ∈ letters) {δ : ℝ}
    (hδ : @Metric.IsDeltaHyperbolic G P.normedGroup.toPseudoMetricSpace δ)
    {K : ℕ} (hK : δ + 3 < K) (short : List (Word ι))
    (base : ∀ w : Word ι, w.length < 4 * K → P.wordProd w = 1 → w ∈ short)
    (n : ℕ) (w : Word ι) (hn : w.length ≤ n) (hw : P.wordProd w = 1) :
    w ∈ table letters short n := by
  have hpos := hδ.1
  have hp : 0 < K := by exact_mod_cast (show (0 : ℝ) < K by linarith)
  have keep (j : ℕ) (v : Word ι) (hv : v ∈ short) : v ∈ table letters short j := by
    induction j with
    | zero => exact hv
    | succ j ih => exact (mem_extend letters all _ _ _).mpr (Or.inl ih)
  induction n generalizing w with
  | zero => exact base w (by omega) hw
  | succ n ih =>
    by_cases hshort : w.length < 4 * K
    · exact keep _ _ (base _ hshort hw)
    obtain ⟨a, u, b, s, rfl, hu, hv, hl, hr⟩ := exists_shortcut P hδ hK w (by omega) hw
    simp only [List.length_append] at hn hv
    apply (mem_extend letters all _ _ _).mpr
    refine Or.inr ⟨a, u, b, s, by omega, by omega, by omega, by omega, hu,
      by simpa only [List.length_append] using hv, ih _ ?_ hl, ih _ ?_ hr, rfl⟩ <;>
      simp only [List.length_append, invRev_length] <;> omega

private theorem primrec_null [Primcodable ι] [Finite ι] {δ : ℝ}
    (hδ : @Metric.IsDeltaHyperbolic G P.normedGroup.toPseudoMetricSpace δ) :
    PrimrecPred (fun w : Word ι => P.wordProd w = 1) := by
  classical
  let _ := Fintype.ofFinite ι
  let letters : List (ι × Bool) := Finset.univ.toList
  have all (x : ι × Bool) : x ∈ letters := by simp [letters]
  obtain ⟨K, hK⟩ := exists_nat_gt (δ + 3)
  -- The table of short relations is fixed for this marking. Computing it uniformly
  -- from a presentation would be a different statement.
  let short := (boundedWords letters (4 * K)).filter (fun w => P.wordProd w = 1)
  have base (w : Word ι) : w ∈ short ↔ w.length ≤ 4 * K ∧ P.wordProd w = 1 := by
    simp [short, mem_boundedWords letters all]
  have hmem : PrimrecRel (fun (w : Word ι) (ws : List (Word ι)) => w ∈ ws) :=
    Primrec.eq.exists_mem_list.swap.of_eq fun _ _ => by simp
  apply (hmem.comp .id ((primrec_table letters short).comp Primrec.list_length)).of_eq
  intro w
  exact ⟨table_sound P letters all short (fun v hv => ((base v).mp hv).2) _ w,
    fun hw => table_complete P letters all hδ hK short
      (fun v h hv => (base v).mpr ⟨h.le, hv⟩) w.length w le_rfl hw⟩

open WordProblemSolvableShared

/-- **Hyperbolic groups have solvable word problem** (Gromov, *Hyperbolic groups*, 1987,
Corollary 2.3.B: a linear isoperimetric inequality holds for every finite presentation, "in
particular, the word problem is solvable"; the algorithm is Dehn's). If `G` is word-hyperbolic and
`P` is a generating family indexed by `Fin n`, it is decidable by an algorithm whether a word in the
generators and their inverses represents the identity of `G`. -/
public theorem wordProblemSolvable_of_isHyperbolic {G : Type*} [Group G]
    (h : Group.IsHyperbolic G) {n : ℕ} (P : Group.Generators G (Fin n)) :
    WordProblemSolvable P.lift := by
  classical
  obtain ⟨ι, hι, Q, δ, hδ⟩ := h
  let _ := Fintype.ofFinite ι
  let _ : Primcodable ι := Primcodable.ofEquiv (Fin (Fintype.card ι)) (Fintype.equivFin ι)
  -- Translate each signed input letter once into the hyperbolic marking. As the
  -- input alphabet is finite, even a nonuniform choice gives a primitive recursive map.
  choose rep _ he using fun x : Fin n × Bool => Q.exists_isGeodesic (P.wordProd [x])
  have ht : Primrec (fun w : Word (Fin n) => w.flatMap rep) :=
    Primrec.list_flatMap .id ((Primrec.dom_finite rep).comp₂ .right)
  apply ((primrec_null Q hδ).comp ht).computablePred.of_eq
  intro w
  change (Q.wordProd (w.flatMap rep) = 1) ↔ P.wordProd w = 1
  have eval : Q.wordProd (w.flatMap rep) = P.wordProd w := by
    induction w with
    | nil => simp
    | cons x w ih =>
      rw [List.flatMap_cons, Q.wordProd_append, he, ih, ← P.wordProd_append]
      rfl
  rw [eval]

end Decision

end MathlibExt.GroupTheory.HyperbolicGroupWanted

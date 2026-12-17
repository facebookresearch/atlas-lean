/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.Pomset.Automaton
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Set.Card


/-!
# Rational expressions for well-nested pomset automata

## Main results

* `Cslib.Pomset.exists_expression_of_wellNested` gives a denoting series-parallel rational
  expression for every state of a well-nested, finitely supported pomset automaton over a
  finite alphabet.

## References

* [Kappé, Brunet, Luttik, Silva and Zanasi, *On series-parallel pomset languages: rationality,
  context-freeness and automata* (Theorem 4.9)][kappe2019pomset]
-/

public section

namespace Cslib.Pomset

private theorem sequential_assoc {α : Type*} (p q r : Pom α) :
    seq (seq p q) r = seq p (seq q r) := by
  induction p using Quotient.inductionOn with | _ p =>
  induction q using Quotient.inductionOn with | _ q =>
  induction r using Quotient.inductionOn with | _ r =>
  refine Quotient.sound ⟨OrderIso.sumLexAssoc _ _ _, ?_⟩
  rintro ((i | i) | i) <;> rfl

private def joinExpressions {α : Type*} : List (Expr α) → Expr α
  | [] => .zero
  | e :: es => .union e (joinExpressions es)

private theorem mem_joinExpressions {α : Type*} (es : List (Expr α)) (u : Pom α) :
    u ∈ (joinExpressions es).denote ↔ ∃ e ∈ es, u ∈ e.denote := by
  induction es with
  | nil => simp [joinExpressions, Expr.denote]
  | cons e es ih => simp [joinExpressions, Expr.denote, ih]

private noncomputable def finiteUnion {α ι : Type*} [Finite ι] (f : ι → Expr α) : Expr α :=
  letI := Fintype.ofFinite ι
  joinExpressions (Finset.univ.toList.map f)

private theorem mem_finiteUnion {α ι : Type*} [Finite ι] (f : ι → Expr α) (u : Pom α) :
    u ∈ (finiteUnion f).denote ↔ ∃ i, u ∈ (f i).denote := by
  classical
  let _ := Fintype.ofFinite ι
  simp [finiteUnion, mem_joinExpressions]

private theorem mem_star_empty {α : Type*} (e : Expr α) : empty ∈ e.star.denote := by
  exact Set.mem_iUnion.mpr ⟨0, rfl⟩

private theorem mem_star_cons {α : Type*} (e : Expr α) {u v : Pom α}
    (hu : u ∈ e.denote) (hv : v ∈ e.star.denote) : seq u v ∈ e.star.denote := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hv
  exact Set.mem_iUnion.mpr ⟨n + 1, Set.mem_image2_of_mem hu hn⟩

private theorem star_action {α : Type*} (e : Expr α) (L : Set (Pom α))
    (h : ∀ u ∈ e.denote, ∀ v ∈ L, seq u v ∈ L) :
    ∀ u ∈ e.star.denote, ∀ v ∈ L, seq u v ∈ L := by
  intro u hu v hv
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hu
  clear hu
  induction n generalizing u with
  | zero =>
    change u = empty at hn
    subst u
    simpa only [empty_seq] using hv
  | succ n ih =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hn
    rw [sequential_assoc]
    exact h a ha _ (ih b hb)

private def Closed {α ι : Type*} (E : ι → ι → Expr α) (B : ι → Expr α)
    (L : ι → Set (Pom α)) : Prop :=
  (∀ i, (B i).denote ⊆ L i) ∧
    ∀ i j, ∀ u ∈ (E i j).denote, ∀ v ∈ L j, seq u v ∈ L i

private theorem finite_system {α ι : Type*} [Finite ι]
    (E : ι → ι → Expr α) (B : ι → Expr α) :
    ∃ R : ι → Expr α, Closed E B (fun i => (R i).denote) ∧
      ∀ L, Closed E B L → ∀ i, (R i).denote ⊆ L i := by
  classical
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨R, hc, hm⟩ := ih (fun i j => E (e i) (e j)) (fun i => B (e i))
    refine ⟨fun i => R (e.symm i), ?_, ?_⟩
    · exact ⟨fun i => by simpa using hc.1 (e.symm i),
        fun i j => by simpa using hc.2 (e.symm i) (e.symm j)⟩
    · intro L h i
      exact hm (fun j => L (e j))
        ⟨fun j => h.1 (e j), fun j k => h.2 (e j) (e k)⟩ (e.symm i) |>.trans (by simp)
  | h_empty =>
    exact ⟨PEmpty.elim, ⟨fun i => i.elim, fun i => i.elim⟩, fun _ _ i => i.elim⟩
  | @h_option ι _ ih =>
    let X : Expr α := .star (E none none)
    let E' : ι → ι → Expr α := fun i j =>
      .union (E (some i) (some j)) (.seq (E (some i) none) (.seq X (E none (some j))))
    let B' : ι → Expr α := fun i =>
      .union (B (some i)) (.seq (E (some i) none) (.seq X (B none)))
    obtain ⟨R, hc, hm⟩ := ih E' B'
    let Y : Expr α := .union (B none) (finiteUnion fun j => .seq (E none (some j)) (R j))
    let R' : Option ι → Expr α := fun i => match i with
      | none => .seq X Y
      | some j => R j
    refine ⟨R', ?_, ?_⟩
    · constructor
      · intro i u hu
        cases i with
        | none =>
          rw [← empty_seq u]
          exact Set.mem_image2_of_mem (mem_star_empty (E none none)) (Or.inl hu)
        | some i => exact hc.1 i (Or.inl hu)
      · intro i j u hu v hv
        cases i with
        | none =>
          cases j with
          | none =>
            obtain ⟨a, ha, b, hb, rfl⟩ := hv
            rw [← sequential_assoc]
            exact Set.mem_image2_of_mem (mem_star_cons _ hu ha) hb
          | some j =>
            have hy : seq u v ∈ Y.denote := Or.inr
              ((mem_finiteUnion _ _).mpr ⟨j, Set.mem_image2_of_mem hu hv⟩)
            rw [← empty_seq (seq u v)]
            exact Set.mem_image2_of_mem (mem_star_empty (E none none)) hy
        | some i =>
          cases j with
          | some j => exact hc.2 i j u (Or.inl hu) v hv
          | none =>
            obtain ⟨a, ha, b, hb, rfl⟩ := hv
            rcases hb with hb | hb
            · exact hc.1 i (Or.inr (Set.mem_image2_of_mem hu
                (Set.mem_image2_of_mem ha hb)))
            · obtain ⟨j, c, hce, d, hdr, rfl⟩ := (mem_finiteUnion _ _).mp hb
              rw [← sequential_assoc a c d, ← sequential_assoc u (seq a c) d]
              exact hc.2 i j _ (Or.inr (Set.mem_image2_of_mem hu
                (Set.mem_image2_of_mem ha hce))) d hdr
    · intro L h
      have hx := star_action (E none none) (L none) (h.2 none none)
      have hb : ∀ i, (B' i).denote ⊆ L (some i) := by
        intro i u hu
        rcases hu with hu | ⟨a, ha, b, ⟨c, hc, d, hd, rfl⟩, rfl⟩
        · exact h.1 _ hu
        · exact h.2 _ none a ha _ (hx c hc d (h.1 none hd))
      have he : ∀ i j, ∀ u ∈ (E' i j).denote, ∀ v ∈ L (some j),
          seq u v ∈ L (some i) := by
        intro i j u hu v hv
        rcases hu with hu | ⟨a, ha, b, ⟨c, hc, d, hd, rfl⟩, rfl⟩
        · exact h.2 _ _ u hu v hv
        · rw [sequential_assoc, sequential_assoc]
          exact h.2 _ none a ha _ (hx c hc _ (h.2 none _ d hd v hv))
      have hr := hm (fun i => L (some i)) ⟨hb, he⟩
      intro i u hu
      cases i with
      | some i => exact hr i hu
      | none =>
        obtain ⟨a, ha, b, hb, rfl⟩ := hu
        apply hx a ha b
        rcases hb with hb | hb
        · exact h.1 none hb
        · obtain ⟨j, c, hc, d, hd, rfl⟩ := (mem_finiteUnion _ _).mp hb
          exact h.2 none _ c hc d (hr j hd)

private theorem trace_sink {α Q : Type*} (A : PA Q α) (t : A.Terminals)
    {p r : Q} {u : Pom α} (h : A.Trace p u r) (hp : p = t.sink) : r = t.sink := by
  induction h with
  | empty => exact hp
  | letter p a => simpa only [hp] using t.sink_letter a
  | seq _ _ ih jh => exact jh (ih hp)
  | fork p _ _ _ _ _ _ => simpa only [hp] using t.sink_fork _ _

private theorem language_sink {α Q : Type*} (A : PA Q α) (t : A.Terminals) :
    A.language t.sink = ∅ := by
  ext u
  constructor
  · rintro ⟨r, hr, h⟩
    exact t.sink_rejects (trace_sink A t h rfl ▸ hr)
  · exact False.elim

private theorem trace_dependency {α Q : Type*} (A : PA Q α) (sink : Q)
    {p r : Q} {u : Pom α} (h : A.Trace p u r) : A.Depends sink r p := by
  induction h with
  | empty => exact .refl
  | letter => exact .single (.letter _ _)
  | seq _ _ ih jh => exact jh.trans ih
  | fork => exact .single (.join _ _ _)

private theorem language_prepend {α Q : Type*} (A : PA Q α) {p r : Q} {u v : Pom α}
    (h : A.Trace p u r) (hv : v ∈ A.language r) : seq u v ∈ A.language p := by
  obtain ⟨s, hs, hv⟩ := hv
  exact ⟨s, hs, .seq h hv⟩

private theorem trace_terminal {α Q : Type*} (A : PA Q α) (t : A.Terminals)
    {p r : Q} {u : Pom α} (h : A.Trace p u r) :
    p = t.sink ∨ p = t.finish → r = t.sink ∨ (r = p ∧ u = empty) := by
  induction h with
  | empty => exact fun _ => Or.inr ⟨rfl, rfl⟩
  | letter p a =>
    rintro (rfl | rfl)
    · exact Or.inl (t.sink_letter a)
    · exact Or.inl (t.finish_letter a)
  | seq h k ih jh =>
    intro hp
    rcases ih hp with hr | ⟨rfl, rfl⟩
    · exact Or.inl (trace_sink A t k hr)
    · simpa only [empty_seq] using jh hp
  | fork p _ _ _ _ _ _ =>
    rintro (rfl | rfl)
    · exact Or.inl (t.sink_fork _ _)
    · exact Or.inl (t.finish_fork _ _)

private theorem language_finish {α Q : Type*} (A : PA Q α) (t : A.Terminals) :
    A.language t.finish = {empty} := by
  ext u
  constructor
  · rintro ⟨r, hr, h⟩
    rcases trace_terminal A t h (Or.inr rfl) with hs | ⟨_, hu⟩
    · exact (t.sink_rejects (hs ▸ hr)).elim
    · exact hu
  · rintro rfl
    exact ⟨t.finish, t.finish_accepts, .empty _⟩

private theorem direct_terminal {α Q : Type*} (A : PA Q α) (t : A.Terminals)
    {p r : Q} (h : A.DirectDependency t.sink r p)
    (hp : p = t.sink ∨ p = t.finish) : r = t.sink := by
  cases h with
  | letter p a =>
    rcases hp with rfl | rfl
    · exact t.sink_letter a
    · exact t.finish_letter a
  | join p r s =>
    rcases hp with rfl | rfl
    · exact t.sink_fork r s
    · exact t.finish_fork r s
  | left p r s h =>
    rcases hp with rfl | rfl
    · exact (h (t.sink_fork r s)).elim
    · exact (h (t.finish_fork r s)).elim
  | right p r s h =>
    rcases hp with rfl | rfl
    · exact (h (t.sink_fork _ _)).elim
    · exact (h (t.finish_fork _ _)).elim

private theorem depends_sink {α Q : Type*} (A : PA Q α) (t : A.Terminals)
    {p r : Q} (h : A.Depends t.sink r p) : p = t.sink → r = t.sink := by
  induction h with
  | refl => exact id
  | tail _ hd ih => exact fun hp => ih (direct_terminal A t hd (Or.inl hp))

private theorem depends_terminal {α Q : Type*} (A : PA Q α) (t : A.Terminals)
    {p r : Q} (h : A.Depends t.sink r p) :
    p = t.sink ∨ p = t.finish → r = t.sink ∨ r = t.finish := by
  induction h with
  | refl => exact id
  | tail _ hd ih => exact fun hp => ih (Or.inl (direct_terminal A t hd hp))

private theorem terminal_sequential {α Q : Type*} (A : PA Q α) (t : A.Terminals)
    {q : Q} (hq : q = t.sink ∨ q = t.finish) : A.Sequential t.sink q := by
  intro r s h
  rcases hq with rfl | rfl
  · exact (h (t.sink_fork r s)).elim
  · exact (h (t.finish_fork r s)).elim

private theorem recursive_singleton {α Q : Type*} (A : PA Q α) (t : A.Terminals)
    {q r : Q} (hq : A.Recursive t q) (h : A.Depends t.sink r q)
    (k : A.Depends t.sink q r) : r = q := by
  have ht : ¬ (q = t.sink ∨ q = t.finish) := fun he =>
    hq.2.1 (terminal_sequential A t he)
  have hd : ∀ r, A.DirectDependency t.sink r q → A.Depends t.sink q r → r = q := by
    intro r h k
    cases h with
    | letter q a =>
      rw [hq.2.2.1 a] at k
      exact (ht (Or.inl (depends_sink A t k rfl))).elim
    | join q r s =>
      by_cases hl : A.gamma q r s = t.sink
      · rw [hl] at k
        exact (ht (Or.inl (depends_sink A t k rfl))).elim
      · rw [(hq.2.2.2 r s hl).2.2] at k
        exact (ht (depends_terminal A t k (Or.inr rfl))).elim
    | left q r s hl => exact ((hq.2.2.2 r s hl).2.1.2 k).elim
    | right q r s hl => exact (hq.2.2.2 _ _ hl).1
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | @head a b hab h ih =>
    have hb := ih (k.trans (.single hab))
    subst b
    exact hd a hab k

private theorem support_lt {α Q : Type*} (A : PA Q α) (t : A.Terminals)
    (hf : A.FinitelySupported t.sink) {q r : Q} (hr : A.StrictlyBelow t.sink r q) :
    {s | A.Depends t.sink s r}.ncard < {s | A.Depends t.sink s q}.ncard := by
  apply Set.ncard_lt_ncard
  · refine ⟨fun s hs => hs.trans hr.1, ?_⟩
    intro h
    exact hr.2 (h (Relation.ReflTransGen.refl : A.Depends t.sink q q))
  · exact hf q

private theorem sequential_expression {α Q : Type*} [Finite α] (A : PA Q α)
    (t : A.Terminals) (hn : A.WellNested t) (hf : A.FinitelySupported t.sink)
    (q : Q) (hq : A.Sequential t.sink q)
    (ih : ∀ r, A.StrictlyBelow t.sink r q → ∃ e : Expr α, e.denote = A.language r) :
    ∃ e : Expr α, e.denote = A.language q := by
  classical
  let C := {r // A.Depends t.sink r q ∧ A.Depends t.sink q r}
  let D := {r // A.StrictlyBelow t.sink r q}
  let _ : Finite C := (show {r | A.Depends t.sink r q ∧ A.Depends t.sink q r}.Finite from
    (hf q).subset (fun _ h => h.1)).to_subtype
  let _ : Finite D := (show {r | A.StrictlyBelow t.sink r q}.Finite from
    (hf q).subset (fun _ h => h.1)).to_subtype
  let f : D → Expr α := fun r => (ih r r.property).choose
  have hf' : ∀ r : D, (f r).denote = A.language r := fun r => (ih r r.property).choose_spec
  have hs : ∀ x : C, A.Sequential t.sink x := by
    intro x
    rcases hn x with hs | hr
    · exact hs
    · have he := recursive_singleton A t hr x.property.2 x.property.1
      exact (hr.2.1 (he ▸ hq)).elim
  have lower : ∀ x : C, ∀ r, A.StrictlyBelow t.sink r x → A.StrictlyBelow t.sink r q := by
    intro x r hr
    exact ⟨hr.1.trans x.property.1, fun h => hr.2 (x.property.1.trans h)⟩
  let edge : C → Q → Expr α := fun x y =>
    .union (finiteUnion fun a : {a : α // A.delta x a = y} => .letter a)
      (finiteUnion fun rs : {rs : D × D // A.gamma x rs.1 rs.2 = y} =>
        .par (f rs.val.1) (f rs.val.2))
  have edge_sound : ∀ x y u, u ∈ (edge x y).denote → A.Trace x u y := by
    intro x y u hu
    rcases hu with hu | hu
    · obtain ⟨a, ha⟩ := (mem_finiteUnion _ _).mp hu
      change u = atom a.val at ha
      subst u
      simpa only [a.property] using PA.Trace.letter (A := A) x a.val
    · obtain ⟨rs, a, ha, b, hb, rfl⟩ := (mem_finiteUnion _ _).mp hu
      rw [hf'] at ha hb
      obtain ⟨r, hr, htr⟩ := ha
      obtain ⟨s, hs, hts⟩ := hb
      simpa only [rs.property] using PA.Trace.fork (A := A) x htr hr hts hs
  have edge_letter : ∀ x : C, ∀ a,
      atom a ∈ (edge x (A.delta x a)).denote := by
    intro x a
    exact Or.inl ((mem_finiteUnion _ _).mpr ⟨⟨a, rfl⟩, rfl⟩)
  have edge_fork : ∀ x : C, ∀ r s, A.gamma x r s ≠ t.sink →
      ∀ u ∈ A.language r, ∀ v ∈ A.language s, par u v ∈ (edge x (A.gamma x r s)).denote := by
    intro x r s hl u hu v hv
    let r' : D := ⟨r, lower x r (hs x r s hl).1⟩
    let s' : D := ⟨s, lower x s (hs x r s hl).2⟩
    apply Or.inr
    apply (mem_finiteUnion _ _).mpr
    refine ⟨⟨(r', s'), rfl⟩, Set.mem_image2_of_mem ?_ ?_⟩
    · simpa only [hf'] using hu
    · simpa only [hf'] using hv
  let B : C → Expr α := fun x =>
    .union (if x.val ∈ A.final then .one else .zero)
      (finiteUnion fun r : D => .seq (edge x r) (f r))
  have hb : ∀ x : C, (B x).denote ⊆ A.language x := by
    intro x u hu
    rcases hu with hu | hu
    · by_cases hx : x.val ∈ A.final
      · change u ∈ (if x.val ∈ A.final then Expr.one else Expr.zero).denote at hu
        simp only [hx, ite_eq_left, Expr.denote, Set.mem_singleton_iff] at hu
        subst u
        exact ⟨x, hx, .empty _⟩
      · change u ∈ (if x.val ∈ A.final then Expr.one else Expr.zero).denote at hu
        simp [hx, Expr.denote] at hu
    · obtain ⟨r, a, ha, b, hb, rfl⟩ := (mem_finiteUnion _ _).mp hu
      rw [hf'] at hb
      exact language_prepend A (edge_sound x r a ha) hb
  obtain ⟨R, hc, hm⟩ := finite_system (fun x y : C => edge x y) B
  have sound : ∀ x : C, (R x).denote ⊆ A.language x :=
    hm (fun x => A.language x) ⟨hb, fun x y u hu v hv =>
      language_prepend A (edge_sound x y u hu) hv⟩
  let K : Q → Set (Pom α) := fun r =>
    if h : A.Depends t.sink r q ∧ A.Depends t.sink q r then (R ⟨r, h⟩).denote
    else A.language r
  have class_eq : ∀ x : C, K x = (R x).denote := by
    intro x
    simp only [K, dite_eq_left x.property]
    rfl
  have ksound : ∀ r, K r ⊆ A.language r := by
    intro r
    dsimp only [K]
    split
    · exact sound _
    · exact Set.Subset.rfl
  have ke : ∀ x : C, ∀ y u, u ∈ (edge x y).denote → ∀ v ∈ K y, seq u v ∈ K x := by
    intro x y u hu v hv
    rw [class_eq]
    have hy : A.Depends t.sink y q :=
      (trace_dependency A t.sink (edge_sound x y u hu)).trans x.property.1
    by_cases hc' : A.Depends t.sink y q ∧ A.Depends t.sink q y
    · let y' : C := ⟨y, hc'⟩
      have hv' : v ∈ (R y').denote := by simpa only [← class_eq] using hv
      exact hc.2 x y' u hu v hv'
    · let y' : D := ⟨y, ⟨hy, fun h => hc' ⟨hy, h⟩⟩⟩
      have hv' : v ∈ (f y').denote := by
        rw [hf']
        exact ksound y hv
      exact hc.1 x (Or.inr ((mem_finiteUnion _ _).mpr
        ⟨y', Set.mem_image2_of_mem hu hv'⟩))
  have kfinal : ∀ r, r ∈ A.final → empty ∈ K r := by
    intro r hr
    by_cases hx : A.Depends t.sink r q ∧ A.Depends t.sink q r
    · let x : C := ⟨r, hx⟩
      rw [show K r = (R x).denote from class_eq x]
      apply hc.1 x
      apply Or.inl
      change empty ∈ (if r ∈ A.final then Expr.one else Expr.zero).denote
      simp only [hr, ite_eq_left, Expr.denote, Set.mem_singleton_iff]
    · simp only [K, dite_eq_right hx]
      exact ⟨r, hr, .empty _⟩
  have kl : ∀ p a, A.Depends t.sink p q →
      ∀ v ∈ K (A.delta p a), seq (atom a) v ∈ K p := by
    intro p a hp v hv
    by_cases hx : A.Depends t.sink p q ∧ A.Depends t.sink q p
    · exact ke ⟨p, hx⟩ _ _ (edge_letter ⟨p, hx⟩ a) v hv
    · simp only [K, dite_eq_right hx]
      exact language_prepend A (.letter p a) (ksound _ hv)
  have kf : ∀ p r s, A.Depends t.sink p q →
      ∀ u ∈ A.language r, ∀ v ∈ A.language s,
      ∀ w ∈ K (A.gamma p r s), seq (par u v) w ∈ K p := by
    intro p r s hp u hu v hv w hw
    by_cases hl : A.gamma p r s = t.sink
    · have hw' := ksound _ hw
      rw [hl, language_sink A t] at hw'
      exact hw'.elim
    · by_cases hx : A.Depends t.sink p q ∧ A.Depends t.sink q p
      · exact ke ⟨p, hx⟩ _ _ (edge_fork ⟨p, hx⟩ r s hl u hu v hv) w hw
      · simp only [K, dite_eq_right hx]
        obtain ⟨r', hr', hru⟩ := hu
        obtain ⟨s', hs', hsv⟩ := hv
        exact language_prepend A (.fork p hru hr' hsv hs') (ksound _ hw)
  have kt : ∀ {p r u}, A.Trace p u r → A.Depends t.sink p q →
      ∀ v ∈ K r, seq u v ∈ K p := by
    intro p r u h
    induction h with
    | empty => intro _ v hv; simpa only [empty_seq] using hv
    | letter p a => exact kl p a
    | seq h k ih jh =>
      intro hp v hv
      rw [sequential_assoc]
      exact ih hp _ (jh ((trace_dependency A t.sink h).trans hp) v hv)
    | fork p h hr k hs _ _ =>
      exact fun hp => kf p _ _ hp _ ⟨_, hr, h⟩ _ ⟨_, hs, k⟩
  let x : C := ⟨q, .refl, .refl⟩
  refine ⟨R x, Set.Subset.antisymm (sound x) ?_⟩
  rintro u ⟨r, hr, h⟩
  have hu := kt h Relation.ReflTransGen.refl empty (kfinal r hr)
  rw [← class_eq x]
  simpa only [seq_empty] using hu

private theorem recursive_expression {α Q : Type*} (A : PA Q α) (t : A.Terminals)
    (hf : A.FinitelySupported t.sink) (q : Q) (hq : A.Recursive t q)
    (ih : ∀ r, A.StrictlyBelow t.sink r q → ∃ e : Expr α, e.denote = A.language r) :
    ∃ e : Expr α, e.denote = A.language q := by
  classical
  let D := {r // A.StrictlyBelow t.sink r q ∧ A.gamma q r q = t.finish}
  let _ : Finite D :=
    (show {r | A.StrictlyBelow t.sink r q ∧ A.gamma q r q = t.finish}.Finite from
      (hf q).subset (fun _ h => h.1.1)).to_subtype
  let f : D → Expr α := fun r => (ih r r.property.1).choose
  have hf' : ∀ r : D, (f r).denote = A.language r :=
    fun r => (ih r r.property.1).choose_spec
  let B : Expr α := finiteUnion f
  let L : Set (Pom α) := B.parallelStar.denote
  have hzero : empty ∈ L := Set.mem_iUnion.mpr ⟨0, rfl⟩
  have hcons : ∀ r : D, ∀ u ∈ A.language r, ∀ v ∈ L, par u v ∈ L := by
    intro r u hu v hv
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hv
    apply Set.mem_iUnion.mpr
    refine ⟨n + 1, Set.mem_image2_of_mem ?_ hn⟩
    exact (mem_finiteUnion _ _).mpr ⟨r, by simpa only [hf'] using hu⟩
  have sound : L ⊆ A.language q := by
    intro u hu
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hu
    clear hu
    induction n generalizing u with
    | zero =>
      change u = empty at hn
      subst u
      exact ⟨q, hq.1, .empty _⟩
    | succ n ih =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hn
      obtain ⟨r, hr⟩ := (mem_finiteUnion _ _).mp ha
      rw [hf'] at hr
      obtain ⟨r', hr', hru⟩ := hr
      obtain ⟨s', hs', hsb⟩ := ih hb
      refine ⟨t.finish, t.finish_accepts, ?_⟩
      simpa only [r.property.2] using PA.Trace.fork (A := A) q hru hr' hsb hs'
  have classify : ∀ {p r u}, A.Trace p u r → p = q →
      r = t.sink ∨ (r = q ∧ u = empty) ∨ (r = t.finish ∧ u ∈ L) := by
    intro p r u h
    induction h with
    | empty => exact fun hp => Or.inr (Or.inl ⟨hp, rfl⟩)
    | letter p a => exact fun hp => Or.inl (hp ▸ hq.2.2.1 a)
    | seq h k ih jh =>
      intro hp
      rcases ih hp with hs | ⟨he, hu⟩ | ⟨he, hu⟩
      · exact Or.inl (trace_sink A t k hs)
      · subst he
        simpa only [hu, empty_seq] using jh rfl
      · rcases trace_terminal A t k (Or.inr he) with hs | ⟨hr, hv⟩
        · exact Or.inl hs
        · exact Or.inr (Or.inr ⟨hr.trans he, by simpa only [hv, seq_empty] using hu⟩)
    | @fork r s r' s' u v p h hr k hs ih jh =>
      intro hp
      subst p
      by_cases hl : A.gamma q r s = t.sink
      · exact Or.inl hl
      · obtain ⟨he, hbelow, hjoin⟩ := hq.2.2.2 r s hl
        subst s
        have hv : v ∈ L := by
          rcases jh rfl with hbad | ⟨_, hv⟩ | ⟨_, hv⟩
          · exact (t.sink_rejects (hbad ▸ hs)).elim
          · simpa only [hv] using hzero
          · exact hv
        exact Or.inr (Or.inr ⟨hjoin, hcons ⟨r, hbelow, hjoin⟩ u ⟨r', hr, h⟩ v hv⟩)
  refine ⟨B.parallelStar, Set.Subset.antisymm sound ?_⟩
  rintro u ⟨r, hr, h⟩
  rcases classify h rfl with hs | ⟨_, hu⟩ | ⟨_, hu⟩
  · exact (t.sink_rejects (hs ▸ hr)).elim
  · simpa only [hu] using hzero
  · exact hu

/-- Theorem 4.9: every state of a well-nested, finitely supported PA has a denoting
series-parallel rational expression. The whole state set can be infinite. -/
public theorem exists_expression_of_wellNested {α Q : Type*} [Finite α]
    (A : PA Q α) (t : A.Terminals) (hn : A.WellNested t) (hf : A.FinitelySupported t.sink)
    (q : Q) : ∃ e : Expr α, e.denote = A.language q := by
  have h : ∀ n, ∀ q : Q, {r | A.Depends t.sink r q}.ncard = n →
      ∃ e : Expr α, e.denote = A.language q := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro q he
      have lower : ∀ r, A.StrictlyBelow t.sink r q →
          ∃ e : Expr α, e.denote = A.language r := by
        intro r hr
        apply ih {s | A.Depends t.sink s r}.ncard
        · rw [← he]
          exact support_lt A t hf hr
        · rfl
      rcases hn q with hs | hr
      · exact sequential_expression A t hn hf q hs lower
      · exact recursive_expression A t hf q hr lower
  exact h _ q rfl

end Cslib.Pomset

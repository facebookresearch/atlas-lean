/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Propositional.CNF.Restriction
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Pairing

/-!
# Relativized pigeonhole principle formulas

The wide formula says that each of `k` pigeons reaches a distinct one of `n` resting places,
that these places are marked, and that distinct marked places choose distinct holes among `k - 1`
holes. The narrow formula replaces the long disjunctions by chains and uses one auxiliary per
ordered pair of distinct resting places in the hole-exclusion clauses.

## References

* A. Atserias, M. Lauria and J. Nordström, [Narrow proofs may be maximally long][aln], §3.1,
  equations (3.1a)–(3.1e) and (3.2a)–(3.2j). Indices in this file start at zero. Only clauses
  wider than three are split. This file does not formalize the resolution bounds.

[aln]: https://arxiv.org/abs/1409.2731v1
-/

@[expose] public section

namespace Cslib.Logic.LegacyPL.RelativizedPigeonhole

/-- Encode a variable family and its two coordinates. Pairing separates the families and
coordinates. Unary families use zero for the second coordinate. -/
def var (family i j : ℕ) : ℕ := Nat.pair family (Nat.pair i j)

/-- Variable saying that pigeon `u` chooses resting place `v`. -/
def pVar (u v : ℕ) : ℕ := var 0 u v

/-- Variable saying that resting place `v` chooses hole `w`. -/
def qVar (v w : ℕ) : ℕ := var 1 v w

/-- Variable marking resting place `v`. -/
def rVar (v : ℕ) : ℕ := var 2 v 0

/-- The auxiliary at position `i` in the placement chain for pigeon `u`. -/
def yVar (u i : ℕ) : ℕ := var 3 u i

/-- The auxiliary at position `i` in the hole-choice chain for resting place `v`. -/
def zVar (v i : ℕ) : ℕ := var 4 v i

/-- The auxiliary shared by the hole clauses for the ordered resting-place pair `(v, v')`. -/
def pairVar (v v' : ℕ) : ℕ := var 5 v v'

/-- The placement literals for one pigeon, in increasing resting-place order. -/
def rowP (n u : ℕ) : CNFClause :=
  (List.finRange n).map (fun (v : Fin n) => (pVar u v, true))

/-- The conditional hole clause for one resting place. Its first literal negates the mark. -/
def rowQ (k v : ℕ) : CNFClause :=
  (rVar v, false) :: (List.finRange (k - 1)).map (fun (w : Fin (k - 1)) => (qVar v w, true))

private theorem mem_distinctPairs {n : ℕ} {i j : Fin n} :
    (i, j) ∈ (List.finRange n).offDiag ↔ i ≠ j := by
  rw [(List.nodup_finRange n).mem_offDiag]
  simp only [List.mem_finRange, true_and]

/-- The placement clause for each pigeon. -/
def placements (k n : ℕ) : CNF := (List.finRange k).map (fun (u : Fin k) => rowP n u)

/-- The two-literal exclusions for distinct pigeons visiting the same resting place. -/
def separateP (k n : ℕ) : CNF :=
  (List.finRange k).offDiag.flatMap fun (u, u') =>
    (List.finRange n).map (fun (v : Fin n) => [(pVar u v, false), (pVar u' v, false)])

/-- Each pigeon-to-place edge implies that the resting place is marked. -/
def marking (k n : ℕ) : CNF :=
  (List.finRange k).flatMap fun (u : Fin k) =>
    (List.finRange n).map (fun (v : Fin n) => [(pVar u v, false), (rVar v, true)])

/-- The hole clause for each resting place. -/
def holes (k n : ℕ) : CNF := (List.finRange n).map (fun (v : Fin n) => rowQ k v)

/-- The four-literal exclusions for distinct marked places visiting the same hole. -/
def separateQ (k n : ℕ) : CNF :=
  (List.finRange n).offDiag.flatMap fun (v, v') =>
    (List.finRange (k - 1)).map fun (w : Fin (k - 1)) =>
      [(rVar v, false), (rVar v', false), (qVar v w, false), (qVar v' w, false)]

/-- The wide relativized pigeonhole formula for `k` pigeons, `n` resting places, and `k - 1`
holes. Its five families require every pigeon to choose a place, different pigeons to choose
different places, chosen places to be marked, marked places to choose holes, and different
marked places to choose different holes. The intended parameter range is `2 ≤ k ≤ n`. -/
def wide (k n : ℕ) : CNF :=
  placements k n ++ separateP k n ++ marking k n ++ holes k n ++ separateQ k n

/-- Given an incoming auxiliary, extend the chain one literal at a time until at most two
original literals remain, then finish with the negated incoming auxiliary and those literals. -/
def chainTail (aux : ℕ → ℕ) : ℕ → CNFClause → CNF
  | i, a :: b :: c :: ls =>
      [(aux i, false), a, (aux (i + 1), true)] :: chainTail aux (i + 1) (b :: c :: ls)
  | i, ls => [(aux i, false) :: ls]

/-- Keep widths at most three unchanged. A split clause retains two original literals in each
end clause and one in each intermediate clause. Adjacent clauses share an auxiliary with
opposite signs. The auxiliary sequence starts at zero. -/
def splitClause (aux : ℕ → ℕ) : CNFClause → CNF
  | a :: b :: c :: d :: ls => [a, b, (aux 0, true)] :: chainTail aux 0 (c :: d :: ls)
  | ls => [ls]

/-- Placement clauses in 3-CNF, using a separate auxiliary sequence for each pigeon. -/
def narrowPlacements (k n : ℕ) : CNF :=
  (List.finRange k).flatMap (fun (u : Fin k) => splitClause (yVar u) (rowP n u))

/-- Hole choices in 3-CNF, using a separate auxiliary sequence for each resting place. -/
def narrowHoles (k n : ℕ) : CNF :=
  (List.finRange n).flatMap (fun (v : Fin n) => splitClause (zVar v) (rowQ k v))

/-- One clause per ordered pair, asserting its auxiliary when both places are marked. -/
def markPairs (n : ℕ) : CNF :=
  (List.finRange n).offDiag.map fun (v, v') =>
    [(rVar v, false), (rVar v', false), (pairVar v v', true)]

/-- One clause per ordered pair and hole, excluding shared holes when the pair is marked. -/
def narrowSeparateQ (k n : ℕ) : CNF :=
  (List.finRange n).offDiag.flatMap fun (v, v') =>
    (List.finRange (k - 1)).map fun (w : Fin (k - 1)) =>
      [(pairVar v v', false), (qVar v w, false), (qVar v' w, false)]

/-- The extended formula in 3-CNF. It splits only wide choice clauses and replaces every
four-literal exclusion with a marking clause for the pair and an exclusion for each hole. -/
def narrow (k n : ℕ) : CNF :=
  narrowPlacements k n ++ separateP k n ++ marking k n ++ narrowHoles k n ++
    markPairs n ++ narrowSeparateQ k n

private theorem rowP_choose {a : ℕ → Bool} {n u : ℕ} (h : (rowP n u).Satisfies a) :
    ∃ v : Fin n, a (pVar u v) = true := by
  obtain ⟨l, hl, hs⟩ := h
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl
  exact ⟨v, hs⟩

private theorem rowQ_choose {a : ℕ → Bool} {k v : ℕ} (hr : a (rVar v) = true)
    (h : (rowQ k v).Satisfies a) : ∃ w : Fin (k - 1), a (qVar v w) = true := by
  rcases CNFClause.satisfies_cons.mp h with hn | hs
  · simp [CNFLiteral.Satisfies, hr] at hn
  · obtain ⟨l, hl, hsat⟩ := hs
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hl
    exact ⟨w, hsat⟩

/-- An assignment cannot satisfy the wide formula when there is at least one pigeon. The
selected place and hole for each pigeon would give an injection `Fin k → Fin (k - 1)`. -/
theorem wide_unsatisfiable {k n : ℕ} (hk : 0 < k) (a : ℕ → Bool) :
    ¬ (wide k n).Satisfies a := by
  classical
  intro h
  simp only [wide, CNF.satisfies_append] at h
  obtain ⟨⟨⟨⟨hp, hsP⟩, hm⟩, hq⟩, hsQ⟩ := h
  have pExists (u : Fin k) : ∃ v : Fin n, a (pVar u v) = true :=
    rowP_choose (hp _ (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩))
  choose f hf using pExists
  have hfinj : Function.Injective f := by
    intro u u' he
    by_contra hn
    have hc : [(pVar u (f u), false), (pVar u' (f u), false)] ∈ separateP k n :=
      List.mem_flatMap.mpr ⟨(u, u'), mem_distinctPairs.mpr hn,
        List.mem_map.mpr ⟨f u, List.mem_finRange _, rfl⟩⟩
    have hc' := hsP _ hc
    have hs : a (pVar u' (f u)) = true := by rw [he]; exact hf u'
    simp [hf u, hs] at hc'
  have marked (u : Fin k) : a (rVar (f u)) = true := by
    have hc : [(pVar u (f u), false), (rVar (f u), true)] ∈ marking k n :=
      List.mem_flatMap.mpr ⟨u, List.mem_finRange u,
        List.mem_map.mpr ⟨f u, List.mem_finRange _, rfl⟩⟩
    have hc' := hm _ hc
    simpa [CNFClause.satisfies_cons, hf u] using hc'
  have qExists (u : Fin k) : ∃ w : Fin (k - 1), a (qVar (f u) w) = true :=
    rowQ_choose (marked u) (hq _ (List.mem_map.mpr ⟨f u, List.mem_finRange _, rfl⟩))
  choose g hg using qExists
  have hginj : Function.Injective g := by
    intro u u' he
    by_contra hn
    have hv : f u ≠ f u' := fun hv => hn (hfinj hv)
    have hc : [(rVar (f u), false), (rVar (f u'), false),
        (qVar (f u) (g u), false), (qVar (f u') (g u), false)] ∈ separateQ k n :=
      List.mem_flatMap.mpr ⟨(f u, f u'), mem_distinctPairs.mpr hv,
        List.mem_map.mpr ⟨g u, List.mem_finRange _, rfl⟩⟩
    have hc' := hsQ _ hc
    have he' : a (qVar (f u') (g u)) = true := by rw [he]; exact hg u'
    simp [marked u, marked u', hg u, he'] at hc'
  have hcard := Fintype.card_le_of_injective g hginj
  simp only [Fintype.card_fin] at hcard
  omega

private theorem chainEnd_sound (aux : ℕ → ℕ) (a : ℕ → Bool) (i : ℕ) (ls : CNFClause)
    (hi : a (aux i) = true) (h : CNF.Satisfies a [(aux i, false) :: ls]) :
    ls.Satisfies a :=
  (CNFClause.satisfies_cons.mp (CNF.satisfies_cons.mp h).1).resolve_left
    (by change a (aux i) ≠ false; simp [hi])

private theorem chainTail_sound (aux : ℕ → ℕ) (a : ℕ → Bool) (i : ℕ) (ls : CNFClause)
    (hi : a (aux i) = true) (h : (chainTail aux i ls).Satisfies a) : ls.Satisfies a := by
  match ls with
  | [] => exact chainEnd_sound aux a i [] hi h
  | [l] => exact chainEnd_sound aux a i [l] hi h
  | [l, m] => exact chainEnd_sound aux a i [l, m] hi h
  | l :: m :: n :: rest =>
    rw [chainTail, CNF.satisfies_cons] at h
    by_cases hl : CNFLiteral.Satisfies a l
    · exact CNFClause.satisfies_cons.mpr (.inl hl)
    · change a l.1 ≠ l.2 at hl
      have hn : a (aux (i + 1)) = true := by
        simpa [CNFClause.satisfies_cons, CNFLiteral.satisfies_def, hl, hi] using h.1
      exact CNFClause.satisfies_cons.mpr
        (.inr (chainTail_sound aux a (i + 1) (m :: n :: rest) hn h.2))
termination_by ls.length

/-- A model of the split clauses satisfies the original disjunction on the same assignment. -/
theorem splitClause_sound {aux : ℕ → ℕ} {a : ℕ → Bool} {ls : CNFClause}
    (h : (splitClause aux ls).Satisfies a) : ls.Satisfies a := by
  match ls with
  | [] => exact (CNF.satisfies_cons.mp h).1
  | [l] => exact (CNF.satisfies_cons.mp h).1
  | [l, m] => exact (CNF.satisfies_cons.mp h).1
  | [l, m, n] => exact (CNF.satisfies_cons.mp h).1
  | l :: m :: n :: o :: rest =>
    rw [splitClause, CNF.satisfies_cons] at h
    by_cases hl : CNFLiteral.Satisfies a l
    · exact CNFClause.satisfies_cons.mpr (.inl hl)
    by_cases hm : CNFLiteral.Satisfies a m
    · exact CNFClause.satisfies_cons.mpr (.inr (CNFClause.satisfies_cons.mpr (.inl hm)))
    change a l.1 ≠ l.2 at hl
    change a m.1 ≠ m.2 at hm
    have ha : a (aux 0) = true := by
      simpa [CNFClause.satisfies_cons, CNFLiteral.satisfies_def, hl, hm] using h.1
    exact CNFClause.satisfies_cons.mpr
      (.inr (CNFClause.satisfies_cons.mpr (.inr (chainTail_sound aux a 0 (n :: o :: rest) ha h.2))))

/-- Every model of the extended formula satisfies the wide formula. For each pair, the marking
clause and its hole-exclusion clause together imply the corresponding four-literal clause. -/
theorem narrow_satisfies_wide {k n : ℕ} {a : ℕ → Bool} (h : (narrow k n).Satisfies a) :
    (wide k n).Satisfies a := by
  simp only [wide, narrow, CNF.satisfies_append] at h ⊢
  obtain ⟨⟨⟨⟨⟨hp, hsp⟩, hm⟩, hq⟩, hmp⟩, hsq⟩ := h
  refine ⟨⟨⟨⟨?_, hsp⟩, hm⟩, ?_⟩, ?_⟩
  · intro c hc
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
    exact splitClause_sound fun c hc' => hp c (List.mem_flatMap.mpr ⟨u, hu, hc'⟩)
  · intro c hc
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
    exact splitClause_sound fun c hc' => hq c (List.mem_flatMap.mpr ⟨v, hv, hc'⟩)
  · intro c hc
    obtain ⟨⟨v, v'⟩, hv, ht⟩ := List.mem_flatMap.mp hc
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
    have hm' : [(rVar v, false), (rVar v', false), (pairVar v v', true)] ∈ markPairs n :=
      List.mem_map.mpr ⟨(v, v'), hv, rfl⟩
    have he : [(pairVar v v', false), (qVar v w, false), (qVar v' w, false)] ∈
        narrowSeparateQ k n :=
      List.mem_flatMap.mpr ⟨(v, v'), hv, List.mem_map.mpr ⟨w, hw, rfl⟩⟩
    have hmark := hmp _ hm'
    have hsep := hsq _ he
    simp only [CNFClause.satisfies_cons, CNFClause.satisfies_nil, CNFLiteral.satisfies_def,
      or_false] at hmark hsep ⊢
    cases hx : a (pairVar v v')
    · have hr : a (rVar v) = false ∨ a (rVar v') = false := by
        simpa only [hx, Bool.false_eq_true, or_false] using hmark
      exact hr.elim Or.inl (fun h' => .inr (.inl h'))
    · exact .inr (.inr (hsep.resolve_left (by simp [hx])))

/-- The 3-CNF formula is unsatisfiable for every positive number of pigeons. -/
theorem narrow_unsatisfiable {k n : ℕ} (hk : 0 < k) (a : ℕ → Bool) :
    ¬ (narrow k n).Satisfies a := fun h => wide_unsatisfiable hk a (narrow_satisfies_wide h)

private theorem chainTail_width (aux : ℕ → ℕ) (i : ℕ) (ls : CNFClause) (c : CNFClause)
    (h : c ∈ chainTail aux i ls) : c.length ≤ 3 := by
  match ls with
  | [] => simp [chainTail] at h; simp [h]
  | [l] => simp [chainTail] at h; simp [h]
  | [l, m] => simp [chainTail] at h; simp [h]
  | l :: m :: n :: rest =>
    rw [chainTail, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · exact chainTail_width aux (i + 1) (m :: n :: rest) c h
termination_by ls.length

/-- Each output clause of the split has at most three literal occurrences. -/
theorem splitClause_width {aux : ℕ → ℕ} {ls c : CNFClause} (h : c ∈ splitClause aux ls) :
    c.length ≤ 3 := by
  match ls with
  | [] => simp [splitClause] at h; simp [h]
  | [l] => simp [splitClause] at h; simp [h]
  | [l, m] => simp [splitClause] at h; simp [h]
  | [l, m, n] => simp [splitClause] at h; simp [h]
  | l :: m :: n :: o :: rest =>
    rw [splitClause, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · exact chainTail_width aux 0 (n :: o :: rest) c h

/-- Every clause of the extended formula has at most three literal occurrences. -/
theorem narrow_width {k n : ℕ} {c : CNFClause} (hc : c ∈ narrow k n) : c.length ≤ 3 := by
  simp only [narrow, List.mem_append, or_assoc] at hc
  rcases hc with h | h | h | h | h | h
  · obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h
    exact splitClause_width h
  · obtain ⟨⟨_, _⟩, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    simp
  · obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    simp
  · obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h
    exact splitClause_width h
  · obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp h
    simp
  · obtain ⟨⟨_, _⟩, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    simp

private theorem chainTail_count (aux : ℕ → ℕ) (i : ℕ) (ls : CNFClause) :
    (chainTail aux i ls).length ≤ max 1 (ls.length - 1) := by
  match ls with
  | [] => simp [chainTail]
  | [_] => simp [chainTail]
  | [_, _] => simp [chainTail]
  | l :: m :: n :: rest =>
    have ih := chainTail_count aux (i + 1) (m :: n :: rest)
    simp only [chainTail, List.length_cons] at ih ⊢
    omega
termination_by ls.length

/-- Splitting emits at most `max 1 ls.length` clauses, where `ls.length` counts input literals. -/
theorem splitClause_count_le (aux : ℕ → ℕ) (ls : CNFClause) :
    (splitClause aux ls).length ≤ max 1 ls.length := by
  match ls with
  | [] => simp [splitClause]
  | [_] => simp [splitClause]
  | [_, _] => simp [splitClause]
  | [_, _, _] => simp [splitClause]
  | l :: m :: n :: o :: rest =>
    have ih := chainTail_count aux 0 (n :: o :: rest)
    simp only [splitClause, List.length_cons] at ih ⊢
    omega

private theorem length_flatMap_le_mul {α β : Type*} (l : List α) (f : α → List β) (n : ℕ)
    (h : ∀ x ∈ l, (f x).length ≤ n) : (l.flatMap f).length ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem distinctPairs_length_le (n : ℕ) : (List.finRange n).offDiag.length ≤ n * n := by
  simpa only [List.length_offDiag', List.length_finRange] using
    Nat.mul_le_mul_left n (Nat.sub_le n 1)

/-- If `1 ≤ m` and each clause `c i`, for `i < N`, has at most `m` literals, then splitting every
`c i` with its own auxiliary sequence `aux i` emits at most `N * m` clauses in total. -/
private theorem splitClause_flatMap_length_le {N m : ℕ} (aux : ℕ → ℕ → ℕ) (c : ℕ → CNFClause)
    (hm : 1 ≤ m) (h : ∀ i : Fin N, (c i).length ≤ m) :
    ((List.finRange N).flatMap fun (i : Fin N) => splitClause (aux i) (c i)).length ≤ N * m := by
  simpa only [List.length_finRange] using length_flatMap_le_mul (List.finRange N) _ m
    fun i _ => (splitClause_count_le (aux i) (c i)).trans (max_le hm (h i))

/-- If each list `f p`, for `p` an ordered pair of distinct elements of `Fin n`, has length at
most `m`, then flattening `f` over these pairs gives at most `n * n * m` entries. -/
private theorem distinctPairs_flatMap_length_le {β : Type*} (n : ℕ) (f : Fin n × Fin n → List β)
    (m : ℕ) (h : ∀ p ∈ (List.finRange n).offDiag, (f p).length ≤ m) :
    ((List.finRange n).offDiag.flatMap f).length ≤ n * n * m :=
  (length_flatMap_le_mul _ f m h).trans (Nat.mul_le_mul_right m (distinctPairs_length_le n))

/-- At most `6 * k * n * n` clause occurrences in the extended formula in the intended range.
The bound counts ordered pairs and includes the auxiliary clauses. -/
theorem narrow_length_le {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    (narrow k n).length ≤ 6 * (k * n * n) := by
  have hn : 0 < n := hk.trans_le hkn
  have hp : (narrowPlacements k n).length ≤ k * n :=
    splitClause_flatMap_length_le yVar (rowP n) hn (fun u => by simp [rowP])
  have hq : (narrowHoles k n).length ≤ n * k :=
    splitClause_flatMap_length_le zVar (rowQ k) hk (fun v => by simp [rowQ]; omega)
  have hsP : (separateP k n).length ≤ (k * k) * n :=
    distinctPairs_flatMap_length_le k _ n (fun ⟨u, u'⟩ _ => by simp)
  have hm : (marking k n).length ≤ k * n := by
    unfold marking
    simp
  have hmp : (markPairs n).length ≤ n * n := by
    simpa only [markPairs, List.length_map] using distinctPairs_length_le n
  have hsQ : (narrowSeparateQ k n).length ≤ (n * n) * k :=
    distinctPairs_flatMap_length_le n _ k (fun ⟨v, v'⟩ _ => by simp)
  let M := k * n * n
  have hb : k * n ≤ M := Nat.le_mul_of_pos_right _ hn
  have hbp : (k * k) * n ≤ M := Nat.mul_le_mul_right n (Nat.mul_le_mul_left k hkn)
  have hbm : n * n ≤ M := by
    calc
      n * n = 1 * (n * n) := by simp
      _ ≤ k * (n * n) := Nat.mul_le_mul_right _ hk
      _ = M := by simp [M, Nat.mul_assoc]
  have hbq : (n * n) * k = M := by simp [M, Nat.mul_comm, Nat.mul_left_comm]
  rw [hbq] at hsQ
  rw [Nat.mul_comm n k] at hq
  simp only [narrow, List.length_append]
  change _ ≤ 6 * M
  omega

private def availableVars (n : ℕ) : Finset ℕ :=
  ((Finset.range 6).product ((Finset.range n).product (Finset.range n))).image
    (fun t => var t.1 t.2.1 t.2.2)

private theorem var_mem_available {family i j n : ℕ}
    (hf : family < 6) (hi : i < n) (hj : j < n) : var family i j ∈ availableVars n :=
  Finset.mem_image.mpr ⟨(family, i, j),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr hf,
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩⟩, rfl⟩

private theorem chainEnd_vars {V : Finset ℕ} {v : ℕ} {ls c : CNFClause} {l : ℕ × Bool}
    (hv : v ∈ V) (hold : ∀ l ∈ ls, l.1 ∈ V) (hc : c ∈ ([(v, false) :: ls] : CNF)) (hl : l ∈ c) :
    l.1 ∈ V := by
  rcases List.mem_singleton.mp hc with rfl
  rcases List.mem_cons.mp hl with rfl | h
  · exact hv
  · exact hold l h

private theorem chainTail_vars {V : Finset ℕ} {aux : ℕ → ℕ} {N : ℕ}
    (ha : ∀ j < N, aux j ∈ V) (i : ℕ) (ls : CNFClause) (hi : i + ls.length < N)
    (hold : ∀ l ∈ ls, l.1 ∈ V) {c : CNFClause} (hc : c ∈ chainTail aux i ls)
    {l : ℕ × Bool} (hl : l ∈ c) : l.1 ∈ V := by
  have hav : aux i ∈ V := ha i (by omega)
  match ls with
  | [] => exact chainEnd_vars hav hold hc hl
  | [a] => exact chainEnd_vars hav hold hc hl
  | [a, b] => exact chainEnd_vars hav hold hc hl
  | a :: b :: x :: rest =>
    rw [chainTail, List.mem_cons] at hc
    have hb : i + 1 + (b :: x :: rest).length < N := by
      simp only [List.length_cons] at hi ⊢
      omega
    rcases hc with rfl | hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact hav
      · exact hold _ (by simp)
      · exact ha (i + 1) (by omega)
    · exact chainTail_vars ha (i + 1) (b :: x :: rest) hb
        (fun t ht => hold t (List.mem_cons_of_mem _ ht)) hc hl
termination_by ls.length

private theorem splitClause_vars {V : Finset ℕ} {aux : ℕ → ℕ} {N : ℕ}
    (ha : ∀ i < N, aux i ∈ V) (ls : CNFClause) (hN : ls.length ≤ N)
    (hold : ∀ l ∈ ls, l.1 ∈ V) {c : CNFClause} (hc : c ∈ splitClause aux ls)
    {l : ℕ × Bool} (hl : l ∈ c) : l.1 ∈ V := by
  match ls with
  | [] => exact hold l (List.mem_singleton.mp hc ▸ hl)
  | [a] => exact hold l (List.mem_singleton.mp hc ▸ hl)
  | [a, b] => exact hold l (List.mem_singleton.mp hc ▸ hl)
  | [a, b, x] => exact hold l (List.mem_singleton.mp hc ▸ hl)
  | a :: b :: x :: y :: rest =>
    rw [splitClause, List.mem_cons] at hc
    have hn : (x :: y :: rest).length < N := by
      simp only [List.length_cons] at hN ⊢
      omega
    rcases hc with rfl | hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact hold _ (by simp)
      · exact hold _ (by simp)
      · exact ha 0 (by omega)
    · exact chainTail_vars ha 0 (x :: y :: rest) (by simpa using hn)
        (fun t ht => hold t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))) hc hl

/-- The 3-CNF uses at most `6 * n * n` distinct variables in the intended parameter range,
counting both the original variables and the three extension-variable families. -/
theorem narrow_card_vars_le {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    (narrow k n).vars.card ≤ 6 * n * n := by
  have hn : 0 < n := hk.trans_le hkn
  have hsub : (narrow k n).vars ⊆ availableVars n := by
    intro z hz
    obtain ⟨c, hc, b, hl⟩ := CNF.mem_vars.mp hz
    simp only [narrow, List.mem_append, or_assoc] at hc
    rcases hc with h | h | h | h | h | h
    · obtain ⟨u, _, hs⟩ := List.mem_flatMap.mp h
      exact splitClause_vars
        (fun i hi => var_mem_available (by decide) (u.isLt.trans_le hkn) hi) (rowP n u)
        (by simp [rowP]) (fun t ht => by
          obtain ⟨v, _, rfl⟩ := List.mem_map.mp ht
          exact var_mem_available (by decide) (u.isLt.trans_le hkn) v.isLt) hs hl
    · obtain ⟨⟨u, u'⟩, _, hs⟩ := List.mem_flatMap.mp h
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hs
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hl
      rcases hl with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact var_mem_available (by decide) (u.isLt.trans_le hkn) v.isLt
      · exact var_mem_available (by decide) (u'.isLt.trans_le hkn) v.isLt
    · obtain ⟨u, _, hs⟩ := List.mem_flatMap.mp h
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hs
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hl
      rcases hl with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact var_mem_available (by decide) (u.isLt.trans_le hkn) v.isLt
      · exact var_mem_available (by decide) v.isLt hn
    · obtain ⟨v, _, hs⟩ := List.mem_flatMap.mp h
      exact splitClause_vars
        (fun i hi => var_mem_available (by decide) v.isLt hi) (rowQ k v)
        (by simp only [rowQ, List.length_cons, List.length_map, List.length_finRange]; omega)
        (fun t ht => by
          rcases List.mem_cons.mp ht with rfl | ht
          · exact var_mem_available (by decide) v.isLt hn
          · obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
            have hj : j.val < n := j.isLt.trans_le ((Nat.sub_le k 1).trans hkn)
            exact var_mem_available (by decide) v.isLt hj) hs hl
    · obtain ⟨⟨v, v'⟩, _, rfl⟩ := List.mem_map.mp h
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hl
      rcases hl with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact var_mem_available (by decide) v.isLt hn
      · exact var_mem_available (by decide) v'.isLt hn
      · exact var_mem_available (by decide) v.isLt v'.isLt
    · obtain ⟨⟨v, v'⟩, _, hs⟩ := List.mem_flatMap.mp h
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
      have hj : j.val < n := j.isLt.trans_le ((Nat.sub_le k 1).trans hkn)
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hl
      rcases hl with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact var_mem_available (by decide) v.isLt v'.isLt
      · exact var_mem_available (by decide) v.isLt hj
      · exact var_mem_available (by decide) v'.isLt hj
  calc
    (narrow k n).vars.card ≤ (availableVars n).card := Finset.card_le_card hsub
    _ ≤ ((Finset.range 6).product ((Finset.range n).product (Finset.range n))).card :=
      Finset.card_image_le
    _ = 6 * n * n := by simp [Finset.card_product, Nat.mul_assoc]

end Cslib.Logic.LegacyPL.RelativizedPigeonhole

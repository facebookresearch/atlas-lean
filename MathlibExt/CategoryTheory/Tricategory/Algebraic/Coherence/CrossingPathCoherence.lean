/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Tricategory.Algebraic.Coherence.CrossingCriticalPairs

/-!
# Actual source critical regions for crossing-path coherence

The raw decreasing path carrier retains the recursive position of every
elementary swap. Its interpretation is the original literal crossing path.
The distant interchange and three-strand overlap are actual path relation
generators, not an all-parallel equality hypothesis.

These source region proofs are the input to well-founded normalization
coherence. Original Gray interpretation and enriched/free-carrier
identification remain separate required source proofs.
-/

@[expose] public section

namespace CategoryTheory.Gurski.CrossingPathCoherence

open CrossingWordReduction CrossingCriticalPairs

/-- A finite actual decreasing source path, retaining every elementary recursive swap as data. -/
inductive DownPath : List Nat → List Nat → Type
  | nil (l : List Nat) : DownPath l l
  | cons {l m n : List Nat} (s : Swap l m) (h : Decreases s) (p : DownPath m n) : DownPath l n

/-- The actual literal crossing path of a data-bearing decreasing source path. -/
def DownPath.toPath {l m : List Nat} : DownPath l m → CrossingPaths.Path l m
  | .nil _ => .nil _
  | .cons s _h p => .cons s.crossing p.toPath

/-- Every actual decreasing data path has its genuine decreasing-word reachability proof. -/
theorem DownPath.reachable {l m : List Nat} (p : DownPath l m) : Relation.ReflTransGen Reduction l m := by
  induction p with
  | nil => exact .refl
  | cons s h p ih => exact ih.head (s.reduction h)

/-- Concatenation keeps the same literal decreasing source swaps in their original order. -/
def DownPath.comp {l m n : List Nat} : DownPath l m → DownPath m n → DownPath l n
  | .nil _, q => q
  | .cons s h p, q => .cons s h (p.comp q)

/-- The literal crossing interpretation preserves actual decreasing path concatenation. -/
theorem DownPath.toPath_comp {l m n : List Nat} (p : DownPath l m) (q : DownPath m n) :
    (p.comp q).toPath = p.toPath.comp q.toPath := by
  induction p with
  | nil => rfl
  | cons s h p ih => simp only [DownPath.comp, DownPath.toPath, CrossingPaths.Path.comp, ih]

/-- Actual decreasing source paths preserve all original occurrence labels and contexts. -/
theorem DownPath.perm {l m : List Nat} (p : DownPath l m) : l.Perm m :=
  reductionPath_perm p.reachable

/-- Sorted endpoints of any two actual decreasing source paths are the same original occurrence word. -/
theorem DownPath.sorted_endpoint {l m n : List Nat} (p : DownPath l m) (q : DownPath l n)
    (hm : m.Pairwise (· ≤ ·)) (hn : n.Pairwise (· ≤ ·)) : m = n :=
  sorted_endpoint_unique p.reachable q.reachable hm hn

/-- Prefix the actual recursive decreasing path without changing a source occurrence label. -/
def DownPath.prefix (a : Nat) {l m : List Nat} : DownPath l m → DownPath (a :: l) (a :: m)
  | .nil _ => .nil _
  | .cons s h p => .cons (.tail a s) (.tail a h) (p.prefix a)

/-- Prefix every literal source crossing path by the same unchanged original word. -/
def prefixPath (p : List Nat) {l m : List Nat} : CrossingPaths.Path l m → CrossingPaths.Path (p ++ l) (p ++ m)
  | .nil _ => .nil _
  | .cons c q => .cons (CrossingPaths.Crossing.prefix p c) (prefixPath p q)

/-- The actual crossing relation closed under original context whiskering. -/
inductive ContextRel : ∀ {l m : List Nat}, CrossingPaths.Path l m → CrossingPaths.Path l m → Prop
  | base {l m : List Nat} {p q : CrossingPaths.Path l m} : CrossingPaths.Rel p q → ContextRel p q
  | refl {l m : List Nat} (p : CrossingPaths.Path l m) : ContextRel p p
  | symm {l m : List Nat} {p q : CrossingPaths.Path l m} : ContextRel p q → ContextRel q p
  | trans {l m : List Nat} {p q r : CrossingPaths.Path l m} : ContextRel p q → ContextRel q r → ContextRel p r
  | comp_left {l m n : List Nat} {p q : CrossingPaths.Path l m} (r : CrossingPaths.Path m n) :
      ContextRel p q → ContextRel (p.comp r) (q.comp r)
  | comp_right {l m n : List Nat} (p : CrossingPaths.Path l m) {q r : CrossingPaths.Path m n} :
      ContextRel q r → ContextRel (p.comp q) (p.comp r)
  | prefix (a : Nat) {l m : List Nat} {p q : CrossingPaths.Path l m} :
      ContextRel p q → ContextRel (prefixPath [a] p) (prefixPath [a] q)

/-- The decreasing-path prefix is the same actual literal source path prefix. -/
theorem DownPath.prefix_toPath (a : Nat) {l m : List Nat} (p : DownPath l m) :
    (p.prefix a).toPath = prefixPath [a] p.toPath := by
  induction p with
  | nil => rfl
  | cons s h p ih => simp only [DownPath.prefix, DownPath.toPath, prefixPath, Swap.crossing, ih]

/-- Literal unchanged source prefixes commute with chronological crossing-path concatenation. -/
theorem prefixPath_comp (a : Nat) {l m n : List Nat} (p : CrossingPaths.Path l m) (q : CrossingPaths.Path m n) :
    prefixPath [a] (p.comp q) = (prefixPath [a] p).comp (prefixPath [a] q) := by
  induction p with
  | nil => rfl
  | cons c p ih => simp only [CrossingPaths.Path.comp, prefixPath, ih]

private theorem crossing_prefix_transport (ctx : List Nat) {l m l' m' : List Nat}
    (hl : l = l') (hm : m = m') (c : Crossing l m) (c' : Crossing l' m') (hc : HEq c c') :
    HEq (CrossingPaths.Crossing.prefix ctx c) (CrossingPaths.Crossing.prefix ctx c') := by
  subst l'
  subst m'
  cases eq_of_heq hc
  rfl

private theorem crossing_prefix_swap_heq (ctx p q : List Nat) (a b : Nat) (h : a ≠ b) :
    HEq (CrossingPaths.Crossing.prefix ctx (Crossing.swap p q a b h))
      (Crossing.swap (ctx ++ p) q a b h) := by
  simp only [CrossingPaths.Crossing.prefix]
  exact cast_heq _ _

private theorem crossing_reverse_transport {l m l' m' : List Nat}
    (hl : l = l') (hm : m = m') (c : Crossing l m) (c' : Crossing l' m')
    (hc : HEq c c') : HEq c.reverse c'.reverse := by
  subst l'
  subst m'
  cases eq_of_heq hc
  rfl

private theorem crossing_prefix_reverse (ctx : List Nat) {l m : List Nat}
    (c : Crossing l m) :
    (CrossingPaths.Crossing.prefix ctx c).reverse =
      CrossingPaths.Crossing.prefix ctx c.reverse := by
  cases c with
  | swap p q a b h =>
    have hp := crossing_prefix_swap_heq ctx p q a b h
    have hr := crossing_reverse_transport
      (by simp only [List.append_assoc]) (by simp only [List.append_assoc])
      (CrossingPaths.Crossing.prefix ctx (Crossing.swap p q a b h))
      (Crossing.swap (ctx ++ p) q a b h) hp
    have hi := crossing_prefix_swap_heq ctx p q b a h.symm
    exact eq_of_heq (hr.trans hi.symm)

private theorem crossing_prefix_prefix (a b : Nat) {l m : List Nat} (c : Crossing l m) :
    CrossingPaths.Crossing.prefix [a] (CrossingPaths.Crossing.prefix [b] c) =
      CrossingPaths.Crossing.prefix [a, b] c := by
  cases c with
  | swap p q d e h =>
    have hb := crossing_prefix_swap_heq [b] p q d e h
    have ht := crossing_prefix_transport [a]
      (by simp only [List.append_assoc]) (by simp only [List.append_assoc])
      (CrossingPaths.Crossing.prefix [b] (Crossing.swap p q d e h))
      (Crossing.swap ([b] ++ p) q d e h) hb
    have ha := crossing_prefix_swap_heq [a] ([b] ++ p) q d e h
    have hab := crossing_prefix_swap_heq [a, b] p q d e h
    exact eq_of_heq (ht.trans (ha.trans hab.symm))

/-- Every actual recursive swap has an exact original prefix/pair/suffix readback. -/
theorem swap_context {l m : List Nat} (s : Swap l m) :
    ∃ (p q : List Nat) (a b : Nat) (h : a ≠ b),
      l = p ++ a :: b :: q ∧ m = p ++ b :: a :: q ∧
        HEq s.crossing (Crossing.swap p q a b h) := by
  induction s with
  | head a b q h => exact ⟨[], q, a, b, h, rfl, rfl, HEq.rfl⟩
  | tail c s ih =>
    obtain ⟨p, q, a, b, h, hl, hm, hc⟩ := ih
    refine ⟨c :: p, q, a, b, h, ?_, ?_, ?_⟩
    · simp only [List.cons_append, hl]
    · simp only [List.cons_append, hm]
    · exact (crossing_prefix_transport [c] hl hm s.crossing (Crossing.swap p q a b h) hc).trans
        (crossing_prefix_swap_heq [c] p q a b h)

/-- Any two distant original crossings have the actual interchange relation at the full original context. -/
theorem distant_relation (a b : Nat) {l m : List Nat} (s : Swap l m) (hab : b < a) :
    ContextRel
      ((CrossingPaths.single (headSwap a b l hab).crossing).comp
        (CrossingPaths.single (Swap.tail b (Swap.tail a s)).crossing))
      ((CrossingPaths.single (Swap.tail a (Swap.tail b s)).crossing).comp
        (CrossingPaths.single (headSwap a b m hab).crossing)) := by
  obtain ⟨p, q, c, d, hcd, hl, hm, hc⟩ := swap_context s
  cases hl
  cases hm
  apply ContextRel.base
  change CrossingPaths.Rel
    ((CrossingPaths.single (Crossing.swap [] (p ++ c :: d :: q) a b (Nat.ne_of_gt hab))).comp
      (CrossingPaths.single (CrossingPaths.Crossing.prefix [b]
        (CrossingPaths.Crossing.prefix [a] s.crossing))))
    ((CrossingPaths.single (CrossingPaths.Crossing.prefix [a]
      (CrossingPaths.Crossing.prefix [b] s.crossing))).comp
      (CrossingPaths.single (Crossing.swap [] (p ++ d :: c :: q) a b (Nat.ne_of_gt hab))))
  rw [eq_of_heq hc, crossing_prefix_prefix, crossing_prefix_prefix]
  simpa only [CrossingPaths.Crossing.prefix, CrossingPaths.single, CrossingPaths.Path.comp,
    CrossingPaths.distantLeft, CrossingPaths.distantRight, List.nil_append, List.singleton_append,
    List.cons_append, List.append_assoc] using
    CrossingPaths.Rel.distant [] p q a b c d (Nat.ne_of_gt hab) hcd

/-- The three-occurrence first critical path retains its two actual decreasing swaps after the initial ab crossing. -/
def overlapLeft (a b c : Nat) (q : List Nat) (hab : b < a) (hbc : c < b) :
    DownPath (b :: a :: c :: q) (c :: b :: a :: q) :=
  .cons (.tail b (headSwap a c q (Nat.lt_trans hbc hab)))
    (.tail b (headSwap_decreases a c q (Nat.lt_trans hbc hab)))
    (.cons (headSwap b c (a :: q) hbc) (headSwap_decreases b c (a :: q) hbc) (.nil _))

/-- The opposite three-occurrence critical path retains ac followed by the original ab crossing. -/
def overlapRight (a b c : Nat) (q : List Nat) (hab : b < a) (hbc : c < b) :
    DownPath (a :: c :: b :: q) (c :: b :: a :: q) :=
  .cons (headSwap a c (b :: q) (Nat.lt_trans hbc hab))
    (headSwap_decreases a c (b :: q) (Nat.lt_trans hbc hab))
    (.cons (.tail c (headSwap a b q hab)) (.tail c (headSwap_decreases a b q hab)) (.nil _))

/-- The actual three-strand critical-region equality uses the literal original braid relation with all labels
retained. -/
theorem overlap_relation (a b c : Nat) (q : List Nat) (hab : b < a) (hbc : c < b) :
    CrossingPaths.Rel
      ((CrossingPaths.single (headSwap a b (c :: q) hab).crossing).comp
        (overlapLeft a b c q hab hbc).toPath)
      ((CrossingPaths.single (Swap.tail a (headSwap b c q hbc)).crossing).comp
        (overlapRight a b c q hab hbc).toPath) := by
  simpa only [overlapLeft, overlapRight, DownPath.toPath, headSwap, Swap.crossing,
    CrossingPaths.Crossing.prefix, CrossingPaths.single, CrossingPaths.Path.comp,
    CrossingPaths.braidLeft, CrossingPaths.braidRight, List.nil_append,
    List.singleton_append, List.append_assoc] using
      CrossingPaths.Rel.braid [] q a b c (Nat.ne_of_gt hab)
        (Nat.ne_of_gt (Nat.lt_trans hbc hab)) (Nat.ne_of_gt hbc)

/-- Every local decreasing source peak has actual decreasing tails and the original critical-region path relation. -/
theorem local_region {l m n : List Nat} (s : Swap l m) (t : Swap l n)
    (hs : Decreases s) (ht : Decreases t) :
    ∃ (z : List Nat) (p : DownPath m z) (q : DownPath n z),
      ContextRel ((CrossingPaths.single s.crossing).comp p.toPath)
        ((CrossingPaths.single t.crossing).comp q.toPath) := by
  induction hs generalizing n with
  | head a b q hab =>
    cases ht with
    | head a b q hab' =>
      exact ⟨b :: a :: q, .nil _, .nil _, .refl _⟩
    | tail a ht =>
      cases ht with
      | head b c q hbc =>
        exact ⟨c :: b :: a :: q, overlapLeft a b c q hab hbc, overlapRight a b c q hab hbc,
          .base (overlap_relation a b c q hab hbc)⟩
      | tail b ht =>
        refine ⟨b :: a :: _, ((DownPath.cons _ ht (.nil _)).prefix a).prefix b,
          .cons (headSwap a b _ hab) (headSwap_decreases a b _ hab) (.nil _), ?_⟩
        exact distant_relation a b _ hab
  | tail a hs ih =>
    cases ht with
    | head a b q hab =>
      cases hs with
      | head b c q hbc =>
        exact ⟨c :: b :: a :: q, overlapRight a b c q hab hbc, overlapLeft a b c q hab hbc,
          .symm (.base (overlap_relation a b c q hab hbc))⟩
      | tail b hs =>
        refine ⟨b :: a :: _, .cons (headSwap a b _ hab) (headSwap_decreases a b _ hab) (.nil _),
          ((DownPath.cons _ hs (.nil _)).prefix a).prefix b, ?_⟩
        exact .symm (distant_relation a b _ hab)
    | tail a ht =>
      obtain ⟨z, p, q, hr⟩ := ih _ ht
      refine ⟨a :: z, p.prefix a, q.prefix a, ?_⟩
      have h := ContextRel.prefix a hr
      simpa only [prefixPath_comp, DownPath.prefix_toPath, prefixPath,
        CrossingPaths.single, Swap.crossing, List.singleton_append] using h

/-- Every unsorted original word has an actual data-bearing decreasing source swap. -/
theorem exists_decreasing_swap (l : List Nat) (hl : ¬ l.Pairwise (· ≤ ·)) :
    ∃ (m : List Nat) (s : Swap l m), Decreases s := by
  induction l with
  | nil => exact False.elim (hl List.Pairwise.nil)
  | cons a l ih =>
    cases l with
    | nil => exact False.elim (hl (by simp))
    | cons b l =>
      by_cases hab : a ≤ b
      · have ht : ¬ (b :: l).Pairwise (· ≤ ·) := by
          intro ht
          apply hl
          refine List.Pairwise.cons ?_ ht
          intro c hc
          rcases List.mem_cons.1 hc with rfl | hc
          · exact hab
          · exact Nat.le_trans hab (List.rel_of_pairwise_cons ht hc)
        obtain ⟨m, s, hs⟩ := ih ht
        exact ⟨a :: m, .tail a s, .tail a hs⟩
      · have hba : b < a := Nat.lt_of_not_ge hab
        exact ⟨b :: a :: l, headSwap a b l hba, headSwap_decreases a b l hba⟩

/-- Every original occurrence word has an actual decreasing source path to a sorted word. -/
theorem exists_sorted_downPath (l : List Nat) :
    ∃ (m : List Nat) (p : DownPath l m), m.Pairwise (· ≤ ·) := by
  induction l using reduction_wellFounded.induction with
  | h l ih =>
    by_cases hl : l.Pairwise (· ≤ ·)
    · exact ⟨l, .nil l, hl⟩
    · obtain ⟨m, s, hs⟩ := exists_decreasing_swap l hl
      obtain ⟨n, p, hn⟩ := ih m (s.reduction hs)
      exact ⟨n, .cons s hs p, hn⟩

/-- The fixed sorted endpoint selected together with an actual decreasing source path. -/
noncomputable def sortedWord (l : List Nat) : List Nat := Classical.choose (exists_sorted_downPath l)

/-- Select the same actual decreasing source path witnessing this endpoint. -/
noncomputable def sortingPath (l : List Nat) : DownPath l (sortedWord l) :=
  Classical.choose (Classical.choose_spec (exists_sorted_downPath l))

/-- The selected actual decreasing source path has a genuinely sorted endpoint. -/
theorem sortedWord_sorted (l : List Nat) : (sortedWord l).Pairwise (· ≤ ·) :=
  Classical.choose_spec (Classical.choose_spec (exists_sorted_downPath l))

/-- Sorted endpoints remain the same original word across an actual decreasing source path. -/
theorem sortedWord_downPath {l m : List Nat} (p : DownPath l m) : sortedWord l = sortedWord m :=
  DownPath.sorted_endpoint (sortingPath l) (p.comp (sortingPath m))
    (sortedWord_sorted l) (sortedWord_sorted m)

/-- Only genuine endpoint equality reindexes an actual crossing path. -/
def castPath {l m n : List Nat} (h : m = n) (p : CrossingPaths.Path l m) : CrossingPaths.Path l n := by
  subst n
  exact p

private def castDownPath {l m n : List Nat} (h : m = n) (p : DownPath l m) : DownPath l n := by
  cases h
  exact p

private theorem castDownPath_toPath {l m n : List Nat} (h : m = n) (p : DownPath l m) :
    (castDownPath h p).toPath = castPath h p.toPath := by
  cases h
  rfl

private theorem castPath_comp {l m n k : List Nat} (h : n = k)
    (p : CrossingPaths.Path l m) (q : CrossingPaths.Path m n) :
    castPath h (p.comp q) = p.comp (castPath h q) := by
  cases h
  rfl

private theorem castPath_castPath {l m n k : List Nat} (h₁ : m = n) (h₂ : n = k)
    (p : CrossingPaths.Path l m) :
    castPath h₂ (castPath h₁ p) = castPath (h₁.trans h₂) p := by
  cases h₁
  cases h₂
  rfl

private theorem castPath_inverse {l m n : List Nat} (h : m = n) (p : CrossingPaths.Path l m) :
    castPath h.symm (castPath h p) = p := by
  cases h
  rfl

private theorem ContextRel.castPath {l m n : List Nat} (h : m = n)
    {p q : CrossingPaths.Path l m} (r : ContextRel p q) :
    ContextRel (CrossingPathCoherence.castPath h p) (CrossingPathCoherence.castPath h q) := by
  cases h
  exact r

private theorem ContextRel.of_castPath {l m n : List Nat} (h : m = n)
    {p q : CrossingPaths.Path l m}
    (r : ContextRel (CrossingPathCoherence.castPath h p)
      (CrossingPathCoherence.castPath h q)) : ContextRel p q := by
  cases h
  exact r

/-- The actual canonical reduction path at a single decreasing source crossing. -/
noncomputable def normalizeStep {l m : List Nat} (s : Swap l m) (hs : Decreases s) :
    CrossingPaths.Path l (sortedWord l) :=
  castPath (sortedWord_downPath (.cons s hs (.nil m))).symm
    ((CrossingPaths.single s.crossing).comp (sortingPath m).toPath)

/-- An actual sorted word has no outgoing decreasing swap. -/
theorem no_decrease_of_sorted {l m : List Nat} (hl : l.Pairwise (· ≤ ·)) (s : Swap l m) (hs : Decreases s) :
    False := by
  induction hs with
  | head a b q hab =>
    have hle : a ≤ b := List.rel_of_pairwise_cons hl List.mem_cons_self
    exact Nat.not_lt_of_ge hle hab
  | tail a hs ih =>
    exact ih (List.pairwise_cons.mp hl).2

private theorem exists_downPath_to_sorted {l m z : List Nat} (p : DownPath l m)
    (q : DownPath l z) (hz : z.Pairwise (· ≤ ·)) : Nonempty (DownPath m z) := by
  obtain ⟨k, r, hk⟩ := exists_sorted_downPath m
  have h := DownPath.sorted_endpoint (p.comp r) q hk hz
  subst k
  exact ⟨r⟩

private theorem sorted_paths_related :
    ∀ l : List Nat, ∀ {z : List Nat} (p q : DownPath l z), z.Pairwise (· ≤ ·) →
      ContextRel p.toPath q.toPath := by
  intro l
  induction l using reduction_wellFounded.induction with
  | h l ih =>
    intro z p q hz
    cases p with
    | nil l =>
      cases q with
      | nil l => exact .refl _
      | cons t ht q => exact False.elim (no_decrease_of_sorted hz t ht)
    | @cons _ m _ s hs p =>
      cases q with
      | nil l => exact False.elim (no_decrease_of_sorted hz s hs)
      | @cons _ n _ t ht q =>
        obtain ⟨k, u, v, hregion⟩ := local_region s t hs ht
        obtain ⟨r⟩ := exists_downPath_to_sorted u p hz
        have hp := ih m (s.reduction hs) p (u.comp r) hz
        have hq := ih n (t.reduction ht) q (v.comp r) hz
        have hr := ContextRel.comp_left r.toPath hregion
        rw [CrossingPaths.Path.comp_assoc, CrossingPaths.Path.comp_assoc,
          ← DownPath.toPath_comp, ← DownPath.toPath_comp] at hr
        change ContextRel ((CrossingPaths.single s.crossing).comp p.toPath)
          ((CrossingPaths.single t.crossing).comp q.toPath)
        exact .trans (.comp_right (CrossingPaths.single s.crossing) hp)
          (.trans hr (.symm (.comp_right (CrossingPaths.single t.crossing) hq)))

/-- Any two actual decreasing source paths to the same sorted occurrence word differ only by the original critical
regions. -/
theorem DownPath.sorted_coherence {l z : List Nat} (p q : DownPath l z) (hz : z.Pairwise (· ≤ ·)) :
    ContextRel p.toPath q.toPath := sorted_paths_related l p q hz

/-- The literal first decreasing step followed by the actual sorted path has the same original critical-region normal
form. -/
theorem decreasing_step_normalizes {l m : List Nat} (s : Swap l m) (hs : Decreases s) :
    ContextRel (normalizeStep s hs) (sortingPath l).toPath := by
  have r := DownPath.sorted_coherence
    (castDownPath (sortedWord_downPath (.cons s hs (.nil m))).symm
      (.cons s hs (sortingPath m)))
    (sortingPath l) (sortedWord_sorted l)
  simpa only [castDownPath_toPath, DownPath.toPath, normalizeStep,
    CrossingPaths.single, CrossingPaths.Path.comp] using r

end CategoryTheory.Gurski.CrossingPathCoherence

namespace CategoryTheory.Gurski.CrossingCriticalPairs.Swap

/-- Each actual elementary crossing has a literal reverse recursive swap. -/
def reverse {l m : List Nat} : Swap l m → Swap m l
  | .head a b q h => .head b a q h.symm
  | .tail a s => .tail a (Swap.reverse s)

end CategoryTheory.Gurski.CrossingCriticalPairs.Swap

namespace CategoryTheory.Gurski.CrossingPathCoherence

open CrossingWordReduction CrossingCriticalPairs

/-- The recursive opposite swap is precisely the original opposite elementary crossing. -/
theorem Swap.reverse_crossing {l m : List Nat} (s : Swap l m) : s.reverse.crossing = s.crossing.reverse := by
  induction s with
  | head a b q h => rfl
  | tail a s ih =>
    change CrossingPaths.Crossing.prefix [a] (Swap.reverse s).crossing =
      (CrossingPaths.Crossing.prefix [a] s.crossing).reverse
    rw [ih, crossing_prefix_reverse]

/-- Every actual source crossing is decreasing in exactly one orientation because its occurrence labels are distinct. -/
theorem swap_orientation {l m : List Nat} (s : Swap l m) : Decreases s ∨ Decreases s.reverse := by
  induction s with
  | head a b q h =>
    rcases Nat.lt_or_gt_of_ne h with hab | hba
    · exact Or.inr (.head b a q hab)
    · exact Or.inl (.head a b q hba)
  | tail a s ih =>
    cases ih with
    | inl h => exact Or.inl (.tail a h)
    | inr h => exact Or.inr (.tail a h)

/-- Every actual crossing source and target have the identical original sorted occurrence word. -/
theorem sortedWord_swap {l m : List Nat} (s : Swap l m) : sortedWord l = sortedWord m := by
  cases swap_orientation s with
  | inl hs => exact sortedWord_downPath (.cons s hs (.nil _))
  | inr hs => exact (sortedWord_downPath (.cons s.reverse hs (.nil _))).symm

/-- Every actual swap followed by the original sorted continuation normalizes by the same critical regions and
inverse law. -/
theorem swap_normalizes {l m : List Nat} (s : Swap l m) :
    ContextRel
      (castPath (sortedWord_swap s).symm ((CrossingPaths.single s.crossing).comp (sortingPath m).toPath))
      (sortingPath l).toPath := by
  cases swap_orientation s with
  | inl hs => exact decreasing_step_normalizes s hs
  | inr hs =>
    let hw := sortedWord_swap s
    have hr := decreasing_step_normalizes (Swap.reverse s) hs
    change ContextRel
      (castPath hw ((CrossingPaths.single (Swap.reverse s).crossing).comp
        (sortingPath l).toPath)) (sortingPath m).toPath at hr
    have hc := ContextRel.castPath hw.symm
      (ContextRel.comp_right (CrossingPaths.single s.crossing) hr)
    rw [← castPath_comp hw (CrossingPaths.single s.crossing)
          ((CrossingPaths.single (Swap.reverse s).crossing).comp (sortingPath l).toPath),
      castPath_inverse, Swap.reverse_crossing, ← CrossingPaths.Path.comp_assoc] at hc
    have hi := ContextRel.comp_left (sortingPath l).toPath
      (ContextRel.base (CrossingPaths.Rel.inverse s.crossing))
    exact .trans (.symm hc) hi

/-- The actual recursive source swap at a complete literal prefix and suffix. -/
def contextSwap (p q : List Nat) (a b : Nat) (h : a ≠ b) :
    Swap (p ++ a :: b :: q) (p ++ b :: a :: q) :=
  match p with
  | [] => .head a b q h
  | c :: p => .tail c (contextSwap p q a b h)

/-- The recursive full-context swap has exactly the original literal elementary crossing as its image. -/
theorem contextSwap_crossing (p q : List Nat) (a b : Nat) (h : a ≠ b) :
    (contextSwap p q a b h).crossing = Crossing.swap p q a b h := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    change CrossingPaths.Crossing.prefix [c] (contextSwap p q a b h).crossing =
      Crossing.swap (c :: p) q a b h
    exact eq_of_heq
      ((crossing_prefix_transport [c] rfl rfl
        (contextSwap p q a b h).crossing (Crossing.swap p q a b h)
        (heq_of_eq ih)).trans (crossing_prefix_swap_heq [c] p q a b h))

/-- Every literal crossing retains its original recursive source position. -/
def toSwap {l m : List Nat} : Crossing l m → Swap l m
  | .swap p q a b h => contextSwap p q a b h

/-- Converting an original literal crossing changes no crossing label or context. -/
theorem toSwap_crossing {l m : List Nat} (c : Crossing l m) : (toSwap c).crossing = c := by
  cases c with
  | swap p q a b h => exact contextSwap_crossing p q a b h

/-- Every literal source path has the same sorted endpoint as its actual target word. -/
theorem path_sortedWord {l m : List Nat} (p : CrossingPaths.Path l m) : sortedWord l = sortedWord m := by
  induction p with
  | nil => rfl
  | cons c p ih => exact (sortedWord_swap (toSwap c)).trans ih

/-- Every complete original crossing path followed by the actual sorted continuation reduces by the original local
regions. -/
theorem path_normalizes {l m : List Nat} (p : CrossingPaths.Path l m) :
    ContextRel (castPath (path_sortedWord p).symm (p.comp (sortingPath m).toPath))
      (sortingPath l).toPath := by
  induction p with
  | nil => exact .refl _
  | @cons l k m c p ih =>
    let h₁ := sortedWord_swap (toSwap c)
    let h₂ := path_sortedWord p
    have hc := ContextRel.castPath h₁.symm
      (ContextRel.comp_right (CrossingPaths.single c) ih)
    rw [← castPath_comp h₂.symm (CrossingPaths.single c)
          (p.comp (sortingPath m).toPath), castPath_castPath] at hc
    have hs := swap_normalizes (toSwap c)
    rw [toSwap_crossing] at hs
    simpa only [CrossingPaths.single, CrossingPaths.Path.comp] using ContextRel.trans hc hs

/-- Equality of all actual parallel source crossing paths follows from the same normalization and complete inverse
cancellation. -/
theorem paths_coherent {l m : List Nat} (p q : CrossingPaths.Path l m) : ContextRel p q := by
  have h := ContextRel.of_castPath
    (p := p.comp (sortingPath m).toPath) (q := q.comp (sortingPath m).toPath)
    (path_sortedWord p).symm
    (ContextRel.trans (path_normalizes p) (ContextRel.symm (path_normalizes q)))
  have hc := ContextRel.comp_left (sortingPath m).toPath.reverse h
  rw [CrossingPaths.Path.comp_assoc, CrossingPaths.Path.comp_assoc] at hc
  have hi := ContextRel.base (CrossingPaths.Path.comp_reverse (sortingPath m).toPath)
  have hleft := ContextRel.comp_right p hi
  have hright := ContextRel.comp_right q hi
  rw [CrossingPaths.Path.comp_nil] at hleft hright
  exact .trans (.symm hleft) (.trans hc hright)

end CategoryTheory.Gurski.CrossingPathCoherence

#print axioms CategoryTheory.Gurski.CrossingPathCoherence.overlap_relation
#print axioms CategoryTheory.Gurski.CrossingPathCoherence.DownPath.sorted_endpoint
#print axioms CategoryTheory.Gurski.CrossingPathCoherence.local_region
#print axioms CategoryTheory.Gurski.CrossingPathCoherence.exists_sorted_downPath
#print axioms CategoryTheory.Gurski.CrossingPathCoherence.DownPath.sorted_coherence
#print axioms CategoryTheory.Gurski.CrossingPathCoherence.swap_normalizes
#print axioms CategoryTheory.Gurski.CrossingPathCoherence.paths_coherent

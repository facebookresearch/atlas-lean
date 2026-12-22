/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Tricategory.Algebraic.Coherence.CrossingWordReduction
import MathlibExt.CategoryTheory.Tricategory.Algebraic.Coherence.CrossingPaths
import MathlibExt.CategoryTheory.Tricategory.Algebraic.Coherence.CrossingCriticalPairs
import MathlibExt.CategoryTheory.Tricategory.Algebraic.Coherence.CrossingPathCoherence
import MathlibExt.CategoryTheory.Tricategory.Free.Gray.SupportedCrossingWords
import MathlibExt.CategoryTheory.Tricategory.Free.Gray.SupportedCriticalRegions
import MathlibExtTest.CategoryTheory.Tricategory.Algebraic.Coherence.CrossingCoherence

/-!
# Crossing words and supported critical regions as an ordinary importing client

These examples exercise the complete crossing presentation and the strand-supported
decreasing-path theorem. Prefixes, suffixes, source occurrences and fixed strands stay
explicit. The final examples distinguish repeated strands from repeated occurrences
and retain the actual decreasing braid paths as data.

The original crossing-coherence test is imported whole. Interpretation in a free Gray
carrier is a separate mathematical step beyond the word presentation tested here.
-/

namespace CategoryTheory.Gurski.Tests.SupportedCrossingImportIntegrity

open CrossingWordReduction CrossingCriticalPairs CrossingPathCoherence
open CategoryTheory.Gurski.FreeGray.SupportedCrossingWords (Strand Ordered Supported SupportedPath)

-- Whole arbitrary contexts retain the original adjacent pair and inversion decrement.
example (p q : List Nat) (a b : Nat) (hba : b < a) :
    inversions (p ++ a :: b :: q) = inversions (p ++ b :: a :: q) + 1 :=
  inversions_context_swap a b p q hba

example {l m : List Nat} (c : Crossing l m) : c.reverse.reverse = c :=
  c.reverse_reverse

example {l m n : List Nat} (p : DownPath l m) (q : DownPath m n) :
    (p.comp q).toPath = p.toPath.comp q.toPath :=
  p.toPath_comp q

example {l m : List Nat} (p q : CrossingPaths.Path l m) : ContextRel p q :=
  paths_coherent p q

example {l m : List Nat} (p : CrossingPaths.Path l m) : sortedWord l = sortedWord m :=
  path_sortedWord p

example (l : List Nat) (hl : l.Nodup) : (normalForm l).Nodup :=
  normalForm_nodup l hl

-- Admissibility is obtained from the whole source word and its fixed strand function.
example (strand : Strand) (p q : List Nat) (a b : Nat)
    (hl : Ordered strand (p ++ a :: b :: q)) (hba : b < a) :
    strand a ≠ strand b :=
  FreeGray.SupportedCrossingWords.inversion_different_strands strand p q a b hl hba

example (strand : Strand) (p q : List Nat) (a b : Nat)
    (hl : Ordered strand (p ++ a :: b :: q)) (hs : strand a ≠ strand b) :
    Ordered strand (p ++ b :: a :: q) :=
  FreeGray.SupportedCrossingWords.ordered_swap strand p q a b hl hs

example (strand : Strand) {l m : List Nat}
    (r : Relation.ReflTransGen Reduction l m) (hl : Ordered strand l) :
    Ordered strand m :=
  FreeGray.SupportedCrossingWords.reductionPath_ordered strand r hl

example (strand : Strand) {l m : List Nat} (p : DownPath l m)
    (hl : Ordered strand l) : SupportedPath strand p.toPath :=
  FreeGray.SupportedCrossingWords.DownPath.supported strand p hl

example (strand : Strand) (l : List Nat) (hl : Ordered strand l) :
    SupportedPath strand (sortingPath l).toPath :=
  FreeGray.SupportedCrossingWords.sortingPath_supported strand l hl

example {strand : Strand} {l m n : List Nat}
    {p : CrossingPaths.Path l m} {q : CrossingPaths.Path m n}
    (hp : SupportedPath strand p) (hq : SupportedPath strand q) :
    SupportedPath strand (p.comp q) :=
  hp.comp hq

example {strand : Strand} {l m : List Nat} {p : CrossingPaths.Path l m}
    (hp : SupportedPath strand p) : SupportedPath strand p.reverse :=
  hp.reverse

example {strand : Strand} {l m : List Nat} {p q : CrossingPaths.Path l m}
    (h : FreeGray.SupportedCrossingWords.Rel strand p q) : ContextRel p q :=
  h.toContext

-- The local join and its complete decreasing tails have the original carrier Types.
example (strand : Strand) {l m n : List Nat} (s : Swap l m) (t : Swap l n)
    (hs : Decreases s) (ht : Decreases t) (hl : Ordered strand l) :
    ∃ (z : List Nat) (p : DownPath m z) (q : DownPath n z),
      FreeGray.SupportedCrossingWords.Rel strand
        ((CrossingPaths.single s.crossing).comp p.toPath)
        ((CrossingPaths.single t.crossing).comp q.toPath) :=
  FreeGray.SupportedCrossingWords.local_supported_region strand s t hs ht hl

example (strand : Strand) {l z : List Nat} (p q : DownPath l z)
    (hl : Ordered strand l) (hz : z.Pairwise (· ≤ ·)) :
    FreeGray.SupportedCrossingWords.Rel strand p.toPath q.toPath :=
  FreeGray.SupportedCrossingWords.DownPath.supported_sorted_coherence strand p q hl hz

example {strand : Strand} {l m : List Nat} (c : Crossing l m)
    (hc : Supported strand c) :
    FreeGray.SupportedCrossingWords.Rel strand
      ((CrossingPaths.single c).comp (CrossingPaths.single c.reverse)) (.nil l) :=
  FreeGray.SupportedCrossingWords.Rel.inverse c hc

-- Empty paths are admissible; repeating an occurrence or crossing one strand is not.
example (strand : Strand) : Ordered strand [] :=
  List.Pairwise.nil

example (strand : Strand) (l : List Nat) : SupportedPath strand (.nil l) :=
  SupportedPath.nil l

example (strand : Strand) (a : Nat) : ¬ Ordered strand [a, a] := by
  intro hl
  have haa : a < a :=
    FreeGray.SupportedCrossingWords.ordered_pair strand [] [] a a hl rfl
  exact (Nat.lt_asymm haa) haa

private def SameStrand (strand : Strand) {l m : List Nat} (c : Crossing l m) : Prop :=
  match c with
  | .swap _ _ a b _ => strand a = strand b

private theorem not_sameStrand_of_supported {strand : Strand} {l m : List Nat}
    {c : Crossing l m} (hc : Supported strand c) : ¬ SameStrand strand c := by
  cases hc with
  | swap _ _ _ _ _ hdiff => exact hdiff

example (strand : Strand) (p q : List Nat) (a b : Nat) (hab : a ≠ b)
    (hs : strand a = strand b) : ¬ Supported strand (Crossing.swap p q a b hab) := by
  intro hc
  exact not_sameStrand_of_supported hc hs

private def twoStrands : Strand := fun a => a % 2

private def individualStrands : Strand := fun a => a

private theorem twoStrands_ordered : Ordered twoStrands [0, 2, 1, 3, 4, 5] := by
  unfold Ordered
  decide

private theorem individualStrands_ordered : Ordered individualStrands [3, 2, 1] := by
  unfold Ordered
  decide

-- Two fixed strands each keep their own occurrence order inside the whole word.
example : Ordered twoStrands [0, 2, 1, 3, 4, 5] := twoStrands_ordered

example : Supported twoStrands
    (Crossing.swap [0] [3, 4, 5] 2 1 (by decide)) :=
  Supported.swap [0] [3, 4, 5] 2 1 (by decide) (by decide)

example : Ordered twoStrands [0, 1, 2, 3, 4, 5] :=
  FreeGray.SupportedCrossingWords.ordered_swap twoStrands [0] [3, 4, 5] 2 1
    twoStrands_ordered (by decide)

example : SupportedPath twoStrands (sortingPath [0, 2, 1, 3, 4, 5]).toPath :=
  FreeGray.SupportedCrossingWords.sortingPath_supported twoStrands _ twoStrands_ordered

example : ¬ Ordered twoStrands [2, 0] := by
  intro hl
  have h20 : (2 : Nat) < 0 :=
    FreeGray.SupportedCrossingWords.ordered_pair twoStrands [] [] 2 0 hl rfl
  exact (by decide : ¬ (2 : Nat) < 0) h20

example {m : List Nat} (s : Swap [0, 1, 2, 3, 4, 5] m) : ¬ Decreases s := by
  intro hs
  exact no_decrease_of_sorted (by decide) s hs

-- The two actual braid reductions are retained as data, with identical sorted endpoints.
private def leftBraid : DownPath [3, 2, 1] [1, 2, 3] :=
  .cons (headSwap 3 2 [1] (by decide))
    (headSwap_decreases 3 2 [1] (by decide))
    (overlapLeft 3 2 1 [] (by decide) (by decide))

private def rightBraid : DownPath [3, 2, 1] [1, 2, 3] :=
  .cons (.tail 3 (headSwap 2 1 [] (by decide)))
    (.tail 3 (headSwap_decreases 2 1 [] (by decide)))
    (overlapRight 3 2 1 [] (by decide) (by decide))

example : SupportedPath individualStrands leftBraid.toPath :=
  FreeGray.SupportedCrossingWords.DownPath.supported individualStrands leftBraid
    individualStrands_ordered

example : SupportedPath individualStrands rightBraid.toPath :=
  FreeGray.SupportedCrossingWords.DownPath.supported individualStrands rightBraid
    individualStrands_ordered

example : FreeGray.SupportedCrossingWords.Rel individualStrands
    leftBraid.toPath rightBraid.toPath :=
  FreeGray.SupportedCrossingWords.DownPath.supported_sorted_coherence individualStrands
    leftBraid rightBraid individualStrands_ordered (by decide)

-- Full prefix/suffix braid and distant regions require the appropriate strand inequalities.
example : FreeGray.SupportedCrossingWords.Rel individualStrands
    (CrossingPaths.braidLeft [9] [8] 3 2 1 (by decide) (by decide) (by decide))
    (CrossingPaths.braidRight [9] [8] 3 2 1 (by decide) (by decide) (by decide)) :=
  FreeGray.SupportedCrossingWords.Rel.braid [9] [8] 3 2 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

example : FreeGray.SupportedCrossingWords.Rel individualStrands
    (CrossingPaths.distantLeft [9] [7] [8] 4 3 2 1 (by decide) (by decide))
    (CrossingPaths.distantRight [9] [7] [8] 4 3 2 1 (by decide) (by decide)) :=
  FreeGray.SupportedCrossingWords.Rel.distant [9] [7] [8] 4 3 2 1
    (by decide) (by decide) (by decide) (by decide)

end CategoryTheory.Gurski.Tests.SupportedCrossingImportIntegrity

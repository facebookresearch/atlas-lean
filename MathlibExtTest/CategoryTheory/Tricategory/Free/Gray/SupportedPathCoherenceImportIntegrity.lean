/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Tricategory.Free.Gray.SupportedPathCoherence

/-!
# Supported occurrence-path coherence as an ordinary importing client

These examples read back the five public theorems of `SupportedPathCoherence` at their
exact statements: the decreasing normalization step, both orientations of a supported
crossing, normalization of a whole supported path, cancellation against its reverse, and
coherence of two parallel supported paths. The fixed strand function, the ordered source
word and the supported hypotheses stay explicit, and every path stays data.

The sorting path of an ordered word is itself supported, so the coherence theorem applies
to it; the reverse of a supported path is supported, so cancellation applies there too.
Interpretation in a free Gray carrier, the coverage identification and the adjacent
crossing coverage are separate mathematical steps beyond the path presentation read here.
-/

namespace CategoryTheory.Gurski.Tests.SupportedPathCoherenceImportIntegrity

open CrossingWordReduction CrossingCriticalPairs CrossingPathCoherence
open CategoryTheory.Gurski.FreeGray.SupportedCrossingWords (Strand Ordered Supported
  SupportedPath Rel sortingPath_supported decreasing_supported_normalizes
  swap_supported_normalizes supported_path_normalizes supported_path_inverse
  supported_paths_coherent)

-- The decreasing step of an ordered source word normalizes onto the sorting path.
example (strand : Strand) {l m : List Nat} (s : Swap l m) (hs : Decreases s)
    (hl : Ordered strand l) :
    Rel strand (normalizeStep s hs) (sortingPath l).toPath :=
  decreasing_supported_normalizes strand s hs hl

-- Both orientations of a supported crossing normalize onto the same sorting path.
example (strand : Strand) {l m : List Nat} (s : Swap l m)
    (hc : Supported strand s.crossing) (hl : Ordered strand l) :
    Rel strand
      (castPath (sortedWord_swap s).symm
        ((CrossingPaths.single s.crossing).comp (sortingPath m).toPath))
      (sortingPath l).toPath :=
  swap_supported_normalizes strand s hc hl

-- A whole supported occurrence path normalizes onto the sorting path of its source word.
example (strand : Strand) {l m : List Nat} (p : CrossingPaths.Path l m)
    (hp : SupportedPath strand p) (hl : Ordered strand l) :
    Rel strand (castPath (path_sortedWord p).symm (p.comp (sortingPath m).toPath))
      (sortingPath l).toPath :=
  supported_path_normalizes strand p hp hl

-- A supported path cancels against its own reverse.
example (strand : Strand) {l m : List Nat} (p : CrossingPaths.Path l m)
    (hp : SupportedPath strand p) : Rel strand (p.comp p.reverse) (.nil l) :=
  supported_path_inverse strand p hp

-- Two parallel supported paths are related.
example (strand : Strand) {l m : List Nat} (p q : CrossingPaths.Path l m)
    (hp : SupportedPath strand p) (hq : SupportedPath strand q) (hl : Ordered strand l) :
    Rel strand p q :=
  supported_paths_coherent strand p q hp hq hl

-- The sorting path of an ordered word is supported, so coherence applies to it.
example (strand : Strand) (l : List Nat) (hl : Ordered strand l)
    (p : CrossingPaths.Path l (sortedWord l)) (hp : SupportedPath strand p) :
    Rel strand p (sortingPath l).toPath :=
  supported_paths_coherent strand p (sortingPath l).toPath hp
    (sortingPath_supported strand l hl) hl

-- The reverse of a supported path is supported, so cancellation applies there too.
example (strand : Strand) {l m : List Nat} (p : CrossingPaths.Path l m)
    (hp : SupportedPath strand p) :
    Rel strand (p.reverse.comp p.reverse.reverse) (.nil m) :=
  supported_path_inverse strand p.reverse hp.reverse

#check @decreasing_supported_normalizes
#check @swap_supported_normalizes
#check @supported_path_normalizes
#check @supported_path_inverse
#check @supported_paths_coherent

end CategoryTheory.Gurski.Tests.SupportedPathCoherenceImportIntegrity

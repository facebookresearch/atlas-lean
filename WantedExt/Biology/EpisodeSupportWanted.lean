/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Rel
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation

/-! # Episode support of a disease concept -/

@[expose] public section

namespace WantedExt.Biology.EpisodeSupportWanted

/-- For one fixed observation window and vocabulary release, `E` is the finite set of eligible
episodes and `C` the finite set of concepts. The acyclic hierarchy `H` consists of validated
parent-to-child inclusions, and `J` consists of direct positive episode annotations.

The first component of the report for `c` is its episode support: episodes annotated to some
descendant of `c`, including `c` itself via a path of length zero. The second component is the
cardinality of that support, counting each episode once regardless of how many annotations or
paths qualify. `H` relates only elements of `C`, so every hierarchy path stays in `C`.

Sources: Peng, Jiang and Radivojac, "Enumerating consistent sub-graphs of directed acyclic graphs",
§§3.1–3.3, https://pmc.ncbi.nlm.nih.gov/articles/PMC6022688/, for parent-to-child orientation and
inheritance of annotations to ancestors. Here the counted objects are episodes, not consistent
subgraphs. Lehman, Leighton and Meyer, "Mathematics for Computer Science", Fall 2010, §11.8,
https://ocw.mit.edu/courses/6-042j-mathematics-for-computer-science-fall-2010/fd14182dfb1a679eda5cbd38c48c8bb5_MIT6_042JF10_chap11.pdf,
for cardinality of unions of finite sets. -/
public def_wanted episodeSupportAndCount {Episode Concept : Type*}
    (E : Set Episode) (C : Set Concept) (hE : E.Finite) (hC : C.Finite)
    (H : SetRel C C)
    (hH : ∀ c : C, ¬ Relation.TransGen (fun a b : C => (a, b) ∈ H) c c)
    (J : SetRel E C) :
    {report : C → Set E × ℕ // ∀ c : C,
      (report c).1 = {e : E | ∃ d : C, (e, d) ∈ J ∧
        Relation.ReflTransGen (fun a b : C => (a, b) ∈ H) c d} ∧
      (report c).2 = (report c).1.ncard}

end WantedExt.Biology.EpisodeSupportWanted

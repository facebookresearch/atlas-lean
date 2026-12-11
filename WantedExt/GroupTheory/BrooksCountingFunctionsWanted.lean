/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Powerset
public import Mathlib.GroupTheory.FreeGroup.Reduce

@[expose] public section

namespace MathlibExt.GroupTheory.BrooksCountingFunctionsWanted

open Classical in
noncomputable def occurrenceStarts {S : Type*} (w u : FreeGroup S) : Finset ℕ :=
  (Finset.range (u.toWord.length + 1)).filter fun i =>
    i + w.toWord.length ≤ u.toWord.length ∧
      (u.toWord.drop i).take w.toWord.length = w.toWord

noncomputable def bigCount {S : Type*} (w u : FreeGroup S) : ℕ :=
  (occurrenceStarts w u).card

open Classical in
noncomputable def smallCount {S : Type*} (w u : FreeGroup S) : ℕ :=
  ((occurrenceStarts w u).powerset.filter fun (t : Finset ℕ) =>
    (t : Set ℕ).Pairwise fun i j => i + w.toWord.length ≤ j ∨ j + w.toWord.length ≤ i).sup
    Finset.card

/-- **Brooks counting functions.** For a generating set $S$ and a nonidentity element
$w \in F(S)$, use the reduced words `FreeGroup.toWord` to define $C_w(u)$ as the number of
contiguous occurrences of $w$ in $u$, allowing overlaps, and $c_w(u)$ as the maximum number
of pairwise non-overlapping such occurrences. The pair of integer-valued functions
$(H_w,h_w)$ is defined by $H_w(u)=C_w(u)-C_{w^{-1}}(u)$ and
$h_w(u)=c_w(u)-c_{w^{-1}}(u)$ for every $u \in F(S)$. Counts are converted to integers
before subtraction. The inverse word is the reduced word of $w^{-1}$.

Sources: R. Brooks, *Some remarks on bounded cohomology*, Ann. of Math. Stud. 97 (1981),
53–64; D. Calegari, *scl*, MSJ Memoirs 20 (2009), Chapter 2, Section 2.3.2, Definition 2.25;
R. Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs
227 (2017), Chapter 2, Section 2.6, DOI: 10.1090/surv/227. -/
public def_wanted brooksCountingFunctions {S : Type*}
    (w : {w : FreeGroup S // w ≠ 1}) :
    { Hh : (FreeGroup S → ℤ) × (FreeGroup S → ℤ) //
      ∀ u : FreeGroup S,
        Hh.1 u = (bigCount w.1 u : ℤ) - (bigCount w.1⁻¹ u : ℤ) ∧
        Hh.2 u = (smallCount w.1 u : ℤ) - (smallCount w.1⁻¹ u : ℤ) }

end MathlibExt.GroupTheory.BrooksCountingFunctionsWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.PCP
public import Cslib.Foundations.Data.OmegaSequence.Init
public import Mathlib.Algebra.FreeMonoid.Basic

/-!
# The infinite Post correspondence problem

For a pair of morphisms between free monoids on finite alphabets, an infinite solution
is a stream whose every finite prefix has comparable images. The morphisms can erase
letters; comparability does not require either output to grow without bound. We relate
finite solutions in the same morphism model to the list-of-dominoes PCP. The size of an
instance is the cardinality of the domain alphabet, counting one domino for each letter
even if the images coincide.

Ultimate periodicity is not a condition on solutions. For a stream `ω` it is expressed as
`MetaMathlibExt.IsUltimatelyPeriodic ⇑ω`. The form $u v^\omega$ with nonempty $v$ is
characterized by `Cslib.ωSequence.isUltimatelyPeriodic_iff_exists_append`.

## References

* Vesa Halava and Tero Harju, *Undecidability of infinite Post correspondence problem for
  instances of size 9*, RAIRO – Theoretical Informatics and Applications 40(4), 2006,
  pp. 551–557, §1, pp. 551–552.
-/

@[expose] public section

namespace Cslib.Decidability.Post

variable {A B : Type*}

/-- **Infinite solution of a Post correspondence instance.** For morphisms `h` and `g`
of free monoids and a stream `ω` of letters in the domain alphabet, `ω` is a solution when
for each finite prefix of `ω` one image word is a prefix of the other. This includes the
empty prefix and imposes no nonerasing condition. See Halava and Harju, §1, p. 552. -/
def IsInfiniteSolution (h g : FreeMonoid A →* FreeMonoid B) (ω : ωSequence A) : Prop :=
  ∀ n : ℕ,
    let u := FreeMonoid.ofList (ω.take n)
    (h u).toList <+: (g u).toList ∨ (g u).toList <+: (h u).toList

/-- **The infinite Post correspondence problem.** Given morphisms `h, g : A* → B*`
on finite alphabets, the instance has answer yes if it has an infinite solution.
The alphabets may be empty, and erasing letters is allowed. See Halava and Harju, §1,
pp. 551–552. -/
def InfinitePCP [Finite A] [Finite B] (h g : FreeMonoid A →* FreeMonoid B) : Prop :=
  ∃ ω : ωSequence A, IsInfiniteSolution h g ω

/-- **Infinite solutions tested on lists.** A stream solves the instance if and only if
any word agreeing with the stream at each of its positions has comparable images. -/
theorem isInfiniteSolution_iff_forall_prefix (h g : FreeMonoid A →* FreeMonoid B)
    (ω : ωSequence A) :
    IsInfiniteSolution h g ω ↔ ∀ u : List A, (∀ i : Fin u.length, u[i.val] = ω i) →
      (h (FreeMonoid.ofList u)).toList <+: (g (FreeMonoid.ofList u)).toList ∨
      (g (FreeMonoid.ofList u)).toList <+: (h (FreeMonoid.ofList u)).toList := by
  constructor
  · intro hω u hu
    have he : u = ω.take u.length := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simpa using hu ⟨i, hi⟩
    simpa only [← he] using hω u.length
  · intro hω n
    exact hω (ω.take n) (fun i ↦ by simp)

/-- **Infinite PCP by comparable finite images.** On finite alphabets the instance is solvable
exactly when some stream has comparable images for each word that agrees with it throughout
that word's length. -/
theorem infinitePCP_iff_forall_prefix [Finite A] [Finite B]
    (h g : FreeMonoid A →* FreeMonoid B) :
    InfinitePCP h g ↔ ∃ ω : ωSequence A,
      ∀ u : List A, (∀ i : Fin u.length, u[i.val] = ω i) →
        (h (FreeMonoid.ofList u)).toList <+: (g (FreeMonoid.ofList u)).toList ∨
        (g (FreeMonoid.ofList u)).toList <+: (h (FreeMonoid.ofList u)).toList :=
  exists_congr (isInfiniteSolution_iff_forall_prefix h g)

/-- **A common erased letter gives an infinite solution.** Over finite alphabets, if both
morphisms send a letter to the empty word then the instance has an infinite solution. -/
theorem infinitePCP_of_erasing [Finite A] [Finite B] {h g : FreeMonoid A →* FreeMonoid B}
    (a : A) (hh : h (FreeMonoid.of a) = 1) (hg : g (FreeMonoid.of a) = 1) : InfinitePCP h g := by
  -- Use the stream that repeats the erased letter.
  refine (infinitePCP_iff_forall_prefix h g).mpr ⟨ωSequence.const a, ?_⟩
  intro u hu
  have he : h (FreeMonoid.ofList u) = g (FreeMonoid.ofList u) := by
    induction u with
    | nil => simp
    | cons b u ih =>
      have hb : b = a := by simpa using hu ⟨0, by simp⟩
      have htail : ∀ i : Fin u.length, u[i.val] = (ωSequence.const a) i :=
        fun i ↦ by simpa using hu i.succ
      simp [FreeMonoid.ofList_cons, hb, hh, hg, ih htail]
  exact Or.inl (he ▸ List.prefix_rfl)

private def letterDomino (h g : FreeMonoid A →* FreeMonoid B) (a : A) : Domino B :=
  ((h (FreeMonoid.of a)).toList, (g (FreeMonoid.of a)).toList)

private theorem mapped_word (h g : FreeMonoid A →* FreeMonoid B) (u : List A) :
    top (u.map (letterDomino h g)) = (h (FreeMonoid.ofList u)).toList ∧
    bottom (u.map (letterDomino h g)) = (g (FreeMonoid.ofList u)).toList := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp [FreeMonoid.ofList_cons, top_cons, bottom_cons, letterDomino, ih.1, ih.2]

/-- **Finite PCP solutions in the morphism presentation.** Enumerate the finite domain
alphabet by `e`. The list of the resulting dominoes, one per letter, has a PCP solution
exactly when the two morphisms agree on some nonempty word. The enumeration retains both
copies when different letters yield identical dominoes. See Halava and Harju, §1, p. 551. -/
theorem pcp_iff_exists_nonempty_word [Fintype A] (e : Fin (Fintype.card A) ≃ A)
    (h g : FreeMonoid A →* FreeMonoid B) :
    PCP (List.ofFn fun i ↦ ((h (FreeMonoid.of (e i))).toList, (g (FreeMonoid.of (e i))).toList)) ↔
      ∃ u : List A, u ≠ [] ∧ h (FreeMonoid.ofList u) = g (FreeMonoid.ofList u) := by
  change PCP (List.ofFn fun i ↦ letterDomino h g (e i)) ↔ _
  rw [pcp_iff_exists_domino_cons]
  constructor
  · rintro ⟨d, s, hmem, he⟩
    have preimage {s : List (Domino B)}
        (hm : ∀ d ∈ s, d ∈ List.ofFn fun i ↦ letterDomino h g (e i)) :
        ∃ u : List A, u.map (letterDomino h g) = s := by
      induction s with
      | nil => exact ⟨[], rfl⟩
      | cons d s ih =>
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (hm d (by simp))
        obtain ⟨u, hu⟩ := ih fun d' hd' ↦ hm d' (List.mem_cons_of_mem _ hd')
        exact ⟨e i :: u, by simp [hu]⟩
    obtain ⟨u, hu⟩ := preimage hmem
    refine ⟨u, fun hnil ↦ by simp [hnil] at hu, FreeMonoid.ext ?_⟩
    rwa [← (mapped_word h g u).1, ← (mapped_word h g u).2, hu]
  · rintro ⟨u, hu, he⟩
    obtain ⟨a, u, rfl⟩ := List.exists_cons_of_ne_nil hu
    refine ⟨letterDomino h g a, u.map (letterDomino h g), ?_, ?_⟩
    · intro d hd
      rw [← List.map_cons] at hd
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp hd
      exact List.mem_ofFn.mpr ⟨e.symm b, by simp⟩
    · rw [← List.map_cons, (mapped_word h g (a :: u)).1, (mapped_word h g (a :: u)).2, he]

end Cslib.Decidability.Post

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
import Mathlib.Data.Nat.Periodic

/-!
# The infinite Post correspondence problem

For a pair of morphisms between free monoids on finite alphabets, an infinite solution
is a stream whose every finite prefix has comparable images. The morphisms can erase
letters; comparability does not require either output to grow without bound. We relate
finite solutions in the same morphism model to the list-of-dominoes PCP and define
ultimate periodicity separately from solvability.

## References

* Vesa Halava and Tero Harju, *Undecidability of infinite Post correspondence problem for
  instances of size 9*, RAIRO – Theoretical Informatics and Applications 40(4), 2006,
  pp. 551–557, §1, pp. 551–552.
-/

public section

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
on finite alphabets, the instance has answer yes if it has an infinite solution. Its
size is the cardinality of `A`, counting a domino for each letter even if images coincide.
The alphabets may be empty, and erasing letters is allowed. See Halava and Harju, §1,
pp. 551–552. -/
def InfinitePCP [Finite A] [Finite B] (h g : FreeMonoid A →* FreeMonoid B) : Prop :=
  ∃ ω : ωSequence A, IsInfiniteSolution h g ω

/-- **Ultimate periodicity of an infinite word.** A stream `ω` is a finite word `u`
followed by infinitely many copies of a nonempty finite word `v`. The initial word `u`
may be empty. See Halava and Harju, §1, p. 552. -/
def IsUltimatelyPeriodic (ω : ωSequence A) : Prop :=
  ∃ u v : List A, ∃ hv : 0 < v.length,
    u ++ω ⟨fun n ↦ v[n % v.length]'(Nat.mod_lt n hv)⟩ = ω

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
morphisms send a letter to the empty word then the instance has an infinite solution,
obtained by repeating that letter. -/
theorem infinitePCP_of_erasing [Finite A] [Finite B] {h g : FreeMonoid A →* FreeMonoid B}
    (a : A) (hh : h (FreeMonoid.of a) = 1) (hg : g (FreeMonoid.of a) = 1) : InfinitePCP h g := by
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

/-- **Ultimate periodicity by a positive period after an offset.** A stream is ultimately
periodic exactly when some suffix has a positive period. -/
theorem isUltimatelyPeriodic_iff (ω : ωSequence A) :
    IsUltimatelyPeriodic ω ↔ ∃ m p : ℕ, 0 < p ∧ ∀ n, ω (m + (n + p)) = ω (m + n) := by
  constructor
  · rintro ⟨u, v, hv, rfl⟩
    exact ⟨u.length, v.length, hv, fun n ↦ by
      simp only [ωSequence.get_append_right, ωSequence.get_fun, Nat.add_mod_right]⟩
  · rintro ⟨m, p, hp, hω⟩
    have hperiod : Function.Periodic (ω.drop m) p := fun n ↦ by
      simpa only [ωSequence.get_drop] using hω n
    refine ⟨ω.take m, (ω.drop m).take p, by simpa using hp, ?_⟩
    trans ω.take m ++ω ω.drop m
    · congr 1
      apply ωSequence.ext
      intro n
      simpa only [ωSequence.get_fun, ωSequence.take_get, ωSequence.length_take] using
        hperiod.map_mod_nat n
    · exact ωSequence.append_take_drop m ω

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
  constructor
  · rintro ⟨s, hs, hmem, he⟩
    have preimage {s : List (Domino B)}
        (hm : ∀ d ∈ s, d ∈ List.ofFn fun i ↦ letterDomino h g (e i)) :
        ∃ u : List A, u.map (letterDomino h g) = s := by
      induction s with
      | nil => exact ⟨[], rfl⟩
      | cons d s ih =>
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (hm d (by simp))
        obtain ⟨u, hu⟩ := ih fun d' hd' ↦ hm d' (List.mem_cons_of_mem _ hd')
        exact ⟨e i :: u, by simp [hu]⟩
    obtain ⟨u, rfl⟩ := preimage hmem
    refine ⟨u, fun hu ↦ hs (by simp [hu]), FreeMonoid.ext ?_⟩
    rwa [← (mapped_word h g u).1, ← (mapped_word h g u).2]
  · rintro ⟨u, hu, he⟩
    refine ⟨u.map (letterDomino h g), by simpa using hu, ?_, ?_⟩
    · intro d hd
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hd
      exact List.mem_ofFn.mpr ⟨e.symm a, by simp⟩
    · rw [(mapped_word h g u).1, (mapped_word h g u).2, he]

end Cslib.Decidability.Post

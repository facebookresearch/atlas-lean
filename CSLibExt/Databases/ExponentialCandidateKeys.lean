/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.FunctionalDependencies
public import Mathlib.Data.Fintype.Prod

/-! # A family of functional dependencies with exponentially many candidate keys -/

@[expose] public section

namespace Cslib.Databases

private abbrev Attr (n : ℕ) := Fin n × Bool

private def partner {n : ℕ} (a : Attr n) : Attr n := (a.1, !a.2)
private def pairFD {n : ℕ} (a : Attr n) : FD (Attr n) := ⟨{a}, {partner a}⟩

private def pairFDEmbedding (n : ℕ) : Attr n ↪ FD (Attr n) where
  toFun := pairFD
  inj' := by
    intro a b h
    have hl : ({a} : Finset (Attr n)) = {b} := congrArg FD.lhs h
    have ha : a ∈ ({b} : Finset (Attr n)) := by
      rw [← hl]
      exact Finset.mem_singleton.mpr rfl
    exact Finset.mem_singleton.mp ha

private def pairFDs (n : ℕ) : Finset (FD (Attr n)) := Finset.univ.map (pairFDEmbedding n)

private def chosen {n : ℕ} (c : Fin n → Bool) : Finset (Attr n) :=
  Finset.univ.image fun i => (i, c i)

private theorem mem_chosen {n : ℕ} (c : Fin n → Bool) (i : Fin n) (b : Bool) :
    (i, b) ∈ chosen c ↔ b = c i := by
  constructor
  · intro h
    change (i, b) ∈ Finset.univ.image (fun j : Fin n => (j, c j)) at h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    have hi : j = i := congrArg Prod.fst hj
    subst j
    exact (congrArg Prod.snd hj).symm
  · rintro rfl
    change (i, c i) ∈ Finset.univ.image (fun j : Fin n => (j, c j))
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

private theorem chosen_superkey {n : ℕ} (c : Fin n → Bool) :
    IsSuperkey (pairFDs n) (chosen c) := by
  apply isSuperkey_iff_attrClosure.mpr
  apply Finset.eq_univ_of_forall
  rintro ⟨i, b⟩
  have hc : (i, c i) ∈ attrClosure (pairFDs n) (chosen c) :=
    subset_attrClosure _ _ ((mem_chosen c i (c i)).mpr rfl)
  have hb : b = c i ∨ b = !(c i) := by
    cases b <;> cases c i <;> simp
  rcases hb with rfl | hflip
  · exact hc
  · have hfd : pairFD (i, c i) ∈ pairFDs n := by
      change pairFDEmbedding n (i, c i) ∈ Finset.univ.map (pairFDEmbedding n)
      exact Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩
    have hside : (pairFD (i, c i)).lhs ⊆ attrClosure (pairFDs n) (chosen c) := by
      intro a ha
      have he : a = (i, c i) := by simpa [pairFD] using ha
      simpa only [he] using hc
    apply rhs_subset_attrClosure hfd hside
    simp [pairFD, partner, hflip]

private theorem chosen_candidateKey {n : ℕ} (c : Fin n → Bool) :
    IsCandidateKey (pairFDs n) (chosen c) := by
  classical
  apply isCandidateKey_iff.mpr
  refine ⟨chosen_superkey c, ?_⟩
  rintro ⟨i, b⟩ hchosen hkey
  let z : Attr n → Bool := fun _ => false
  let w : Attr n → Bool := fun a => decide (a.1 = i)
  let rel : Set (Attr n → Bool) := {z, w}
  have hflat : ∀ t ∈ rel, ∀ a a' : Attr n, a.1 = a'.1 → t a = t a' := by
    intro t ht a a' he
    change t ∈ ({z, w} : Set (Attr n → Bool)) at ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · rfl
    · simp [w, he]
  have hrel : Satisfies rel (pairFDs n) := by
    intro g hg
    change g ∈ Finset.univ.map (pairFDEmbedding n) at hg
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hg
    intro t ht u hu hagree x hx
    change x ∈ ({partner a} : Finset (Attr n)) at hx
    have he : x = partner a := Finset.mem_singleton.mp hx
    subst x
    calc
      t (partner a) = t a := hflat t ht (partner a) a rfl
      _ = u a := hagree a (by
        change a ∈ ({a} : Finset (Attr n))
        exact Finset.mem_singleton.mpr rfl)
      _ = u (partner a) := hflat u hu a (partner a) rfl
  have hb : b = c i := (mem_chosen c i b).mp hchosen
  have hagree : ∀ a ∈ (chosen c).erase (i, b), z a = w a := by
    rintro ⟨k, v⟩ hk
    have hne : k ≠ i := by
      intro hki
      subst k
      have hv := (mem_chosen c i v).mp (Finset.mem_erase.mp hk).2
      exact (Finset.mem_erase.mp hk).1 (Prod.ext rfl (hv.trans hb.symm))
    simp [z, w, hne]
  have he := hkey.eq_of_agree hrel (t := z) (u := w)
    (by simp [rel]) (by simp [rel]) hagree
  have hbad := congrFun he (i, b)
  simp [z, w] at hbad

/-- For every n, some set of 2n functional dependencies on 2n attributes has at least
2^n candidate keys. Compare Abiteboul, Hull and Vianu, *Foundations of Databases*,
Exercise 11.18, p. 268. -/
theorem exists_exponential_candidate_keys (n : ℕ) :
    ∃ F : Finset (FD (Fin n × Bool)), F.card = 2 * n ∧
      Nonempty ((Fin n → Bool) ↪ {K : Finset (Fin n × Bool) // IsCandidateKey F K}) := by
  refine ⟨pairFDs n, ?_, ⟨⟨fun c => ⟨chosen c, chosen_candidateKey c⟩, ?_⟩⟩⟩
  · simp [pairFDs, Fintype.card_prod, Nat.mul_comm]
  · intro c d h
    funext i
    have hc : (i, c i) ∈ chosen c := (mem_chosen c i (c i)).mpr rfl
    have he : chosen c = chosen d := congrArg Subtype.val h
    rw [he] at hc
    exact (mem_chosen d i (c i)).mp hc

end Cslib.Databases

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.AlgebraicDynamicProgramming
public import CSLibExt.Bioinformatics.RNA.Nussinov
import Mathlib.Data.List.MinMax

/-!
# The Nussinov recursion as algebraic dynamic programming

The Nussinov recursion (`Cslib.Bioinformatics.RNA.Nussinov.nussinov`) is an algebraic dynamic
programming problem (Steffen and Giegerich 2005): over the signature `nil : {ε} → Ans`,
`skip : A × Ans → Ans` and `pair : A × Ans × A × Ans → Ans`, the tree grammar
`s → nil(ε) | skip(base, s) | pair(base, s, base, s)`, whose `pair` needs complementary bases
around at least `m` letters, describes the secondary structures as the recursion decomposes them:
the first base is unpaired, or paired with a later base. Base-pair maximization (`nil = 0`,
`skip(a, x) = x`, `pair(a, x, b, y) = 1 + x + y`, objective the maximum) satisfies Bellman's
principle, and its yield parser is the Nussinov recursion.

## Main results

* `isSolution_nussinov`: base-pair maximization on this grammar solves each instance `w` with the
  Nussinov value `[nussinov pair m w]`.

The source's own grammar `nussinov78` (with `right`, `pair` and `split`) decomposes structures
differently; this grammar follows the recursion of `CSLibExt.Bioinformatics.RNA.Nussinov`.

## References

* P. Steffen and R. Giegerich, *Versatile and declarative dynamic programming using pair
  algebras*, BMC Bioinformatics 6 (2005), 224.
* R. Nussinov, G. Pieczenik, J. R. Griggs and D. J. Kleitman, *Algorithms for loop matchings*,
  SIAM J. Appl. Math. 35 (1978), 68–82.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.RNA.Nussinov

open Cslib.Bioinformatics.ADP

universe u

-- Function symbols of a grammar for the Nussinov recursion.
inductive ADPSym where
  /-- The empty structure. -/
  | nil
  /-- An unpaired first base. -/
  | skip
  /-- A first base paired with a later base. -/
  | pair
  deriving DecidableEq

-- Its signature: `nil : {ε} → Ans`, `skip : A × Ans → Ans`, `pair : A × Ans × A × Ans → Ans`.
abbrev adpSig (B : Type u) : Signature B where
  Sym := ADPSym
  slots
    | .nil => [.term]
    | .skip => [.term, .ans]
    | .pair => [.term, .ans, .term, .ans]

-- The terminal parser of one base.
def single {B : Type u} (y : List B) : Bool := y.length == 1

-- The syntactic predicate of `pair`: complementary bases enclosing at least `m` positions.
def pairGuard {B : Type u} (pair : B → B → Prop) [DecidableRel pair] (m : ℕ) :
    List (List B) → Bool
  | [[a], y, [b], _] => decide (pair a b) && decide (m ≤ y.length)
  | _ => false

-- The grammar `s → nil(ε) | skip(base, s) | pair(base, s, base, s)`, with `pairGuard` on `pair`.
def adpGrammar {B : Type u} (pair : B → B → Prop) [DecidableRel pair] (m : ℕ) :
    TreeGrammar.{u, 0, 0} (adpSig B) where
  V := Unit
  start := ()
  prods _ :=
    [⟨ADPSym.nil, [.term List.isEmpty], fun _ => true, rfl⟩,
     ⟨ADPSym.skip, [.term single, .nt ()], fun _ => true, rfl⟩,
     ⟨ADPSym.pair, [.term single, .nt (), .term single, .nt ()], pairGuard pair m, rfl⟩]

-- Base-pair maximization: `nil = 0`, `skip(a, x) = x`, `pair(a, x, b, y) = 1 + x + y`, maximum.
def bpmax (B : Type u) : EvalAlgebra (adpSig B) ℕ :=
  EvalAlgebra.maximize fun f _ xs =>
    match f, xs with
    | ADPSym.nil, _ => 0
    | ADPSym.skip, [x] => x
    | ADPSym.pair, [x, y] => 1 + x + y
    | _, _ => 0

private theorem mem_nussinov_alternatives {B : Type u} (pair : B → B → Prop) [DecidableRel pair]
    (m n : ℕ) (ih : ∀ u : List B, u.length < n →
      (adpGrammar pair m).solve (bpmax B) n () u = [nussinov pair m u])
    (u : List B) (hu : u.length < n + 1) (b : ℕ) :
    b ∈ ((adpGrammar pair m).prods ()).flatMap (fun p =>
      (TreeGrammar.cuts p.items.length u).flatMap fun ys =>
        if p.guard ys then
          ((adpGrammar pair m).matchArgs ((adpGrammar pair m).solve (bpmax B) n)
            p.items ys).map fun r => (bpmax B).interp p.sym r.1 r.2
        else []) ↔
    (u = [] ∧ b = 0) ∨ (∃ a rest, u = a :: rest ∧ b = nussinov pair m rest) ∨
      (∃ a rest, ∃ k : Fin rest.length, u = a :: rest ∧ m ≤ k.val ∧ pair a rest[k] ∧
        b = 1 + nussinov pair m (rest.take k.val) + nussinov pair m (rest.drop (k.val + 1))) := by
  refine (TreeGrammar.mem_alternatives (adpGrammar pair m) (bpmax B)
    ((adpGrammar pair m).solve (bpmax B) n) () u b).trans ?_
  constructor
  · rintro ⟨p, hp, ys, hl, hf, hg, ws, hw, xs, hxs, rfl⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · obtain ⟨y0, rfl⟩ := List.length_eq_one_iff.mp (hl.trans rfl)
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hf
      subst hf
      simp only [TreeGrammar.termWords] at hw
      by_cases h0 : y0.isEmpty = true
      · simp only [List.isEmpty_iff] at h0
        subst h0
        exact Or.inl ⟨rfl, rfl⟩
      · simp [h0] at hw
    rcases List.mem_cons.mp hp with rfl | hp
    · obtain ⟨y0, y1, rfl⟩ := List.length_eq_two.mp (hl.trans rfl)
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hf
      subst hf
      by_cases h0 : single y0 = true
      · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by simpa [single] using h0)
        simp only [TreeGrammar.termWords, h0, ↓reduceIte, Option.map_some,
          Option.some.injEq] at hw
        subst hw
        have hlen : y1.length < n := by simp at hu; omega
        simp only [TreeGrammar.ntCalls, ih y1 hlen] at hxs
        simp only [cart, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
          List.append_nil, List.mem_singleton] at hxs
        subst hxs
        exact Or.inr (Or.inl ⟨a, y1, rfl, rfl⟩)
      · simp [TreeGrammar.termWords, h0] at hw
    rcases List.mem_cons.mp hp with rfl | hp
    · have hl4 : ys.length = 4 := hl
      obtain ⟨y0, y1, y2, y3, rfl⟩ : ∃ y0 y1 y2 y3, ys = [y0, y1, y2, y3] := by
        rcases ys with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, ys⟩⟩⟩⟩⟩ <;>
          simp only [List.length_cons, List.length_nil] at hl4 <;> try omega
        exact ⟨y0, y1, y2, y3, rfl⟩
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hf
      subst hf
      by_cases h0 : single y0 = true
      · by_cases h2 : single y2 = true
        · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by simpa [single] using h0)
          obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp (by simpa [single] using h2)
          simp only [TreeGrammar.termWords, h0, h2, ↓reduceIte, Option.map_some,
            Option.some.injEq] at hw
          subst hw
          simp only [pairGuard, Bool.and_eq_true, decide_eq_true_eq] at hg
          have hlen1 : y1.length < n := by simp at hu; omega
          have hlen3 : y3.length < n := by simp at hu; omega
          simp only [TreeGrammar.ntCalls, ih y1 hlen1, ih y3 hlen3] at hxs
          simp only [cart, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
            List.append_nil, List.mem_singleton] at hxs
          subst hxs
          refine Or.inr (Or.inr ⟨a, y1 ++ c :: y3, ⟨y1.length, by simp⟩, rfl, hg.2, ?_, ?_⟩)
          · simpa using hg.1
          · simp [bpmax, EvalAlgebra.maximize]
        · simp [TreeGrammar.termWords, h0, h2] at hw
      · simp [TreeGrammar.termWords, h0] at hw
    cases hp
  · rintro (⟨rfl, rfl⟩ | ⟨a, rest, rfl, rfl⟩ | ⟨a, rest, k, rfl, hk, hpk, rfl⟩)
    · exact ⟨_, List.mem_cons_self .., [[]], rfl, rfl, rfl, [[]], rfl, [], by simp [cart,
        TreeGrammar.ntCalls], rfl⟩
    · have hlen : rest.length < n := by simp at hu; omega
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), [[a], rest], rfl, by simp, rfl,
        [[a]], by simp [TreeGrammar.termWords, single], [nussinov pair m rest], ?_, rfl⟩
      simp [TreeGrammar.ntCalls, ih rest hlen, cart]
    · have hk' := k.isLt
      have hlen1 : (rest.take k.val).length < n := by simp at hu ⊢; omega
      have hlen3 : (rest.drop (k.val + 1)).length < n := by simp at hu ⊢; omega
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
        [[a], rest.take k.val, [rest[k]], rest.drop (k.val + 1)], rfl, ?_, ?_,
        [[a], [rest[k]]], by simp [TreeGrammar.termWords, single],
        [nussinov pair m (rest.take k.val), nussinov pair m (rest.drop (k.val + 1))], ?_, ?_⟩
      · simp
      · have hkl : m ≤ (rest.take k.val).length := by simp; omega
        simp only [pairGuard, hpk, hkl, decide_true, Bool.and_self]
      · simp [TreeGrammar.ntCalls, ih _ hlen1, ih _ hlen3, cart]
      · simp [bpmax, EvalAlgebra.maximize]

private theorem solve_nussinov_lt {B : Type u} (pair : B → B → Prop) [DecidableRel pair] (m : ℕ)
    (n : ℕ) : ∀ u : List B, u.length < n →
      (adpGrammar pair m).solve (bpmax B) n () u = [nussinov pair m u] := by
  induction n with
  | zero => intro u hu; omega
  | succ n ih =>
    intro u hu
    have hmem := mem_nussinov_alternatives pair m n ih u hu
    change (List.flatMap _ _).max?.toList = _
    suffices h : (List.flatMap _ _).max? = some (nussinov pair m u) by
      rw [h]
      rfl
    rw [List.max?_eq_some_iff]
    refine ⟨(hmem _).mpr ?_, fun b hb => ?_⟩
    · cases u with
      | nil => exact Or.inl ⟨rfl, by simp [nussinov]⟩
      | cons a rest =>
        rw [nussinov]
        set M := listMax ((List.finRange rest.length).map fun k =>
          if m ≤ k.val ∧ pair a rest[k] then
            1 + nussinov pair m (rest.take k.val) + nussinov pair m (rest.drop (k.val + 1))
          else 0) with hM
        by_cases hle : M ≤ nussinov pair m rest
        · exact Or.inr (Or.inl ⟨a, rest, rfl, by rw [max_eq_left hle]⟩)
        · have hne : ((List.finRange rest.length).map fun k =>
              if m ≤ k.val ∧ pair a rest[k] then
                1 + nussinov pair m (rest.take k.val) + nussinov pair m (rest.drop (k.val + 1))
              else 0) ≠ [] := by
            intro h0
            rw [h0] at hM
            simp only [listMax, List.foldr_nil] at hM
            omega
          have hin : M ∈ ((List.finRange rest.length).map fun k =>
              if m ≤ k.val ∧ pair a rest[k] then
                1 + nussinov pair m (rest.take k.val) + nussinov pair m (rest.drop (k.val + 1))
              else 0) := by
            rw [hM]
            exact List.maximum_mem (List.foldr_max_of_ne_nil hne).symm
          obtain ⟨k, -, hk⟩ := List.mem_map.mp hin
          by_cases hc : m ≤ k.val ∧ pair a rest[k]
          · simp only [hc, and_self, ↓reduceIte] at hk
            refine Or.inr (Or.inr ⟨a, rest, k, rfl, hc.1, hc.2, ?_⟩)
            rw [max_eq_right (by omega), ← hk]
          · simp only [hc, ↓reduceIte] at hk
            omega
    · rcases (hmem b).mp hb with ⟨rfl, rfl⟩ | ⟨a, rest, rfl, rfl⟩ | ⟨a, rest, k, rfl, hk, hp, rfl⟩
      · exact Nat.zero_le _
      · rw [nussinov]
        exact le_max_left _ _
      · rw [nussinov]
        refine le_trans ?_ (le_max_right _ _)
        refine List.le_max_of_le ?_ le_rfl
        exact List.mem_map.mpr ⟨k, List.mem_finRange k, by simp only [hk, hp, and_self, ↓reduceIte]⟩

-- Base-pair maximization on the grammar of the Nussinov recursion computes the recursion.
theorem solve_nussinov {B : Type u} (pair : B → B → Prop) [DecidableRel pair] (m : ℕ)
    (w : List B) :
    (adpGrammar pair m).solve (bpmax B) (w.length + 1) () w = [nussinov pair m w] :=
  solve_nussinov_lt pair m _ w (by omega)

theorem adpGrammar_consuming {B : Type u} (pair : B → B → Prop) [DecidableRel pair]
    (m : ℕ) : (adpGrammar pair m).Consuming := by
  intro v p hp hnt
  rcases List.mem_cons.mp hp with rfl | hp
  · obtain ⟨w, hw⟩ := hnt
    rcases List.mem_cons.mp hw with h | h
    · cases h
    · cases h
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨single, List.mem_cons_self .., rfl⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨single, List.mem_cons_self .., rfl⟩
  cases hp

theorem adpGrammar_disjointProductions {B : Type u} (pair : B → B → Prop) [DecidableRel pair]
    (m : ℕ) : (adpGrammar pair m).DisjointProductions :=
  TreeGrammar.disjointProductions_of_nodup _ fun _ => by simp [adpGrammar]

theorem satisfiesBellman_bpmax (B : Type u) : (bpmax B).SatisfiesBellman := by
  apply EvalAlgebra.satisfiesBellman_maximize
  intro f ws xs ys h
  cases f with
  | nil => exact le_rfl
  | skip =>
    rcases h with _ | ⟨h1, h⟩
    · exact le_rfl
    · rcases h with _ | ⟨h2, h⟩
      · exact h1
      · exact le_rfl
  | pair =>
    rcases h with _ | ⟨h1, h⟩
    · exact le_rfl
    · rcases h with _ | ⟨h2, h⟩
      · exact le_rfl
      · rcases h with _ | ⟨h3, h⟩
        · exact Nat.add_le_add (Nat.add_le_add_left h1 1) h2
        · exact le_rfl

/-- **Base-pair maximization on a grammar for the Nussinov recursion yields the Nussinov value.**
For a decidable complementarity relation `pair` and a minimum hairpin size `m`, take the signature
`nil : {ε} → Ans`, `skip : A × Ans → Ans` and `pair : A × Ans × A × Ans → Ans`; the tree grammar
`s → nil(ε) | skip(base, s) | pair(base, s, base, s)`, in which `ε` accepts the empty word, `base` a
single letter, and `pair` needs complementary bases around a first `s` of at least `m` letters (the
first base is unpaired, or paired with a later base, as in the Nussinov recursion); and base-pair
maximization: `nil = 0`, `skip(a, x) = x`, `pair(a, x, b, y) = 1 + x + y` and the objective
returning the maximum. Then for every word `w`, the list `[nussinov pair m w]` solves the instance
`w`: the Nussinov value is the largest value of a tree of the search space.

Source: P. Steffen and R. Giegerich, *Versatile and declarative dynamic programming using pair
algebras*, BMC Bioinformatics 6 (2005), 224, section "Algebraic dynamic programming by example"
(base-pair maximization by Nussinov's algorithm), where the source uses its grammar `nussinov78`;
this grammar follows the Nussinov recursion instead; proved here. -/
theorem isSolution_nussinov {B : Type u} (pair : B → B → Prop) [DecidableRel pair] (m : ℕ)
    (w : List B) : (adpGrammar pair m).IsSolution (bpmax B) w [nussinov pair m w] := by
  have h := (adpGrammar pair m).isSolution_solve_of_productive
    ((adpGrammar pair m).productive_of_consuming (adpGrammar_consuming pair m))
    (adpGrammar_disjointProductions pair m) (satisfiesBellman_bpmax B) w
  exact solve_nussinov pair m w ▸ h

end Cslib.Bioinformatics.RNA.Nussinov

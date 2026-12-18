/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueries
public import Mathlib.Data.Finset.Prod

/-!
# Direct products of conjunctive-query databases

We pair tuples coordinatewise, keeping their arities, and characterize satisfaction in the
product in terms of satisfaction under the two factor assignments.
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries

/-- For each relation name, return exactly the tuples obtained by pairing equal-length tuples
from that relation in `D` and `E` coordinatewise, using the supplied bijection
`pair : ℕ × ℕ ≃ ℕ`.

Compare Arenas, Barceló, Libkin, Martens and Pieris, *Principles of Databases*
(preliminary version, July 8, 2022), p. 103; the explicit equal-length filter is our
convention for relations stored as raw lists. -/
def dbDirectProduct (pair : (ℕ × ℕ) ≃ ℕ) (D E : DB) : DB := fun r =>
  (((D r).product (E r)).filter fun p => p.1.length = p.2.length).image fun p =>
    List.zipWith (fun x y => pair (x, y)) p.1 p.2

private theorem zipWith_map_assign (pair : (ℕ × ℕ) ≃ ℕ) (σ τ : Assign) (vs : List ℕ) :
    List.zipWith (fun x y => pair (x, y)) (vs.map σ) (vs.map τ) =
      vs.map (fun v => pair (σ v, τ v)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      change pair (σ v, τ v) :: List.zipWith (fun x y => pair (x, y)) (vs.map σ) (vs.map τ) =
        pair (σ v, τ v) :: vs.map (fun w => pair (σ w, τ w))
      exact congrArg (List.cons (pair (σ v, τ v))) ih

private theorem eq_maps_of_zipWith_eq (pair : (ℕ × ℕ) ≃ ℕ) (σ τ : Assign)
    {vs xs ys : List ℕ} (hlen : xs.length = ys.length)
    (hzip : List.zipWith (fun x y => pair (x, y)) xs ys =
      vs.map (fun v => pair (σ v, τ v))) :
    xs = vs.map σ ∧ ys = vs.map τ := by
  induction vs generalizing xs ys with
  | nil =>
      cases xs with
      | nil =>
          cases ys with
          | nil => exact ⟨rfl, rfl⟩
          | cons _ _ => simp at hlen
      | cons x xs =>
          cases ys with
          | nil => simp at hlen
          | cons y ys =>
              change pair (x, y) :: List.zipWith (fun a b => pair (a, b)) xs ys = [] at hzip
              cases hzip
  | cons v vs ih =>
      cases xs with
      | nil => cases ys <;> cases hzip
      | cons x xs =>
          cases ys with
          | nil => cases hzip
          | cons y ys =>
              change pair (x, y) :: List.zipWith (fun a b => pair (a, b)) xs ys =
                pair (σ v, τ v) :: vs.map (fun w => pair (σ w, τ w)) at hzip
              obtain ⟨hhead, htail⟩ := List.cons.inj hzip
              have hpair := pair.injective hhead
              have hx : x = σ v := congrArg Prod.fst hpair
              have hy : y = τ v := congrArg Prod.snd hpair
              obtain ⟨hxs, hys⟩ := ih (Nat.succ.inj hlen) htail
              exact ⟨by rw [List.map_cons, hx, hxs], by rw [List.map_cons, hy, hys]⟩

/-- For a constant-free conjunctive query and a supplied bijection `pair : ℕ × ℕ ≃ ℕ`, its body
holds on the direct product of `D` and `E` under `v ↦ pair (σ v, τ v)` if and only if it
holds on `D` under `σ` and on `E` under `τ`.

Compare Arenas, Barceló, Libkin, Martens and Pieris, *Principles of Databases*
(preliminary version, July 8, 2022), Proposition 13.9, p. 104, for forward Boolean
preservation; the equivalence for these specified assignments is derived here. -/
theorem satisfies_dbDirectProduct_iff (pair : (ℕ × ℕ) ≃ ℕ) (D E : DB)
    (q : CQ) (σ τ : Assign) :
    Satisfies (dbDirectProduct pair D E) q (fun v => pair (σ v, τ v)) ↔
      Satisfies D q σ ∧ Satisfies E q τ := by
  constructor
  · intro h
    have factors (a : ℕ × List ℕ) (ha : a ∈ q.body) :
        a.2.map σ ∈ D a.1 ∧ a.2.map τ ∈ E a.1 := by
      have hmem := h a ha
      unfold dbDirectProduct at hmem
      obtain ⟨p, hp, hpair⟩ := Finset.mem_image.mp hmem
      obtain ⟨hp, hlen⟩ := Finset.mem_filter.mp hp
      obtain ⟨hD, hE⟩ := Finset.mem_product.mp hp
      obtain ⟨hx, hy⟩ := eq_maps_of_zipWith_eq pair σ τ hlen hpair
      exact ⟨hx ▸ hD, hy ▸ hE⟩
    exact ⟨fun a ha => (factors a ha).1, fun a ha => (factors a ha).2⟩
  · rintro ⟨hD, hE⟩ a ha
    unfold dbDirectProduct
    refine Finset.mem_image.mpr ⟨(a.2.map σ, a.2.map τ), ?_, zipWith_map_assign pair σ τ a.2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hD a ha, hE a ha⟩,
      by simp only [List.length_map]⟩

end Cslib.Databases.ConjunctiveQueries

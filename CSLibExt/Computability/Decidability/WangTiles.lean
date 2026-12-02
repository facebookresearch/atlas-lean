/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Dynamics.SymbolicDynamics.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

/-!
# Wang tiles and valid tilings

A Wang tiling is a configuration on `ℤ × ℤ` in the alphabet of tiles from a finite set.
Tiles have fixed orientation, so validity is equality of facing edge colors. Periodicity
requires two independent translation periods. Valid tilings form a subshift over the
finite discrete tile alphabet. Compactness gives a plane tiling from compatible edge
matches on arbitrarily large squares; the square tilings need not agree with one another.

## References

* Jarkko Kari, *Theory of cellular automata: A survey*, Theoretical Computer Science
  334(1–3):3–33 (2005), §2.8, pp. 13–14. https://doi.org/10.1016/j.tcs.2004.11.021
-/

@[expose] public section

namespace Cslib.Decidability

open SymbolicDynamics

/-- **Wang tile.** An oriented unit square with a color from `C` on each of its four named
edges. No rotations or reflections are implicit when a tile is placed.

Source: Kari, *Theory of cellular automata: A survey*, §2.8, p. 13. -/
structure WangTile (C : Type*) where
  /-- The north edge color. -/
  north : C
  /-- The east edge color. -/
  east : C
  /-- The south edge color. -/
  south : C
  /-- The west edge color. -/
  west : C
  deriving DecidableEq

namespace WangTile

variable {C : Type*} {T : Finset (WangTile C)}

/-- **Validity at a point.** A placement from the finite tile set `T` is valid at `p`
if its north, south, east and west edges at `p` match their four facing neighbors.
The second coordinate grows north and the first grows east.

Source: Kari, *Theory of cellular automata: A survey*, §2.8, p. 13. -/
def IsValidAt (t : ℤ × ℤ → T) (p : ℤ × ℤ) : Prop :=
  (t p).1.north = (t (p + (0, 1))).1.south ∧
  (t p).1.south = (t (p + (0, -1))).1.north ∧
  (t p).1.east = (t (p + (1, 0))).1.west ∧
  (t p).1.west = (t (p + (-1, 0))).1.east

/-- **Validity of a tiling.** A placement on the whole integer lattice with tiles
from a finite set is valid when all four matches hold at every point.

Source: Kari, *Theory of cellular automata: A survey*, §2.8, p. 13. -/
def IsValid (t : ℤ × ℤ → T) : Prop := ∀ p, IsValidAt t p

/-- **North and east matches suffice.** Requiring the north and east match at every
point already checks every adjacent pair, so is equivalent to validity. -/
theorem isValid_iff (t : ℤ × ℤ → T) : IsValid t ↔
    (∀ p, (t p).1.north = (t (p + (0, 1))).1.south) ∧
    (∀ p, (t p).1.east = (t (p + (1, 0))).1.west) := by
  refine ⟨fun h => ⟨fun p => (h p).1, fun p => (h p).2.2.1⟩, ?_⟩
  rintro ⟨hn, he⟩ p
  refine ⟨hn p, ?_, he p, ?_⟩
  · have h : (p + (0, -1)) + (0, 1) = p := by simp [add_assoc, Prod.mk_add_mk]
    have hh := (hn (p + (0, -1))).symm
    rw [h] at hh
    exact hh
  · have h : (p + (-1, 0)) + (1, 0) = p := by simp [add_assoc, Prod.mk_add_mk]
    have hh := (he (p + (-1, 0))).symm
    rw [h] at hh
    exact hh

/- The four edge equalities for local validity. -/
theorem isValidAt_iff (t : ℤ × ℤ → T) (p : ℤ × ℤ) : IsValidAt t p ↔
    (t p).1.north = (t (p + (0, 1))).1.south ∧
    (t p).1.south = (t (p + (0, -1))).1.north ∧
    (t p).1.east = (t (p + (1, 0))).1.west ∧
    (t p).1.west = (t (p + (-1, 0))).1.east := Iff.rfl

/-- **Two independent periods.** A placement on the integer lattice is periodic if
it is fixed by translation through two integer vectors with nonzero determinant.
This condition does not require validity.

Source: Kari, *Theory of cellular automata: A survey*, §2.8, pp. 13–14. -/
def IsDoublyPeriodic (t : ℤ × ℤ → T) : Prop :=
  ∃ u v : ℤ × ℤ, u.1 * v.2 - u.2 * v.1 ≠ 0 ∧
    FullShift.shift u t = t ∧ FullShift.shift v t = t

/-- **Pointwise periods.** Double periodicity means that two vectors with nonzero
 determinant preserve the tile at every lattice point. -/
theorem isDoublyPeriodic_iff (t : ℤ × ℤ → T) : IsDoublyPeriodic t ↔
    ∃ u v : ℤ × ℤ, u.1 * v.2 - u.2 * v.1 ≠ 0 ∧
      (∀ p, t (p + u) = t p) ∧ (∀ p, t (p + v) = t p) := by
  simp only [IsDoublyPeriodic, funext_iff, FullShift.shift_apply, add_comm]

/-- **Aperiodic tile set.** A finite tile set is aperiodic if it has some valid plane
tiling but no valid tiling with two independent translation periods. In particular,
a set that cannot tile the plane is not aperiodic.

Source: Kari, *Theory of cellular automata: A survey*, §2.8, p. 14. -/
def IsAperiodic (T : Finset (WangTile C)) : Prop :=
  (∃ t : ℤ × ℤ → T, IsValid t) ∧ ¬∃ t : ℤ × ℤ → T, IsValid t ∧ IsDoublyPeriodic t

/-- **A valid periodic tiling rules out aperiodicity.** A finite tile set that admits
a valid tiling with two independent periods is not aperiodic. -/
theorem not_isAperiodic_of_periodic {t : ℤ × ℤ → T} (hv : IsValid t)
    (hp : IsDoublyPeriodic t) : ¬IsAperiodic T := fun h => h.2 ⟨t, hv, hp⟩

/-- **Northwest determinism.** The north and west colors together determine a tile
among the tiles of `T`.

Source: Kari, *Theory of cellular automata: A survey*, §2.8, p. 14. -/
def IsNWDeterministic (T : Finset (WangTile C)) : Prop :=
  Function.Injective (fun t : T => (t.1.north, t.1.west))

/-- **NW determinism by comparing tiles.** It is equivalent to equality of any two
tiles of `T` when both their north colors and their west colors agree. -/
theorem isNWDeterministic_iff (T : Finset (WangTile C)) : IsNWDeterministic T ↔
    ∀ (s t : T), s.1.north = t.1.north → s.1.west = t.1.west → s = t := by
  refine ⟨fun h s t hn hw => h (Prod.ext hn hw), ?_⟩
  exact fun h _ _ e => h _ _ (congrArg Prod.fst e) (congrArg Prod.snd e)

/-- **Validity on a region.** A placement on a set of lattice points is valid there if
facing edges match for every adjacent pair wholly in the region. It imposes no
conditions on edges facing out of the region. Each pair is checked from its south
or west endpoint. -/
def IsValidOn {R : Set (ℤ × ℤ)} (t : R → T) : Prop :=
  (∀ p q : R, q.1 = p.1 + (0, 1) → (t p).1.north = (t q).1.south) ∧
  (∀ p q : R, q.1 = p.1 + (1, 0) → (t p).1.east = (t q).1.west)

/- Checking all internal north and east edges characterizes regional validity. -/
theorem isValidOn_iff {R : Set (ℤ × ℤ)} (t : R → T) : IsValidOn t ↔
    (∀ p q : R, q.1 = p.1 + (0, 1) → (t p).1.north = (t q).1.south) ∧
    (∀ p q : R, q.1 = p.1 + (1, 0) → (t p).1.east = (t q).1.west) := Iff.rfl

/-- **Restriction of a plane tiling.** Every region cut out of a valid plane tiling
is a valid placement on that region. -/
theorem IsValid.restrict {t : ℤ × ℤ → T} (ht : IsValid t) (R : Set (ℤ × ℤ)) :
    IsValidOn (fun p : R => t p.1) := by
  obtain ⟨hn, he⟩ := (isValid_iff t).mp ht
  exact ⟨fun p q h => by simpa only [h] using hn p.1,
    fun p q h => by simpa only [h] using he p.1⟩

/-- **Centered square.** These lattice points form the square `[-n,n] × [-n,n]`.
The square of radius zero contains the origin. -/
def square (n : ℕ) : Set (ℤ × ℤ) := {p | p.1.natAbs ≤ n ∧ p.2.natAbs ≤ n}

/-- **The center of a square.** The origin belongs even to the square of radius zero. -/
theorem origin_mem_square (n : ℕ) : (0, 0) ∈ square n := by simp [square]

private theorem closed_matches [TopologicalSpace T] [DiscreteTopology T]
    [TopologicalSpace C] [DiscreteTopology C] (p q : ℤ × ℤ) (c d : T → C) :
    IsClosed {t : ℤ × ℤ → T | c (t p) = d (t q)} :=
  isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply p))
    (continuous_of_discreteTopology.comp (continuous_apply q))

private def mismatchedPairs [Inhabited T] (d : ℤ × ℤ) (c₁ c₂ : T → C) :
    Set (FullShift.Pattern T (ℤ × ℤ)) :=
  {P | P.support = {0, d} ∧ c₁ (P.config 0) ≠ c₂ (P.config d)}

private theorem mem_forbidden_mismatchedPairs_iff [Inhabited T] (d : ℤ × ℤ) (c₁ c₂ : T → C)
    (t : ℤ × ℤ → T) : t ∈ FullShift.forbidden (mismatchedPairs d c₁ c₂) ↔
    ∀ p, c₁ (t p) = c₂ (t (p + d)) := by
  constructor
  · intro h p
    by_contra hne
    let P := FullShift.Pattern.fromConfig (FullShift.shift p t) {0, d}
    have hs : P.support = {0, d} := rfl
    have hconfig (q : ℤ × ℤ) (hq : q ∈ ({0, d} : Finset (ℤ × ℤ))) :
        P.config q = t (p + q) := by
      simp only [P, FullShift.Pattern.fromConfig, ite_eq_left hq, FullShift.shift_apply]
    have hP : P ∈ mismatchedPairs d c₁ c₂ := by
      refine ⟨hs, ?_⟩
      simpa only [hconfig 0 (by simp), hconfig d (by simp), add_zero] using hne
    exact h P hP p fun q hq => (hconfig q (hs ▸ hq)).symm
  · intro h P hP p hocc
    obtain ⟨hs, hne⟩ := hP
    have hzero := hocc 0 (by simp [hs])
    have hd := hocc d (by simp [hs])
    exact hne (by rw [← hzero, ← hd, add_zero]; exact h p)

/-- **Wang subshift.** With the tile alphabet given any discrete topology, the valid
tilings form a subshift obtained by forbidding mismatched north and east pairs. If the
tile set is empty, the subshift is empty. -/
@[no_expose]
noncomputable def subshift (T : Finset (WangTile C)) [TopologicalSpace T] [DiscreteTopology T] :
    FullShift.Subshift T (ℤ × ℤ) := by
  classical
  by_cases hT : Nonempty T
  · letI : Inhabited T := ⟨Classical.choice hT⟩
    exact FullShift.Subshift.ofForbidden
      (mismatchedPairs (0, 1) (·.1.north) (·.1.south) ∪
        mismatchedPairs (1, 0) (·.1.east) (·.1.west))
  · exact { carrier := ∅, isClosed := isClosed_empty, mapsTo := fun _ _ ht => ht.elim }

/-- **Membership in the Wang subshift.** Avoiding the forbidden north and east pairs is
 equivalent to validity at every lattice point. -/
theorem mem_subshift_iff [TopologicalSpace T] [DiscreteTopology T] (t : ℤ × ℤ → T) :
    t ∈ (subshift T).carrier ↔ IsValid t := by
  classical
  have hT : Nonempty T := ⟨t 0⟩
  rw [subshift, dite_eq_left hT, isValid_iff]
  let : Inhabited T := ⟨Classical.choice hT⟩
  let N := mismatchedPairs (0, 1) (fun s : T => s.1.north) (·.1.south)
  let E := mismatchedPairs (1, 0) (fun s : T => s.1.east) (·.1.west)
  change t ∈ FullShift.forbidden (N ∪ E) ↔ _
  rw [← mem_forbidden_mismatchedPairs_iff (0, 1) (·.1.north) (·.1.south) t,
    ← mem_forbidden_mismatchedPairs_iff (1, 0) (·.1.east) (·.1.west) t]
  exact ⟨fun h => ⟨fun P hP => h P (Or.inl hP), fun P hP => h P (Or.inr hP)⟩,
    fun ⟨hn, he⟩ P hP => hP.elim (hn P) (he P)⟩

/-- **Compactness criterion for Wang tilings.** A finite tile set admits a valid
plane tiling exactly when it admits valid tilings of arbitrarily large squares.
Centered squares of all radii suffice because these are cofinal among finite regions;
only internal adjacent pairs are checked. The finite-square witnesses need not agree.

Source: Kari, *Theory of cellular automata: A survey*, §2.8, p. 13 (compactness remark). -/
theorem exists_valid_iff_squares (T : Finset (WangTile C)) :
    (∃ t : ℤ × ℤ → T, IsValid t) ↔ ∀ n : ℕ, ∃ t : square n → T, IsValidOn t := by
  refine ⟨fun ⟨t, ht⟩ n => ⟨_, ht.restrict (square n)⟩, ?_⟩
  intro hs
  classical
  let : TopologicalSpace T := ⊥
  let : DiscreteTopology T := ⟨rfl⟩
  let : TopologicalSpace C := ⊥
  let : DiscreteTopology C := ⟨rfl⟩
  let K (n : ℕ) : Set (ℤ × ℤ → T) := {t | IsValidOn (fun p : square n => t p.1)}
  have hcl (n : ℕ) : IsClosed (K n) := by
    simp only [K, IsValidOn, Set.ofPred_and, Set.ofPred_forall]
    exact
      (isClosed_iInter fun (p : square n) => isClosed_iInter fun (q : square n) =>
        isClosed_iInter fun _ => closed_matches p.1 q.1 (·.1.north) (·.1.south)).inter
      (isClosed_iInter fun (p : square n) => isClosed_iInter fun (q : square n) =>
        isClosed_iInter fun _ => closed_matches p.1 q.1 (·.1.east) (·.1.west))
  have hn (n : ℕ) : (K n).Nonempty := by
    obtain ⟨t, ht⟩ := hs n
    have hz := origin_mem_square n
    let extend (p : ℤ × ℤ) := if hp : p ∈ square n then t ⟨p, hp⟩ else t ⟨(0, 0), hz⟩
    refine ⟨extend, ?_⟩
    change IsValidOn (fun p : square n => extend p.1)
    have he (p : square n) : extend p.1 = t p := dite_eq_left p.2
    simpa only [he] using ht
  have hdec (n : ℕ) : K (n + 1) ⊆ K n := by
    intro t ht
    let lift (p : square n) : square (n + 1) :=
      ⟨p.1, p.2.1.trans (Nat.le_succ _), p.2.2.trans (Nat.le_succ _)⟩
    change IsValidOn (fun p : square (n + 1) => t p.1) at ht
    exact ⟨fun p q h => ht.1 (lift p) (lift q) h, fun p q h => ht.2 (lift p) (lift q) h⟩
  obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K hdec hn (hcl 0).isCompact hcl
  have hedge (p q : ℤ × ℤ) :
      (q = p + (0, 1) → (t p).1.north = (t q).1.south) ∧
      (q = p + (1, 0) → (t p).1.east = (t q).1.west) := by
    let n := max (max p.1.natAbs p.2.natAbs) (max q.1.natAbs q.2.natAbs)
    have hp : p ∈ square n :=
      ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _)⟩
    have hq : q ∈ square n :=
      ⟨(le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
    have h : t ∈ K n := Set.mem_iInter.mp ht n
    change IsValidOn (fun p : square n => t p.1) at h
    exact ⟨h.1 ⟨p, hp⟩ ⟨q, hq⟩, h.2 ⟨p, hp⟩ ⟨q, hq⟩⟩
  exact ⟨t, (isValid_iff t).mpr
    ⟨fun p => (hedge p _).1 rfl, fun p => (hedge p _).2 rfl⟩⟩

end WangTile
end Cslib.Decidability

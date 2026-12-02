/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Dynamics.SymbolicDynamics.Basic

/-!
# Cellular automata between subshifts over a group

The finite-memory definition uses `MulSubshift` for closed invariant configuration spaces.
The local rule at `g` reads the restriction of `mulShift g x` to the memory set. In the
left-action convention this is the restriction of `g⁻¹ • x`. The finite-memory arguments
work for arbitrary groups and topological alphabets.

## References

* Tullio Ceccherini-Silberstein and Michel Coornaert, *The Garden of Eden theorem: old and new*,
  [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), §3.1, Definition 3.1,
  equation (3.1), Remark 3.4 and Examples 3.5–3.7.
-/

public section

namespace MathlibExt.Dynamics.SymbolicDynamics

open _root_.SymbolicDynamics.FullShift

variable {G A B : Type*} [Group G] [TopologicalSpace A] [TopologicalSpace B]
  {X : MulSubshift A G} {Y : MulSubshift B G}

/-- **Memory set of a map between subshifts.** For subshifts `X` and `Y` over a group `G`
with topological alphabets `A` and `B`, a finite set `S` is a memory set of `τ : X → Y`
if some total rule `μ : A^S → B` satisfies `τ(x)(g) = μ(s ↦ x(g * s))` for all `x ∈ X`
and `g ∈ G`. In particular, `μ` is defined even on patterns not occurring in `X`.
See Definition 3.1 and equation (3.1) of Ceccherini-Silberstein and Coornaert. -/
def IsMemorySet (τ : X.carrier → Y.carrier) (S : Finset G) : Prop :=
  ∃ μ : (S → A) → B, ∀ (x : X.carrier) (g : G), (τ x).val g = μ (fun s => mulShift g x.val s)

/-- **Cellular automaton between subshifts.** A map `τ` between subshifts over a group with
 topological alphabets is a cellular automaton if it has some finite memory set `S`. The set
`S` and either subshift may be empty. This is Definition 3.1 and equation (3.1) of
Ceccherini-Silberstein and Coornaert, without the countability or finite-alphabet restrictions. -/
def IsCellularAutomaton (τ : X.carrier → Y.carrier) : Prop :=
  ∃ S : Finset G, IsMemorySet τ S

/-- **Build a memory set from a local rule.** A total rule that computes `τ` at each position
from the corresponding translated `S`-pattern makes `S` a memory set of `τ`. -/
theorem isMemorySet_of_localRule {τ : X.carrier → Y.carrier} {S : Finset G}
    (μ : (S → A) → B) (hμ : ∀ x g, (τ x).val g = μ (fun s => mulShift g x.val s)) :
    IsMemorySet τ S :=
  ⟨μ, hμ⟩

/-- **A rule on an indexed neighborhood.** Given positions `u i` in a finite set `S`, a rule
that reads the coordinates `g * u i` at each `g` gives `S` as a memory set. On an additive
lattice (viewed multiplicatively) these are the coordinates `v + u i` of an ordered
neighborhood. -/
theorem isMemorySet_of_indexed_localRule {ι : Type*} {τ : X.carrier → Y.carrier} {S : Finset G}
    (u : ι → S) (μ : (ι → A) → B)
    (hμ : ∀ x g, (τ x).val g = μ (fun i => x.val (g * (u i).val))) : IsMemorySet τ S :=
  isMemorySet_of_localRule (fun q => μ (q ∘ u)) hμ

/-- **A map with finite memory is a cellular automaton.** A witness that `S` is a memory set
of a map between subshifts suffices. -/
theorem IsMemorySet.isCellularAutomaton {τ : X.carrier → Y.carrier} {S : Finset G}
    (h : IsMemorySet τ S) : IsCellularAutomaton τ :=
  ⟨S, h⟩

/-- **Dependence on the translated pattern.** For a memory set `S` of `τ`, inputs agreeing
on `gS` give the same output at `g`. -/
theorem IsMemorySet.eq_of_mem_cylinder {τ : X.carrier → Y.carrier} {S : Finset G}
    (h : IsMemorySet τ S) (x y : X.carrier) (g : G)
    (hy : y.val ∈ cylinder (S.map (Equiv.mulLeft g).toEmbedding) x.val) :
    (τ x).val g = (τ y).val g := by
  obtain ⟨μ, hμ⟩ := h
  rw [hμ x g, hμ y g]
  congr 1
  funext s
  exact (mem_cylinder.mp hy _ (Finset.mem_map.mpr ⟨s, s.property, rfl⟩)).symm

/-- **Enlarge a memory set.** A finite superset `T` of a memory set `S` is again a memory set
of the same map. The rule on `T` first restricts its input pattern to `S`. -/
theorem IsMemorySet.mono {τ : X.carrier → Y.carrier} {S T : Finset G}
    (h : IsMemorySet τ S) (hST : S ⊆ T) : IsMemorySet τ T := by
  obtain ⟨μ, hμ⟩ := h
  exact isMemorySet_of_localRule (fun q => μ (fun s => q ⟨s, hST s.property⟩)) hμ

/-- **Memory can include the identity.** A cellular automaton between subshifts has a finite
memory set containing `1`. -/
theorem IsCellularAutomaton.exists_memorySet_one_mem {τ : X.carrier → Y.carrier}
    (h : IsCellularAutomaton τ) : ∃ S : Finset G, IsMemorySet τ S ∧ 1 ∈ S := by
  classical
  obtain ⟨S, hS⟩ := h
  exact ⟨insert 1 S, hS.mono (Finset.subset_insert _ _), Finset.mem_insert_self ..⟩

/-- **Full-shift extension.** A map of subshifts is a cellular automaton if and only if
it extends to a cellular automaton of the ambient full shifts. The extension maps `X`
into `Y` and agrees there with `τ`; no claim is made about its image outside `X`. -/
theorem isCellularAutomaton_iff_exists_fullShift_extension (τ : X.carrier → Y.carrier) :
    IsCellularAutomaton τ ↔
      ∃ F : (mulFullShift A G).carrier → (mulFullShift B G).carrier,
        IsCellularAutomaton F ∧ ∀ x : X.carrier, (F ⟨x.val, Set.mem_univ _⟩).val = (τ x).val := by
  constructor
  · rintro ⟨S, μ, hμ⟩
    exact ⟨fun x => ⟨fun g => μ (fun s => mulShift g x.val s), Set.mem_univ _⟩,
      ⟨S, μ, fun _ _ => rfl⟩, fun x => funext (fun g => (hμ x g).symm)⟩
  · rintro ⟨F, ⟨S, μ, hμ⟩, hF⟩
    refine ⟨S, μ, fun x g => ?_⟩
    rw [← hF x]
    exact hμ ⟨x.val, Set.mem_univ _⟩ g

/-- **Memory of the identity.** The identity of any subshift is computed by the singleton
rule that reads the letter at the identity of the group. -/
theorem isMemorySet_id (X : MulSubshift A G) : IsMemorySet (id : X.carrier → X.carrier) {1} :=
  isMemorySet_of_localRule (fun p => p ⟨1, Finset.mem_singleton_self _⟩) (by simp)

/-- **Right translation.** For a subshift `X` and a group element `s`, the right translate
`x ↦ (g ↦ x(g * s))` maps `X` onto the subshift whose carrier is its image, with memory
`{s}`. If `s` commutes with every group element, the target subshift is `X` itself and the
translation agrees with `mulShift s`, i.e. the action of `s⁻¹` in the left-action convention. -/
theorem exists_rightTranslation_subshift (X : MulSubshift A G) (s : G) :
    ∃ (Y : MulSubshift A G) (h : Set.MapsTo (fun x g => x (g * s)) X.carrier Y.carrier),
      Set.SurjOn (fun x g => x (g * s)) X.carrier Y.carrier ∧
      IsMemorySet (fun x : X.carrier => (⟨fun g => x.val (g * s), h x.property⟩ : Y.carrier)) {s} ∧
      ((∀ g, Commute s g) → Y = X ∧ ∀ x : G → A, (fun g => x (g * s)) = mulShift s x) := by
  let Y : MulSubshift A G :=
    { carrier := (fun x : G → A => fun g : G => x (g * s⁻¹)) ⁻¹' X.carrier
      isClosed := X.isClosed.preimage (continuous_pi fun g => continuous_apply (g * s⁻¹))
      mapsTo := fun g x hx => by
        change (fun i => mulShift g x (i * s⁻¹)) ∈ X.carrier
        have hm := X.mapsTo g (x := fun i => x (i * s⁻¹)) hx
        change (fun i => x ((g * i) * s⁻¹)) ∈ X.carrier at hm
        simpa only [mulShift_apply, mul_assoc] using hm }
  have h : Set.MapsTo (fun x g => x (g * s)) X.carrier Y.carrier := by
    intro x hx
    change (fun g => x ((g * s⁻¹) * s)) ∈ X.carrier
    simpa [mul_assoc] using hx
  refine ⟨Y, h, ?_, isMemorySet_of_localRule (fun p => p ⟨s, Finset.mem_singleton_self _⟩)
    (fun _ _ => rfl), ?_⟩
  · intro y hy
    exact ⟨fun g => y (g * s⁻¹), hy, by funext g; simp [mul_assoc]⟩
  · intro hc
    have he (x : G → A) : (fun g => x (g * s)) = mulShift s x := by
      funext g
      rw [mulShift_apply, (hc g).eq]
    refine ⟨?_, he⟩
    have hen (x : G → A) : (fun g => x (g * s⁻¹)) = mulShift s⁻¹ x := by
      funext g
      rw [mulShift_apply, ((hc g).inv_left).eq]
    have hXY : Y.carrier = X.carrier := by
      ext x
      change (fun g => x (g * s⁻¹)) ∈ X.carrier ↔ x ∈ X.carrier
      rw [hen]
      exact ⟨fun hx => by simpa [← mulShift_mul] using X.mapsTo s hx,
        fun hx => X.mapsTo s⁻¹ hx⟩
    clear h
    generalize Y = Z at hXY ⊢
    cases Z
    cases X
    exact (MulSubshift.mk.injEq ..).mpr hXY

end MathlibExt.Dynamics.SymbolicDynamics

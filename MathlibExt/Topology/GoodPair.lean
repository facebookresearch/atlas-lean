/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.UnitInterval

/-!
# Good pairs and collapsing a subspace to a point

A good pair `(X, A)` is a nonempty closed subspace `A` of `X` that is a deformation
retract of some neighbourhood of `A` in `X`. We work with the quotient `X/A` through any
quotient map `q : X → Y` whose fibres are `A` and the singletons of points outside `A`.

The results here are the point-set inputs of the proof that the relative homology of a
good pair is the homology of the quotient pair: the restriction of `q` to a subset that
contains `A` or misses `A` is a quotient map onto its image, `q` maps `X \ A`
homeomorphically onto `Y \ q(A)`, and a deformation retraction of a neighbourhood `V` of
`A` onto `A` descends to a deformation retraction of `q(V)` onto the point `q(A)`.

## Main definitions

* `IsGoodPair`: `(X, A)` is a good pair.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Chapter 0, p. 2;
  §2.1, p. 114 (good pairs); Proposition 2.22, p. 124. Page numbers here are those of that edition.
-/

@[expose] public section

open Set Topology Filter
open scoped unitInterval

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Good pair.** For a topological space $X$ and a subset $A \subseteq X$, the pair
$(X, A)$ is a good pair when $A$ is nonempty, $A$ is closed in $X$, and there is a
neighbourhood $V$ of $A$ in $X$ such that $A$ is a deformation retract of $V$: there is a
homotopy $F \colon V \times [0, 1] \to V$, where $V$ carries the subspace topology, with
$F(v, 0) = v$ and $F(v, 1) \in A$ for every $v \in V$, and $F(a, t) = a$ for every $a \in A$
and $t \in [0, 1]$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, p. 114 (good pairs) and Chapter 0, p. 2 (deformation retractions). -/
def IsGoodPair (A : Set X) : Prop :=
  A.Nonempty ∧ IsClosed A ∧ ∃ V ∈ 𝓝ˢ A, ∃ F : C(V × I, V),
    (∀ v, F (v, 0) = v) ∧ (∀ v, (F (v, 1) : X) ∈ A) ∧
      ∀ v : V, (v : X) ∈ A → ∀ t, F (v, t) = v

namespace Topology.IsQuotientMap

variable {q : X → Y} {A : Set X}

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- **Saturated sets for a collapse of $A$.** Let $q \colon X \to Y$ identify two points
exactly when they are equal or both lie in $A$. If a set $O \subseteq X$ contains $A$ or is
disjoint from $A$, then $q^{-1}(q(O)) = O$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Proposition 2.22, p. 124, for the collapse application. The general
statement here is derived for that application. -/
theorem preimage_image_eq_of_collapse
    (hker : ∀ x y, q x = q y ↔ x = y ∨ (x ∈ A ∧ y ∈ A)) {O : Set X}
    (hO : A ⊆ O ∨ Disjoint O A) : q ⁻¹' (q '' O) = O := by
  ext x
  refine ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
  rintro ⟨o, ho, hox⟩
  rcases (hker o x).1 hox with rfl | ⟨hoA, hxA⟩
  · exact ho
  · rcases hO with hO | hO
    · exact hO hxA
    · exact absurd hoA (Set.disjoint_left.1 hO ho)

/-- **Open saturated sets have open images under a collapse.** Let $q \colon X \to Y$ be a
quotient map identifying two points exactly when they are equal or both lie in $A$. If an
open set $O \subseteq X$ contains $A$ or is disjoint from $A$, then $q(O)$ is open in $Y$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Proposition 2.22, p. 124, for the collapse application. The general
statement here is derived for that application. -/
theorem isOpen_image_of_collapse (hq : IsQuotientMap q)
    (hker : ∀ x y, q x = q y ↔ x = y ∨ (x ∈ A ∧ y ∈ A)) {O : Set X} (hOo : IsOpen O)
    (hO : A ⊆ O ∨ Disjoint O A) : IsOpen (q '' O) := by
  rw [← hq.isCoinducing.isOpen_preimage, preimage_image_eq_of_collapse hker hO]
  exact hOo

/-- **Restricting a collapse to a saturated set.** Let $q \colon X \to Y$ be a quotient map
identifying two points exactly when they are equal or both lie in a closed set $A$. If a set
$S \subseteq X$ contains $A$ or is disjoint from $A$, and $T = q(S)$, then the restriction
$S \to T$ of $q$, with subspace topologies, is a quotient map.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Proposition 2.22, p. 124, for the collapse application. The general
statement here is derived for that application. -/
theorem restrict_of_collapse (hq : IsQuotientMap q)
    (hker : ∀ x y, q x = q y ↔ x = y ∨ (x ∈ A ∧ y ∈ A)) (hA : IsClosed A)
    {S : Set X} {T : Set Y} (hS : A ⊆ S ∨ Disjoint S A) (hST : q '' S = T) :
    IsQuotientMap ((Set.mapsTo_iff_image_subset.2 hST.le).restrict q S T) := by
  set g := (Set.mapsTo_iff_image_subset.2 hST.le).restrict q S T with hg
  have hgval : ∀ s : S, (g s : Y) = q s := fun _ => rfl
  refine ⟨IsCoinducing.of_isOpen_preimage_iff_isOpen fun s => ⟨fun hs => ?_, fun hs =>
    hs.preimage (hq.continuous.restrict _)⟩, ?_⟩
  · obtain ⟨O, hOo, hOs⟩ := isOpen_induced_iff.1 hs
    have hmemO : ∀ x : S, (x : X) ∈ O ↔ g x ∈ s := fun x => by
      change x ∈ Subtype.val ⁻¹' O ↔ x ∈ g ⁻¹' s
      rw [hOs]
    -- Every point of `T` is the image of a point of `S`.
    have hT : ∀ y : T, ∃ x : S, g x = y := by
      rintro ⟨y, hy⟩
      rw [← hST] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨⟨x, hx⟩, rfl⟩
    by_cases hA' : ∃ x : S, (x : X) ∈ A ∧ g x ∈ s
    · obtain ⟨x₀, hx₀A, hx₀s⟩ := hA'
      have hAS : A ⊆ S := by
        rcases hS with hS | hS
        · exact hS
        · exact absurd hx₀A (Set.disjoint_left.1 hS x₀.2)
      have hAO : A ⊆ O := by
        intro a ha
        have hga : g ⟨a, hAS ha⟩ = g x₀ := Subtype.ext ((hker a x₀).2 (Or.inr ⟨ha, hx₀A⟩))
        exact (hmemO ⟨a, hAS ha⟩).2 (hga ▸ hx₀s)
      have hEq : s = Subtype.val ⁻¹' (q '' O) := by
        ext y
        obtain ⟨x, rfl⟩ := hT y
        change g x ∈ s ↔ (g x : Y) ∈ q '' O
        rw [hgval, ← hmemO, ← Set.mem_preimage (f := q),
          preimage_image_eq_of_collapse hker (Or.inl hAO)]
      rw [hEq]
      exact (isOpen_image_of_collapse hq hker hOo (Or.inl hAO)).preimage continuous_subtype_val
    · simp only [not_exists, not_and] at hA'
      have hdisj : Disjoint (O \ A) A := Set.disjoint_sdiff_left
      have hEq : s = Subtype.val ⁻¹' (q '' (O \ A)) := by
        ext y
        obtain ⟨x, rfl⟩ := hT y
        change g x ∈ s ↔ (g x : Y) ∈ q '' (O \ A)
        rw [hgval, ← Set.mem_preimage (f := q), preimage_image_eq_of_collapse hker (Or.inr hdisj)]
        constructor
        · intro hx
          exact ⟨(hmemO x).2 hx, fun hxA => hA' x hxA hx⟩
        · intro hx
          exact (hmemO x).1 hx.1
      rw [hEq]
      exact (isOpen_image_of_collapse hq hker (hOo.sdiff hA) (Or.inr hdisj)).preimage
        continuous_subtype_val
  · rintro ⟨y, hy⟩
    rw [← hST] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨⟨x, hx⟩, rfl⟩

/-- **A collapse is a homeomorphism away from the collapsed set.** Let $q \colon X \to Y$ be
a quotient map identifying two points exactly when they are equal or both lie in a closed
set $A$. If $S \subseteq X$ is disjoint from $A$ and $T = q(S)$, then the restriction
$S \to T$ of $q$, with subspace topologies, is a homeomorphism.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Proposition 2.22, p. 124, for the collapse application. The general
statement here is derived for that application. -/
theorem isHomeomorph_restrict_of_collapse (hq : IsQuotientMap q)
    (hker : ∀ x y, q x = q y ↔ x = y ∨ (x ∈ A ∧ y ∈ A)) (hA : IsClosed A)
    {S : Set X} {T : Set Y} (hS : Disjoint S A) (hST : q '' S = T) :
    IsHomeomorph ((Set.mapsTo_iff_image_subset.2 hST.le).restrict q S T) := by
  refine isHomeomorph_iff_isQuotientMap_injective.2
    ⟨restrict_of_collapse hq hker hA (Or.inr hS) hST, ?_⟩
  intro x y hxy
  have hxy' : q x = q y := congrArg Subtype.val hxy
  rcases (hker x y).1 hxy' with h | ⟨hx, _⟩
  · exact Subtype.ext h
  · exact absurd hx (Set.disjoint_left.1 hS x.2)

/-- **A homotopy fixing the collapsed subspace descends to the quotient.** Let $q:X\to Y$ be a
quotient map identifying $x,x'$ precisely when $x=x'$ or both belong to a closed subset $A$.
Let $A\subseteq V\subseteq X$ and let $F:V\times[0,1]\to V$ be continuous with $F(a,t)=a$ for
all $a\in A$ and $t\in[0,1]$. Then there is a continuous $G:q(V)\times[0,1]\to q(V)$ satisfying
$G(q(v),t)=q(F(v,t))$ for every $v\in V$ and $t\in[0,1]$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Proposition 2.22, p. 124, for the collapse application. The general
statement here is derived for that application. -/
theorem exists_homotopy_descend_of_collapse (hq : IsQuotientMap q)
    (hker : ∀ x y, q x = q y ↔ x = y ∨ (x ∈ A ∧ y ∈ A)) (hA : IsClosed A)
    {V : Set X} (hAV : A ⊆ V) (F : C(V × I, V))
    (hFA : ∀ v : V, (v : X) ∈ A → ∀ t, F (v, t) = v) :
    ∃ G : C((q '' V) × I, q '' V),
      ∀ (v : V) (t : I), (G (⟨q v, Set.mem_image_of_mem q v.2⟩, t) : Y) = q (F (v, t)) := by
  set g := (Set.mapsTo_iff_image_subset.2 (le_refl (q '' V))).restrict q V (q '' V) with hg
  have hgq : IsQuotientMap g := restrict_of_collapse hq hker hA (Or.inl hAV) rfl
  have hgval : ∀ v : V, (g v : Y) = q v := fun _ => rfl
  -- `g ∘ F` is constant on the fibres of `g` in the first variable.
  have hfac : ∀ (v w : V) (t : I), g v = g w → g (F (v, t)) = g (F (w, t)) := by
    intro v w t hvw
    have h' : q v = q w := congrArg Subtype.val hvw
    rcases (hker v w).1 h' with h | ⟨hv, hw⟩
    · rw [Subtype.ext h]
    · rw [hFA v hv t, hFA w hw t]
      exact hvw
  let sec : q '' V → V := Function.surjInv hgq.surjective
  have hsec : ∀ y, g (sec y) = y := Function.surjInv_eq hgq.surjective
  let G : (q '' V) × I → q '' V := fun p => g (F (sec p.1, p.2))
  have hGg : ∀ (v : V) (t : I), G (g v, t) = g (F (v, t)) := fun v t =>
    hfac _ _ t (hsec (g v))
  have hGcont : Continuous G := by
    refine hgq.continuous_lift_prod_left ?_
    have : (fun p : V × I => G (g p.1, p.2)) = fun p => g (F p) := by
      funext p
      exact hGg p.1 p.2
    rw [this]
    exact hgq.continuous.comp F.continuous
  exact ⟨⟨G, hGcont⟩, fun v t => by
    change (G (g v, t) : Y) = q (F (v, t))
    rw [hGg]
    rfl⟩

end Topology.IsQuotientMap

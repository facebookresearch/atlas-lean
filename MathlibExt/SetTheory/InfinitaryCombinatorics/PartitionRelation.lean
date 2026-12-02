/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Ordinal.Basic
public import MathlibExt.Combinatorics.AlephOmegaPartitionSumErdosProblem1219

/-!
# Partition relations for cardinals

The exponent is a cardinal, and the target cardinality of the homogeneous set can depend on
its colour. The ground type may be replaced by any type of the same cardinality.

## References

* J. Donald Monk, *Notes on Set Theory*, July 22, 2024, Chapter 20 (p. 312, before Theorem 20.12)
  and Chapter 24 (p. 449, before Theorem 24.7).
* Peter Koepke, *Set Theory*, 2018/19, §23, Definitions 183 and 187 (the related ordinal version).
-/

@[expose] public section

open Cardinal Set

namespace MetaMathlibExt

universe u

/-- **Partition relation for cardinals.** Let $\kappa$ be the ground cardinal, $\sigma$ the
exponent, $\rho \ne 0$ the number of colours, and $\lambda_a$ the target for colour $a<\rho$,
with $1\leq\sigma\leq\lambda_a\leq\kappa$ for each $a$. The arrow holds when every colouring
of the $\sigma$-element subsets of $\kappa$ has a subset $H$ of cardinality $\lambda_a$ all of
whose $\sigma$-element subsets have colour $a$, for some $a<\rho$. All cardinal parameters are
in the same universe; in particular the exponent need not be finite. The predicate is false
for inadmissible parameters. On admissible parameters the negative arrow is its negation.
A constant target function gives the equal-target arrow; for two colours the function assigns
one target to each of the two indices. See J. Donald Monk, *Notes on Set Theory*, pp. 312 and 449
(before Theorems 20.12 and 24.7). -/
def PartitionRelation (κ σ ρ : Cardinal.{u}) (targets : ρ.ord.ToType → Cardinal.{u}) : Prop :=
  ρ ≠ 0 ∧ (∀ a, 1 ≤ σ ∧ σ ≤ targets a ∧ targets a ≤ κ) ∧
    ∀ c : {s : Set κ.ord.ToType // #s = σ} → ρ.ord.ToType,
      ∃ (a : ρ.ord.ToType) (H : Set κ.ord.ToType), #H = targets a ∧
        ∀ s : {s : Set κ.ord.ToType // #s = σ}, s.val ⊆ H → c s = a

private theorem transport_coloring {X Y C D : Type u} {σ : Cardinal.{u}}
    (e : X ≃ Y) (d : C ≃ D) (targets : D → Cardinal.{u})
    (h : ∀ c : {s : Set Y // #s = σ} → D,
      ∃ (a : D) (H : Set Y), #H = targets a ∧
        ∀ s : {s : Set Y // #s = σ}, s.val ⊆ H → c s = a)
    (c : {s : Set X // #s = σ} → C) :
    ∃ (a : C) (H : Set X), #H = targets (d a) ∧
      ∀ s : {s : Set X // #s = σ}, s.val ⊆ H → c s = a := by
  obtain ⟨a, H, hH, hmono⟩ := h fun s ↦
    d (c ⟨e ⁻¹' s.val, (mk_preimage_equiv e _).trans s.property⟩)
  refine ⟨d.symm a, e ⁻¹' H, by simpa [mk_preimage_equiv] using hH, ?_⟩
  intro s hs
  have hs' : e '' s.val ⊆ H := image_subset_iff.mpr hs
  have hsub : e ⁻¹' (e '' s.val) = s.val := preimage_image_eq _ e.injective
  have hh := hmono ⟨e '' s.val, (mk_image_eq e.injective).trans s.property⟩ hs'
  exact d.injective ((congrArg (fun t : {s : Set X // #s = σ} ↦ d (c t))
    (Subtype.ext hsub)).symm.trans (hh.trans (d.apply_symm_apply a).symm))

/-- **Partition arrows can use any ground type of the given cardinality.** If $|X|=\kappa$,
any type of colours identified by `d` with the ordinals below $\rho$ may be used to colour the
$\sigma$-element subsets of $X$. The homogeneous set for colour `a` then has cardinality
`targets (d a)`. The same nonzero-colour and size bounds apply. In particular an identification
with `Fin 2` in the other direction gives the two targets indexed by `0` and `1`. -/
theorem partitionRelation_iff_forall_coloring {κ σ ρ : Cardinal.{u}}
    {targets : ρ.ord.ToType → Cardinal.{u}} {X C : Type u} (hX : #X = κ)
    (d : C ≃ ρ.ord.ToType) :
    PartitionRelation κ σ ρ targets ↔
      ρ ≠ 0 ∧ (∀ a : C, 1 ≤ σ ∧ σ ≤ targets (d a) ∧ targets (d a) ≤ κ) ∧
        ∀ c : {s : Set X // #s = σ} → C,
          ∃ (a : C) (H : Set X), #H = targets (d a) ∧
            ∀ s : {s : Set X // #s = σ}, s.val ⊆ H → c s = a := by
  obtain ⟨e⟩ : Nonempty (X ≃ κ.ord.ToType) := Cardinal.eq.mp (by simpa using hX)
  constructor
  · rintro ⟨hρ, hsize, h⟩
    exact ⟨hρ, fun a ↦ hsize (d a), transport_coloring e d targets h⟩
  · rintro ⟨hρ, hsize, h⟩
    refine ⟨hρ, fun a ↦ ?_, ?_⟩
    · simpa using hsize (d.symm a)
    · simpa using transport_coloring e.symm d.symm (fun a ↦ targets (d a)) h

private theorem mk_pair_of_ne {X : Type u} {x y : X} (hne : x ≠ y) :
    #({x, y} : Set X) = 2 := by
  rw [mk_insert (by simpa using hne), mk_singleton, one_add_one_eq_two]

private theorem exists_eq_pair {X : Type u} {s : Set X} (hs : #s = 2) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ s = {x, y} := by
  obtain ⟨x, y, hne, hxy⟩ := mk_eq_two_iff.mp hs
  refine ⟨x.val, x.property, y.val, y.property, fun h ↦ hne (Subtype.ext h), ?_⟩
  ext z
  constructor
  · intro hz
    have hmem : (⟨z, hz⟩ : s) ∈ ({x, y} : Set s) := by simp [hxy]
    rcases mem_insert_iff.mp hmem with hx | hy
    · exact mem_insert_iff.mpr (Or.inl (congrArg Subtype.val hx))
    · exact mem_insert_of_mem _ <|
        Set.mem_singleton_iff.mpr (congrArg Subtype.val (mem_singleton_iff.mp hy))
  · intro hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact x.property
    · exact y.property

open MathlibExt.Combinatorics.AlephOmegaPartitionSumErdosProblem1219Wanted in
/-- **The two-colour arrow for pairs is the symmetric pair relation.** For cardinals
$\kappa,\mu$ in universe zero with $2\leq\mu\leq\kappa$, the arrow of exponent two with two
colours and common target $\mu$ is equivalent to `ArrowsPairs κ μ`. Only pairs with distinct
endpoints affect the relation. -/
theorem partitionRelation_two_two_iff_arrowsPairs {κ μ : Cardinal.{0}}
    (hμ : 2 ≤ μ) (hκ : μ ≤ κ) :
    PartitionRelation κ 2 2 (fun _ ↦ μ) ↔ ArrowsPairs κ μ := by
  classical
  obtain ⟨d⟩ : Nonempty (Bool ≃ (2 : Cardinal.{0}).ord.ToType) :=
    Cardinal.eq.mp (by simp)
  have hsize : (1 : Cardinal.{0}) ≤ 2 ∧ 2 ≤ μ ∧ μ ≤ κ :=
    ⟨one_le_two, hμ, hκ⟩
  constructor
  · intro h X hX c hsymm
    let a₁ (s : {s : Set X // #s = 2}) := (exists_eq_pair s.property).choose
    let a₂ (s : {s : Set X // #s = 2}) := (exists_eq_pair s.property).choose_spec.2.choose
    obtain ⟨a, H, hH, hm⟩ := (partitionRelation_iff_forall_coloring hX d).mp h |>.2.2
      (fun s ↦ c (a₁ s) (a₂ s))
    refine ⟨H, hH, a, fun x hx y hy hne ↦ ?_⟩
    let s : {s : Set X // #s = 2} := ⟨{x, y}, mk_pair_of_ne hne⟩
    have hcol := hm s (by simpa [s, insert_subset_iff] using And.intro hx hy)
    have hx' : a₁ s ∈ ({x, y} : Set X) := (exists_eq_pair s.property).choose_spec.1
    have hy' : a₂ s ∈ ({x, y} : Set X) := (exists_eq_pair s.property).choose_spec.2.choose_spec.1
    have hne' : a₁ s ≠ a₂ s := (exists_eq_pair s.property).choose_spec.2.choose_spec.2.1
    simp only [mem_insert_iff, mem_singleton_iff] at hx' hy'
    rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy'
    · exact (hne' (hx'.trans hy'.symm)).elim
    · simpa only [hx', hy'] using hcol
    · simpa only [hx', hy', hsymm y x] using hcol
    · exact (hne' (hx'.trans hy'.symm)).elim
  · intro h
    apply (partitionRelation_iff_forall_coloring (X := κ.ord.ToType) (by simp) d).mpr
    refine ⟨by simp, fun _ ↦ hsize, fun c ↦ ?_⟩
    let col (x y : κ.ord.ToType) : Bool :=
      if hxy : x ≠ y then c ⟨{x, y}, mk_pair_of_ne hxy⟩ else false
    have hcol (x y : κ.ord.ToType) : col x y = col y x := by
      by_cases hxy : x = y
      · subst y; rfl
      · have hyx : y ≠ x := Ne.symm hxy
        simp only [col, dite_eq_left hxy, dite_eq_left hyx]
        exact congrArg c (Subtype.ext (Set.pair_comm x y))
    obtain ⟨H, hH, a, ha⟩ := h _ (by simp) col hcol
    refine ⟨a, H, hH, fun s hs ↦ ?_⟩
    obtain ⟨x, hx, y, hy, hxy, he⟩ := exists_eq_pair s.property
    have hc := ha x (hs hx) y (hs hy) hxy
    rw [show s = ⟨{x, y}, mk_pair_of_ne hxy⟩ from Subtype.ext he]
    simpa only [col, dite_eq_left hxy] using hc

end MetaMathlibExt

end

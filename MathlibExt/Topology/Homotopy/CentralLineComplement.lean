/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.FinitePlanePunctures
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Data.Finset.Preimage
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Real three-space minus a finite family of concurrent lines -/

noncomputable section
open Set Function Topology Metric Module FundamentalGroup NormedSpace
open scoped LinearAlgebra.Projectivization
namespace CentralLineComplement

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The complement of a finite real central line arrangement.**
A point belongs to this subset of a real inner product space precisely when it does not
belong to any of the one-dimensional linear subspaces in the given finite set. The empty
family has the whole space as its complement.

Source: Derived from the space in the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 4, p. 53. -/
@[expose] public def outside (L : Finset (ℙ ℝ E)) : Set E := {x | ∀ l ∈ L, x ∉ l.submodule}

private def pole (l : ℙ ℝ E) : sphere (0 : E) 1 :=
  ⟨normalize l.rep, mem_sphere_zero_iff_norm.mpr (norm_normalize l.rep_ne_zero)⟩

private lemma pole_mem (l : ℙ ℝ E) : (pole l).val ∈ l.submodule := by
  rw [l.submodule_eq]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

private lemma antipodes (l : ℙ ℝ E) (v : sphere (0 : E) 1) :
    v.val ∈ l.submodule ↔ v = pole l ∨ v = -pole l := by
  constructor
  · intro h
    have line := eq_span_singleton_of_mem_of_finrank_eq_one l.finrank_submodule
      (pole_mem l) (ne_zero_of_mem_unit_sphere _)
    rw [line] at h; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    have norm := congrArg norm hc
    rw [norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs] at norm
    rcases (abs_eq zero_le_one).mp norm with e | e <;> subst c
    · left; exact Subtype.ext (by simpa using hc.symm)
    · right; exact Subtype.ext (by simpa using hc.symm)
  · rintro (rfl | rfl); exacts [pole_mem l, l.submodule.neg_mem (pole_mem l)]

private def pair (l : ℙ ℝ E) : Finset (sphere (0 : E) 1) := by
  classical exact {pole l, -pole l}

public def directions (L : Finset (ℙ ℝ E)) : Finset (sphere (0 : E) 1) := by
  classical exact L.biUnion pair

public theorem mem_directions (L : Finset (ℙ ℝ E)) (v : sphere (0 : E) 1) :
    v ∈ directions L ↔ ∃ l ∈ L, v.val ∈ l.submodule := by
  classical simp [directions, pair, antipodes]

/-- **Each distinct central real line deletes two distinct directions.**
The unit directions removed from the sphere are precisely the antipodal pairs on the
unoriented lines. No direction can belong to two different lines, so the count is twice
the number of lines, with no general-position hypothesis.

Source: Derived in solving the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 4, p. 53. -/
public theorem card_directions (L : Finset (ℙ ℝ E)) : (directions L).card = 2 * L.card := by
  classical
  have disj : (L : Set (ℙ ℝ E)).PairwiseDisjoint pair := by
    intro l hl k hk h; apply Finset.disjoint_left.mpr; intro v hv hw
    have mem (a : ℙ ℝ E) (m : v ∈ pair a) := (antipodes a v).mpr (by simpa [pair] using m)
    apply h; apply Projectivization.submodule_injective
    exact (eq_span_singleton_of_mem_of_finrank_eq_one l.finrank_submodule (mem l hv)
      (ne_zero_of_mem_unit_sphere v)).trans
      (eq_span_singleton_of_mem_of_finrank_eq_one k.finrank_submodule (mem k hw)
        (ne_zero_of_mem_unit_sphere v)).symm
  rw [directions, Finset.card_biUnion disj]; simp [pair, ne_neg_of_mem_unit_sphere ℝ, Nat.mul_comm]

private lemma nonzero {L : Finset (ℙ ℝ E)} (hL : L.Nonempty) {x : E} (hx : x ∈ outside L) :
    x ≠ 0 := fun he ↦ hL.elim fun l hl ↦ hx l hl (he ▸ l.submodule.zero_mem)

/-- **Radial coordinates split off a positive radius from a central line complement.**
For a nonempty finite family of real lines the complement is homeomorphic to the sphere
minus their unit directions, times the positive half-line. The two coordinates of a
point are its unit direction and its Euclidean norm.

Source: Derived for the computation posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 4, p. 53. -/
public def radial (L : Finset (ℙ ℝ E)) (hL : L.Nonempty) :
    outside L ≃ₜ ↥((↑(directions L) : Set (sphere (0 : E) 1))ᶜ) × Ioi (0 : ℝ) := by
  let e := homeomorphUnitSphereProd E
  let embed (x : outside L) : ({0}ᶜ : Set E) := ⟨x.val, nonzero hL x.2⟩
  have non (x : outside L) : (e (embed x)).1 ∉ directions L := by
    intro h; obtain ⟨l, hl, hm⟩ := (mem_directions L _).mp h
    apply x.2 l hl
    apply (l.submodule.smul_mem_iff (inv_ne_zero (norm_ne_zero_iff.mpr (nonzero hL x.2)))).mp
    simpa only [e, homeomorphUnitSphereProd_apply_fst_coe, embed] using hm
  refine ⟨⟨fun x ↦ (⟨(e (embed x)).1, non x⟩, (e (embed x)).2),
    fun z ↦ ⟨(e.symm (z.1.val, z.2)).val, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro l hl hm
    have h := (l.submodule.smul_mem_iff z.2.2.out.ne').mp hm
    exact z.1.2 ((mem_directions L _).mpr ⟨l, hl, h⟩)
  · intro x; exact Subtype.ext
      (congrArg (fun v : ({0}ᶜ : Set E) ↦ v.val) (e.symm_apply_apply (embed x)))
  · intro z; have h := e.apply_symm_apply (z.1.val, z.2)
    apply Prod.ext
    · exact Subtype.ext (congrArg (fun t : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ t.1) h)
    · exact congrArg (fun t : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ t.2) h
  · have ce : Continuous embed := continuous_subtype_val.subtype_mk _
    exact ((e.continuous.comp ce).fst.subtype_mk _).prodMk (e.continuous.comp ce).snd
  · exact (continuous_subtype_val.comp (e.symm.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))).subtype_mk _

public theorem radial_coordinates (L : Finset (ℙ ℝ E)) (hL : L.Nonempty) (x : outside L) :
    (radial L hL x).1.val.val = ‖x.val‖⁻¹ • x.val ∧ (radial L hL x).2.val = ‖x.val‖ :=
  ⟨homeomorphUnitSphereProd_apply_fst_coe E _, homeomorphUnitSphereProd_apply_snd_coe E _⟩

private def chartPlane (dim : finrank ℝ E = 3)
    (p : sphere (0 : E) 1) : ℂ ≃ₜ ({p}ᶜ : Set (sphere (0 : E) 1)) := by
  have : Fact (finrank ℝ E = 2+1) := ⟨dim⟩
  let s := stereographic' 2 p
  let flat : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
      (by simp [Complex.finrank_real_complex])).some
  exact flat.symm.toHomeomorph.trans (((Homeomorph.Set.univ _).symm.trans
    (Homeomorph.setCongr (stereographic'_target p).symm)).trans
    (s.symm.toHomeomorphSourceTarget.trans (Homeomorph.setCongr (stereographic'_source p))))

/-- **A sphere with finitely many punctures is a plane with one fewer puncture.**
Let a nonempty finite set of points be deleted from the unit sphere in a three-dimensional
real inner product space. Its complement is homeomorphic to a complex plane with exactly
one fewer point deleted, including when the planar set is empty.

Source: Derived for the computation posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 4, p. 53. -/
public theorem sphere_chart (dim : finrank ℝ E = 3)
    (S : Finset (sphere (0 : E) 1)) (hS : S.Nonempty) : ∃ T : Finset ℂ,
    T.card = S.card - 1 ∧ Nonempty (↥((S : Set (sphere (0 : E) 1))ᶜ) ≃ₜ ↥((T : Set ℂ)ᶜ)) := by
  classical
  obtain ⟨p, hp⟩ := hS
  let e := chartPlane dim p
  let f (z : ℂ) := (e z).val
  have emb : IsEmbedding f := IsEmbedding.subtypeVal.comp e.isEmbedding
  have hr : range f = {p}ᶜ := by
    exact (e.surjective.range_comp Subtype.val).trans Subtype.range_coe
  let T := S.preimage f emb.injective.injOn
  have card : T.card = S.card - 1 := by
    rw [Finset.card_preimage]; convert Finset.card_erase_of_mem hp using 1
    congr 1; rw [← Finset.filter_ne']; exact Finset.filter_congr fun z _ ↦ Set.ext_iff.mp hr z
  have sub : (S : Set (sphere (0 : E) 1))ᶜ ⊆ range f := by
    rw [hr]; rintro z hz rfl; exact hz hp
  have eq : (T : Set ℂ)ᶜ = f ⁻¹' (S : Set (sphere (0 : E) 1))ᶜ := by ext; simp [T]
  let c := (Homeomorph.setCongr eq).trans (emb.homeomorphOfSubsetRange sub)
  exact ⟨T, card, ⟨c.symm⟩⟩

/-- **Deleting a nonempty finite set from the two-sphere gives a free fundamental group.**
At every surviving basepoint of the unit sphere of a three-dimensional real inner product
space, the free rank is one less than the number of deleted points.

Source: Derived for the computation posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 4, p. 53. -/
public theorem sphere_group (dim : finrank ℝ E = 3)
    (S : Finset (sphere (0 : E) 1)) (hS : S.Nonempty) (b : ↥((S : Set (sphere (0 : E) 1))ᶜ)) :
    Nonempty (FundamentalGroup _ b ≃* FreeGroup (Fin (S.card - 1))) := by
  obtain ⟨T, card, ⟨c⟩⟩ := sphere_chart dim S hS
  obtain ⟨v⟩ := FinitePlanePunctures.fundamental_group T (c b)
  exact ⟨(mulEquivOfHomeomorphAt c b _ rfl).trans
    (v.trans (FreeGroup.freeGroupCongr (finCongr card)))⟩

/-- **For $n>0$ distinct central lines in real three-space, the complement has free rank $2n-1$.**
For $n>0$ distinct unoriented lines through zero in real three-space, the fundamental
group of their complement at any basepoint is isomorphic to the free group on $2n-1$
generators. With no lines the complement is all of space and the group is trivial.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 4, p. 53; the empty-family case is derived here. -/
public theorem fundamental_group (dim : finrank ℝ E = 3)
    (L : Finset (ℙ ℝ E)) (b : outside L) :
    Nonempty (FundamentalGroup _ b ≃* FreeGroup (Fin (2 * L.card - 1))) := by
  classical
  rcases L.eq_empty_or_nonempty with rfl | hL
  · have eq : outside (∅ : Finset (ℙ ℝ E)) = univ := by ext; simp [outside]
    have e := (Homeomorph.setCongr eq).trans (Homeomorph.Set.univ E)
    have : ContractibleSpace (outside (∅ : Finset (ℙ ℝ E))) := e.contractibleSpace
    change Nonempty (FundamentalGroup _ b ≃* FreeGroup (Fin 0))
    let := uniqueOfSubsingleton (1 : FundamentalGroup _ b)
    let := uniqueOfSubsingleton (1 : FreeGroup (Fin 0)); exact ⟨MulEquiv.ofUnique⟩
  · have : ContractibleSpace (Ioi (0 : ℝ)) :=
      (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, zero_lt_one⟩
    let drop := (ContinuousMap.HomotopyEquiv.refl
        ↥((↑(directions L) : Set (sphere (0 : E) 1))ᶜ)).prodCongr
      (ContractibleSpace.hequiv_unit (Ioi (0 : ℝ))).some
    let e := (radial L hL).toHomotopyEquiv.trans
      (drop.trans (Homeomorph.prodUnique _ Unit).toHomotopyEquiv)
    have hd : (directions L).Nonempty := by
      rw [← Finset.card_pos, card_directions]; exact Nat.mul_pos (by decide) hL.card_pos
    obtain ⟨g⟩ := sphere_group dim (directions L) hd (e b)
    exact ⟨(mulEquivOfHomotopyEquivAt e b _ rfl).trans
      (g.trans (FreeGroup.freeGroupCongr (finCongr (congrArg (· - 1) (card_directions L)))))⟩

/-- **A finite central line complement in real three-space is path-connected.**
Any two points outside the union of finitely many lines through the origin can be joined
by a path avoiding all the lines; the complement is nonempty, including for the empty
arrangement.

Source: Derived for the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 4, p. 53. -/
public theorem path_connected (dim : finrank ℝ E = 3)
    (L : Finset (ℙ ℝ E)) : PathConnectedSpace (outside L) := by
  classical
  rcases L.eq_empty_or_nonempty with rfl | hL
  · have eq : outside (∅ : Finset (ℙ ℝ E)) = univ := by ext; simp [outside]
    exact ((Homeomorph.setCongr eq).trans (Homeomorph.Set.univ E)).symm.pathConnectedSpace
  · have hd : (directions L).Nonempty := by
      rw [← Finset.card_pos, card_directions]; exact Nat.mul_pos (by decide) hL.card_pos
    obtain ⟨T, _, ⟨e⟩⟩ := sphere_chart dim (directions L) hd
    have := isPathConnected_iff_pathConnectedSpace.mp
      (Set.Countable.isPathConnected_compl_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; norm_num) T.finite_toSet.countable)
    have := e.symm.pathConnectedSpace
    have : ContractibleSpace (Ioi (0 : ℝ)) :=
      (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, zero_lt_one⟩
    exact (radial L hL).symm.pathConnectedSpace

end CentralLineComplement
end

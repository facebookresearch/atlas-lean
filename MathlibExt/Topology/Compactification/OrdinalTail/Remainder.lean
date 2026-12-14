/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactification.OrdinalTail.Extension
public import MathlibExt.Topology.Compactification.OrdinalTail.Ladder
import Mathlib.Tactic

/-!
# Escaping sections inside a Stone–Čech endpoint fiber
-/

public noncomputable section

open Set Function Filter Ordinal Order Topology Cardinal
open scoped Topology Cardinal Ordinal
namespace Topology.OrdinalTail

universe u v w
variable {o : Ordinal.{u}}

private lemma free_closure {p : StoneCech ℕ} (free : p ∉ range stoneCechUnit) {A : Set ℕ}
    (fin : Aᶜ.Finite) : p ∈ closure (stoneCechUnit '' A) := by
  have un : range (stoneCechUnit : ℕ → StoneCech ℕ) = stoneCechUnit '' A ∪ stoneCechUnit '' Aᶜ := by
    rw [← image_union, union_compl_self, image_univ]
  have mem := denseRange_stoneCechUnit p
  rw [un, closure_union, (fin.image _).isClosed.closure_eq] at mem
  exact mem.elim id (fun h => False.elim (free (image_subset_range _ _ h)))

lemma free_value {Y : Type*} [TopologicalSpace Y] [T2Space Y] (F : C(StoneCech ℕ, Y)) {v : Y}
    (lim : Tendsto (fun n => F (stoneCechUnit n)) atTop (𝓝 v)) (p : StoneCech ℕ)
    (free : p ∉ range stoneCechUnit) : F p = v := by
  by_contra ne; obtain ⟨U, V, oU, oV, inU, inV, dis⟩ := t2_separation ne
  let A := {n : ℕ | F (stoneCechUnit n) ∈ V}
  have hA : A ∈ (cofinite : Filter ℕ) := Nat.cofinite_eq_atTop.symm ▸ lim (oV.mem_nhds inV)
  have near := mem_closure_image F.continuous.continuousAt (free_closure free (mem_cofinite.mp hA))
  have sub : F '' (stoneCechUnit '' A) ⊆ Uᶜ := by
    rintro _ ⟨_, ⟨n, h, rfl⟩, rfl⟩; exact fun hu => Set.disjoint_left.mp dis hu h
  exact (oU.isClosed_compl.closure_subset_iff.mpr sub near) inU

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]

/-- **A marked copy of the Stone–Čech remainder of the naturals lies over each terminal point.**
At an endpoint of countably infinite cofinality, fix $k\in K$ in a compact Hausdorff parameter
space. The Stone–Čech compactification of the naturals embeds as a closed subspace of
$\beta([0, \lambda)\times K)$, taking its natural-number marks to a strictly increasing cofinal
ordinal ladder at $k$. Within this copy the inverse image of $(\lambda, k)$ is exactly the
complement of the natural-number marks; no claim is made about the rest of that fiber.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19′2x, 19.Kx, printed p. 102, for context on compactifications only.
The ordinal statement here is derived. -/
theorem fiber_copy (cnt : o.cof = ℵ₀) (k : K) : ∃ s : ℕ → Iio o,
    ∃ E : C(StoneCech ℕ, StoneCech (Iio o × K)), StrictMono s ∧ IsCofinal (range s) ∧
    IsClosedEmbedding E ∧ (∀ n, E (stoneCechUnit n) = stoneCechUnit (s n, k)) ∧
    ∀ p, comparison o K (E p) = (tip o, k) ↔ p ∉ range stoneCechUnit := by
  obtain ⟨s, r, m, c, read⟩ := clopen_ladder cnt
  let j (n : ℕ) := stoneCechUnit (s n, k)
  have cj : Continuous j := continuous_of_discreteTopology
  let E : C(StoneCech ℕ, StoneCech (Iio o × K)) :=
    ⟨stoneCechExtend cj, continuous_stoneCechExtend cj⟩
  let u : C(Iio o × K, StoneCech ℕ) :=
    ⟨_, continuous_stoneCechUnit.comp (r.continuous.comp continuous_fst)⟩
  let R := stoneCechExtend u.continuous
  have marks (n) : E (stoneCechUnit n) = j n := stoneCechExtend_stoneCechUnit cj n
  have undo : R ∘ E = id := stoneCech_hom_ext
    ((continuous_stoneCechExtend u.continuous).comp E.continuous) continuous_id (by
      funext n; change R (E (stoneCechUnit n)) = stoneCechUnit n
      rw [marks]; change stoneCechExtend u.continuous (stoneCechUnit (s n, k)) = stoneCechUnit n
      rw [stoneCechExtend_stoneCechUnit]; exact congrArg stoneCechUnit (read n))
  have inj : Injective E := (show LeftInverse R E from congrFun undo).injective
  refine ⟨s, E, m, c, E.continuous.isClosedEmbedding inj, marks, ?_⟩
  intro p; constructor
  · rintro e ⟨n, rfl⟩; rw [marks] at e; change comparison o K (stoneCechUnit (s n, k)) = _ at e
    rw [cmp_unit] at e; exact (s n).property.ne (congrArg (fun z : Iic o × K => z.1.val) e)
  · intro free; let F : C(StoneCech ℕ, Iic o × K) := ⟨_, cmp_cont.comp E.continuous⟩
    change F p = (tip o, k)
    refine free_value F ?_ p free
    have lim : IsSuccLimit o := one_lt_cof_iff.mp (cnt ▸ one_lt_aleph0)
    have h := ((approach lim).comp (ladder_tendsto m.monotone c)).prodMk_nhds
      (tendsto_const_nhds (x := k))
    exact h.congr fun n => ((congrArg (comparison o K) (marks n)).trans (cmp_unit (s n, k))).symm

/-- **Each terminal fiber at countable cofinality contains a closed natural-number remainder.**
For compact Hausdorff $K$, countably infinite cofinality, and any $k\in K$, the remainder
$\beta\mathbb N\setminus\mathbb N$ embeds as a closed subspace of the actual comparison fiber
over $(\lambda,k)$.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19′2x, 19.Kx, printed p. 102, for context on compactifications only.
The ordinal statement here is derived. -/
theorem remainder_embedding (cnt : o.cof = ℵ₀) (k : K) :
    ∃ j : {p : StoneCech ℕ // p ∉ range stoneCechUnit} →
      {z : StoneCech (Iio o × K) // comparison o K z = (tip o,k)}, IsClosedEmbedding j := by
  obtain ⟨_,E,_,_,emb,_,test⟩ := fiber_copy cnt k
  let J : {p : StoneCech ℕ // p ∉ range stoneCechUnit} →
      {z : StoneCech (Iio o × K) // comparison o K z = (tip o,k)} :=
    fun p => ⟨E p.val,(test p.val).mpr p.property⟩
  have e : IsEmbedding J :=
    (emb.isEmbedding.comp (IsEmbedding.subtypeVal (p := fun p : StoneCech ℕ =>
      p ∉ range stoneCechUnit))).codRestrict {z | comparison o K z = (tip o,k)}
        (fun p => (test p.val).mpr p.property)
  refine ⟨J,⟨e,?_⟩⟩
  have eq : range J = Subtype.val ⁻¹' range E := by
    ext z; constructor
    · rintro ⟨p,rfl⟩; exact ⟨p.val,rfl⟩
    · rintro ⟨p,hp⟩; exact ⟨⟨p,(test p).mp (hp ▸ z.property)⟩,Subtype.ext hp⟩
  rw [eq]; exact emb.isClosed_range.preimage continuous_subtype_val

end Topology.OrdinalTail

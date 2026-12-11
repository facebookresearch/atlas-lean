/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.TDA.PersistenceIntervalSubquotient
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Topology.Order.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.Final.Type
import Mathlib.CategoryTheory.Limits.Types.Images
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Evaluation on inverse limits of persistence interval subspaces

The upper limit consists of compatible families in the upper interval subspaces. Its lower
subspace consists of those families that take values in the lower interval subspaces. Evaluation
at any one index of the interval induces a linear equivalence on the quotient. This is an
isomorphism to the quotient in the chosen fibre, not just to a limit of abstractly isomorphic
spaces.

## References

* J. Cochoy and S. Oudot, *Decomposition of exact pfd persistence bimodules*,
  [arXiv:1605.09726v4](https://arxiv.org/pdf/1605.09726v4), §5, pp. 13–14, including Lemmas 5.1
  and 5.2, for limits and evaluation on a block of a pointwise finite-dimensional bimodule.
* F. Chazal, W. Crawley-Boevey and V. de Silva, *The observable structure of persistence
  modules*, [arXiv:1405.5644v1](https://arxiv.org/pdf/1405.5644v1), §3, pp. 8–9 (left separability).
-/

public section

open CategoryTheory Limits Set Filter Function TopologicalSpace

noncomputable section

namespace MathlibExt.Topology.TDA.PersistenceInterval

universe u v

private theorem sections_surj {J : Type v} [LinearOrder J] [(atBot : Filter J).IsCountablyGenerated]
    (P : J ⥤ Type u) (hP : ∀ {i j} (f : i ⟶ j), Surjective (P.map f)) (t : J) :
    Surjective (fun s : P.sections ↦ s.val t) := by
  have : Nonempty J := ⟨t⟩
  obtain ⟨d, hd, hco⟩ := exists_seq_antitone_tendsto_atTop_atBot J
  let q (n : ℕ) := min t (d n)
  have hq : Antitone q := fun _ _ h ↦ min_le_min_left _ (hd h)
  let D : ℕᵒᵖ ⥤ J := { obj := fun n ↦ q n.unop, map := fun f ↦ homOfLE (hq (leOfHom f.unop)) }
  have : D.Initial := D.initial_of_exists_of_isCofiltered (fun j ↦ by
    obtain ⟨n, hn⟩ := (hco.eventually (eventually_le_atBot j)).exists
    exact ⟨Opposite.op n, ⟨homOfLE (le_trans (min_le_right ..) hn)⟩⟩)
    (fun {_ _} _ _ ↦ ⟨_, 𝟙 _, Subsingleton.elim ..⟩)
  intro x
  let f : D.obj (Opposite.op 0) ⟶ t := homOfLE (min_le_left ..)
  obtain ⟨x₀, hx₀⟩ := hP f x
  obtain ⟨a, ha⟩ := Types.surjective_π_app_zero_of_surjective_map
    (Types.limitConeIsLimit (D ⋙ P)) (fun n ↦ hP _) x₀
  obtain ⟨s, hs⟩ := (D.bijective_sectionsPrecomp P).2 a
  have hv : s.val (D.obj (Opposite.op 0)) = x₀ :=
    (congrArg (fun z ↦ z.val (Opposite.op 0)) hs).trans ha
  exact ⟨s, (s.2 f).symm.trans ((congrArg _ hv).trans hx₀)⟩

variable {T : Type v} [LinearOrder T] {k : Type u} [Field k] (V : T ⥤ ModuleCat.{u} k)
  (l u : LowerSet T)

/-- **Upper inverse limit on an interval.** Let $V$ be a persistence module over a linearly
ordered set, and let $I=\ell^+\cap u^-$ be the part between two cuts. The upper inverse limit
$V_I^+$ consists of families $(a_s)_{s\in I}$ with $a_s\in V^+_{Is}$ and
$\rho_{ts}(a_s)=a_t$ whenever $s\le t$ in $I$, where $\rho_{ts}$ is the structure map.
It is a vector subspace of the space of compatible families of vectors in the fibres.

Source: J. Cochoy and S. Oudot, *Decomposition of exact pfd persistence bimodules*,
[§5, p. 13, before Lemma 5.1](https://arxiv.org/pdf/1605.09726v4#page=13),
for the inverse limit of the upper subspaces over a block. Here the indexing set is an
interval in an arbitrary linear order. -/
@[expose] def upperLimit : Submodule k (∀ t : {r : T // r ∉ l ∧ r ∈ u}, V.obj t.val) :=
  ModuleCat.sectionsSubmodule ((Subtype.mono_coe (p := fun r ↦ r ∉ l ∧ r ∈ u)).functor ⋙ V) ⊓
    ⨅ t, (plus V l u t).comap (LinearMap.proj t)

/-- **Lower inverse limit on an interval.** Let $V$ be a persistence module over a linearly
ordered set and $I=\ell^+\cap u^-$ the part between two cuts. Inside the upper inverse limit
$V_I^+$, the subspace $V_I^-$ consists of the compatible families whose entry at every $s\in I$
lies in the lower interval subspace $V^-_{Is}$.

Source: J. Cochoy and S. Oudot, *Decomposition of exact pfd persistence bimodules*,
[§5, pp. 13–14, before Lemmas 5.1 and 5.2](https://arxiv.org/pdf/1605.09726v4#page=13),
for the lower inverse limit over a block and its description inside the upper inverse limit.
Here the compatible families are indexed by a one-parameter interval. -/
@[expose] def lowerLimit : Submodule k (upperLimit V l u) :=
  ⨅ t, (minus V l u t).comap ((LinearMap.proj t).comp (upperLimit V l u).subtype)

/-- **Evaluation of an upper interval section.** For a persistence module $V$ on a linearly
ordered set, take $I=\ell^+\cap u^-$ between two cuts and $t\in I$. The linear projection
$\pi_t:V_I^+\to V^+_{It}$ sends the compatible family $(a_s)_{s\in I}$ to $a_t$.

Source: J. Cochoy and S. Oudot, *Decomposition of exact pfd persistence bimodules*,
[§5, p. 14, before Lemma 5.2](https://arxiv.org/pdf/1605.09726v4#page=14),
for the component projection from the upper limit over a block. Here it is evaluated
on compatible families over an interval. -/
@[expose] def upperEval (t : {r : T // r ∉ l ∧ r ∈ u}) :
    upperLimit V l u →ₗ[k] plus V l u t :=
  ((LinearMap.proj t).comp (upperLimit V l u).subtype).codRestrict _ fun a ↦
    ((Submodule.mem_iInf _).mp a.2.2) t

private abbrev qEval (t : {r : T // r ∉ l ∧ r ∈ u}) :=
  ((minus V l u t).comap (plus V l u t).subtype).mkQ.comp (upperEval V l u t)

variable (hw : ∀ t : {r : T // r ∉ l ∧ r ∈ u},
  (range fun r : Iic t.val ↦ LinearMap.range (V.map (homOfLE r.2)).hom).IsWF)

private def upperSystem : {r : T // r ∉ l ∧ r ∈ u} ⥤ Type u where
  obj t := plus V l u t
  map {s t} f := ↾fun a ↦ ⟨(V.map (homOfLE (show s.val ≤ t.val from leOfHom f))).hom a.val,
    (map_plus V l u s t (leOfHom f) (hw s)).le (Submodule.mem_map_of_mem a.2)⟩
  map_id s := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    change (V.map (𝟙 s.val)).hom a.val = a.val
    simp
  map_comp {s t r} f g := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    change (V.map (homOfLE (show s.val ≤ t.val from leOfHom f) ≫
      homOfLE (show t.val ≤ r.val from leOfHom g))).hom _ = _
    rw [V.map_comp]
    rfl

include hw in
private theorem upperEval_surj [(atBot : Filter ({r : T // r ∉ l ∧ r ∈ u})).IsCountablyGenerated]
    (t : {r : T // r ∉ l ∧ r ∈ u}) :
    Surjective (upperEval V l u t) := by
  intro a
  obtain ⟨s, hs⟩ := sections_surj (upperSystem V l u hw) (fun {i j} f b ↦ by
    have hb := (map_plus V l u i j (leOfHom f) (hw i)).ge b.2
    obtain ⟨c, hc, he⟩ := hb
    exact ⟨⟨c, hc⟩, Subtype.ext he⟩) t a
  refine ⟨⟨fun j ↦ (s.val j).val, ?_, (Submodule.mem_iInf _).mpr (fun j ↦ (s.val j).2)⟩, ?_⟩
  · exact fun {_ _} f ↦ congrArg Subtype.val (s.2 f)
  · exact Subtype.ext (congrArg Subtype.val hs)

private lemma qEval_compat (s t : {r : T // r ∉ l ∧ r ∈ u}) (hst : s ≤ t) (a : upperLimit V l u) :
    gradedEquiv V l u s t hst (hw s) (qEval V l u s a) = qEval V l u t a := by
  apply gradedEquiv_mk
  exact a.2.1 (homOfLE hst)

include hw in
private lemma qEval_ker (t : {r : T // r ∉ l ∧ r ∈ u}) :
    (qEval V l u t).ker = lowerLimit V l u := by
  ext a
  change (Submodule.Quotient.mk (upperEval V l u t a) : Graded V l u t) = 0 ↔ _
  constructor
  · intro ht
    apply (Submodule.mem_iInf _).mpr
    intro s
    have hs : qEval V l u s a = 0 := by
      rcases le_total s t with h | h
      · apply (gradedEquiv V l u s t h (hw s)).injective
        rw [map_zero, qEval_compat]
        exact ht
      · rw [← qEval_compat V l u hw t s h a, show qEval V l u t a = 0 from ht, map_zero]
    exact (Submodule.Quotient.mk_eq_zero ((minus V l u s).comap (plus V l u s).subtype)).mp hs
  · intro h
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((Submodule.mem_iInf _).mp h t)

section Countable

variable [TopologicalSpace T] [OrderTopology T] [SeparableSpace T]

/-- **Countable coinitial subset of an interval.** Let a linearly ordered set have a countable
dense subset in its order topology. For cuts $\ell,u$, the set $I=\ell^+\cap u^-$ contains a
countable subset $A$ such that every $t\in I$ is at least one element of $A$.

Source: F. Chazal, W. Crawley-Boevey and V. de Silva, *The observable structure of
persistence modules*,
[§3, p. 8 and discussion after Theorem 3.2, p. 9](https://arxiv.org/pdf/1405.5644v1#page=8),
for left separability of intervals, the real-line case, and its relationship to a
countable order-topology dense set. The explicit subset for an interval specified by
two cuts, including the empty case, is derived here. -/
theorem exists_countable_coinitial :
    ∃ A : Set {r : T // r ∉ l ∧ r ∈ u}, A.Countable ∧ ∀ t, ∃ s ∈ A, s ≤ t := by
  by_cases hm : ∃ x : {r : T // r ∉ l ∧ r ∈ u}, IsBot x
  · obtain ⟨x, hx⟩ := hm
    exact ⟨{x}, countable_singleton _, fun t ↦ ⟨x, mem_singleton _, hx t⟩⟩
  obtain ⟨S, hSc, hSd⟩ := exists_countable_dense T
  refine ⟨Subtype.val ⁻¹' S, hSc.preimage Subtype.val_injective, fun x ↦ ?_⟩
  have lower (x : {r : T // r ∉ l ∧ r ∈ u}) : ∃ y, y < x := by
    by_contra! hn
    exact hm ⟨x, fun y ↦ hn y⟩
  obtain ⟨y, hy⟩ := lower x
  obtain ⟨z, hz⟩ := lower y
  obtain ⟨w, hSw, hw⟩ := hSd.exists_mem_open (isOpen_Ioo (a := z.val) (b := x.val))
    ⟨y.val, hz, hy⟩
  have wmem : w ∉ l ∧ w ∈ u := ⟨fun h ↦ z.2.1 (l.lower hw.1.le h), u.lower hw.2.le x.2.2⟩
  exact ⟨⟨w, wmem⟩, hSw, hw.2.le⟩

private lemma countablyGenerated :
    (atBot : Filter {r : T // r ∉ l ∧ r ∈ u}).IsCountablyGenerated := by
  obtain ⟨A, hA, hl⟩ := exists_countable_coinitial l u
  rw [atBot_eq_generate_of_forall_exists_le hl]
  exact ⟨_, hA.image _, rfl⟩

/-- **Evaluation isomorphism on interval subquotients.** Let $V$ be a persistence module on a
linearly ordered set with a countable dense subset in its order topology. Put $I=\ell^+\cap u^-$
for two cuts. Suppose at each $s\in I$ the images of incoming structure maps in $V_s$ have no
infinite strictly descending chain. For each $t\in I$, evaluation induces a linear isomorphism
$V_I^+/V_I^-\cong V_{It}^+/V_{It}^-$ from the quotient of the two inverse limits to the
interval subquotient at $t$.

Source: J. Cochoy and S. Oudot, *Decomposition of exact pfd persistence bimodules*,
[§5, Lemma 5.2, p. 14](https://arxiv.org/pdf/1605.09726v4#page=14),
for the evaluation isomorphism on a block of a pointwise finite-dimensional bimodule
satisfying the image and kernel identities (2). The interval result for an arbitrary
separable linear order with the stated incoming-image chain conditions is derived here. -/
def limitGradedEquiv (hw : ∀ t : {r : T // r ∉ l ∧ r ∈ u},
    (range fun r : Iic t.val ↦ LinearMap.range (V.map (homOfLE r.2)).hom).IsWF)
    (t : {r : T // r ∉ l ∧ r ∈ u}) :
    (upperLimit V l u ⧸ lowerLimit V l u) ≃ₗ[k] Graded V l u t := by
  have := countablyGenerated l u
  exact (Submodule.quotEquivOfEq _ _ (qEval_ker V l u hw t).symm).trans
    ((qEval V l u t).quotKerEquivOfSurjective
      (((minus V l u t).comap (plus V l u t).subtype).mkQ_surjective.comp
        (upperEval_surj V l u hw t)))

/-- **Evaluation on a representative of a limit class.** Let $V$ be a persistence module on a
linearly ordered set with a countable dense subset in its order topology, and $I=\ell^+\cap u^-$
the interval between two cuts. Suppose the images of incoming structure maps at each index in
$I$ have no infinite strictly descending chain. If $a$ is a compatible family in the upper
inverse limit and $t\in I$, evaluation sends its class modulo $V_I^-$ to the class of $a_t$
modulo $V^-_{It}$.

Source: J. Cochoy and S. Oudot, *Decomposition of exact pfd persistence bimodules*,
[§5, Lemma 5.2, p. 14](https://arxiv.org/pdf/1605.09726v4#page=14),
for the map induced by the limit projection on a block under pointwise finite
dimensionality and the image and kernel identities (2). The representative formula
under the stated one-parameter hypotheses is derived here. -/
theorem limitGradedEquiv_mk (t : {r : T // r ∉ l ∧ r ∈ u}) (a : upperLimit V l u) :
    limitGradedEquiv V l u hw t (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (upperEval V l u t a) := by
  rfl

end Countable

end MathlibExt.Topology.TDA.PersistenceInterval

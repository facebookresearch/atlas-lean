/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.Algebra.MulAction
import MathlibExt.Topology.Covering.DeckTransformations
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.LinearCombination

/-! # Marking one point of an unordered planar configuration

An ordering is an injective tuple of complex numbers. Quotient by relabeling to get the unordered
space, and mark a point using the incidence subspace of its product with the plane. Forgetting
the marked point is an $n$-sheeted covering. Its loop action is the entire symmetric group, not
its deck group: for $n\geq3$ every deck transformation is the identity. For $n=2$ the second
deck transformation exchanges the two possible marks.

## References

* O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov, *Elementary Topology*
  ([author's copy](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf)),
  §41x, Exercise 41.11x, printed p. 209, asks for a three-fold covering with no nonidentity
  automorphism. The planar configuration-space construction for general $n$ is derived here.
-/

noncomputable section

open Set Function Topology FundamentalGroup

namespace MarkedConfiguration

/-- **Ordered configurations of distinct points of the complex plane.**

An ordered configuration of $n$ points is an injective tuple indexed by the integers from zero to
$n-1$. The space has the subspace topology from the product of $n$ copies of the complex plane.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.11x, printed p. 209, for a three-fold cover without nontrivial automorphisms.
The ordered configuration model used in this solution is derived here. -/
public abbrev Ordered (n : ℕ) := {u : Fin n → ℂ // Injective u}

private def blend {n : ℕ} (z w : Ordered n) (t : ℂ) (i : Fin n) :=
  z.val i + t * (w.val i - z.val i)

private lemma joined {n : ℕ} (z w : Ordered n) : Joined z w := by
  classical
  let bad := {t : ℂ | ¬Injective (blend z w t)}
  let cross (c : Fin n × Fin n) :=
    (z.val c.2 - z.val c.1) / ((w.val c.1 - z.val c.1) - (w.val c.2 - z.val c.2))
  have fin : bad.Finite := (finite_range cross).subset (by
    intro t ht; change ¬Injective (blend z w t) at ht
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp ht
    dsimp [blend] at hij
    have hf : t * ((w.val i - z.val i) - (w.val j - z.val j)) = z.val j - z.val i := by
      linear_combination hij
    have hd : (w.val i - z.val i) - (w.val j - z.val j) ≠ 0 := fun h ↦ hne (z.property (by
      rw [h, mul_zero] at hf; linear_combination hf))
    exact ⟨(i, j), (div_eq_iff hd).mpr hf.symm⟩)
  have h0 : (0 : ℂ) ∈ badᶜ := by
    change ¬¬Injective (blend z w 0); refine not_not_intro (fun _ _ h ↦ z.property ?_)
    simpa [blend] using h
  have h1 : (1 : ℂ) ∈ badᶜ := by
    change ¬¬Injective (blend z w 1); refine not_not_intro (fun _ _ h ↦ w.property ?_)
    simpa [blend] using h
  have hp := Set.Countable.isPathConnected_compl_of_one_lt_rank (E := ℂ)
    (by rw [Complex.rank_real_complex]; norm_num) fin.countable
  let c := (hp.joinedIn _ h0 _ h1).somePath
  have hc (t : unitInterval) : c t ∈ badᶜ := (hp.joinedIn _ h0 _ h1).somePath_mem t
  refine ⟨⟨⟨fun t ↦ ⟨blend z w (c t), not_not.mp (hc t)⟩, Continuous.subtype_mk ?_ _⟩, ?_, ?_⟩⟩
  · apply continuous_pi; intro i; unfold blend; fun_prop
  · apply Subtype.ext; funext i; simp [blend, c]
  · apply Subtype.ext; funext i; simp [blend, c]

private def start (n : ℕ) : Ordered n :=
  ⟨fun i ↦ i.val, fun _ _ h ↦ Fin.ext (Nat.cast_injective (R := ℂ) h)⟩

/-- **The ordered planar configuration space is path-connected.**

Any two ordered tuples of distinct complex numbers of the same finite length can be joined
through ordered tuples without a collision. This includes the empty tuple.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.11x, printed p. 209, for a three-fold cover without nontrivial automorphisms.
The path-connectedness of the planar models is established here. -/
public instance ordered_pathConnected (n : ℕ) : PathConnectedSpace (Ordered n) :=
  ⟨⟨start n⟩, joined⟩

/-- **Permutations act on ordered configurations by inverse relabeling.**

A permutation $g$ of the indices acts on a tuple by putting its old entry at $g^{-1}(i)$ into
slot $i$. In particular this relabeling is a left action, and it preserves distinctness.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.11x, printed p. 209, for a three-fold cover without nontrivial automorphisms.
The action and its convention in this example are specified here. -/
public instance relabel (n : ℕ) : MulAction (Equiv.Perm (Fin n)) (Ordered n) where
  smul s z := ⟨z.val ∘ s.symm, z.property.comp s.symm.injective⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private instance cont (n : ℕ) : ContinuousConstSMul (Equiv.Perm (Fin n)) (Ordered n) :=
  ⟨fun g ↦ by
    change Continuous fun z : Ordered n ↦
      (⟨z.val ∘ g.symm, z.property.comp g.symm.injective⟩ : Ordered n)
    apply Continuous.subtype_mk
    exact continuous_pi fun i ↦ (continuous_apply (g.symm i)).comp continuous_subtype_val⟩
private instance free (n : ℕ) : IsCancelSMul (Equiv.Perm (Fin n)) (Ordered n) where
  right_cancel' a b z h := by
    have he : a.symm = b.symm := Equiv.ext fun i ↦ z.property (show z.val (a.symm i) = _ from
      congrArg (fun u : Ordered n ↦ u.val i) h)
    exact congrArg Equiv.symm he

private lemma openOrd (n : ℕ) : IsOpen {u : Fin n → ℂ | Injective u} := by
  classical
  have eq : {u : Fin n → ℂ | Injective u} = ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {u | u i ≠ u j} := by
    ext u; simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h i j hn hh ↦ hn (h hh), fun h i j hh ↦ by_contra fun hn ↦ h i j hn hh⟩
  rw [eq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_iInter_of_finite fun _ ↦ isOpen_ne_fun (continuous_apply i) (continuous_apply j)
private instance lc (n : ℕ) : LocallyCompactSpace (Ordered n) := (openOrd n).locallyCompactSpace

/-- **The space of unordered planar configurations as an orbit space.**

Quotient the injective complex $n$-tuples by all permutations of their labels and give the orbit
space the quotient topology. It records exactly which $n$ points are present, not an ordering of
them.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.11x, printed p. 209, for a three-fold cover without nontrivial automorphisms.
This configuration-space base is the model used here. -/
public abbrev Base (n : ℕ) := MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (Ordered n)

/-- **Forgetting the ordering of distinct planar points.**

An ordered injective tuple maps to its orbit under permutations of the index set. This identifies
all ways to order the same configuration, not the smaller set of ways of choosing just one
distinguished point.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.11x, printed p. 209, for a three-fold cover without nontrivial automorphisms.
The projection in the planar model is specified here. -/
public abbrev forgetOrder {n : ℕ} : Ordered n → Base n := Quotient.mk _

/-- **Forgetting an entire ordering is a quotient covering by the symmetric group.**

For finite injective configurations in the complex plane the projection from the space of ordered
tuples to unordered configurations is a quotient covering for the relabeling action of the full
symmetric group. This is not the projection that forgets just one mark.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.11x, printed p. 209, for a three-fold cover without nontrivial automorphisms.
The ordered auxiliary cover in this construction is derived here. -/
public theorem orderedCover (n : ℕ) : IsQuotientCoveringMap (@forgetOrder n) (Equiv.Perm (Fin n)) :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- **The underlying set of an unordered complex configuration.**

Each unordered configuration defines a finite set of complex numbers, namely the range of any of
its injective tuple representatives. Changing the ordering does not change this set.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.11x, printed p. 209, for a three-fold cover without nontrivial automorphisms.
The representative-independent set is used here to define a marked configuration. -/
@[expose] public def points {n : ℕ} : Base n → Set ℂ :=
  Quotient.lift (fun z : Ordered n ↦ range z.val) (by
    intro a b h; obtain ⟨g, rfl⟩ := h; exact g.symm.surjective.range_comp _)

/-- **The incidence space of configurations with one point marked.**

A marked configuration consists of an unordered configuration and a complex number belonging to
it. Give this incidence set the subspace topology from the product of the unordered configuration
space and the complex plane.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.11x, printed p. 209, for a three-fold cover without nontrivial automorphisms.
The marked incidence construction is derived here. -/
public abbrev Marked (n : ℕ) := {v : Base n × ℂ // v.2 ∈ points v.1}

/-- **Forgetting which planar point is distinguished.**

Project a pair consisting of an unordered configuration and one of its points onto the underlying
configuration. Only the mark is forgotten.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.11x, printed p. 209, for a three-fold cover without nontrivial automorphisms.
The explicit map realizing the example is derived here. -/
public abbrev forget {n : ℕ} (v : Marked n) : Base n := v.val.1

/-- **Marking the point at a given slot of an ordered configuration.**

An injective complex tuple and a slot specify an unordered configuration together with the
complex number occupying that slot. No other slot of that tuple gives the same marked point.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.11x, printed p. 209, for a three-fold cover without nontrivial automorphisms.
The representative used to describe sheets is specified here. -/
@[expose] public def marked {n : ℕ} (z : Ordered n) (i : Fin n) : Marked n :=
  ⟨(forgetOrder z, z.val i), mem_range_self i⟩

/-- **An ordering labels the sheets of the marked configuration projection.**

Over the unordered configuration of a given tuple, the possible marks are in bijection with the
indices of that tuple. This is a labeling of a single fiber and does not give a global ordering
of all configurations.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.11x, printed p. 209, for a three-fold cover without nontrivial automorphisms.
The fiber bijection for arbitrary tuple length is derived here. -/
public def labels {n : ℕ} (z : Ordered n) : Fin n ≃ (@forget n) ⁻¹' {forgetOrder z} :=
  Equiv.ofBijective (fun i ↦ ⟨marked z i, rfl⟩) ⟨fun _ _ h ↦ z.property
    (congrArg (fun a : (@forget n) ⁻¹' {forgetOrder z} ↦ a.val.val.2) h), by
      rintro ⟨⟨⟨b, y⟩, hy⟩, hb⟩; change b = forgetOrder z at hb; subst b
      obtain ⟨i, hi⟩ := hy; exact ⟨i, Subtype.ext (Subtype.ext (Prod.ext rfl hi))⟩⟩

/-- **The sheet at a given label is the corresponding marked point.**

For a chosen ordered representative of an unordered configuration, the sheet at index $i$ has
mark equal to the actual complex point in slot $i$.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.11x, printed p. 209, for a three-fold cover without nontrivial automorphisms.
The normalization on a representative is derived here. -/
public theorem labels_apply {n : ℕ} (z : Ordered n) (i : Fin n) :
    (labels z i).val = marked z i := by rfl

/-- **A configuration of n distinct planar points gives exactly n possible marks.**

Over every unordered configuration of $n$ distinct complex numbers, there are exactly $n$ marked
configurations. At $n=0$ there is no possible mark: labeling the fiber by the indices of the empty
tuple gives a bijection with the empty set.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.11x, printed p. 209, for a three-fold cover without nontrivial automorphisms.
The sheet count for general finite configurations is derived here. -/
public theorem card_fiber {n : ℕ} (b : Base n) : Nat.card (forget ⁻¹' {b}) = n := by
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective b
  exact (Nat.card_congr (labels z).symm).trans (Nat.card_fin n)

private lemma contFor (n : ℕ) : Continuous (@forget n) := continuous_fst.comp continuous_subtype_val

private lemma chart {n : ℕ} {U : Set (Base n)} (s : C(U, Ordered n))
    (hs : ∀ b, forgetOrder (s b) = b.val) :
    ∃ H : forget ⁻¹' U ≃ₜ U × Fin n, ∀ v, (H v).1.val = forget v.val := by
  classical
  let b (v : forget ⁻¹' U) : U := ⟨forget v.val, v.property⟩
  let y (v : forget ⁻¹' U) := v.val.val.2
  have cb : Continuous b := ((contFor n).comp continuous_subtype_val).subtype_mk _
  have cy : Continuous y := continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  have all (v : forget ⁻¹' U) : ∃ i, (s (b v)).val i = y v := by
    have h : y v ∈ points (b v).val := v.val.property
    rw [← hs (b v)] at h; exact h
  choose idx hi using all
  have hiff (v : forget ⁻¹' U) (i : Fin n) : idx v = i ↔ (s (b v)).val i = y v :=
    ⟨fun h ↦ h ▸ hi v, fun h ↦ (s (b v)).property ((hi v).trans h.symm)⟩
  have ci : Continuous idx := by
    apply continuous_iff_isClosed.mpr; intro V _
    have eq : idx ⁻¹' V = ⋃ i ∈ V, {v | (s (b v)).val i = y v} := by
      ext v; simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, ← hiff]
      exact ⟨fun h ↦ ⟨idx v, h, rfl⟩, by rintro ⟨j, h, rfl⟩; exact h⟩
    rw [eq]; apply V.toFinite.isClosed_biUnion; intro i _
    exact isClosed_eq ((continuous_apply i).comp
      (continuous_subtype_val.comp (s.continuous.comp cb))) cy
  let mk (u : U × Fin n) : (@forget n) ⁻¹' U := ⟨marked (s u.1) u.2, by
    change forgetOrder (s u.1) ∈ U; rw [hs]; exact u.1.property⟩
  have back (u : U × Fin n) : b (mk u) = u.1 := Subtype.ext (hs _)
  have cm : Continuous mk := by
    apply continuous_prod_of_discrete_right.mpr; intro i
    apply Continuous.subtype_mk; apply Continuous.subtype_mk
    exact ((orderedCover n).continuous.comp s.continuous).prodMk
      ((continuous_apply i).comp (continuous_subtype_val.comp s.continuous))
  refine ⟨{ toFun := fun v ↦ (b v, idx v), invFun := mk, left_inv := ?_, right_inv := ?_,
            continuous_toFun := cb.prodMk ci, continuous_invFun := cm }, fun _ ↦ rfl⟩
  · intro v; exact Subtype.ext (Subtype.ext (Prod.ext (hs (b v)) (hi v)))
  · intro u; apply Prod.ext (back u); apply (hiff ..).mpr; rw [back]; rfl

/-- **Forgetting a distinguished point of a planar configuration is a covering.**

The projection forgetting one marked point of an unordered configuration of $n$ distinct points
of the complex plane is an $n$-sheeted covering for $n>0$. The empty incidence space at $n=0$
also satisfies the covering-map convention that permits empty fibers.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.11x, printed p. 209, for a three-fold cover without nontrivial automorphisms.
The finite-configuration covering construction and the empty-fiber case are derived here. -/
public theorem covering (n : ℕ) : IsCoveringMap (@forget n) := by
  intro b
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective b
  obtain ⟨c, hz, hc⟩ := (orderedCover n).isCoveringMap.isLocalHomeomorph z
  let s : C(c.target, Ordered n) := ⟨fun v ↦ c.symm v.val,
    continuousOn_iff_continuous_domRestrict.mp c.continuousOn_symm⟩
  have hs (v : c.target) : forgetOrder (s v) = v.val := by rw [hc]; exact c.right_inv v.property
  obtain ⟨H, hH⟩ := chart s hs
  have he : IsEvenlyCovered forget (forgetOrder z) (Fin n) :=
    ⟨inferInstance, c.target, (congrFun hc z).symm ▸ c.map_source hz, c.open_target,
      c.open_target.preimage (contFor n), H, hH⟩
  exact he.to_isEvenlyCovered_preimage

private lemma markedCont {n : ℕ} (i : Fin n) : Continuous (fun z : Ordered n ↦ marked z i) :=
  ((orderedCover n).continuous.prodMk
    ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _
private lemma markedSurj {n : ℕ} (i : Fin n) : Surjective (fun z : Ordered n ↦ marked z i) := by
  classical
  rintro ⟨⟨b, y⟩, hy⟩; obtain ⟨z, rfl⟩ := Quotient.mk_surjective b
  obtain ⟨j, hj⟩ := hy
  let g := Equiv.swap i j
  refine ⟨g • z, Subtype.ext (Prod.ext (MulAction.orbitRel.Quotient.quotient_smul_eq (g := g)) ?_)⟩
  change z.val (g.symm i) = y; simpa [g] using hj

/-- **The space of planar configurations with one marked point is path-connected.**

For every positive finite number of points, any two marked configurations in the complex plane
can be joined by a path of such configurations. The mark moves with the configuration and never
collides with another point.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.11x, printed p. 209, for a three-fold cover without nontrivial automorphisms.
The connected total spaces of the examples are established here. -/
public theorem marked_pathConnected {n : ℕ} (hn : 0 < n) : PathConnectedSpace (Marked n) :=
  (markedSurj (⟨0, hn⟩ : Fin n)).pathConnectedSpace (markedCont _)

/-- **Lifting a path of configurations follows the marked slot.**

An ordered path of injective tuples projects to a path of unordered configurations. If the
initial mark is the point in slot $i$, forward transport ends at the point in that same slot of
the final tuple. The actual complex number in the slot can change.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.11x, printed p. 209, for a three-fold cover without nontrivial automorphisms.
The transport formula along the specified ordered path is derived here. -/
public theorem transport_path {n : ℕ} {z w : Ordered n} (r : Path z w) (i : Fin n) :
    (covering n).monodromy (.mk (r.map (orderedCover n).continuous)) (labels z i) = labels w i := by
  apply Subtype.ext
  let l := r.map (markedCont i)
  exact ((covering n).monodromy_eq_apply_one (γ := r.map (orderedCover n).continuous)
    (e := labels z i) (Γ := l.toContinuousMap) rfl l.source).trans l.target

private lemma realize {n : ℕ} (z : Ordered n) (g : Equiv.Perm (Fin n)) :
    ∃ γ : FundamentalGroup (Base n) (forgetOrder z),
      ∀ i, (covering n).monodromy γ.asHom (labels z i) = labels z (g i) := by
  let w := g⁻¹ • z
  have hw : forgetOrder w = forgetOrder z := MulAction.orbitRel.Quotient.quotient_smul_eq (g := g⁻¹)
  let r := PathConnectedSpace.somePath z w
  let c := (r.map (orderedCover n).continuous).cast rfl hw.symm
  refine ⟨fromPath (.mk c), fun i ↦ Subtype.ext ?_⟩
  let l := r.map (markedCont i)
  apply ((covering n).monodromy_eq_apply_one (γ := c) (e := labels z i) (Γ := l.toContinuousMap)
    rfl l.source).trans
  exact l.target.trans (Subtype.ext (Prod.ext hw rfl))

/-- **The marked planar configuration cover has full symmetric monodromy.**

At any unordered configuration of $n$ distinct complex numbers, every permutation of the $n$
possible marks is induced by forward transport along a loop of unordered configurations. This is
the loop action on the fiber, not an assertion about deck symmetries.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.11x, printed p. 209, for a three-fold cover without nontrivial automorphisms.
The full symmetric action for arbitrary $n$ is derived here. -/
public theorem monodromy_surjective (n : ℕ) (b : Base n) :
    Surjective ((covering n).monodromyPerm b) := by
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective b
  intro v
  let g : Equiv.Perm (Fin n) := ((labels z).trans v).trans (labels z).symm
  obtain ⟨γ, hγ⟩ := realize z g
  refine ⟨γ, Equiv.ext fun a ↦ ?_⟩
  obtain ⟨i, rfl⟩ := (labels z).surjective a
  exact (hγ i).trans ((labels z).apply_symm_apply _)

private abbrev sheetAct {n : ℕ} {b : Base n} (d : deck (@forget n)) (a : forget ⁻¹' {b}) :
    forget ⁻¹' {b} := ⟨d • a.val, (deck.proj_smul d a.val).trans a.property⟩

/-- **Marking one of at least three distinct planar points gives a trivial deck group.**

For every $n\geq3$, the only self-homeomorphism of the marked planar configuration space that
preserves the underlying unordered configuration is the identity. For $n=3$ this gives a
path-connected three-sheeted cover without nonidentity automorphisms.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.11x, printed p. 209, for a three-fold cover without nontrivial automorphisms.
The uniform rigidity statement for this family is derived here; its three-point case answers the
exercise. -/
public theorem deck_eq_one {n : ℕ} (hn : 2 < n) (d : deck (@forget n)) : d = 1 := by
  classical
  let i : Fin n := ⟨0, by omega⟩
  have := marked_pathConnected (n := n) (by omega)
  let z := start n
  let D (j : Fin n) := (labels z).symm (sheetAct d (labels z j))
  have actD (j : Fin n) : labels z (D j) = sheetAct d (labels z j) := (labels z).apply_symm_apply _
  have comm (g : Equiv.Perm (Fin n)) (j : Fin n) : g (D j) = D (g j) := by
    obtain ⟨γ, h⟩ := realize z g
    apply (labels z).injective
    rw [← h (D j), actD, actD, ← h j]; apply Subtype.ext
    exact (covering n).monodromy_deck_smul d γ.asHom (labels z j)
  have Hd : D i = i := by
    by_contra hne
    obtain ⟨k, hki, hkd⟩ := Fin.exists_ne_and_ne_of_two_lt i (D i) hn
    have h := comm (Equiv.swap (D i) k) i
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm hne) (Ne.symm hki)] at h
    exact hkd h
  have h := (actD i).symm; rw [Hd] at h
  exact (covering n).deck_eq_of_smul_eq (g := d) (g' := 1) (e := (labels z i).val)
    (congrArg Subtype.val h)

private def total {n : ℕ} : Base n → ℂ := Quotient.lift (fun z : Ordered n ↦ ∑ i, z.val i) (by
  intro a b h; obtain ⟨g, rfl⟩ := h; exact Equiv.sum_comp g.symm _)
private lemma contTotal (n : ℕ) : Continuous (@total n) := by
  apply (orderedCover n).toIsQuotientMap.continuous_iff.mpr
  change Continuous fun z : Ordered n ↦ ∑ i, z.val i
  exact continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp continuous_subtype_val
private def flipPoint (a : Marked 2) : Marked 2 := ⟨(forget a, total (forget a) - a.val.2), by
  obtain ⟨z, rfl⟩ := markedSurj (0 : Fin 2) a
  exact ⟨1, by change z.val 1 = (∑ i, z.val i) - z.val 0; rw [Fin.sum_univ_two]; ring⟩⟩
private lemma flipCont : Continuous flipPoint := Continuous.subtype_mk
  ((contFor 2).prodMk (((contTotal 2).comp (contFor 2)).sub
    (continuous_snd.comp continuous_subtype_val))) _

/-- **The two-point configuration cover has a deck involution exchanging the mark.**

For an unordered pair of distinct complex numbers, replace the chosen point by the other point.
This is a continuous deck transformation of the marked cover and is its own inverse.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.11x, printed p. 209, for a three-fold cover without nontrivial automorphisms.
See also 41.Kx, printed p. 209, for the nontrivial automorphism of a two-fold covering. The
explicit involution in this family is derived here. -/
public def swapDeck : deck (@forget 2) :=
  ⟨{ toFun := flipPoint, invFun := flipPoint,
     left_inv := fun _ ↦ Subtype.ext (Prod.ext rfl (sub_sub_cancel ..)),
     right_inv := fun _ ↦ Subtype.ext (Prod.ext rfl (sub_sub_cancel ..)),
     continuous_toFun := flipCont, continuous_invFun := flipCont }, rfl⟩

/-- **The mark exchange on two-point configurations swaps the two slot labels.**

For any ordering of the two complex points and either marked slot, the deck involution replaces
the mark by the point in the opposite slot of the same ordering.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.11x, printed p. 209, for a three-fold cover without nontrivial automorphisms.
See also 41.Kx, printed p. 209, on the two-fold case. The labeled action in this example is
derived here. -/
public theorem swap_at (z : Ordered 2) (i : Fin 2) :
    swapDeck • marked z i = marked z (Equiv.swap 0 1 i) := by
  apply Subtype.ext; apply Prod.ext
  · rfl
  change (∑ j, z.val j) - z.val i = z.val (Equiv.swap 0 1 i)
  rw [Fin.sum_univ_two]; fin_cases i <;> simp

/-- **Exchanging two distinct planar marks is not the identity.**

The map replacing the distinguished point in a two-point configuration by its companion is
different from the identity deck transformation.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.11x, printed p. 209, for a three-fold cover without nontrivial automorphisms.
The general nontrivial automorphism of a two-fold covering is the assertion of 41.Kx on the same
page; this explicit witness is derived here. -/
public theorem swap_ne_one : swapDeck ≠ 1 := by
  intro h; have hh := swap_at (start 2) 0
  rw [h, one_smul, Equiv.swap_apply_left] at hh
  have h01 : (0 : Fin 2) = 1 := (start 2).property (congrArg (fun u : Marked 2 ↦ u.val.2) hh)
  exact (by decide : (0 : Fin 2) ≠ 1) h01

/-- **Identity and mark exchange exhaust the two-point configuration deck group.**

Every deck transformation of the marked two-point planar configuration covering is either the
identity or the involution interchanging the marks. Thus the two-sheet case behaves differently
from all cases with at least three sheets.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.11x, printed p. 209, for a three-fold cover without nontrivial automorphisms.
See also 41.Kx, printed p. 209, for the existence of a nonidentity automorphism in degree two.
Exhaustion by the two specified maps is derived here. -/
public theorem deck_two (d : deck (@forget 2)) : d = 1 ∨ d = swapDeck := by
  have := marked_pathConnected (n := 2) (by decide)
  let z := start 2
  obtain ⟨i, hi⟩ := (labels z).surjective (sheetAct d (labels z 0))
  have hh := congrArg Subtype.val hi.symm
  change d • marked z 0 = marked z i at hh
  fin_cases i
  · exact Or.inl ((covering 2).deck_eq_of_smul_eq (g' := 1) (e := marked z 0) hh)
  · right; apply (covering 2).deck_eq_of_smul_eq (e := marked z 0)
    rw [swap_at, Equiv.swap_apply_left]; exact hh

end MarkedConfiguration

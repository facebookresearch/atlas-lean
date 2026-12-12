/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.CategoryTheory.Limits.Creates

/-! # Finite cyclic diagrams and the subgroups of the rational circle

All colimits here are in abelian groups, without a topology. We use the additive circle of
period one over the rationals as the concrete model of $\mathbb Q/\mathbb Z$.
-/

noncomputable section

open AddSubgroup CategoryTheory Limits

namespace AddCommGrpCat.RationalCircle

private abbrev C := AddCircle (1 : ℚ)
private abbrev gen (n : ℕ) : C := ((1 / n : ℚ) : C)
private abbrev cell (n : ℕ) := zmultiples (gen n)

private lemma order_gen {n : ℕ} (hn : 0 < n) : addOrderOf (gen n) = n :=
  AddCircle.addOrderOf_period_div hn

private lemma order_pos (x : C) : 0 < addOrderOf x := by
  induction x using QuotientAddGroup.induction_on with | _ r =>
    have h := AddCircle.addOrderOf_coe_rat (p := (1 : ℚ)) (q := r)
    simpa using (show 0 < addOrderOf (↑((r : ℚ) * 1) : C) from h.symm ▸ r.pos)

private lemma cell_card {n : ℕ} (hn : 0 < n) : Nat.card (cell n) = n :=
  (Nat.card_zmultiples _).trans (order_gen hn)

private lemma mem_cell {n : ℕ} (hn : 0 < n) (x : C) : x ∈ cell n ↔ addOrderOf x ∣ n := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero]
  constructor
  · rintro ⟨i, rfl⟩
    have h := addOrderOf_nsmul_eq_zero (gen n)
    rw [order_gen hn] at h
    rw [← smul_comm i, h, smul_zero]
  · intro h
    obtain ⟨i, _, hi⟩ := (AddCircle.nsmul_eq_zero_iff (p := (1 : ℚ)) hn).mp h
    rw [← hi, AddCircle.natCast_div_mul_eq_nsmul]
    exact (cell n).nsmul_mem (mem_zmultiples _) _

private lemma cyclic_eq_cell (x : C) : zmultiples x = cell (addOrderOf x) := by
  have p := order_pos x
  have : Finite (cell (addOrderOf x)) := Nat.finite_of_card_ne_zero ((cell_card p).trans_ne p.ne')
  exact AddSubgroup.eq_of_le_of_card_ge (zmultiples_le.mpr ((mem_cell p x).mpr dvd_rfl))
    (by rw [cell_card p, Nat.card_zmultiples])

/-- **Orders occurring in a subgroup of the rational circle.**

Record the positive integers that occur as the additive orders of elements of the subgroup
of $\mathbb Q/\mathbb Z$. For the zero subgroup the set is the singleton containing one.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.F, Example 3F.2, printed p. 311, on determining subgroups of
$\mathbb Q/\mathbb Z$. The order-set terminology is used here. -/
@[expose] public def orderSet (S : AddSubgroup (AddCircle (1 : ℚ))) : Set ℕ :=
  {n | ∃ x ∈ S, addOrderOf x = n}

/-- **Membership in a rational-circle subgroup depends only on order.**

An element of $\mathbb Q/\mathbb Z$ lies in a given subgroup if and only if the subgroup
contains some element of the same order. In particular a subgroup cannot contain just some
of the elements of a fixed order.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.F, Example 3F.2, printed p. 311. This criterion is derived here
for the subgroup classification mentioned in the example. -/
public theorem mem_iff_order (S : AddSubgroup (AddCircle (1 : ℚ))) (x : AddCircle (1 : ℚ)) :
    x ∈ S ↔ addOrderOf x ∈ orderSet S := by
  refine ⟨fun hx ↦ ⟨x, hx, rfl⟩, ?_⟩
  rintro ⟨y, hy, h⟩
  have he : zmultiples x = zmultiples y := by rw [cyclic_eq_cell x, cyclic_eq_cell y, h]
  exact (zmultiples_le.mpr hy) (he ▸ mem_zmultiples x)

/-- **The factorial stages of a rational-circle subgroup.**

Inside $S\leq\mathbb Q/\mathbb Z$, take the elements lying in the cyclic subgroup generated
by $1/n!$ modulo the integers. These are precisely the elements whose order divides $n!$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.F, Example 3F.2, printed p. 311, for a presentation by finite
cyclic groups. The choice of factorial stages is derived here. -/
public def factorialStage (S : AddSubgroup (AddCircle (1 : ℚ))) (n : ℕ) : AddSubgroup S :=
  (cell n.factorial).comap S.subtype

/-- **Recognizing a point of a factorial stage.**

A point of $S\leq\mathbb Q/\mathbb Z$ occurs at stage $n$ exactly when its order in the
ambient rational circle divides $n!$. Consequently every point occurs by the stage indexed
by its own order, including the zero point.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.F, Example 3F.2, printed p. 311. The stage bound for the finite
cyclic presentation is derived here. -/
public theorem mem_factorialStage (S : AddSubgroup (AddCircle (1 : ℚ))) (n : ℕ) (x : S) :
    x ∈ factorialStage S n ↔ addOrderOf x.val ∣ n.factorial := mem_cell (Nat.factorial_pos _) _

private def toCell (S : AddSubgroup C) (n : ℕ) : factorialStage S n →+ cell n.factorial :=
  (S.subtype.comp (factorialStage S n).subtype).codRestrict _ fun z ↦ z.property

/-- **Finite cyclic groups in the factorial tower.**

For any subgroup of $\mathbb Q/\mathbb Z$, every factorial stage is finite and cyclic, even
when the subgroup itself has infinitely many elements and the stage is trivial.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.F, Example 3F.2, printed p. 311, for finite cyclic presentations;
the assertion for these particular stages is derived here. -/
public theorem factorialStage_finite_cyclic (S : AddSubgroup (AddCircle (1 : ℚ))) (n : ℕ) :
    Finite (factorialStage S n) ∧ IsAddCyclic (factorialStage S n) := by
  have h : Function.Injective (toCell S n) := fun a b hab ↦
    Subtype.ext (Subtype.ext (congrArg (fun a : cell n.factorial ↦ a.val) hab))
  have : Finite (cell n.factorial) :=
    Nat.finite_of_card_ne_zero
      ((cell_card (Nat.factorial_pos n)).trans_ne (Nat.factorial_ne_zero n))
  exact ⟨Finite.of_injective _ h, isAddCyclic_of_injective _ h⟩

private lemma stage_le (S : AddSubgroup C) {m n : ℕ} (hle : m ≤ n) :
    factorialStage S m ≤ factorialStage S n := fun x hx ↦
  (mem_factorialStage S n x).mpr (((mem_factorialStage S m x).mp hx).trans
    (Nat.factorial_dvd_factorial hle))

private lemma stage_cover (S : AddSubgroup C) (x : S) : x ∈ factorialStage S (addOrderOf x.val) :=
  (mem_factorialStage S _ x).mpr (Nat.dvd_factorial (order_pos x.val) le_rfl)

/-- **An injective tower presenting a rational-circle subgroup.**

The natural numbers index the finite cyclic factorial stages of a subgroup of
$\mathbb Q/\mathbb Z$. Every transition is the inclusion of one subgroup into the next,
so these maps require no choices of generators.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.F, Example 3F.2, printed p. 311, for the injective tower;
the functor with factorial stages is constructed here. -/
@[expose] public def factorialTower (S : AddSubgroup (AddCircle (1 : ℚ))) :
    ℕ ⥤ AddCommGrpCat.{0} where
  obj n := of (factorialStage S n)
  map {m n} f := ofHom (AddSubgroup.inclusion (by exact stage_le S (leOfHom f)))

private def cone (S : AddSubgroup C) : Cocone (factorialTower S) where
  pt := of S
  ι := { app := fun n ↦ ofHom (factorialStage S n).subtype }

private def coconeColimit (S : AddSubgroup C) : IsColimit (cone S) := by
  letI : CreatesColimit (factorialTower S) (forget AddCommGrpCat) :=
    createsColimitOfReflectsIsomorphismsOfPreserves
  apply isColimitOfReflects (forget AddCommGrpCat)
  apply Types.FilteredColimit.isColimitOf'
  · intro x
    exact ⟨addOrderOf x.val, ⟨x, stage_cover S x⟩, rfl⟩
  · intro i x y h
    exact ⟨i, 𝟙 _, congrArg _ (Subtype.ext h)⟩

/-- **Every rational-circle subgroup is a direct limit of finite cyclic groups.**

The colimit of the factorial tower in the category of abelian groups is isomorphic to the
given subgroup of $\mathbb Q/\mathbb Z$. No finite generation, bounded exponent or restriction
to one prime is needed.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.F, Example 3F.2, printed p. 311, for realization of every
subgroup as a direct limit of finite cyclic groups under injections. -/
public def factorialColimitIso (S : AddSubgroup (AddCircle (1 : ℚ))) :
    colimit (factorialTower S) ≅ of S :=
  (colimit.isColimit _).coconePointUniqueUpToIso (coconeColimit S)

/-- **A finite-stage class maps to its original rational residue.**

The comparison from the colimit of the factorial stages to the given subgroup restricts
on each stage to its actual inclusion. It does not rescale the rational-circle coordinates.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.F, Example 3F.2, printed p. 311; the normalization on all stage
inclusions is derived here. -/
public theorem ι_factorialColimitIso (S : AddSubgroup (AddCircle (1 : ℚ))) (n : ℕ) :
    colimit.ι (factorialTower S) n ≫ (factorialColimitIso S).hom =
      ofHom (factorialStage S n).subtype :=
  (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom (coconeColimit S) n

/-- **The possible sets of orders in a rational-circle subgroup.**

An admissible set contains one, consists of positive integers, is closed under taking
divisors, and contains a common multiple of any two of its members. The last two conditions
are equivalently closure under divisors and least common multiples.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.F, Example 3F.2, printed p. 311, notes the subgroup classification.
This order-set description of the parameters is derived here. -/
@[expose] public def IsOrderSet (D : Set ℕ) : Prop :=
  1 ∈ D ∧ (∀ n ∈ D, 0 < n) ∧ (∀ m n, m ∣ n → n ∈ D → m ∈ D) ∧
    ∀ m ∈ D, ∀ n ∈ D, ∃ k ∈ D, m ∣ k ∧ n ∣ k

private lemma ordersProfile (S : AddSubgroup C) : IsOrderSet (orderSet S) := by
  refine ⟨⟨0, S.zero_mem, addOrderOf_zero⟩, fun n ⟨x, _, h⟩ ↦ h ▸ order_pos x, ?_, ?_⟩
  · rintro m n hd ⟨x, hx, rfl⟩
    have hm := Nat.pos_of_dvd_of_pos hd (order_pos x)
    refine ⟨gen m, ?_, order_gen hm⟩
    apply zmultiples_le.mpr hx
    rw [cyclic_eq_cell]
    exact (mem_cell (order_pos x) _).mpr (by rwa [order_gen hm])
  · rintro m ⟨x, hx, rfl⟩ n ⟨y, hy, rfl⟩
    let j := max (addOrderOf x) (addOrderOf y)
    have h₁ : (⟨x, hx⟩ : S) ∈ factorialStage S j :=
      stage_le S (le_max_left ..) (stage_cover S ⟨x, hx⟩)
    have h₂ : (⟨y, hy⟩ : S) ∈ factorialStage S j :=
      stage_le S (le_max_right ..) (stage_cover S ⟨y, hy⟩)
    have := (factorialStage_finite_cyclic S j).1
    obtain ⟨z, hz⟩ := isAddCyclic_iff_exists_addOrderOf_eq_natCard.mp
      (factorialStage_finite_cyclic S j).2
    let f := S.subtype.comp (factorialStage S j).subtype
    have hf : Function.Injective f := Subtype.val_injective.comp Subtype.val_injective
    refine ⟨Nat.card (factorialStage S j), ⟨z.val.val, z.val.property,
      (addOrderOf_injective f hf z).trans hz⟩, ?_, ?_⟩
    · exact addOrderOf_injective f hf ⟨_, h₁⟩ ▸
        _root_.addOrderOf_dvd_natCard (⟨_, h₁⟩ : factorialStage S j)
    · exact addOrderOf_injective f hf ⟨_, h₂⟩ ▸
        _root_.addOrderOf_dvd_natCard (⟨_, h₂⟩ : factorialStage S j)

private def fromProfile (D : Set ℕ) (h : IsOrderSet D) : AddSubgroup C where
  carrier := {x | addOrderOf x ∈ D}
  zero_mem' := by simpa using h.1
  add_mem' := by
    intro x y hx hy
    obtain ⟨k, hk, hxk, hyk⟩ := h.2.2.2 _ hx _ hy
    apply h.2.2.1 _ k _ hk
    rw [addOrderOf_dvd_iff_nsmul_eq_zero] at hxk hyk ⊢
    rw [nsmul_add, hxk, hyk, add_zero]
  neg_mem' := by
    intro x hx
    simpa only [Set.mem_ofPred_eq, addOrderOf_neg] using hx

/-- **Classification of the additive subgroups of the rational circle.**

Sending a subgroup of $\mathbb Q/\mathbb Z$ to its set of element orders is an order
isomorphism onto the admissible sets of positive integers, both ordered by inclusion.
Thus each such set determines an actual subgroup, not only an isomorphism class.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.F, Example 3F.2, printed p. 311, on determining all subgroups.
The explicit order isomorphism is derived here. -/
public def orderSetIso : AddSubgroup (AddCircle (1 : ℚ)) ≃o {D : Set ℕ // IsOrderSet D} where
  toFun S := ⟨orderSet S, ordersProfile S⟩
  invFun D := fromProfile D.val D.property
  left_inv S := by ext x; exact (mem_iff_order S x).symm
  right_inv D := by
    apply Subtype.ext
    ext n
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hn
      have hp := order_gen (D.property.2.1 n hn)
      exact ⟨gen n, show addOrderOf (gen n) ∈ D.val from hp.symm ▸ hn, hp⟩
  map_rel_iff' := by
    intro S T
    change orderSet S ⊆ orderSet T ↔ S ≤ T
    refine ⟨fun h x hx ↦ (mem_iff_order T x).mpr (h ((mem_iff_order S x).mp hx)), ?_⟩
    rintro h n ⟨x, hx, rfl⟩
    exact ⟨x, h hx, rfl⟩

/-- **Reading the order parameter of a rational-circle subgroup.**

The classification sends a given subgroup to the orders of its own elements. This identifies
the forward direction without referring to any chosen generators.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.F, Example 3F.2, printed p. 311; the normalization is derived here. -/
public theorem orderSetIso_apply (S : AddSubgroup (AddCircle (1 : ℚ))) :
    (orderSetIso S).val = orderSet S := by exact Eq.refl _

section Converse

variable {J : Type} [SmallCategory J] [IsFiltered J] (F : J ⥤ AddCommGrpCat.{0})
variable (hi : ∀ ⦃i j⦄ (f : i ⟶ j), Function.Injective (F.map f))

private abbrev faithfulChars (A : AddCommGrpCat.{0}) := {χ : A →+ C // Function.Injective χ}

private def chars : Jᵒᵖ ⥤ Type where
  obj j := faithfulChars (F.obj j.unop)
  map f := TypeCat.ofHom fun χ ↦ ⟨χ.val.comp (F.map f.unop).hom, χ.property.comp (hi f.unop)⟩
  map_id _ := by ext χ x; change χ.val ((F.map _).hom x) = χ.val x; rw [unop_id, F.map_id]; rfl
  map_comp f g := by
    ext χ x
    change χ.val ((F.map _).hom x) = _
    rw [unop_comp, F.map_comp]
    rfl

private lemma char_finite (A : AddCommGrpCat.{0}) [Finite A] : Finite (faithfulChars A) := by
  let n := Nat.card A
  have hn : 0 < n := Nat.card_pos
  have : Finite (cell n) := Nat.finite_of_card_ne_zero ((cell_card hn).trans_ne hn.ne')
  let t (χ : faithfulChars A) (x : A) : cell n := ⟨χ.val x, (mem_cell hn _).mpr (by
    rw [addOrderOf_injective χ.val χ.property]
    exact _root_.addOrderOf_dvd_natCard x)⟩
  exact Finite.of_injective t fun a b h ↦
    Subtype.ext (AddMonoidHom.ext fun x ↦ congrArg Subtype.val (congrFun h x))

private lemma char_exists (A : AddCommGrpCat.{0}) [Finite A] [IsAddCyclic A] :
    Nonempty (faithfulChars A) := by
  have hn : 0 < Nat.card A := Nat.card_pos
  let e : A ≃+ cell (Nat.card A) := addEquivOfAddCyclicCardEq (cell_card hn).symm
  exact ⟨⟨(cell _).subtype.comp e.toAddMonoidHom, Subtype.val_injective.comp e.injective⟩⟩

variable [∀ i, Finite (F.obj i)] [∀ i, IsAddCyclic (F.obj i)]

include hi in
private lemma compatible : ∃ τ : F ⟶ (Functor.const J).obj (of C),
    ∀ i, Function.Injective (τ.app i) := by
  have (j : Jᵒᵖ) : Finite ((chars F hi).obj j) := char_finite _
  have (j : Jᵒᵖ) : Nonempty ((chars F hi).obj j) := char_exists _
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_cofiltered_system (chars F hi)
  refine ⟨{ app := fun i ↦ ofHom (s (.op i)).val, naturality := ?_ }, fun i ↦ (s (.op i)).property⟩
  intro i j f
  apply ConcreteCategory.hom_ext
  intro a
  exact congrArg (fun v : faithfulChars (F.obj i) ↦ v.val a) (hs f.op)

private lemma range_cell (A : AddCommGrpCat.{0}) [Finite A] (f : A →+ C)
    (hf : Function.Injective f) : f.range = cell (Nat.card A) := by
  have hn : 0 < Nat.card A := Nat.card_pos
  have : Finite (cell (Nat.card A)) := Nat.finite_of_card_ne_zero ((cell_card hn).trans_ne hn.ne')
  apply AddSubgroup.eq_of_le_of_card_ge
  · rintro x ⟨a, rfl⟩
    apply (mem_cell hn _).mpr
    rw [addOrderOf_injective f hf]
    exact _root_.addOrderOf_dvd_natCard _
  · rw [cell_card hn, Nat.card_congr (AddMonoidHom.ofInjective hf).symm.toEquiv]

include hi in
/-- **A filtered colimit of finite cyclic injections embeds in the rational circle.**

For a small filtered diagram of finite cyclic abelian groups and injective transition maps,
there is an injective character from its colimit into $\mathbb Q/\mathbb Z$. Its image is
exactly the elements whose order divides the cardinality of at least one stage. The embedding
need not be canonical, but this subgroup of the rational circle is determined by the sizes.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.F, Example 3F.2, printed p. 311, for the converse for sequences.
The filtered-diagram generalization and the formula for the actual image are derived here. -/
public theorem exists_injective_character : ∃ χ : (↑(colimit F) : Type) →+ AddCircle (1 : ℚ),
    Function.Injective χ ∧ ∀ x, x ∈ χ.range ↔ ∃ j, addOrderOf x ∣ Nat.card (F.obj j) := by
  obtain ⟨τ, hmono⟩ := compatible F hi
  let c : Cocone F := ⟨of C, τ⟩
  let χ := (colimit.desc F c).hom
  have fac (j : J) (a : F.obj j) : χ ((colimit.ι F j) a) = τ.app j a :=
    ConcreteCategory.congr_hom (colimit.ι_desc c j) a
  have hcol := isColimitOfPreserves (forget AddCommGrpCat) (colimit.isColimit F)
  refine ⟨χ, ?_, fun x ↦ ?_⟩
  · intro a b h
    obtain ⟨j, v, w, hv, hw⟩ := Types.FilteredColimit.jointly_surjective_of_isColimit₂ hcol a b
    subst a
    subst b
    apply congrArg (fun z : F.obj j ↦ (colimit.ι F j) z)
    exact hmono j ((fac j v).symm.trans (h.trans (fac j w)))
  · constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨j, a, rfl⟩ := Types.jointly_surjective_of_isColimit hcol v
      refine ⟨j, ?_⟩
      change addOrderOf (χ ((colimit.ι F j) a)) ∣ _
      rw [fac, addOrderOf_injective (τ.app j).hom (hmono j)]
      exact _root_.addOrderOf_dvd_natCard (G := ↑(F.obj j)) a
    · rintro ⟨j, hj⟩
      have h : x ∈ (τ.app j).hom.range := by
        rw [range_cell _ _ (hmono j)]
        exact (mem_cell Nat.card_pos _).mpr hj
      obtain ⟨a, rfl⟩ := h
      exact ⟨(colimit.ι F j) a, fac j a⟩

end Converse

section Compare

variable {J K : Type} [SmallCategory J] [SmallCategory K] [IsFiltered J] [IsFiltered K]
  (F : J ⥤ AddCommGrpCat.{0}) (G : K ⥤ AddCommGrpCat.{0})
  (hf : ∀ ⦃i j⦄ (f : i ⟶ j), Function.Injective (F.map f))
  (hg : ∀ ⦃i j⦄ (f : i ⟶ j), Function.Injective (G.map f))
  [∀ i, Finite (F.obj i)] [∀ i, IsAddCyclic (F.obj i)]
  [∀ j, Finite (G.obj j)] [∀ j, IsAddCyclic (G.obj j)]

include hf hg in
private lemma divs_of_embedding (e : (↑(colimit F) : Type) →+ (↑(colimit G) : Type))
    (he : Function.Injective e) : ∀ i, ∃ j, Nat.card (F.obj i) ∣ Nat.card (G.obj j) := by
  obtain ⟨χ, hχ, rχ⟩ := exists_injective_character F hf
  obtain ⟨ψ, hψ, rψ⟩ := exists_injective_character G hg
  intro i
  let n := Nat.card (F.obj i)
  have h := order_gen (show 0 < n from Nat.card_pos)
  obtain ⟨x, hx⟩ := (rχ (gen n)).mpr ⟨i, by rw [h]⟩
  obtain ⟨j, hj⟩ := (rψ (ψ (e x))).mp ⟨e x, rfl⟩
  rw [addOrderOf_injective ψ hψ, addOrderOf_injective e he,
    ← addOrderOf_injective χ hχ, hx, h] at hj
  exact ⟨j, hj⟩

include hf hg in
/-- **When two finite cyclic diagrams have isomorphic direct limits.**

For two small filtered diagrams of finite cyclic abelian groups with injective transitions,
the colimits are additively isomorphic exactly when every stage size in either diagram
divides some stage size in the other. No comparison functor between the index categories
and no agreement of chosen generators is required.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.F, Example 3F.2, printed p. 311, identifies such sequential
limits with rational-circle subgroups. The two-sided divisibility test is derived here. -/
public theorem colimits_addEquiv_iff : Nonempty ((↑(colimit F) : Type) ≃+ ↑(colimit G)) ↔
    (∀ i, ∃ j, Nat.card (F.obj i) ∣ Nat.card (G.obj j)) ∧
      (∀ j, ∃ i, Nat.card (G.obj j) ∣ Nat.card (F.obj i)) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨divs_of_embedding F G hf hg e.toAddMonoidHom e.injective,
      divs_of_embedding G F hg hf e.symm.toAddMonoidHom e.symm.injective⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨χ, hχ, rχ⟩ := exists_injective_character F hf
    obtain ⟨ψ, hψ, rψ⟩ := exists_injective_character G hg
    have h : χ.range = ψ.range := by
      ext x
      rw [rχ, rψ]
      constructor
      · rintro ⟨i, hi⟩
        obtain ⟨j, hj⟩ := h₁ i
        exact ⟨j, hi.trans hj⟩
      · rintro ⟨j, hj⟩
        obtain ⟨i, hi⟩ := h₂ j
        exact ⟨i, hj.trans hi⟩
    exact ⟨(AddMonoidHom.ofInjective hχ).trans
      ((AddEquiv.addSubgroupCongr h).trans (AddMonoidHom.ofInjective hψ).symm)⟩

end Compare

end AddCommGrpCat.RationalCircle

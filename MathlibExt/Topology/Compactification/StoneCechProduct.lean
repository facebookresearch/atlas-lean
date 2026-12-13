/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic

/-! # Products of discrete Stone–Čech compactifications -/

public noncomputable section

open Set Filter Function Topology

namespace StoneCechProduct

variable {D E : Type*}

/-- **The ultrafilter model of a discrete Stone–Čech compactification.**

For a discrete space $D$, its Stone–Čech compactification is homeomorphic to the compact
Hausdorff space of ultrafilters on $D$. The homeomorphism sends the canonical image of $d$
to the principal ultrafilter at $d$.

Source: Classical discrete ultrafilter model, obtained from Mathlib's two compact Hausdorff
extension properties. O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, p. 102, defines compactifications; its one-point theorem is not this identification. -/
@[expose]
def discreteModel (D : Type*) [TopologicalSpace D] [DiscreteTopology D] :
    StoneCech D ≃ₜ Ultrafilter D :=
  let f := stoneCechExtend (g := (pure : D → Ultrafilter D)) continuous_of_discreteTopology
  let g := Ultrafilter.extend (stoneCechUnit : D → StoneCech D)
  have hc : Continuous f := continuous_stoneCechExtend _
  have hd : Continuous g := continuous_ultrafilter_extend _
  { toFun := f
    invFun := g
    left_inv := fun z ↦ congrFun (stoneCech_hom_ext (hd.comp hc) continuous_id (by
      funext x; simp [f,g])) z
    right_inv := fun z ↦ congrFun (denseRange_pure.equalizer (hc.comp hd) continuous_id (by
      funext x; simp [f,g])) z
    continuous_toFun := hc
    continuous_invFun := hd }

private lemma model_unit [TopologicalSpace D] [DiscreteTopology D] (d : D) :
    discreteModel D (stoneCechUnit d) = pure d := by simp [discreteModel]

/-- **The coordinate comparison on ultrafilters.**

An ultrafilter on $D\times E$ gives ultrafilters on $D$ and on $E$ by pushing it forward along
the two projections. For discrete $D,E$ this is the comparison from the compactification of
the product to the product of the Stone–Čech compactifications in their ultrafilter models.

Source: Coordinate map defined here from Mathlib's pushforward. For the general notion of a
compactification see O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, p. 102. -/
@[expose]
def marginals (w : Ultrafilter (D × E)) : Ultrafilter D × Ultrafilter E :=
  (w.map Prod.fst, w.map Prod.snd)

private lemma cont_map (f : D → E) : Continuous (Ultrafilter.map f) := by
  apply ultrafilterBasis_is_basis.continuous_iff.mpr
  rintro _ ⟨s,rfl⟩; exact ultrafilter_isOpen_basic (f ⁻¹' s)

private lemma continuous_marginals : Continuous (marginals (D := D) (E := E)) :=
  (cont_map Prod.fst).prodMk (cont_map Prod.snd)

private lemma le_prod {w : Ultrafilter (D × E)} {p : Ultrafilter D} {q : Ultrafilter E} :
    (w : Filter (D × E)) ≤ (p : Filter D) ×ˢ (q : Filter E) ↔ marginals w = (p,q) := by
  rw [Filter.prod_eq_inf, le_inf_iff, ← map_le_iff_le_comap, ← map_le_iff_le_comap]
  change ((w.map Prod.fst : Filter D) ≤ p ∧ (w.map Prod.snd : Filter E) ≤ q) ↔ _
  rw [Ultrafilter.coe_le_coe, Ultrafilter.coe_le_coe, marginals, Prod.ext_iff]

/-- **A rectangle test for prescribed marginals and a prescribed relation.**

Let $p,q$ be ultrafilters on sets $D,E$. There is an ultrafilter on $D\times E$ with those
marginals and containing $R$ if and only if every rectangle $A\times B$, with $A\in p$ and
$B\in q$, meets $R$. No countability or freeness hypothesis is needed.

Source: Derived here from Mathlib's ultrafilter extension principle and rectangle basis of the
product filter. O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, p. 102, supplies compactification context only. -/
theorem rectangle_iff (p : Ultrafilter D) (q : Ultrafilter E) (R : Set (D × E)) :
    (∃ w, marginals w = (p,q) ∧ R ∈ w) ↔ ∀ A ∈ p, ∀ B ∈ q, ∃ a ∈ A, ∃ b ∈ B, (a,b) ∈ R := by
  constructor
  · rintro ⟨w,hw,hr⟩ A hA B hB
    obtain ⟨⟨a,b⟩,⟨ha,hb⟩,hab⟩ := w.nonempty_of_mem (inter_mem ((le_prod.mpr hw)
      (prod_mem_prod hA hB)) hr)
    exact ⟨a,ha,b,hb,hab⟩
  · intro h
    have fr : ∃ᶠ z in (p : Filter D) ×ˢ (q : Filter E), z ∈ R := by
      apply frequently_iff.mpr; intro S hS
      obtain ⟨A,ha,B,hb,hS⟩ := mem_prod_iff.mp hS
      obtain ⟨a,ha',b,hb',hr⟩ := h A ha B hb
      exact ⟨(a,b),hS ⟨ha',hb'⟩,hr⟩
    obtain ⟨w,hw⟩ := exists_ultrafilter_iff.mpr (frequently_mem_iff_neBot.mp fr)
    exact ⟨w,le_prod.mp (hw.trans inf_le_left),le_principal_iff.mp (hw.trans inf_le_right)⟩

private lemma onto : Surjective (marginals (D := D) (E := E)) := by
  rintro ⟨p,q⟩; exact ⟨_,le_prod.mp (Ultrafilter.of_le ((p : Filter D) ×ˢ (q : Filter E)))⟩

/-- **A principal coordinate determines the joint ultrafilter.**

If the first marginal is principal at $d$, the only joint ultrafilter with second marginal
$q$ is the image of $q$ by $y\mapsto(d,y)$. With a principal second marginal at $e$, the unique
joint ultrafilter with first marginal $p$ is the image of $p$ by $x\mapsto(x,e)$.

Source: The fiber formulas follow from Mathlib's product-filter formulas with a pure factor.
O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, p. 102, gives compactification context only. -/
theorem principal_fibers :
    (∀ (d : D) (q : Ultrafilter E), marginals ⁻¹' {(pure d,q)} = {q.map (Prod.mk d)}) ∧
    (∀ (p : Ultrafilter D) (e : E), marginals ⁻¹' {(p,pure e)} = {p.map (fun x ↦ (x,e))}) := by
  constructor
  · intro d q; ext w; change marginals w = (pure d,q) ↔ w = q.map _
    rw [← le_prod, Ultrafilter.coe_pure, Filter.pure_prod]
    exact Ultrafilter.coe_le_coe (f := w) (g := q.map (Prod.mk d))
  · intro p e; ext w; change marginals w = (p,pure e) ↔ w = p.map _
    rw [← le_prod, Ultrafilter.coe_pure, Filter.prod_pure]
    exact Ultrafilter.coe_le_coe (f := w) (g := p.map (fun x ↦ (x,e)))

private lemma push_inj {A B : Type*} {f : A → B} (h : Injective f) :
    Injective (Ultrafilter.map f) :=
  fun _ _ he ↦ Ultrafilter.coe_injective <| (Filter.map_injective h)
    (congrArg Ultrafilter.toFilter he)

private lemma not_inj [Infinite D] [Infinite E] : ¬ Injective (marginals (D := D) (E := E)) := by
  let p := hyperfilter ℕ
  let e := Infinite.natEmbedding D; let g := Infinite.natEmbedding E
  let d (z : ℕ × ℕ) := (e z.1,g z.2)
  obtain ⟨u,hu,hlt⟩ := (rectangle_iff p p {z | z.1 < z.2}).mpr (by
    intro A ha B hb; obtain ⟨a,ha'⟩ := p.nonempty_of_mem ha
    have ht : Ioi a ∈ p := Nat.hyperfilter_le_atTop (Ioi_mem_atTop a)
    obtain ⟨b,hb',hl⟩ := p.nonempty_of_mem (inter_mem hb ht); exact ⟨a,ha',b,hb',hl⟩)
  let v := p.map (fun i ↦ (i,i))
  have hv : marginals v = (p,p) := by simp [marginals,v,comp_def]
  have distinct : u ≠ v := fun h ↦ by have := h ▸ hlt; simp [v, Ultrafilter.mem_map] at this
  intro H; apply distinct
  apply push_inj (show Injective d from e.injective.prodMap g.injective)
  apply H
  have hpush (w : Ultrafilter (ℕ × ℕ)) : marginals (w.map d) =
      ((marginals w).1.map e, (marginals w).2.map g) := by simp [marginals,d,comp_def]
  rw [hpush,hpush,hu,hv]

/-- **When Stone–Čech compactification preserves a product of discrete spaces.**

For discrete sets $D,E$ the canonical comparison from $\beta(D\times E)$ to
$\beta D\times\beta E$ is a continuous surjection. It is a homeomorphism exactly when at
least one factor is finite. The finite case includes an empty factor. The comparison is
written in the marked ultrafilter model, where each unit point is a principal ultrafilter.

Source: The finite-factor criterion in the discrete setting is derived here from the rectangle
test. O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, p. 102, gives the definition of a compactification, not a theorem about products. -/
theorem product_criterion : Continuous (marginals (D := D) (E := E)) ∧
    Surjective (marginals (D := D) (E := E)) ∧
    (IsHomeomorph (marginals (D := D) (E := E)) ↔ Finite D ∨ Finite E) := by
  refine ⟨continuous_marginals,onto,?_⟩; rw [isHomeomorph_iff_continuous_bijective]
  constructor
  · rintro ⟨_,hinj,_⟩; by_contra! h
    let : Infinite D := h.1
    let : Infinite E := h.2
    exact not_inj hinj
  · intro h; refine ⟨continuous_marginals,?_,onto⟩; intro u v huv
    obtain ⟨p,q,hpq⟩ : ∃ p q, marginals u = (p,q) := ⟨_,_,rfl⟩
    have hv := huv.symm.trans hpq
    have unique {B : Set (Ultrafilter (D × E))} {w} (h : B = {w}) (a : u ∈ B) (b : v ∈ B) :
        u = v := by subst B; exact subsingleton_singleton a b
    rcases h with hd | he
    · obtain ⟨d,rfl⟩ := p.eq_pure_of_finite; exact unique (principal_fibers.1 d q) hpq hv
    · obtain ⟨e,rfl⟩ := q.eq_pure_of_finite; exact unique (principal_fibers.2 p e) hpq hv

/-- **The canonical product comparison in the marked Stone–Čech model.**

For discrete spaces $D,E$, extend the two coordinate unit maps continuously from $D\times E$
to its Stone–Čech compactification. Under the homeomorphisms from the discrete Stone–Čech
compactifications to ultrafilters, this map takes the two marginals. In particular the actual
canonical comparison is a homeomorphism exactly when one of $D,E$ is finite.

Source: Derived here by the Stone–Čech universal property. O. Viro, O. Ivanov, N. Netsvetaev and
V. Kharlamov, [*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, p. 102, gives general compactification context. -/
theorem canonical [TopologicalSpace D] [DiscreteTopology D]
    [TopologicalSpace E] [DiscreteTopology E] :
    let f := stoneCechExtend <| (continuous_stoneCechUnit.comp
      (continuous_fst (X := D) (Y := E))).prodMk (continuous_stoneCechUnit.comp continuous_snd)
    let e := (discreteModel D).prodCongr (discreteModel E)
    (∀ z : StoneCech (D × E), e (f z) = marginals (discreteModel (D × E) z)) ∧
      (IsHomeomorph f ↔ Finite D ∨ Finite E) := by
  intro f e
  have H : e ∘ f = marginals ∘ discreteModel (D × E) := by
    apply stoneCech_hom_ext (e.continuous.comp (continuous_stoneCechExtend _))
      (continuous_marginals.comp (discreteModel _).continuous)
    funext x; simp [comp_def, e, model_unit, marginals]
  refine ⟨congrFun H, ?_⟩
  have heq : f = e.symm ∘ marginals ∘ discreteModel (D × E) := funext fun z ↦
    e.injective (by simpa using congrFun H z)
  rw [← (product_criterion (D := D) (E := E)).2.2]
  constructor
  · intro hf; have hh := e.isHomeomorph.comp (hf.comp (discreteModel (D × E)).symm.isHomeomorph)
    convert hh using 1; funext z; simpa using (congrFun H ((discreteModel (D × E)).symm z)).symm
  · intro hm; rw [heq]; exact e.symm.isHomeomorph.comp (hm.comp (discreteModel _).isHomeomorph)

end StoneCechProduct

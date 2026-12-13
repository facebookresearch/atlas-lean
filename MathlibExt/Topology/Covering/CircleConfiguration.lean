/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import MathlibExt.Topology.Covering.Lemmas
public import MathlibExt.Topology.Covering.DeckTransformations
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-! # The cyclic cover of unordered configurations on a circle

Distinguishing one of the points is equivalent to choosing an $n$th root of the total angle.
The root and the cyclic gaps form coordinates upstairs. Interpolating the gaps at fixed root
straightens every configuration to the regular polygon with the same total, without collisions.

We use the quotient topology from actual injective tuples, not the full symmetric power with
the collisions left in. The real arguments relative to a moving mark are continuous precisely
because the other points never cross that mark. Cyclic rank counts how many integer carries
occur when the cut moves. This gives the sign of the sheet transport.

## Reference

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
  online edition, §4.K, after Example 4K.4, pp. 481–482, treats the full symmetric power.
  The collision-free marked and unmarked spaces and their transport are derived here.
-/

public section

noncomputable section

open Function Set Topology Filter
open scoped ContinuousMap

namespace CircleConfiguration

variable {n : ℕ}

abbrev Ordered (n : ℕ) :=
  { u : Fin n → UnitAddCircle // Injective u }

/-! ## Angles measured from a marked point -/

private abbrev v (u : Ordered n) :=
  u.val

private def offset (u : Ordered n) (i j : Fin n) : ℝ :=
  AddCircle.equivIco (1 : ℝ) 0 (v u j - v u i)

private lemma memOff (u : Ordered n) (i j : Fin n) : offset u i j ∈ Ico 0 (0 + 1) :=
  (AddCircle.equivIco (1 : ℝ) 0 _).property

private lemma offCast (u : Ordered n) (i j : Fin n) :
    (↑(offset u i j) : UnitAddCircle) = v u j - v u i :=
  (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply _

private lemma offSelf (u : Ordered n) (i : Fin n) : offset u i i = 0 := by
  apply
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (memOff u i i)
        (show (0 : ℝ) ∈ Ico 0 (0 + 1) by constructor <;> norm_num)).mp
  rw [offCast, sub_self]; rfl

private lemma offInj (u : Ordered n) (i : Fin n) : Injective (offset u i) := by
  intro j k e
  apply u.property; apply sub_left_inj.mp
  exact
    (offCast u i j).symm.trans
      ((congrArg ((↑) : ℝ → UnitAddCircle) e).trans (offCast u i k))

private lemma offCont (i j : Fin n) : Continuous (fun u : Ordered n ↦ offset u i j) := by
  by_cases h : j = i
  · subst j
    simpa only [offSelf] using (continuous_const : Continuous (fun _ : Ordered n ↦ (0 : ℝ)))
  apply continuous_iff_continuousAt.mpr; intro u
  have a : v u j - v u i ≠ ((0 : ℝ) : UnitAddCircle) := sub_ne_zero.mpr (u.property.ne h)
  have c : Continuous (fun w : Ordered n ↦ v w j - v w i) :=
    ((continuous_apply j).comp continuous_subtype_val).sub
      ((continuous_apply i).comp continuous_subtype_val)
  exact
    continuous_subtype_val.continuousAt.comp
      ((AddCircle.continuousAt_equivIco 1 0 a).comp (f := fun w : Ordered n ↦ v w j - v w i)
        c.continuousAt)

private def avg (u : Ordered n) (i : Fin n) :=
  (∑ j, offset u i j) / (n : ℝ)

private def mean (u : Ordered n) (i : Fin n) : UnitAddCircle :=
  v u i + ↑(avg u i)

private lemma avgCont (i : Fin n) : Continuous (fun u : Ordered n ↦ avg u i) :=
  (continuous_finsetSum _ (fun j _ ↦ offCont i j)).div_const _

private lemma meanCont (i : Fin n) : Continuous (fun u : Ordered n ↦ mean u i) :=
  ((continuous_apply i).comp continuous_subtype_val).add
    ((AddCircle.continuous_mk' _).comp (avgCont i))

private def idx (u : Ordered n) (i : Fin n) : Equiv.Perm (Fin n) :=
  (Tuple.sort (offset u i)).symm

private lemma increasing (u : Ordered n) (i : Fin n) :
    StrictMono (offset u i ∘ (idx u i).symm) :=
  (Tuple.monotone_sort _).strictMono_of_injective ((offInj u i).comp (Equiv.injective _))

private lemma rank_lt (u : Ordered n) (i j k : Fin n) :
    idx u i j < idx u i k ↔ offset u i j < offset u i k := by
  simpa [comp_def] using
    (increasing u i).lt_iff_lt (a := (idx u i) j) (b := (idx u i) k) |>.symm

variable [NeZero n]

private lemma rank_self (u : Ordered n) (i : Fin n) : idx u i i = 0 := by
  apply le_antisymm _ (Fin.zero_le _); by_contra! h
  have e := (rank_lt u i ((idx u i).symm 0) i).mp (by simpa using h); rw [offSelf] at e
  exact (memOff u i _).1.not_gt e

omit [NeZero n] in
private lemma off_change (u : Ordered n) (i j k : Fin n) :
    offset u j k = offset u i k - offset u i j + (if idx u i k < idx u i j then 1 else 0) := by
  have hi := memOff u i k; have hj := memOff u i j
  have cast_ite : (↑(if idx u i k < idx u i j then (1 : ℝ) else 0) : UnitAddCircle) = 0 :=
    by split <;> simp [AddCircle.coe_period]
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (memOff u j k) ?_).mp
  · rw [AddCircle.coe_add, AddCircle.coe_sub, cast_ite, offCast, offCast, offCast]; abel
  · rcases hi with ⟨ha, hb⟩; rcases hj with ⟨hc, hd⟩; split
    · rename_i e; have := (rank_lt u i k j).mp e; constructor <;> linarith
    · rename_i e; have := not_lt.mp (mt (rank_lt u i k j).mpr e); constructor <;> linarith

omit [NeZero n] in
private lemma count_before (u : Ordered n) (i j : Fin n) :
    (∑ k, if idx u i k < idx u i j then (1 : ℝ) else 0) = (idx u i j).val := by
  have h := Equiv.sum_comp (idx u i) (fun k ↦ if k < idx u i j then (1 : ℝ) else 0)
  rw [h]
  classical
  simp only [Finset.sum_boole]; congr 1
  change (Finset.univ.filter (· < idx u i j)).card = _
  have e : Finset.univ.filter (· < idx u i j) = Finset.Iio (idx u i j) := by ext; simp
  rw [e, Fin.card_Iio]

private lemma avg_change (u : Ordered n) (i j : Fin n) :
    avg u j = avg u i - offset u i j + (idx u i j).val / (n : ℝ) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  unfold avg; rw [Finset.sum_congr rfl (fun k _ ↦ off_change u i j k)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, count_before]; simp; field_simp

private lemma mean_change (u : Ordered n) (i j : Fin n) :
    mean u j = mean u i + ↑((idx u i j).val / (n : ℝ)) := by
  unfold mean
  rw [avg_change u i j, AddCircle.coe_add, AddCircle.coe_sub, offCast]; abel

private lemma power_mean (u : Ordered n) (i : Fin n) : n • mean u i = ∑ j, v u j := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [mean, nsmul_add, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  change n • _ + (↑((n : ℝ) * ((∑ j, offset u i j) / (n : ℝ))) : UnitAddCircle) = _
  rw [mul_comm (n : ℝ), div_mul_cancel₀ _ hn]
  change
    n • _ + (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) (∑ j, offset u i j) = _
  rw [map_sum]; change n • _ + (∑ j, (↑(offset u i j) : UnitAddCircle)) = _
  simp_rw [offCast]; rw [Finset.sum_sub_distrib]; simp

/-! ## The permutation quotient and continuous marking data -/

private def permute (u : Ordered n) (e : Equiv.Perm (Fin n)) : Ordered n :=
  ⟨v u ∘ e, u.property.comp e.injective⟩

omit [NeZero n] in
private lemma enum_exists {u w : Ordered n} (h : range (v u) = range (v w)) :
    ∃ e : Equiv.Perm (Fin n), w = permute u e := by
  let c : range (v w) ≃ range (v u) :=
    ⟨fun x ↦ ⟨x.val, h.symm ▸ x.property⟩, fun x ↦ ⟨x.val, h ▸ x.property⟩, fun _ ↦ rfl,
      fun _ ↦ rfl⟩
  let e :=
    ((Equiv.ofInjective (v w) w.property).trans c).trans
      (Equiv.ofInjective (v u) u.property).symm
  refine ⟨e, Subtype.ext (funext fun j ↦ ?_)⟩
  exact
    (congrArg Subtype.val
        ((Equiv.ofInjective (v u) u.property).apply_symm_apply
          (c ((Equiv.ofInjective (v w) w.property) j)))).symm

abbrev Base (n : ℕ) :=
  Quotient (Setoid.ker (fun u : Ordered n ↦ range u.val))

abbrev unordered (u : Ordered n) : Base n :=
  Quotient.mk _ u

omit [NeZero n] in
private lemma perm_eq (u : Ordered n) (e : Equiv.Perm (Fin n)) :
    unordered (permute u e) = unordered u :=
  Quotient.sound (by change range (v u ∘ e) = _; rw [e.surjective.range_comp])

omit [NeZero n] in
private lemma unorderedOpen : IsOpenQuotientMap (unordered (n := n)) := by
  refine
    ⟨Quotient.mk_surjective, continuous_quotient_mk', fun U hU ↦ isOpen_coinduced.mpr ?_⟩
  have eq :
    unordered ⁻¹' (unordered '' U) =
      ⋃ e : Equiv.Perm (Fin n), (fun x ↦ permute x e) ⁻¹' U :=
    by
    ext u; simp only [mem_preimage, mem_image, mem_iUnion]; constructor
    · rintro ⟨w, hw, h⟩; obtain ⟨e, rfl⟩ := enum_exists (Quotient.exact h.symm)
      exact ⟨e, hw⟩
    · rintro ⟨e, he⟩; exact ⟨_, he, perm_eq u e⟩
  change IsOpen (unordered ⁻¹' (unordered '' U)); rw [eq]; apply isOpen_iUnion; intro e
  apply hU.preimage; apply Continuous.subtype_mk
  exact continuous_pi fun j ↦ (continuous_apply (e j)).comp continuous_subtype_val

@[expose] def points : Base n → Set UnitAddCircle :=
  Quotient.lift (fun u : Ordered n ↦ range u.val) fun _ _ h ↦ h

abbrev Marked (n : ℕ) :=
  { z : Base n × UnitAddCircle // z.2 ∈ points z.1 }

abbrev forget (z : Marked n) : Base n :=
  z.val.1

abbrev marked (u : Ordered n) (i : Fin n) : Marked n :=
  ⟨(unordered u, u.val i), mem_range_self i⟩

def total : C(Base n, UnitAddCircle) where
  toFun :=
    Quotient.lift (fun u ↦ ∑ i, v u i)
      (fun u w h ↦ by
        obtain ⟨e, rfl⟩ := enum_exists (u := u) (w := w) h
        exact (Equiv.sum_comp e (v u)).symm)
  continuous_toFun :=
    unorderedOpen.continuous_comp_iff.mp
      (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp continuous_subtype_val)

omit [NeZero n] in
lemma total_unordered (u : Ordered n) : total (unordered u) = ∑ i, u.val i := by rfl

abbrev Roots (n : ℕ) :=
  { z : Base n × UnitAddCircle // n • z.2 = total z.1 }

private lemma root_label (u : Ordered n) (q : UnitAddCircle)
    (h : n • q = total (unordered u)) : ∃! i, mean u i = q := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have z : n • (q - mean u 0) = 0 := by
    rw [nsmul_sub, h, power_mean, total_unordered, sub_self]
  obtain ⟨a, ha, he⟩ := (AddCircle.nsmul_eq_zero_iff hn).mp z
  let i := (idx u 0).symm ⟨a, ha⟩
  have val_eq (j : Fin n) : mean u j = mean u 0 + ↑((idx u 0 j).val / (n : ℝ)) :=
    mean_change ..
  refine ⟨i, ?_, fun j hj ↦ ?_⟩
  · change mean u i = q; rw [val_eq]; unfold i; rw [Equiv.apply_symm_apply]
    simp only [mul_one] at he; rw [he]; abel
  · apply (idx u 0).injective; apply Fin.ext
    have he' : (↑((idx u 0 j).val / (n : ℝ)) : UnitAddCircle) = ↑((a : ℝ) / (n : ℝ)) := by
      change mean u j = q at hj; rw [val_eq] at hj; simp only [mul_one] at he
      rw [he, ← hj]; abel
    have bounds (t : Fin n) : ((t.val : ℝ) / (n : ℝ)) ∈ Ico 0 (0 + 1) :=
      by
      constructor
      · positivity
      · rw [zero_add, div_lt_one (by positivity)]; exact_mod_cast t.isLt
    have eq := (AddCircle.coe_eq_coe_iff_of_mem_Ico (bounds _) (bounds ⟨a, ha⟩)).mp he'
    rw [div_left_inj₀ (by positivity : (n : ℝ) ≠ 0)] at eq; unfold i
    rw [Equiv.apply_symm_apply]; exact_mod_cast eq

omit [NeZero n] in
private lemma avg_perm (u : Ordered n) (e : Equiv.Perm (Fin n)) (i : Fin n) :
    avg (permute u e) i = avg u (e i) := by
  unfold avg
  rw [show (∑ j, offset (permute u e) i j) = _ from Equiv.sum_comp e (offset u (e i))]

omit [NeZero n] in
private lemma mean_perm (u : Ordered n) (e : Equiv.Perm (Fin n)) (i : Fin n) :
    mean (permute u e) i = mean u (e i) := by unfold mean; rw [avg_perm]; rfl

omit [NeZero n] in
private lemma family_cont {X B T Y : Type*} [TopologicalSpace X] [TopologicalSpace B]
    [TopologicalSpace T] [T2Space T] [TopologicalSpace Y] {p : X → B}
    (hp : IsOpenQuotientMap p) {s : Set (B × T)} {a : Fin n → X → T}
    (ha : ∀ i, Continuous (a i)) (hs : ∀ x t, (p x, t) ∈ s ↔ ∃ i, a i x = t) (g : s → Y)
    (hg : ∀ i, Continuous fun x ↦ g ⟨(p x, a i x), (hs ..).mpr ⟨i, rfl⟩⟩) : Continuous g := by
  let q : X × T → B × T := Prod.map p id
  have hq : IsOpenQuotientMap q := hp.prodMap IsOpenQuotientMap.id
  apply (hq.restrictPreimage s).continuous_comp_iff.mp
  let D := q ⁻¹' s
  let C (i : Fin n) : Set D := {z | a i z.val.1 = z.val.2}
  apply (locallyFinite_of_finite C).continuous
  · apply eq_univ_of_forall; intro z; obtain ⟨i, h⟩ := (hs ..).mp z.property
    exact mem_iUnion.mpr ⟨i, h⟩
  · intro i
    exact
      isClosed_eq ((ha i).comp (continuous_fst.comp continuous_subtype_val))
        (continuous_snd.comp continuous_subtype_val)
  · intro i
    apply ((hg i).comp (continuous_fst.comp continuous_subtype_val)).continuousOn.congr
    intro z hz; apply congrArg g; apply Subtype.ext; exact Prod.ext rfl hz.symm

omit [NeZero n] in
private lemma present (z : Marked n) : ∃ u i, marked u i = z := by
  rcases z with ⟨⟨b, t⟩, ht⟩
  induction b using Quotient.inductionOn with
  | _ u => obtain ⟨i, hi⟩ := ht; exact ⟨u, i, Subtype.ext (Prod.ext rfl hi)⟩

private def atMark {Y : Type*} (a : Ordered n → Fin n → Y) (z : Marked n) :=
  a (present z).choose (present z).choose_spec.choose

omit [NeZero n] in
private lemma atMark_eq {Y : Type*} (a : Ordered n → Fin n → Y)
    (perm : ∀ u e i, a (permute u e) i = a u (e i)) (u : Ordered n) (i : Fin n) :
    atMark a (marked u i) = a u i := by
  let z := marked u i; let w := (present z).choose; let j := (present z).choose_spec.choose
  have h : marked w j = marked u i := (present z).choose_spec.choose_spec
  have b : unordered w = unordered u := congrArg (fun z : Marked n ↦ z.val.1) h
  have t : v w j = v u i := congrArg (fun z : Marked n ↦ z.val.2) h
  obtain ⟨e, he⟩ := enum_exists (Quotient.exact b)
  have hi : j = e i := w.property (t.trans (congrArg (fun z : Ordered n ↦ v z i) he))
  change a w j = a u i; rw [hi, he, perm]

private abbrev avgAt (z : Marked n) :=
  atMark avg z

omit [NeZero n] in
private lemma avg_marked (u : Ordered n) (i : Fin n) : avgAt (marked u i) = avg u i :=
  atMark_eq avg avg_perm u i

omit [NeZero n] in
private lemma avgAt_cont : Continuous (avgAt (n := n)) := by
  apply
    family_cont (n := n) (s := {z : Base n × UnitAddCircle | z.2 ∈ points z.1}) (a :=
      fun i u ↦ v u i) unorderedOpen
      (fun i ↦ (continuous_apply i).comp continuous_subtype_val) (fun _ _ ↦ Iff.rfl) avgAt
  intro i; change Continuous (fun u ↦ avgAt (marked u i)); simp only [avg_marked]
  exact avgCont i

omit [NeZero n] in
private theorem marked_ind {P : Marked n → Prop} (h : ∀ u i, P (marked u i))
    (z : Marked n) : P z := by obtain ⟨u, i, rfl⟩ := present z; exact h u i

private theorem root_ind {P : Roots n → Prop}
    (h : ∀ u i, P (⟨(unordered u, mean u i), by rw [power_mean, total_unordered]⟩))
    (z : Roots n) : P z := by
  rcases z with ⟨⟨b, t⟩, ht⟩
  induction b using Quotient.inductionOn with
  | _ u => obtain ⟨i, rfl, _⟩ := root_label u t ht; exact h u i

def meanRoot (z : Marked n) : Roots n :=
  ⟨(forget z, z.val.2 + ↑(avgAt z)), by
    induction z using marked_ind with
    | h u i => rw [avg_marked]; exact (power_mean u i).trans (total_unordered _).symm⟩

private lemma root_marked (u : Ordered n) (i : Fin n) :
    (meanRoot (marked u i)).val.2 = mean u i := by
  change v u i + (↑(avgAt (marked u i)) : UnitAddCircle) = mean u i; rw [avg_marked]; rfl

private lemma bijRoot : Bijective (meanRoot (n := n)) := by
  constructor
  · intro x y h
    induction x using marked_ind with
    | h u i =>
      induction y using marked_ind with
      | h w
        j =>
        have hb : unordered u = unordered w := congrArg (fun z : Roots n ↦ z.val.1) h
        obtain ⟨e, rfl⟩ := enum_exists (Quotient.exact hb)
        have hm := congrArg (fun z : Roots n ↦ z.val.2) h
        rw [root_marked, root_marked, mean_perm] at hm
        obtain ⟨k, _, hk⟩ :=
          root_label u (mean u i) ((power_mean ..).trans (total_unordered _).symm)
        have eq := (hk _ rfl).trans (hk _ hm.symm).symm
        exact Subtype.ext (Prod.ext hb (congrArg (v u) eq))
  · intro z
    induction z using root_ind with
    | h u i => exact ⟨marked u i, Subtype.ext (Prod.ext rfl (root_marked ..))⟩

/-- **Marking a point of a circle configuration chooses a root of its sum.**

Let $T=\mathbb R/\mathbb Z$ and let $B$ be the space of unordered configurations of $n\ge1$
distinct points of $T$, with the quotient topology from injective tuples. The space of
configurations with one distinguished point is homeomorphic over $B$ to the pairs $(b,q)$ such
that $nq$ is the sum of the points of $b$. To obtain $q$, start at the distinguished point,
list the other points in positive order in the next full turn, and average their real lifts
together with the starting lift, modulo one. Changing the starting lift by an integer leaves
$q$ unchanged.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §4.K, after Example 4K.4, pp. 481–482, for the full symmetric power.
The distinct-point result here is derived separately. -/
def rootHomeomorph : Marked n ≃ₜ Roots n where
  toEquiv := Equiv.ofBijective meanRoot bijRoot
  continuous_toFun :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).add
            ((AddCircle.continuous_mk' _).comp avgAt_cont))).subtype_mk
      _
  continuous_invFun :=
    by
    let e := Equiv.ofBijective meanRoot (bijRoot (n := n))
    change Continuous e.symm
    refine
      family_cont (n := n) (s := {z : Base n × UnitAddCircle | n • z.2 = total z.1}) (p :=
        unordered) unorderedOpen (fun i ↦ meanCont i) (fun u t ↦ ?_) e.symm ?_
    · exact
        ⟨fun h ↦ (root_label u t h).exists, fun ⟨i, hi⟩ ↦
          hi ▸ (power_mean ..).trans (total_unordered _).symm⟩
    · intro i
      have eq (u : Ordered n) (h) : e.symm ⟨(unordered u, mean u i), h⟩ = marked u i :=
        e.symm_apply_eq.mpr (Subtype.ext (Prod.ext rfl (root_marked ..).symm))
      simp only [eq]
      exact
        (unorderedOpen.continuous.prodMk
              ((continuous_apply i).comp continuous_subtype_val)).subtype_mk
          _

private def totalGraph : { z : Base n × UnitAddCircle // z.2 = total z.1 } ≃ₜ Base n where
  toFun z := z.val.1
  invFun b := ⟨(b, total b), rfl⟩
  left_inv z := Subtype.ext (Prod.ext rfl z.property.symm)
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk total.continuous).subtype_mk _

/-- **Forgetting one distinguished point of a circle configuration is a covering.**

For $n\ge1$, the projection from unordered configurations of $n$ distinct points of the circle
with one marked point to the corresponding unmarked space is a covering map. The marked space
has its incidence subspace topology inside the product of the unmarked space and the circle.
The fiber consists of the $n$ available points, not their $n!$ linear orderings.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §4.K, after Example 4K.4, pp. 481–482, for the full symmetric power.
The distinct-point result here is derived separately. -/
theorem covering : IsCoveringMap (forget (n := n)) := by
  let graph : Set (Base n × UnitAddCircle) := {z | z.2 = total z.1}
  have h :=
    (Homeomorph.refl (Base n)).isCoveringMap.prodMap
      (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) n).isCoveringMap
  exact
    ((h.restrictPreimage graph).homeomorph_comp totalGraph).comp_homeomorph rootHomeomorph

/-! ## Collision-free straightening to regular polygons -/

private def fraction (j : Fin n) :=
  (j.val : ℝ) / (n : ℝ)

private lemma frac_mem (i : Fin n) : fraction i ∈ Ico 0 (0 + 1) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  constructor; · exact div_nonneg (Nat.cast_nonneg _) hn.le
  · rw [zero_add]; exact (div_lt_one hn).mpr (by exact_mod_cast i.isLt)

private def center (n : ℕ) :=
  (∑ i : Fin n, fraction i) / (n : ℝ)

private def lerp (t : unitInterval) (x y : ℝ) :=
  (1 - t.val) * x + t.val * y

private def movePoint (t : unitInterval) (u : Ordered n) (j : Fin n) : UnitAddCircle :=
  v u j + ↑(t.val * (avg u j - center n))

private lemma move_diff (t : unitInterval) (u : Ordered n) (i j : Fin n) :
    movePoint t u j - movePoint t u i = ↑(lerp t (offset u i j) (fraction (idx u i j))) := by
  rw [movePoint, movePoint, avg_change u i j]; unfold lerp fraction
  have e :
    (1 - t.val) * offset u i j + t.val * ((idx u i j).val / (n : ℝ)) =
      offset u i j +
          t.val * (avg u i - offset u i j + ((idx u i j).val / (n : ℝ)) - center n) -
        t.val * (avg u i - center n) :=
    by ring
  rw [e, AddCircle.coe_sub, AddCircle.coe_add, offCast]; abel

private lemma lerp_mem (t : unitInterval) {x y : ℝ} (hx : x ∈ Ico 0 (0 + 1))
    (hy : y ∈ Ico 0 (0 + 1)) : lerp t x y ∈ Ico 0 (0 + 1) := by
  rcases hx with ⟨hx, hx'⟩; rcases hy with ⟨hy, hy'⟩; simp only [zero_add] at *
  have ht := t.property; unfold lerp
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx) (mul_nonneg ht.1 hy)
  · have h : 0 < (1 - t.val) * (1 - x) + t.val * (1 - y) :=
      by
      by_cases e : t.val = 1
      · simp [e, hy']
      · have hh : 0 < 1 - t.val := sub_pos.mpr (lt_of_le_of_ne ht.2 e)
        exact
          add_pos_of_pos_of_nonneg (mul_pos hh (sub_pos.mpr hx'))
            (mul_nonneg ht.1 (sub_nonneg.mpr hy'.le))
    linarith

private def move (t : unitInterval) (u : Ordered n) : Ordered n :=
  ⟨movePoint t u, by
    intro j k eq; by_contra hn
    have h₁ :=
      (memOff u k j).1.lt_of_ne
        (by intro h; exact hn ((offInj u k) (h.symm.trans (offSelf u k).symm)))
    have h₂ : 0 < fraction (idx u k j) :=
      by
      have h :=
        Fin.pos_iff_ne_zero.mpr
          (fun he ↦ hn ((idx u k).injective (he.trans (rank_self u k).symm)))
      apply div_pos
      · exact_mod_cast (show 0 < (idx u k j).val from h)
      · exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    have pos : 0 < lerp t (offset u k j) (fraction (idx u k j)) :=
      by
      unfold lerp; have ht := t.property; by_cases e : t.val = 1
      · simpa [e] using h₂
      · have hh : 0 < 1 - t.val := sub_pos.mpr (lt_of_le_of_ne ht.2 e)
        exact add_pos_of_pos_of_nonneg (mul_pos hh h₁) (mul_nonneg ht.1 h₂.le)
    have h := move_diff t u k j; rw [eq, sub_self] at h
    exact
      pos.ne'
        ((AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ))
              (by simpa using lerp_mem t (memOff u k j) (frac_mem _))).mp
          h.symm)⟩

private lemma offset_move (t : unitInterval) (u : Ordered n) (i j : Fin n) :
    offset (move t u) i j = lerp t (offset u i j) (fraction (idx u i j)) := by
  apply
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (memOff _ _ _)
        (lerp_mem t (memOff ..) (frac_mem _))).mp
  exact (offCast ..).trans (move_diff ..)

private lemma avg_move (t : unitInterval) (u : Ordered n) (i : Fin n) :
    avg (move t u) i = lerp t (avg u i) (center n) := by
  unfold avg; simp_rw [offset_move]; unfold lerp center
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Equiv.sum_comp (idx u i)]
  ring

private lemma mean_move (t : unitInterval) (u : Ordered n) (i : Fin n) :
    mean (move t u) i = mean u i := by
  unfold mean; rw [avg_move]
  change v u i + ↑(t.val * (avg u i - center n)) + ↑(lerp t (avg u i) (center n)) = _
  rw [add_assoc, ← AddCircle.coe_add]; congr 2; unfold lerp; ring

private lemma move_perm (t : unitInterval) (u : Ordered n) (e : Equiv.Perm (Fin n)) :
    move t (permute u e) = permute (move t u) e := by
  ext j
  change v u (e j) + (↑(t.val * (avg (permute u e) j - center n)) : UnitAddCircle) = _
  rw [avg_perm]; rfl

private lemma move_cont : Continuous (fun z : unitInterval × Ordered n ↦ move z.1 z.2) := by
  apply Continuous.subtype_mk; apply continuous_pi; intro j
  exact
    ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)).add
      ((AddCircle.continuous_mk' _).comp
        ((continuous_subtype_val.comp continuous_fst).mul
          (((avgCont j).comp continuous_snd).sub continuous_const)))

private lemma fracInjective : Injective (fraction (n := n)) := by
  intro i j e
  apply Fin.ext; unfold fraction at e
  rw [div_left_inj₀ (by exact_mod_cast NeZero.ne n : (n : ℝ) ≠ 0)] at e; exact_mod_cast e

private lemma power_frac (i : Fin n) : n • (↑(fraction i) : UnitAddCircle) = 0 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, fraction, mul_comm, div_mul_cancel₀ _ hn]
  exact (AddCircle.coe_eq_zero_iff _).mpr ⟨i.val, by simp⟩

private def poly (p : UnitAddCircle) : Ordered n :=
  ⟨fun i ↦ p - ↑(center n) + ↑(fraction i), fun {i j} h ↦
    fracInjective
      ((AddCircle.coe_eq_coe_iff_of_mem_Ico (frac_mem i) (frac_mem j)).mp
        (add_left_cancel h))⟩

private lemma poly_range (p : UnitAddCircle) :
    range (v (poly (n := n) p)) = {t | n • t = n • (p - ↑(center n))} := by
  ext t; constructor
  · rintro ⟨i, rfl⟩; change n • (p - ↑(center n) + (↑(fraction i) : UnitAddCircle)) = _
    rw [nsmul_add, power_frac, add_zero]
  · intro ht
    have e : n • (t - (p - ↑(center n))) = 0 := by rw [nsmul_sub]; exact sub_eq_zero.mpr ht
    obtain ⟨a, ha, h⟩ :=
      (AddCircle.nsmul_eq_zero_iff (Nat.pos_of_ne_zero (NeZero.ne n))).mp e
    refine ⟨⟨a, ha⟩, ?_⟩
    change p - ↑(center n) + (↑((a : ℝ) / (n : ℝ)) : UnitAddCircle) = t
    simp only [mul_one] at h; rw [h]; abel

private lemma poly_eq {p q : UnitAddCircle} (h : n • p = n • q) :
    unordered (poly (n := n) p) = unordered (poly q) := by
  apply Quotient.sound
  change range _ = range _; rw [poly_range, poly_range, nsmul_sub, nsmul_sub, h]

private lemma off_poly (p : UnitAddCircle) (j : Fin n) : offset (poly p) 0 j = fraction j :=
  by
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (memOff ..) (frac_mem j)).mp; rw [offCast]
  change p - ↑(center n) + ↑(fraction j) - (p - ↑(center n) + ↑(fraction (0 : Fin n))) = _
  simp [fraction]

private lemma avg_poly (p : UnitAddCircle) : avg (poly (n := n) p) 0 = center n := by
  unfold avg center; simp_rw [off_poly]

private lemma mean_poly (p : UnitAddCircle) : mean (poly (n := n) p) 0 = p := by
  rw [mean, avg_poly]; change p - ↑(center n) + ↑(fraction (0 : Fin n)) + ↑(center n) = p
  simp [fraction]

private lemma total_poly (p : UnitAddCircle) :
    total (unordered (poly (n := n) p)) = n • p := by
  rw [total_unordered, ← power_mean _ 0, mean_poly]

private def powMap (n : ℕ) : C(UnitAddCircle, UnitAddCircle) :=
  ⟨(n • ·), by fun_prop⟩

private lemma powOpen (n : ℕ) [NeZero n] : IsOpenQuotientMap (powMap n) :=
  let h := AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) n
  ⟨h.surjective, h.isCoveringMap.continuous, h.isCoveringMap.isOpenMap⟩

private def polygonMap : C(UnitAddCircle, Base n) :=
  ⟨fun p ↦ unordered (poly p), by
    apply unorderedOpen.continuous.comp
    apply Continuous.subtype_mk; apply continuous_pi; intro i
    exact (continuous_id.sub continuous_const).add continuous_const⟩

def polygon : C(UnitAddCircle, Base n) :=
  (powOpen n).isQuotientMap.lift polygonMap (fun _ _ h ↦ poly_eq h)

private lemma polygon_pow (p : UnitAddCircle) :
    polygon (n • p) = unordered (poly (n := n) p) :=
  DFunLike.congr_fun
    ((powOpen n).isQuotientMap.lift_comp polygonMap (fun _ _ h ↦ poly_eq h)) p

lemma polygon_total (p : UnitAddCircle) : total (polygon (n := n) p) = p := by
  obtain ⟨a, rfl⟩ := (powOpen n).surjective p; change total (polygon (n • a)) = _
  rw [polygon_pow, total_poly]; rfl

private def here : C(unitInterval × Ordered n, Base n) :=
  ⟨fun z ↦ unordered (move z.1 z.2), unorderedOpen.continuous.comp move_cont⟩

private def pairQ : C(unitInterval × Ordered n, unitInterval × Base n) :=
  ⟨Prod.map id unordered, continuous_id.prodMap unorderedOpen.continuous⟩

omit [NeZero n] in
private lemma pairQuot : IsQuotientMap (pairQ (n := n)) :=
  (IsOpenQuotientMap.id.prodMap unorderedOpen).isQuotientMap

private lemma same_move : FactorsThrough (here (n := n)) pairQ := by
  rintro ⟨t, u⟩ ⟨t', w⟩ h; obtain rfl : t = t' := congrArg Prod.fst h
  have hb : unordered u = unordered w := congrArg Prod.snd h
  obtain ⟨e, rfl⟩ := enum_exists (Quotient.exact hb)
  change unordered _ = unordered (move t (permute u e)); rw [move_perm, perm_eq]

private def sweep : C(unitInterval × Base n, Base n) :=
  pairQuot.lift here same_move

private lemma sweep_mk (t : unitInterval) (u : Ordered n) :
    sweep (t, unordered u) = unordered (move t u) :=
  DFunLike.congr_fun (pairQuot.lift_comp here same_move) (t, u)

private lemma last_move (u : Ordered n) :
    unordered (move 1 u) = unordered (poly (mean u 0)) := by
  have e : move 1 u = permute (poly (mean u 0)) (idx u 0) := by
    apply Subtype.ext; funext j
    change
      v u j + ↑((1 : unitInterval).val * (avg u j - center n)) =
        mean u 0 - ↑(center n) + ↑(fraction (idx u 0 j))
    rw [show (1 : unitInterval).val = (1 : ℝ) from rfl, one_mul, AddCircle.coe_sub]
    have h := mean_change u 0 j
    change v u j + ↑(avg u j) = mean u 0 + ↑(fraction (idx u 0 j)) at h
    rw [← add_sub_assoc, h]; abel
  rw [e, perm_eq]

/-- **Distinct points on a circle deform to a regular polygon without collisions.**

For every positive $n$ there is a homotopy of the space of unordered configurations of $n$
distinct circle points from the identity to the map taking the sum of the configuration and
then choosing its regular polygon. With a mark chosen, interpolate the positive cyclic gaps
towards $1/n$ while keeping the mean of the lifted cyclic list fixed. Positivity prevents
collisions; the resulting unmarked motion does not depend on a choice of labels. The
accompanying identities show that it preserves the sum throughout and fixes the regular
polygons pointwise.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §4.K, after Example 4K.4, pp. 481–482, for the full symmetric power.
The distinct-point result here is derived separately. -/
def deformation : (ContinuousMap.id (Base n)).Homotopy (polygon.comp total) where
  toContinuousMap := sweep
  map_zero_left := by
    intro b
    induction b using Quotient.inductionOn with
    | _ u =>
      change sweep (0, unordered u) = unordered u; rw [sweep_mk]
      apply congrArg unordered; ext j; change v u j + ↑((0 : ℝ) * _) = v u j; simp
  map_one_left := by
    intro b
    induction b using Quotient.inductionOn with
    | _ u =>
      change sweep (1, unordered u) = polygon (total (unordered u))
      rw [sweep_mk, last_move, total_unordered, ← power_mean u 0, polygon_pow]

lemma deformation_over (t : unitInterval) (b : Base n) :
    total (deformation (t, b)) = total b := by
  induction b using Quotient.inductionOn with
  | _ u =>
    change total (sweep (t, unordered u)) = _
    rw [sweep_mk, total_unordered, total_unordered, ← power_mean _ 0, mean_move, power_mean]

private lemma regular_avg (p : UnitAddCircle) (j : Fin n) : avg (poly p) j = center n := by
  have eq : idx (poly p) 0 j = j :=
    by
    have hh : Monotone (offset (poly (n := n) p) 0) := fun a b h ↦ by
      rw [off_poly, off_poly]
      exact
        div_le_div_of_nonneg_right (by exact_mod_cast h : (a.val : ℝ) ≤ b.val)
          (by positivity)
    simp [idx, Tuple.sort_eq_refl_iff_monotone.mpr hh]
  rw [avg_change _ 0 j, avg_poly, off_poly, eq, fraction]; ring

lemma deformation_fixes (t : unitInterval) (q : UnitAddCircle) :
    deformation (t, polygon (n := n) q) = polygon q := by
  obtain ⟨p, rfl⟩ := (powOpen n).surjective q
  change sweep (t, polygon (n • p)) = polygon (n • p); rw [polygon_pow, sweep_mk]
  apply congrArg unordered; ext j
  change v (poly p) j + ↑(_ * (avg (poly p) j - center n)) = _; rw [regular_avg]; simp

def sumEquiv : Base n ≃ₕ UnitAddCircle where
  toFun := total
  invFun := polygon
  left_inv := ⟨deformation.symm⟩
  right_inv := by
    have e : total.comp (polygon (n := n)) = ContinuousMap.id _ :=
      ContinuousMap.ext polygon_total
    rw [e]

/-! ## Coordinates from an ordered list of angles -/

abbrev Shape (n : ℕ) [NeZero n] :=
  { d : Fin n → ℝ // StrictMono d ∧ d 0 = 0 ∧ ∀ i, d i ∈ Ico 0 (0 + 1) }

private def shape (u : Ordered n) (i : Fin n) : Shape n :=
  ⟨offset u i ∘ (idx u i).symm, increasing u i, by
    change offset u i ((idx u i).symm 0) = 0
    rw [← rank_self u i, Equiv.symm_apply_apply, offSelf], fun _ ↦ memOff ..⟩

private lemma shape_eq (u : Ordered n) (i : Fin n) :
    (shape u i).val ∘ idx u i = offset u i :=
  funext fun j ↦ by simp [shape, comp_def]

private lemma shape_perm (u : Ordered n) (e : Equiv.Perm (Fin n)) (i : Fin n) :
    shape (permute u e) i = shape u (e i) :=
  Subtype.ext (Tuple.comp_perm_comp_sort_eq_comp_sort (f := offset u (e i)) (σ := e))

private lemma shapeCont (i : Fin n) : Continuous (fun u : Ordered n ↦ shape u i) := by
  let cell (e : Equiv.Perm (Fin n)) : Set (Ordered n) := {u | Monotone (offset u i ∘ e)}
  apply Continuous.subtype_mk; apply (locallyFinite_of_finite cell).continuous
  · apply eq_univ_of_forall; intro u
    exact mem_iUnion.mpr ⟨(idx u i).symm, (increasing u i).monotone⟩
  · intro e
    have eq : cell e = ⋂ a, ⋂ b, ⋂ (_ : a ≤ b), {u | offset u i (e a) ≤ offset u i (e b)} :=
      by ext u; simp [cell, Monotone]
    rw [eq]
    exact
      isClosed_iInter fun a ↦
        isClosed_iInter fun b ↦
          isClosed_iInter fun _ ↦ isClosed_le (offCont i (e a)) (offCont i (e b))
  · intro e; apply (continuous_pi fun j ↦ offCont i (e j)).continuousOn.congr; intro u hu
    exact (Tuple.comp_sort_eq_comp_iff_monotone.mpr hu).symm

private abbrev shapeAt (z : Marked n) :=
  atMark shape z

private lemma shape_marked (u : Ordered n) (i : Fin n) : shapeAt (marked u i) = shape u i :=
  atMark_eq shape shape_perm u i

private lemma shapeAt_cont : Continuous (shapeAt (n := n)) := by
  apply
    family_cont (n := n) (s := {z : Base n × UnitAddCircle | z.2 ∈ points z.1}) (a :=
      fun i u ↦ v u i) unorderedOpen
      (fun i ↦ (continuous_apply i).comp continuous_subtype_val) (fun _ _ ↦ Iff.rfl) shapeAt
  intro i; change Continuous (fun u ↦ shapeAt (marked u i)); simp only [shape_marked]
  exact shapeCont i

private def average (d : Shape n) :=
  (∑ j, d.val j) / (n : ℝ)

private def fromShape (s : UnitAddCircle) (d : Shape n) : Ordered n :=
  ⟨fun j ↦ s - ↑(average d) + ↑(d.val j), fun {i j} h ↦
    d.property.1.injective
      ((AddCircle.coe_eq_coe_iff_of_mem_Ico (d.property.2.2 i) (d.property.2.2 j)).mp
        (add_left_cancel h))⟩

private lemma shape_off (s : UnitAddCircle) (d : Shape n) :
    offset (fromShape s d) 0 = d.val := by
  funext j
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (memOff ..) (d.property.2.2 j)).mp
  rw [offCast]; change s - ↑(average d) + ↑(d.val j) - (s - ↑(average d) + ↑(d.val 0)) = _
  rw [d.property.2.1, AddCircle.coe_zero, add_zero]; abel

private lemma avg_shape (u : Ordered n) (i : Fin n) : average (shape u i) = avg u i := by
  unfold average avg; congr 1; exact Equiv.sum_comp (idx u i).symm (offset u i)

private lemma shape_back (s : UnitAddCircle) (d : Shape n) : shape (fromShape s d) 0 = d :=
  by
  apply Subtype.ext; change (offset _ 0) ∘ Tuple.sort (offset _ 0) = d.val
  rw [shape_off, Tuple.sort_eq_refl_iff_monotone.mpr d.property.1.monotone]; rfl

private lemma mean_back (s : UnitAddCircle) (d : Shape n) : mean (fromShape s d) 0 = s := by
  change s - ↑(average d) + ↑(d.val 0) + ↑((∑ j, offset (fromShape s d) 0 j) / (n : ℝ)) = s
  rw [shape_off, d.property.2.1, AddCircle.coe_zero, add_zero]
  change s - ↑(average d) + ↑(average d) = _; abel

def coordinates : Marked n ≃ₜ UnitAddCircle × Shape n where
  toFun z := ((meanRoot z).val.2, shapeAt z)
  invFun z := marked (fromShape z.1 z.2) 0
  left_inv := by
    intro z
    induction z using marked_ind with
    | h u
      i =>
      change
        marked (fromShape (meanRoot (marked u i)).val.2 (shapeAt (marked u i))) 0 =
          marked u i
      rw [root_marked, shape_marked]
      have he : fromShape (mean u i) (shape u i) = permute u (idx u i).symm := by
        ext j
        change
          v u i + ↑(avg u i) - ↑(average (shape u i)) + ↑(offset u i ((idx u i).symm j)) =
            _
        rw [avg_shape, offCast]; abel
      rw [he]; apply Subtype.ext; apply Prod.ext (perm_eq ..)
      change v u ((idx u i).symm 0) = v u i; rw [← rank_self u i, Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨s, d⟩
    exact
      Prod.ext ((root_marked ..).trans (mean_back ..))
        ((shape_marked ..).trans (shape_back ..))
  continuous_toFun :=
    (continuous_snd.comp (continuous_subtype_val.comp rootHomeomorph.continuous)).prodMk
      shapeAt_cont
  continuous_invFun :=
    by
    have h : Continuous fun z : UnitAddCircle × Shape n ↦ fromShape z.1 z.2 :=
      by
      apply Continuous.subtype_mk; apply continuous_pi; intro j
      have a : Continuous (fun z : UnitAddCircle × Shape n ↦ average z.2) :=
        (continuous_finsetSum _
              (fun i _ ↦
                (continuous_apply i).comp
                  (continuous_subtype_val.comp continuous_snd))).div_const
          _
      exact
        (continuous_fst.sub ((AddCircle.continuous_mk' _).comp a)).add
          ((AddCircle.continuous_mk' _).comp
            ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)))
    exact
      ((unorderedOpen.continuous.comp h).prodMk
            ((continuous_apply 0).comp (continuous_subtype_val.comp h))).subtype_mk
        _

/-- **The sum of the points computes the fundamental group of an unordered circle configuration.**

For each unordered configuration $b$ of a positive finite number of distinct points of
$T=\mathbb R/\mathbb Z$, the fundamental group at $b$ is isomorphic to $\mathbb Z$. The
isomorphism sends a loop to the winding number of the sum of its points. It is the sum of the
configuration, not the trajectory of a preassigned permanent label, that gives a single-valued
circle coordinate throughout the loop.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §4.K, after Example 4K.4, pp. 481–482, for the full symmetric power.
The distinct-point result here is derived separately. -/
def windingEquiv (b : Base n) : FundamentalGroup (Base n) b ≃* Multiplicative ℤ := by
  refine
    (MulEquiv.ofBijective (FundamentalGroup.map total b) ?_).trans
      (AddCircle.windingNumberIso _)
  let e := FundamentalGroupoidFunctor.equivOfHomotopyEquiv (sumEquiv (n := n))
  let k :=
    e.fullyFaithfulFunctor.homEquiv (X := FundamentalGroupoid.mk b) (Y :=
      FundamentalGroupoid.mk b)
  constructor
  · intro a c eq; apply CategoryTheory.End.ext; apply k.injective
    exact congrArg CategoryTheory.End.asHom eq
  · intro a; obtain ⟨v, hv⟩ := k.surjective a.asHom
    exact ⟨.of v, CategoryTheory.End.ext hv⟩

lemma winding_apply (b : Base n) (g : FundamentalGroup (Base n) b) :
    (windingEquiv b g).toAdd = AddCircle.windingNumber (FundamentalGroup.map total b g) := by rfl

/-! ## Sheet transport and cyclic deck transformations -/

private lemma shift_kernel (k : ZMod n) : n • ZMod.toAddCircle k = 0 := by
  rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]

private def shiftRoot (k : ZMod n) : Roots n → Roots n := fun z ↦
  ⟨(z.val.1, z.val.2 + ZMod.toAddCircle k), by
    rw [nsmul_add, shift_kernel, add_zero]
    exact z.property⟩

private def shiftH (k : ZMod n) : Roots n ≃ₜ Roots n where
  toFun := shiftRoot k
  invFun := shiftRoot (-k)
  left_inv
    z :=
    Subtype.ext
      (Prod.ext rfl (by change _ + ZMod.toAddCircle k + ZMod.toAddCircle (-k) = _; simp))
  right_inv
    z :=
    Subtype.ext
      (Prod.ext rfl (by change _ + ZMod.toAddCircle (-k) + ZMod.toAddCircle k = _; simp))
  continuous_toFun :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).add continuous_const)).subtype_mk
      _
  continuous_invFun :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).add continuous_const)).subtype_mk
      _

def advance (k : ZMod n) : deck (forget (n := n)) :=
  ⟨rootHomeomorph.trans ((shiftH k).trans rootHomeomorph.symm),
    by
    funext z; let w := shiftRoot k (rootHomeomorph z)
    change forget (rootHomeomorph.symm w) = forget z
    exact congrArg (fun r : Roots n ↦ r.val.1) (rootHomeomorph.apply_symm_apply w)⟩

private lemma root_advance (k : ZMod n) (z : Marked n) :
    rootHomeomorph (advance k • z) = shiftRoot k (rootHomeomorph z) :=
  rootHomeomorph.apply_symm_apply _

private lemma shift_rank (u : Ordered n) (i j : Fin n) :
    advance ((idx u i j).val : ZMod n) • marked u i = marked u j := by
  apply rootHomeomorph.injective; rw [root_advance]; apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rfl
  change (meanRoot (marked u i)).val.2 + ZMod.toAddCircle _ = (meanRoot (marked u j)).val.2
  rw [root_marked, root_marked, mean_change u i j, ZMod.toAddCircle_natCast]

private lemma advance_free (x : Marked n) {k l : ZMod n}
    (h : advance k • x = advance l • x) : k = l := by
  have e := congrArg (fun z : Marked n ↦ (rootHomeomorph z).val.2) h
  simp only [root_advance] at e; exact ZMod.toAddCircle_injective _ (add_left_cancel e)

private lemma advance_transitive {x y : Marked n} (h : forget x = forget y) :
    ∃ k : ZMod n, advance k • x = y := by
  obtain ⟨u, i, rfl⟩ := present x; obtain ⟨w, j, rfl⟩ := present y
  obtain ⟨e, rfl⟩ := enum_exists (Quotient.exact h)
  refine ⟨_, (shift_rank u i (e j)).trans ?_⟩
  exact Subtype.ext (Prod.ext (perm_eq ..).symm rfl)

private instance pathShape : PathConnectedSpace (Shape n) := by
  let S : Set (Fin n → ℝ) := {d | StrictMono d ∧ d 0 = 0 ∧ ∀ i, d i ∈ Ico 0 (0 + 1)}
  change PathConnectedSpace S
  apply (isPathConnected_iff_pathConnectedSpace (F := S)).mp; apply Convex.isPathConnected
  · intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · intro i j h; change a * x i + b * y i < a * x j + b * y j
      have h1 := hx.1 h; have h2 := hy.1 h; rcases ha.eq_or_lt with rfl | hpos
      · simp_all
      · exact
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 hpos)
            (mul_le_mul_of_nonneg_left h2.le hb)
    · change a * x 0 + b * y 0 = 0; rw [hx.2.1, hy.2.1]; ring
    · intro i; obtain ⟨hx₀, hx₁⟩ := hx.2.2 i; obtain ⟨hy₀, hy₁⟩ := hy.2.2 i
      change a * x i + b * y i ∈ Ico 0 (0 + 1)
      constructor; · positivity
      · have ht := (lerp_mem (t := ⟨b, hb, by linarith⟩) ⟨hx₀, hx₁⟩ ⟨hy₀, hy₁⟩).2
        unfold lerp at ht; dsimp at ht; rwa [show 1 - b = a by linarith] at ht
  · exact ⟨_, (shape (poly (n := n) 0) 0).property⟩

instance pathMarked : PathConnectedSpace (Marked n) :=
  coordinates.symm.surjective.pathConnectedSpace coordinates.symm.continuous

/-- **The deck group of the marked circle configuration cover is cyclic.**

For $n\ge1$, the full deck group of the map forgetting the mark on an unordered configuration
of $n$ distinct circle points is isomorphic to $\mathbb Z/n$. Adding $k/n$ to the mean root
sends the mark forward by $k$ places in positive cyclic order. These transformations are free
and transitive on every fiber, and connectedness of the marked space rules out further deck
transformations.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §4.K, after Example 4K.4, pp. 481–482, for the full symmetric power.
The distinct-point result here is derived separately. -/
def deckEquiv : Multiplicative (ZMod n) ≃* deck (forget (n := n)) := by
  let hom : Multiplicative (ZMod n) →* deck (forget (n := n)) :=
    { toFun := fun k ↦ advance k.toAdd
      map_one' := by
        apply Subtype.ext; apply Homeomorph.ext; intro z
        apply rootHomeomorph.injective
        change rootHomeomorph (advance (0 : ZMod n) • z) = _; rw [root_advance]
        apply Subtype.ext; refine Prod.ext (by rfl) ?_
        change _ + ZMod.toAddCircle (0 : ZMod n) = _; simp
      map_mul' := by
        intro k l; apply Subtype.ext; apply Homeomorph.ext; intro z
        apply rootHomeomorph.injective
        change
          rootHomeomorph (advance (k.toAdd + l.toAdd) • z) =
            rootHomeomorph (advance k.toAdd • (advance l.toAdd • z))
        rw [root_advance, root_advance, root_advance]; apply Subtype.ext
        refine Prod.ext (by rfl) ?_
        change
          (rootHomeomorph z).val.2 + ZMod.toAddCircle (k.toAdd + l.toAdd) =
            (rootHomeomorph z).val.2 + ZMod.toAddCircle l.toAdd + ZMod.toAddCircle k.toAdd
        rw [map_add]; abel }
  let x := marked (poly (n := n) 0) 0
  refine
    MulEquiv.ofBijective hom
      ⟨fun {k l} h ↦
        Multiplicative.toAdd.injective
          (advance_free x (congrArg (fun d : deck (forget (n := n)) ↦ d • x) h)),
        fun d ↦ ?_⟩
  obtain ⟨k, hk⟩ := advance_transitive (deck.proj_smul d x).symm
  exact ⟨Multiplicative.ofAdd k, covering.deck_eq_of_smul_eq hk⟩

private lemma power_lift (z : UnitAddCircle) (r : ℝ) :
    n • (z + (↑(r / n) : UnitAddCircle)) = n • z + ↑r := by
  rw [nsmul_add, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_comm (n : ℝ),
    div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne n)]

private lemma path_transport {b : Base n} (γ : Path b b) (x : forget ⁻¹' { b }) :
    (covering.monodromy (.mk γ) x).val =
      advance (((windingEquiv b (.of (.mk γ))).toAdd : ℤ) : ZMod n) • x.val := by
  let q := γ.map total.continuous
  obtain ⟨r, hr⟩ := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).surjective (total b)
  let c := AddCircle.isCoveringMap_coe (1 : ℝ)
  have h₀ : (↑r : UnitAddCircle) = q 0 := hr.trans q.source.symm
  let L := c.liftPath q.toContinuousMap r h₀.symm
  have hl (t : unitInterval) : (↑(L t) : UnitAddCircle) = total (γ t) :=
    congrFun (c.liftPath_lifts ..) t
  let z := rootHomeomorph x.val
  have base : z.val.1 = b := x.property
  let up : C(unitInterval, Roots n) :=
    ⟨fun t ↦
      ⟨(γ t, z.val.2 + ↑((L t - L 0) / n)), by
        rw [power_lift, z.property, base, AddCircle.coe_sub, hl, hl, γ.source]; abel⟩,
      by
      apply Continuous.subtype_mk
      exact
        γ.continuous.prodMk
          (continuous_const.add
            ((AddCircle.continuous_mk' _).comp
              ((L.continuous.sub continuous_const).div_const _)))⟩
  let path :=
    (⟨rootHomeomorph.symm, rootHomeomorph.symm.continuous⟩ : C(Roots n, Marked n)).comp up
  have eqp : forget ∘ path = γ := by
    funext t
    exact congrArg (fun a : Roots n ↦ a.val.1) (rootHomeomorph.apply_symm_apply (up t))
  have start : path 0 = x.val :=
    by
    apply rootHomeomorph.injective; change rootHomeomorph (rootHomeomorph.symm (up 0)) = _
    rw [rootHomeomorph.apply_symm_apply]
    exact
      Subtype.ext
        (Prod.ext (γ.source.trans base.symm)
          (by change _ + (↑((L 0 - L 0) / n) : UnitAddCircle) = _; simp [z]))
  rw [covering.monodromy_eq_apply_one (e := x) (Γ := path) eqp start]
  apply rootHomeomorph.injective
  change rootHomeomorph (rootHomeomorph.symm (up 1)) = _
  rw [rootHomeomorph.apply_symm_apply, root_advance]
  apply Subtype.ext; refine Prod.ext (γ.target.trans base.symm) ?_
  change z.val.2 + ↑((L 1 - L 0) / n) = z.val.2 + ZMod.toAddCircle _
  rw [ZMod.toAddCircle_intCast, winding_apply]; congr 2
  have turn := AddCircle.windingNumber_eq_div q L (funext hl); rw [div_one] at turn
  change _ = ↑(AddCircle.windingNumber (.of (.mk q))) / (n : ℝ); rw [turn]

/-- **Winding the total configuration advances the marked sheet by its winding number.**

Let a loop of unordered configurations of $n\ge1$ distinct points of the circle start at $b$,
and choose one of its points as initial mark. In the forward monodromy convention, if the loop
formed by summing the points has winding number $w\in\mathbb Z$, the terminal mark is obtained
by advancing the initial mark $w$ places in the positive cyclic order, modulo $n$. In
particular the positive generator advances once, and a negative winding advances in the reverse
direction.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §4.K, after Example 4K.4, pp. 481–482, for the full symmetric power.
The distinct-point result here is derived separately. -/
theorem transport {b : Base n} (g : FundamentalGroup (Base n) b) (x : forget ⁻¹' { b }) :
    (covering.monodromy g.asHom x).val =
      advance (((windingEquiv b g).toAdd : ℤ) : ZMod n) • x.val := by
  obtain ⟨γ, h⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
  obtain rfl : g = .of (.mk γ) := CategoryTheory.End.ext h.symm
  exact path_transport γ x

/-- **A continuous global choice of a point of a circle configuration exists only for one point.**

For $n\ge1$, forgetting the distinguished point of an unordered configuration of $n$ distinct
circle points admits a continuous section if and only if $n=1$. A section would give a mark
fixed by transport around every loop, but a winding-one loop acts by one cyclic step on all the
sheets.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §4.K, after Example 4K.4, pp. 481–482, for the full symmetric power.
The distinct-point result here is derived separately. -/
theorem section_iff : (∃ s : C(Base n, Marked n), ∀ b, forget (s b) = b) ↔ n = 1 := by
  constructor
  · rintro ⟨s, hs⟩; let b := unordered (poly (n := n) 0)
    let g := (windingEquiv b).symm (Multiplicative.ofAdd (1 : ℤ))
    let x : forget ⁻¹' { b } := ⟨s b, hs b⟩
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
    have fixed : (covering.monodromy g.asHom x).val = x.val := by
      rw [← hγ,
        covering.monodromy_eq_apply_one (e := x) (Γ := s.comp γ.toContinuousMap)
          (funext fun t ↦ hs (γ t)) (congrArg s γ.source)]
      exact congrArg s γ.target
    rw [transport] at fixed
    have h1 : advance (1 : ZMod n) • x.val = x.val := by simpa [g] using fixed
    have h0 : advance (0 : ZMod n) • x.val = x.val := by
      apply rootHomeomorph.injective
      rw [root_advance]
      exact
        Subtype.ext
          (Prod.ext (by rfl) (by change _ + ZMod.toAddCircle (0 : ZMod n) = _; simp))
    have e := advance_free x.val (h1.trans h0.symm)
    by_contra hn; have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr hn
    exact one_ne_zero e
  · rintro rfl
    let f : C(Base 1, Roots 1) :=
      ⟨fun b ↦ ⟨(b, total b), one_smul _ _⟩,
        (continuous_id.prodMk total.continuous).subtype_mk _⟩
    exact
      ⟨(⟨rootHomeomorph.symm, rootHomeomorph.symm.continuous⟩ : C(Roots 1, Marked 1)).comp
          f,
        fun b ↦
        congrArg (fun z : Roots 1 ↦ z.val.1) (rootHomeomorph.apply_symm_apply (f b))⟩

/-! ## The open simplex of gaps -/

abbrev Gaps (n : ℕ) :=
  { g : Fin n → ℝ // (∀ i, 0 < g i) ∧ ∑ i, g i = 1 }

private def boundary (d : Shape n) (k : ℕ) : ℝ :=
  if h : k < n then d.val ⟨k, h⟩ else 1

private def entry (g : Fin n → ℝ) (k : ℕ) :=
  if h : k < n then g ⟨k, h⟩ else 0

private def partialSum (g : Fin n → ℝ) (k : ℕ) :=
  ∑ i ∈ Finset.range k, entry g i

omit [NeZero n] in
private lemma prefix_succ (g : Fin n → ℝ) (k : ℕ) :
    partialSum g (k + 1) = partialSum g k + entry g k :=
  Finset.sum_range_succ _ _

omit [NeZero n] in
private lemma prefix_n (g : Gaps n) : partialSum g.val n = 1 := by
  rw [partialSum, ← Fin.sum_univ_eq_sum_range]; simpa [entry] using g.property.2

private def gaps (d : Shape n) : Gaps n :=
  ⟨fun i ↦ boundary d (i.val + 1) - d.val i,
    by
    constructor
    · intro i; apply sub_pos.mpr; unfold boundary; split
      · exact d.property.1 (show i < ⟨i.val + 1, _⟩ by exact Nat.lt_succ_self _)
      · simpa using (d.property.2.2 i).2
    · have eq (i : Fin n) : d.val i = boundary d i.val := by simp [boundary]
      simp_rw [eq]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ boundary d (k + 1) - boundary d k),
        Finset.sum_range_sub]
      simp [boundary, Nat.pos_of_ne_zero (NeZero.ne n), d.property.2.1]⟩

private def sums (g : Gaps n) : Shape n := by
  let a (i : Fin (n + 1)) := partialSum g.val i.val
  have strict : StrictMono a :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      change partialSum g.val i.val < partialSum g.val (i.val + 1); rw [prefix_succ]
      simp [entry, g.property.1]
  refine ⟨fun i ↦ a i.castSucc, strict.comp Fin.strictMono_castSucc, ?_, fun i ↦ ?_⟩
  · simp [a, partialSum]
  · have z : a 0 = 0 := by simp [a, partialSum]
    have top : a (Fin.last n) = 1 := prefix_n g
    exact
      ⟨z ▸ strict.monotone (Fin.zero_le i.castSucc), by
        rw [zero_add, ← top]
        exact strict (Fin.castSucc_lt_last i)⟩

private lemma prefix_gaps (d : Shape n) {k : ℕ} (hk : k ≤ n) :
    partialSum (gaps d).val k = boundary d k := by
  induction k with
  | zero => simp [partialSum, boundary, Nat.pos_of_ne_zero (NeZero.ne n), d.property.2.1]
  | succ k ih =>
    have h : k < n := hk; rw [prefix_succ, ih (Nat.le_of_lt h)]
    simp only [entry, dite_eq_left h]
    change boundary d k + (boundary d (k + 1) - d.val ⟨k, h⟩) = _
    rw [show boundary d k = _ from dite_eq_left h]; abel

private lemma boundary_sums (g : Gaps n) {k : ℕ} (hk : k ≤ n) :
    boundary (sums g) k = partialSum g.val k := by
  unfold boundary; split
  · rfl
  · rename_i hn; rw [show k = n by omega, prefix_n]

private def gapChart : Shape n ≃ₜ Gaps n where
  toFun := gaps
  invFun := sums
  left_inv
    d :=
    Subtype.ext
      (funext fun i ↦ by
        change partialSum (gaps d).val i.val = d.val i
        rw [prefix_gaps d i.isLt.le]; simp [boundary])
  right_inv
    g :=
    Subtype.ext
      (funext fun i ↦ by
        change boundary (sums g) (i.val + 1) - partialSum g.val i.val = g.val i
        rw [boundary_sums g i.isLt, prefix_succ]; simp [entry])
  continuous_toFun := by
    apply Continuous.subtype_mk; apply continuous_pi; intro i
    change Continuous (fun d : Shape n ↦ boundary d (i.val + 1) - d.val i); unfold boundary
    split
    · exact
        ((continuous_apply _).comp continuous_subtype_val).sub
          ((continuous_apply _).comp continuous_subtype_val)
    · exact continuous_const.sub ((continuous_apply _).comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk; apply continuous_pi; intro i
    change Continuous fun g : Gaps n ↦ partialSum g.val i.val; apply continuous_finsetSum
    intro j _; unfold entry; split
    · exact (continuous_apply _).comp continuous_subtype_val
    · exact continuous_const

/-- **A marked circle configuration is a circular mean and a positive gap vector.**

For $n\ge1$, the space of unordered configurations of $n$ distinct points on the oriented
circle with one distinguished point is homeomorphic to $T\times\{(g_0,\ldots,g_{n-1}):g_i>0,\
\sum_i g_i=1\}$. The circle coordinate is the mean of a cyclically ordered list of lifts
starting at the mark, reduced modulo one. The gaps are in positive order beginning at that
point, including the last gap across the cut. For one point the unique gap is one. There is no
assertion about configurations with zero gaps.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §4.K, after Example 4K.4, pp. 481–482, for the full symmetric power.
The distinct-point result here is derived separately. -/
def gapCoordinates : Marked n ≃ₜ UnitAddCircle × Gaps n :=
  coordinates.trans ((Homeomorph.refl _).prodCongr gapChart)

lemma rooted_point (u : Ordered n) (i : Fin n) :
    (meanRoot (marked u i)).val.2 =
      u.val i +
        ↑((∑ j, (AddCircle.equivIco (1 : ℝ) 0 (u.val j - u.val i)).val) / (n : ℝ)) :=
  root_marked ..

lemma root_over (x : Marked n) : (rootHomeomorph x).val.1 = forget x := by rfl

lemma deckEquiv_apply (k : Multiplicative (ZMod n)) : deckEquiv k = advance k.toAdd := by rfl

lemma advance_mark (k : ZMod n) (x : Marked n) :
    (advance k • x).val.2 = x.val.2 + ↑((coordinates x).2.val ⟨k.val, k.val_lt⟩) := by
  induction x using marked_ind with
  | h u i =>
    let a : Fin n := ⟨k.val, k.val_lt⟩; let j := (idx u i).symm a
    have e : ((idx u i j).val : ZMod n) = k := by simp [j, a]
    rw [← e, shift_rank, e]; change v u j = v u i + ↑((shapeAt (marked u i)).val a)
    rw [shape_marked]; change v u j = v u i + ↑(offset u i j); rw [offCast]; abel

def fiberEquiv (u : Ordered n) : (forget ⁻¹' {unordered u}) ≃ Fin n := by
  let f (i : Fin n) : forget ⁻¹' {unordered u} := ⟨marked u i, rfl⟩
  refine
    (Equiv.ofBijective f
        ⟨fun i j h ↦ u.property (congrArg (fun x ↦ x.val.val.2) h), ?_⟩).symm
  rintro ⟨⟨⟨b, p⟩, hp⟩, h⟩; change b = unordered u at h; subst b; obtain ⟨i, hi⟩ := hp
  exact ⟨i, Subtype.ext (Subtype.ext (Prod.ext rfl hi))⟩

private abbrev slot (k : ZMod n) : Fin n :=
  ⟨k.val, k.val_lt⟩

def gapLength (z : Marked n) (k : ZMod n) :=
  (gapCoordinates z).2.val (slot k)

private lemma boundary_next (d : Shape n) (k : ZMod n) :
    (↑(boundary d (k.val + 1)) : UnitAddCircle) = ↑(d.val (slot (k + 1))) := by
  have eq : k + 1 = ((k.val + 1 : ℕ) : ZMod n) := by simp
  by_cases h : k.val + 1 < n
  · have hv : (k + 1).val = k.val + 1 := eq ▸ ZMod.val_natCast_of_lt h
    rw [boundary, dite_eq_left h,
      show (⟨k.val + 1, h⟩ : Fin n) = slot (k + 1) from Fin.ext hv.symm]
  · have hn : k.val + 1 = n := by have := k.val_lt; omega
    have hz : k + 1 = 0 := by rw [eq, hn, ZMod.natCast_self]
    rw [boundary, dite_eq_right h, hz, show slot (0 : ZMod n) = 0 from Fin.ext (by simp),
      d.property.2.1, AddCircle.coe_period, AddCircle.coe_zero]

private lemma advance_add (k l : ZMod n) (z : Marked n) :
    advance k • (advance l • z) = advance (k + l) • z := by
  have e := deckEquiv.map_mul (Multiplicative.ofAdd k) (Multiplicative.ofAdd l)
  exact congrArg (fun h : deck (forget (n := n)) ↦ h • z) e.symm

private lemma gap_cast (z : Marked n) (k : ZMod n) :
    (↑(gapLength z k) : UnitAddCircle) =
      (advance (k + 1) • z).val.2 - (advance k • z).val.2 := by
  let d := (coordinates z).2
  change (↑(boundary d (k.val + 1) - d.val (slot k)) : UnitAddCircle) = _
  rw [AddCircle.coe_sub, boundary_next, advance_mark, advance_mark]
  change _ = z.val.2 + ↑(d.val (slot (k + 1))) - (z.val.2 + ↑(d.val (slot k))); abel

private lemma gap_mem (z : Marked n) (k : ZMod n) : gapLength z k ∈ Ioc 0 (0 + 1) := by
  let g := (gapCoordinates z).2
  refine ⟨g.property.1 _, ?_⟩; rw [zero_add, ← g.property.2]
  exact Finset.single_le_sum (fun i _ ↦ (g.property.1 i).le) (Finset.mem_univ (slot k))

lemma gap_advance (l k : ZMod n) (z : Marked n) :
    gapLength (advance l • z) k = gapLength z (k + l) := by
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ioc (gap_mem ..) (gap_mem ..)).mp
  rw [gap_cast, gap_cast, advance_add, advance_add]; rw [add_right_comm k 1 l]

lemma center_advance (k : ZMod n) (z : Marked n) :
    (gapCoordinates (advance k • z)).1 = (gapCoordinates z).1 + ZMod.toAddCircle k :=
  congrArg (fun r : Roots n ↦ r.val.2) (root_advance k z)

omit [NeZero n] in
lemma marked_point (u : Ordered n) (i : Fin n) : (marked u i).val.2 = u.val i := by rfl

omit [NeZero n] in
lemma forget_marked (u : Ordered n) (i : Fin n) : forget (marked u i) = unordered u := by rfl

omit [NeZero n] in
lemma points_unordered (u : Ordered n) : points (unordered u) = range u.val := by rfl

lemma equiv_root (z : Marked n) : rootHomeomorph z = meanRoot z := by rfl

lemma gap_center (z : Marked n) : (gapCoordinates z).1 = (meanRoot z).val.2 := by rfl

lemma polygon_points {q : UnitAddCircle} (x : UnitAddCircle) :
    x ∈ points (polygon (n := n) q) ↔
      n • x = q - (↑(∑ i : Fin n, (i.val : ℝ) / n) : UnitAddCircle) :=
  by
  obtain ⟨p, rfl⟩ := (powOpen n).surjective q; change x ∈ points (polygon (n • p)) ↔ _
  rw [polygon_pow, points_unordered, poly_range]; change n • x = n • (p - ↑(center n)) ↔ _
  rw [nsmul_sub, ← AddCircle.coe_nsmul, nsmul_eq_mul, center, mul_comm (n : ℝ),
    div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne n)]
  rfl

lemma gapLength_apply (z : Marked n) (k : ZMod n) :
    gapLength z k = (gapCoordinates z).2.val ⟨k.val, k.val_lt⟩ := by rfl

lemma winding_transport {b : Base n} (w : ℤ) (x : forget ⁻¹' { b }) :
    (covering.monodromy ((windingEquiv b).symm (Multiplicative.ofAdd w)).asHom x).val =
      advance (w : ZMod n) • x.val :=
  by rw [transport]; simp

omit [NeZero n] in
lemma degree (b : Base n) : Nat.card (forget ⁻¹' { b }) = n := by
  induction b using Quotient.inductionOn with
  | _ u => exact (Nat.card_congr (fiberEquiv u)).trans (Nat.card_fin n)

lemma mark_eq_iff (k l : ZMod n) (z : Marked n) : advance k • z = advance l • z ↔ k = l :=
  ⟨advance_free z, fun h ↦ h ▸ rfl⟩

lemma advance_zero (z : Marked n) : advance (0 : ZMod n) • z = z := by
  apply rootHomeomorph.injective; rw [root_advance]
  exact
    Subtype.ext (Prod.ext (by rfl) (by change _ + ZMod.toAddCircle (0 : ZMod n) = _; simp))

theorem successor_point (z : Marked n) :
    (advance (1 : ZMod n) • z).val.2 = z.val.2 + (gapLength z 0 : UnitAddCircle) := by
  have h := gap_cast z 0
  rw [zero_add, advance_zero] at h
  rw [h]; abel

end CircleConfiguration

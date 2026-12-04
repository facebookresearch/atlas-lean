/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

import Mathlib.SetTheory.Cardinal.Regular

/-!
# Cardinal exponentiation and cofinality

This file gives bounds on cardinal powers from bounds on smaller bases, including
a computation of countable powers below the cofinality of the base. It also proves
a Silver-type step for the Singular Cardinals Hypothesis and shows that the
non-minimal limit points form a club in well-orders of uncountable cofinality.
The hypotheses below a cutoff restrict the quantifiers of
`MetaMathlibExt.SingularCardinalsHypothesis` to cardinals below that cutoff.

The proofs are promoted from this repository's FormalizedPapers module
`FormalizedPapers.Logic.Viale2008.CoveringProperties.ProperForcingSCH`, which
formalizes Corollary 13 of Matteo Viale's *A Family of Covering Properties*.
-/

public section

open scoped Cardinal

universe u

/-- In a well-order of uncountable cofinality, the non-minimal limit points form a club. -/
theorem Order.isClub_setOf_isSuccLimit {α : Type u} [LinearOrder α] [WellFoundedLT α]
    (hcf : ℵ₀ < Order.cof α) :
    IsClub {a : α | Order.IsSuccLimit a} := by
  classical
  have : Nonempty α := Order.cof_ne_zero_iff.mp (Cardinal.aleph0_pos.trans hcf).ne'
  have : NoMaxOrder α :=
    (noTopOrder_iff_noMaxOrder α).mp (Order.one_lt_cof_iff.mp (Cardinal.one_lt_aleph0.trans hcf))
  let := WellFoundedLT.toOrderBot α
  let := WellFoundedLT.conditionallyCompleteLinearOrderBot α
  let := SuccOrder.ofLinearWellFoundedLT α
  refine ⟨?_, fun a => ?_⟩
  · intro T hT hTne _ b hb
    refine ⟨?_, Order.isSuccPrelimit_of_succ_lt (fun c hc => ?_)⟩
    · intro hmin
      obtain ⟨t, ht⟩ := hTne
      have heq : t = b := (hb.1 ht).antisymm (hmin (hb.1 ht))
      exact (hT ht).not_isMin (heq ▸ hmin)
    · obtain ⟨t, ht, hct, htb⟩ := hb.exists_between hc
      exact ((hT ht).succ_lt hct).trans_le htb
  · let f : ℕ → α := fun n => (Order.succ^[n]) a
    have hf : StrictMono f := by
      apply strictMono_nat_of_lt_succ
      intro n
      change (Order.succ^[n]) a < (Order.succ^[n + 1]) a
      rw [Function.iterate_succ_apply']
      exact Order.lt_succ (f n)
    have hbd : BddAbove (Set.range f) := by
      apply BddAbove.of_not_isCofinal
      intro h
      have hi := (Cardinal.lift_le.mpr (Order.cof_le h)).trans
        (Cardinal.mk_range_le_lift (f := f))
      exact hcf.not_ge (by simpa using hi)
    have hlub : IsLUB (Set.range f) (sSup (Set.range f)) :=
      isLUB_csSup (Set.range_nonempty f) hbd
    have hlt (n : ℕ) : f n < sSup (Set.range f) :=
      (hf (Nat.lt_succ_self n)).trans_le (hlub.1 (Set.mem_range_self _))
    refine ⟨sSup (Set.range f), ⟨?_, ?_⟩, hlub.1 (Set.mem_range_self 0)⟩
    · intro hm
      exact (hlt 0).not_ge (hm (hlt 0).le)
    · apply Order.isSuccPrelimit_iff_forall_lt_nonempty_Ioo.mpr
      intro b hb
      obtain ⟨_, ⟨n, rfl⟩, hbn, _⟩ := hlub.exists_between hb
      exact ⟨f n, hbn, hlt n⟩

namespace Cardinal

private theorem sch_lower_bound {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    Order.succ κ + (2 : Cardinal.{u}) ^ κ.ord.cof ≤ κ ^ κ.ord.cof := by
  have htwo : (2 : Cardinal.{u}) ≤ κ := Cardinal.natCast_le_aleph0.trans hκ
  have hinf : ℵ₀ ≤ Order.succ κ := hκ.trans (Order.le_succ κ)
  rw [Cardinal.add_eq_max hinf]
  exact max_le (Order.succ_le_of_lt (Cardinal.lt_power_cof_ord hκ))
    (Cardinal.power_le_power_right htwo)

private theorem sch_of_small_cardinal {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hsmall : κ ≤ (2 : Cardinal.{u}) ^ κ.ord.cof) :
    κ ^ κ.ord.cof = Order.succ κ + (2 : Cardinal.{u}) ^ κ.ord.cof := by
  apply le_antisymm _ (sch_lower_bound hκ)
  have hcof : ℵ₀ ≤ κ.ord.cof := by
    rw [Ordinal.aleph0_le_cof_iff, Ordinal.one_lt_cof_iff]
    exact Cardinal.isSuccLimit_ord hκ
  calc
    κ ^ κ.ord.cof ≤ ((2 : Cardinal.{u}) ^ κ.ord.cof) ^ κ.ord.cof :=
      Cardinal.power_le_power_right hsmall
    _ = (2 : Cardinal.{u}) ^ κ.ord.cof := by
      rw [← Cardinal.power_mul, Cardinal.mul_eq_self hcof]
    _ ≤ Order.succ κ + (2 : Cardinal.{u}) ^ κ.ord.cof :=
      self_le_add_left _ _

private theorem sch_of_regular {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    κ ^ κ.ord.cof = Order.succ κ + (2 : Cardinal.{u}) ^ κ.ord.cof := by
  apply sch_of_small_cardinal hκ.aleph0_le
  rw [hκ.cof_ord]
  exact (Cardinal.cantor κ).le

private theorem sch_arithmetic_of_local {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hsch : κ.ord.cof < κ → (2 : Cardinal.{u}) ^ κ.ord.cof < κ → κ ^ κ.ord.cof = Order.succ κ) :
    κ ^ κ.ord.cof = Order.succ κ + (2 : Cardinal.{u}) ^ κ.ord.cof := by
  by_cases hreg : κ.IsRegular
  · exact sch_of_regular hreg
  by_cases hsmall : κ ≤ (2 : Cardinal.{u}) ^ κ.ord.cof
  · exact sch_of_small_cardinal hκ hsmall
  have hlarge := lt_of_not_ge hsmall
  rw [hsch (IsSingular.of_not_isRegular hκ hreg).cof_ord_lt hlarge,
    Cardinal.add_eq_max (hκ.trans (Order.le_succ κ)), max_eq_left (hlarge.le.trans (Order.le_succ κ))]

private theorem function_cardinal_cover_bound {α β ι : Type u} (K : ι → Set α)
    (hcover : ∀ f : β → α, ∃ i, ∀ b, f b ∈ K i) :
    #α ^ #β ≤ Cardinal.sum (fun i => #(K i) ^ #β) := by
  classical
  choose d hd using hcover
  let g : (β → α) → (Σ i, β → K i) := fun f => ⟨d f, fun b => ⟨f b, hd f b⟩⟩
  have hg : Function.Injective g := by
    intro f f' h
    exact funext (fun b => congrArg (fun z : (Σ i, β → K i) => (z.2 b).val) h)
  simpa only [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.mk_sigma] using
    Cardinal.mk_le_of_injective hg

private theorem power_le_of_lt_cofinality {κ τ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hcf : τ < κ.ord.cof) (hsmall : ∀ μ < κ, μ ^ τ ≤ κ) : κ ^ τ ≤ κ := by
  let α := κ.ord.ToType
  let β := τ.ord.ToType
  have hbound : ∀ f : β → α, ∃ a : α, ∀ b, f b ∈ Set.Iio a := by
    intro f
    have hnc : ¬ IsCofinal (Set.range f) := by
      intro h
      have hle := (Order.cof_le h).trans (Cardinal.mk_range_le (f := f))
      rw [Ordinal.cof_toType, Cardinal.mk_ord_toType] at hle
      exact hcf.not_ge hle
    obtain ⟨a, ha⟩ := not_isCofinal_iff.mp hnc
    exact ⟨a, fun b => ha (f b) (Set.mem_range_self b)⟩
  have hi := function_cardinal_cover_bound (β := β) (Set.Iio : α → Set α) hbound
  rw [Cardinal.mk_ord_toType, Cardinal.mk_ord_toType] at hi
  calc
    κ ^ τ ≤ Cardinal.sum (fun a : α => #(Set.Iio a) ^ τ) := hi
    _ ≤ Cardinal.sum (fun _ : α => κ) := Cardinal.sum_le_sum _ _ (fun a => hsmall _
      (by simpa [α] using Cardinal.mk_Iio_lt a (by simp [α])))
    _ = κ * κ := by rw [Cardinal.sum_const', Cardinal.mk_ord_toType]
    _ = κ := Cardinal.mul_eq_self hκ

/-- If the cofinality of an infinite cardinal `κ` is uncountable and every smaller
cardinal has countable power at most `κ`, then `κ ^ ℵ₀ = κ`. -/
theorem power_aleph0_eq_of_lt_cof_ord {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hcf : ℵ₀ < κ.ord.cof) (hsmall : ∀ μ < κ, μ ^ ℵ₀ ≤ κ) : κ ^ ℵ₀ = κ :=
  (power_le_of_lt_cofinality hκ hcf hsmall).antisymm (Cardinal.self_le_power κ Cardinal.one_le_aleph0)

/-- If every base below an infinite cardinal `κ` has `τ`-th power at most `κ`, then `κ ^ τ`
is at most `κ` raised to its cofinality. -/
theorem power_le_power_cof_ord_of_forall_lt {κ τ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hsmall : ∀ μ < κ, μ ^ τ ≤ κ) : κ ^ τ ≤ κ ^ κ.ord.cof := by
  classical
  let α := κ.ord.ToType
  let β := τ.ord.ToType
  obtain ⟨T, hT, hTc⟩ := Order.exists_cof_eq α
  have hTc' : #T = κ.ord.cof := hTc.trans (Ordinal.cof_toType _)
  let g : (β → α) → (∀ a : T, β → Option (Set.Iic a.val)) := fun f a b =>
    if h : f b ≤ a.val then some ⟨f b, h⟩ else none
  have hg : Function.Injective g := by
    intro f f' heq
    funext b
    obtain ⟨a, ha, hfa⟩ := hT (f b)
    have he := congrArg (fun z : (∀ a : T, β → Option (Set.Iic a.val)) => z ⟨a, ha⟩ b) heq
    change (if h : f b ≤ a then some (⟨f b, h⟩ : Set.Iic a) else none) =
      (if h : f' b ≤ a then some (⟨f' b, h⟩ : Set.Iic a) else none) at he
    rw [dite_eq_left hfa] at he
    split_ifs at he with hf'a
    · exact congrArg Subtype.val (Option.some.inj he)
  have hi := Cardinal.mk_le_of_injective hg
  rw [Cardinal.mk_arrow, Cardinal.mk_ord_toType, Cardinal.mk_ord_toType,
    Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_pi] at hi
  calc
    κ ^ τ ≤ Cardinal.prod (fun a : T => #(β → Option (Set.Iic a.val))) := hi
    _ ≤ Cardinal.prod (fun _ : T => κ) := Cardinal.prod_le_prod _ _ (fun a => by
      rw [Cardinal.mk_arrow, Cardinal.mk_option, Cardinal.mk_ord_toType,
        Cardinal.lift_id, Cardinal.lift_id]
      exact hsmall _ (Cardinal.add_one_lt_of_lt hκ
        (by simpa [α] using Cardinal.mk_Iic_lt a.val (by simp [α]) (by simpa [α] using hκ))))
    _ = κ ^ κ.ord.cof := by rw [Cardinal.prod_const', hTc']

/-- If the Singular Cardinals Hypothesis holds below `Λ`, then for an infinite exponent `τ`
and a base `κ < Λ`, the power `κ ^ τ` is bounded by `max (2 ^ τ) (Order.succ κ)`. -/
theorem power_le_max_two_power_succ_of_sch_below {Λ τ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ)
    (hsch : ∀ κ : Cardinal.{u}, κ < Λ → ℵ₀ ≤ κ → κ.ord.cof < κ →
      (2 : Cardinal.{u}) ^ κ.ord.cof < κ → κ ^ κ.ord.cof = Order.succ κ) :
    ∀ κ < Λ, κ ^ τ ≤ max ((2 : Cardinal.{u}) ^ τ) (Order.succ κ) := by
  intro κ
  induction κ using WellFoundedLT.induction with
  | ind κ ih =>
    intro hκΛ
    by_cases hsmall : κ ≤ (2 : Cardinal.{u}) ^ τ
    · calc
        κ ^ τ ≤ ((2 : Cardinal.{u}) ^ τ) ^ τ := Cardinal.power_le_power_right hsmall
        _ = (2 : Cardinal.{u}) ^ τ := by rw [← Cardinal.power_mul, Cardinal.mul_eq_self hτ]
        _ ≤ max ((2 : Cardinal.{u}) ^ τ) (Order.succ κ) := le_max_left _ _
    · have hlarge : (2 : Cardinal.{u}) ^ τ < κ := lt_of_not_ge hsmall
      have hκ : ℵ₀ ≤ κ := hτ.trans ((Cardinal.cantor τ).le.trans hlarge.le)
      have hpre : ∀ μ < κ, μ ^ τ ≤ κ := fun μ hμ =>
        (ih μ hμ (hμ.trans hκΛ)).trans (max_le hlarge.le (Order.succ_le_of_lt hμ))
      obtain hcf | hcf := lt_or_ge τ κ.ord.cof
      · exact (power_le_of_lt_cofinality hκ hcf hpre).trans
          ((Order.le_succ κ).trans (le_max_right _ _))
      · calc
          κ ^ τ ≤ κ ^ κ.ord.cof := power_le_power_cof_ord_of_forall_lt hκ hpre
          _ = Order.succ κ + (2 : Cardinal.{u}) ^ κ.ord.cof := sch_arithmetic_of_local hκ (hsch κ hκΛ hκ)
          _ ≤ Order.succ κ + (2 : Cardinal.{u}) ^ τ :=
            add_le_add le_rfl (Cardinal.power_le_power_left two_ne_zero hcf)
          _ = max ((2 : Cardinal.{u}) ^ τ) (Order.succ κ) := by
            rw [Cardinal.add_eq_max (hκ.trans (Order.le_succ κ)), max_comm]

private theorem small_insections_cardinal_bound {α : Type u} (R : α → α → Prop)
    (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ)
    (htotal : ∀ a b, a ≠ b → R a b ∨ R b a)
    (hbound : ∀ b, #{a | R a b} ≤ κ) : #α ≤ Order.succ κ := by
  classical
  by_contra! hα
  obtain ⟨S, hS⟩ := Cardinal.le_mk_iff_exists_set.mp hα.le
  let U : Set α := S ∪ ⋃ b : S, {a | R a b.val}
  have hU : #U ≤ Order.succ κ := by
    apply (Cardinal.mk_union_le _ _).trans
    apply Cardinal.add_le_of_le (hκ.trans (Order.le_succ κ)) hS.le
    calc
      #(⋃ b : S, {a | R a b.val}) ≤ Cardinal.sum (fun b : S => #{a | R a b.val}) :=
        Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : S => κ) := Cardinal.sum_le_sum _ _ (fun b => hbound b.val)
      _ = Order.succ κ * κ := by rw [Cardinal.sum_const', hS]
      _ ≤ Order.succ κ * Order.succ κ := mul_le_mul' le_rfl (Order.le_succ κ)
      _ = Order.succ κ := Cardinal.mul_eq_self (hκ.trans (Order.le_succ κ))
  have hUneq : U ≠ Set.univ := by
    intro he
    rw [he, Cardinal.mk_univ] at hU
    exact hα.not_ge hU
  have hex : ∃ a, a ∉ U := by
    by_contra! h
    exact hUneq (Set.eq_univ_of_forall h)
  obtain ⟨a, ha⟩ := hex
  have hsub : S ⊆ {b | R b a} := by
    intro b hb
    have hab : a ≠ b := by
      rintro rfl
      exact ha (Or.inl hb)
    obtain h | h := htotal a b hab
    · exact (ha (Or.inr (Set.mem_iUnion.mpr ⟨⟨b, hb⟩, h⟩))).elim
    · exact h
  have hi := (Cardinal.mk_le_mk_of_subset hsub).trans (hbound a)
  rw [hS] at hi
  exact (Order.lt_succ κ).not_ge hi

private theorem stationary_ordering_total {α X : Type u} [LinearOrder α] [WellFoundedLT α]
    [Nonempty α] {β : α → Type u} [∀ i, LinearOrder (β i)]
    (hcf : Order.cof α ≠ ℵ₀) (e : X → ∀ i, β i)
    (hne : ∀ x y, x ≠ y → ¬ IsStationary {i | e x i = e y i}) :
    ∀ x y, x ≠ y → IsStationary {i | e x i < e y i} ∨ IsStationary {i | e y i < e x i} := by
  intro x y hxy
  have hU : {i | e x i < e y i} ∪ {i | e y i < e x i} ∪ {i | e x i = e y i} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro i
    obtain h | h | h := lt_trichotomy (e x i) (e y i)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hstat : IsStationary ({i | e x i < e y i} ∪ {i | e y i < e x i} ∪
      {i | e x i = e y i}) := hU.symm ▸ IsStationary.univ
  exact (isStationary_union_iff hcf).mp
    (((isStationary_union_iff hcf).mp hstat).resolve_right (hne x y hxy))

private theorem stationary_predecessors_bound {α X : Type u} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] [Nonempty α]
    (hcf : Order.cof α ≠ ℵ₀) (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (hα : #α ≤ κ)
    (c : α → Cardinal.{u}) (hc : ∀ i, ℵ₀ ≤ c i)
    (hpow : ∀ i, c i ^ #α ≤ κ) (L : Set α) (hL : IsClub L)
    (hcont : ∀ i ∈ L, ∀ a : (c i).ord.ToType, ∃ j, j < i ∧
      (a : Ordinal.{u}) < (c j).ord)
    (e : X → ∀ i, (Order.succ (c i)).ord.ToType)
    (hne : ∀ x y, x ≠ y → ¬ IsStationary {i | e x i = e y i}) (y : X) :
    #{x | IsStationary {i | e x i < e y i}} ≤ κ := by
  classical
  let S : Set X := {x | IsStationary {i | e x i < e y i}}
  have hcard (i : α) : #(Set.Iio (e y i)) ≤ #(c i).ord.ToType := by
    rw [Cardinal.mk_ord_toType]
    apply Order.le_of_lt_succ
    simpa using Cardinal.mk_Iio_lt (e y i) (by simp)
  let t : ∀ i, Set.Iio (e y i) ↪ (c i).ord.ToType :=
    fun i => Classical.choice ((Cardinal.le_def _ _).mp (hcard i))
  have hex (x : S) : ∃ j : α, ∃ g : α → Option (c j).ord.ToType,
      IsStationary {i | (g i).isSome} ∧
      ∀ i a, g i = some a → ∃ h : e x.val i < e y i,
        (t i ⟨e x.val i, h⟩ : Ordinal.{u}) = (a : Ordinal.{u}) := by
    let T : Set α := {i | e x.val i < e y i} ∩ L
    have hs : IsStationary T := by
      intro C hC
      obtain ⟨i, hi, hiL, hiC⟩ := x.property (hL.inter hcf hC)
      exact ⟨i, ⟨hi, hiL⟩, hiC⟩
    have hsel (i : T) : ∃ j, j < i.val ∧
        (t i.val ⟨e x.val i.val, i.property.1⟩ : Ordinal.{u}) < (c j).ord :=
      hcont i.val i.property.2 _
    choose j hjlt hj using hsel
    let f : α → α := fun i => if h : i ∈ T then j ⟨i, h⟩ else Classical.arbitrary α
    obtain ⟨b, hb⟩ := exists_isStationary_preimage_singleton hcf hs
      (f := f) (fun i hi => by
        change (if h : i ∈ T then j ⟨i, h⟩ else Classical.arbitrary α) < i
        rw [dite_eq_left hi]
        exact hjlt ⟨i, hi⟩)
    let V : Set α := T ∩ f ⁻¹' {b}
    have hbound (i : V) :
        (t i.val ⟨e x.val i.val, i.property.1.1⟩ : Ordinal.{u}) < (c b).ord := by
      have hfb : j ⟨i.val, i.property.1⟩ = b := by
        have h := i.property.2
        change (if h : i.val ∈ T then j ⟨i.val, h⟩ else Classical.arbitrary α) = b at h
        rwa [dite_eq_left i.property.1] at h
      simpa only [hfb] using hj ⟨i.val, i.property.1⟩
    let v : V → (c b).ord.ToType := fun i =>
      Ordinal.ToType.mk ⟨(t i.val ⟨e x.val i.val, i.property.1.1⟩ : Ordinal.{u}), hbound i⟩
    let g : α → Option (c b).ord.ToType := fun i => if h : i ∈ V then some (v ⟨i, h⟩) else none
    refine ⟨b, g, ?_, ?_⟩
    · have heq : {i | (g i).isSome} = V := by
        ext i
        simp [g]
      rwa [heq]
    · intro i a hg
      by_cases hi : i ∈ V
      · have heq : v ⟨i, hi⟩ = a := by
          simpa [g, hi] using hg
        refine ⟨hi.1.1, ?_⟩
        rw [← heq]
        exact (congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply
          (⟨(t i ⟨e x.val i, hi.1.1⟩ : Ordinal.{u}), hbound ⟨i, hi⟩⟩))).symm
      · simp [g, hi] at hg
  choose b g hg hs using hex
  let F : S → (Σ b : α, α → Option (c b).ord.ToType) := fun x => ⟨b x, g x⟩
  have hF : Function.Injective F := by
    intro x x' h
    by_contra hxx
    have hxne : x.val ≠ x'.val := fun h' => hxx (Subtype.ext h')
    apply hne x.val x'.val hxne
    apply (hg x).mono
    intro i hi
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hi
    have hval := congrArg (fun z : (Σ b : α, α → Option (c b).ord.ToType) =>
      (z.2 i).map (fun a : (c z.1).ord.ToType => a.toOrd.val)) h
    change (g x i).map (fun a : (c (b x)).ord.ToType => a.toOrd.val) =
      (g x' i).map (fun a : (c (b x')).ord.ToType => a.toOrd.val) at hval
    obtain ⟨hx, htx⟩ := hs x i a ha
    cases he : g x' i with
    | none => simp [ha, he] at hval
    | some a' =>
      obtain ⟨hx', htx'⟩ := hs x' i a' he
      have hv : (a : Ordinal.{u}) = (a' : Ordinal.{u}) := by simpa [ha, he] using hval
      change e x.val i = e x'.val i
      apply congrArg Subtype.val ((t i).injective
        (a₁ := ⟨e x.val i, hx⟩) (a₂ := ⟨e x'.val i, hx'⟩) ?_)
      apply Ordinal.ToType.mk.symm.injective
      apply Subtype.ext
      exact htx.trans (hv.trans htx'.symm)
  calc
    #S ≤ #(Σ b : α, α → Option (c b).ord.ToType) := Cardinal.mk_le_of_injective hF
    _ = Cardinal.sum (fun b => #(α → Option (c b).ord.ToType)) := Cardinal.mk_sigma _
    _ ≤ Cardinal.sum (fun _ : α => κ) := Cardinal.sum_le_sum _ _ (fun b => by
      simpa [Cardinal.mk_arrow, Cardinal.mk_option, Cardinal.add_one_eq (hc b)] using hpow b)
    _ = #α * κ := Cardinal.sum_const' _ _
    _ ≤ κ * κ := mul_le_mul' hα le_rfl
    _ = κ := Cardinal.mul_eq_self hκ

private theorem stationary_function_family_bound {α X : Type u} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] [Nonempty α]
    (hcf : Order.cof α ≠ ℵ₀) (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (hα : #α ≤ κ)
    (c : α → Cardinal.{u}) (hc : ∀ i, ℵ₀ ≤ c i)
    (hpow : ∀ i, c i ^ #α ≤ κ) (L : Set α) (hL : IsClub L)
    (hcont : ∀ i ∈ L, ∀ a : (c i).ord.ToType, ∃ j, j < i ∧
      (a : Ordinal.{u}) < (c j).ord)
    (e : X → ∀ i, (Order.succ (c i)).ord.ToType)
    (hne : ∀ x y, x ≠ y → ¬ IsStationary {i | e x i = e y i}) : #X ≤ Order.succ κ := by
  exact small_insections_cardinal_bound (fun x y => IsStationary {i | e x i < e y i}) κ hκ
    (stationary_ordering_total hcf e hne)
    (stationary_predecessors_bound hcf κ hκ hα c hc hpow L hL hcont e hne)

private theorem regular_cardinal_order_of_regular {τ : Cardinal.{u}} (hτ : τ.IsRegular) :
    IsRegularCardinalOrder τ.ord.ToType := by
  constructor
  rw [Ordinal.type_toType, Ordinal.cof_toType, hτ.cof_ord]

private theorem continuous_cofinal_cardinals {κ : Cardinal.{u}} (hκ : κ.IsSingular)
    (τ : Cardinal.{u}) (hτ : τ = κ.ord.cof) (hbase : (2 : Cardinal.{u}) ^ τ < κ) :
    ∃ c : τ.ord.ToType → Cardinal.{u},
      (∀ i, (2 : Cardinal.{u}) ^ τ ≤ c i) ∧
      (∀ i, c i < κ) ∧
      Monotone c ∧
      (∀ μ < κ, ∃ i, μ < c i) ∧
      (∀ i : τ.ord.ToType, Order.IsSuccLimit i →
        ∀ a : (c i).ord.ToType, ∃ j, j < i ∧ (a : Ordinal.{u}) < (c j).ord) := by
  classical
  let α := τ.ord.ToType
  let β := κ.ord.ToType
  have hτinf : ℵ₀ ≤ τ := by
    rw [hτ, Ordinal.aleph0_le_cof_iff, Ordinal.one_lt_cof_iff]
    exact Cardinal.isSuccLimit_ord hκ.aleph0_le
  have hτreg : τ.IsRegular := by
    rw [hτ]
    exact Cardinal.isRegular_cof (Cardinal.isSuccLimit_ord hκ.aleph0_le)
  have : Nonempty α := Cardinal.nonempty_ord_toType
    (Cardinal.aleph0_pos.trans_le hτinf).ne'
  have : NoMaxOrder α := by
    apply (noTopOrder_iff_noMaxOrder α).mp
    apply Order.one_lt_cof_iff.mp
    simpa [α, hτreg.cof_ord] using Cardinal.one_lt_aleph0.trans_le hτinf
  obtain ⟨T, hT, hTc⟩ := Order.exists_cof_eq β
  have hTeq : #T = #α := by
    rw [hTc, Ordinal.cof_toType, Cardinal.mk_ord_toType, hτ]
  let e : α ≃ T := Classical.choice (Cardinal.eq.mp hTeq.symm)
  let b : α → Cardinal.{u} := fun i => Order.succ (Ordinal.card ((e i).val : Ordinal.{u}))
  have hb : ∀ i, b i < κ := by
    intro i
    apply hκ.isSuccLimit.succ_lt
    rw [← Cardinal.lt_ord]
    exact (e i).val.toOrd.property
  let c : α → Cardinal.{u} := fun i => max ((2 : Cardinal.{u}) ^ τ) (⨆ j : Set.Iio i, b j.val)
  have hc : ∀ i, c i < κ := by
    intro i
    apply max_lt hbase
    apply Cardinal.iSup_lt_of_lt_cof_ord
    · rw [← hτ]
      simpa [α] using Cardinal.mk_Iio_lt i (by simp [α])
    · exact fun j => hb j.val
  have hbc (i j : α) (hij : i < j) : b i ≤ c j :=
    (le_ciSup (f := fun k : Set.Iio j => b k.val) Cardinal.bddAbove_of_small ⟨i, hij⟩).trans
      (le_max_right _ _)
  have hmono : Monotone c := by
    intro i j hij
    apply max_le (le_max_left _ _)
    apply ciSup_le'
    intro k
    exact hbc k.val j (k.property.trans_le hij)
  refine ⟨c, fun _ => le_max_left _ _, hc, hmono, ?_, ?_⟩
  · intro μ hμ
    have hμo : μ.ord < κ.ord := Cardinal.ord_lt_ord.mpr hμ
    obtain ⟨x, hx, hμx⟩ := hT (Ordinal.ToType.mk ⟨μ.ord, hμo⟩)
    let i : α := e.symm ⟨x, hx⟩
    obtain ⟨j, hij⟩ := exists_gt i
    refine ⟨j, lt_of_lt_of_le ?_ (hbc i j hij)⟩
    have hcard : μ ≤ Ordinal.card (x : Ordinal.{u}) := by
      rw [← Cardinal.card_ord μ]
      apply Ordinal.card_le_card
      have ho := Ordinal.ToType.mk.symm.monotone hμx
      change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨μ.ord, hμo⟩)).val ≤ x.toOrd.val at ho
      simpa only [OrderIso.symm_apply_apply] using ho
    have hxi : (e i).val = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    exact hcard.trans_lt (by simpa only [b, hxi] using
      (Order.lt_succ (Ordinal.card (x : Ordinal.{u}))))
  · intro i hi a
    have ha : Ordinal.card (a : Ordinal.{u}) < c i := by
      rw [← Cardinal.lt_ord]
      exact a.toOrd.property
    obtain ha | ha := lt_max_iff.mp ha
    · obtain ⟨j, hji⟩ := not_isMin_iff.mp hi.not_isMin
      refine ⟨j, hji, ?_⟩
      rw [Cardinal.lt_ord]
      exact ha.trans_le (le_max_left _ _)
    · obtain ⟨k, hk⟩ := exists_lt_of_lt_ciSup' ha
      obtain ⟨j, hkj, hji⟩ := hi.lt_iff_nonempty_Ioo.mp k.property
      refine ⟨j, hji, ?_⟩
      rw [Cardinal.lt_ord]
      exact hk.trans_le (hbc k.val j hkj)

/-- A Silver-type step in cardinal arithmetic. If the Singular Cardinals Hypothesis holds below
an infinite cardinal `κ` of uncountable cofinality, then `κ ^ κ.ord.cof` is the sum of the
successor of `κ` and `2 ^ κ.ord.cof`. -/
theorem power_cof_ord_eq_succ_add_of_sch_below {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hcf : ℵ₀ < κ.ord.cof)
    (hsch : ∀ μ : Cardinal.{u}, μ < κ → ℵ₀ ≤ μ → μ.ord.cof < μ →
      (2 : Cardinal.{u}) ^ μ.ord.cof < μ → μ ^ μ.ord.cof = Order.succ μ) :
    κ ^ κ.ord.cof = Order.succ κ + (2 : Cardinal.{u}) ^ κ.ord.cof := by
  classical
  by_cases hreg : κ.IsRegular
  · exact sch_of_regular hreg
  by_cases hsmall : κ ≤ (2 : Cardinal.{u}) ^ κ.ord.cof
  · exact sch_of_small_cardinal hκ hsmall
  have hsing := Cardinal.IsSingular.of_not_isRegular hκ hreg
  have hlarge : (2 : Cardinal.{u}) ^ κ.ord.cof < κ := lt_of_not_ge hsmall
  let τ := κ.ord.cof
  let α := τ.ord.ToType
  let β := κ.ord.ToType
  let X := α → β
  have hτreg : τ.IsRegular := Cardinal.isRegular_cof (Cardinal.isSuccLimit_ord hκ)
  have : Nonempty α := Cardinal.nonempty_ord_toType (Cardinal.aleph0_pos.trans hcf).ne'
  let : IsRegularCardinalOrder α := regular_cardinal_order_of_regular hτreg
  obtain ⟨c, hcbase, hclt, hcm, hcco, hccont⟩ := continuous_cofinal_cardinals hsing τ rfl hlarge
  have hcinf (i : α) : ℵ₀ ≤ c i := hcf.le.trans ((Cardinal.cantor τ).le.trans (hcbase i))
  have hcpow (i : α) : c i ^ τ ≤ Order.succ (c i) := by
    apply (power_le_max_two_power_succ_of_sch_below hcf.le hsch (c i) (hclt i)).trans
    exact max_le ((hcbase i).trans (Order.le_succ _)) le_rfl
  have hcode (i : α) : #(α → Option (c i).ord.ToType) ≤ #(Order.succ (c i)).ord.ToType := by
    simpa [α, Cardinal.mk_arrow, Cardinal.mk_option, Cardinal.add_one_eq (hcinf i)] using hcpow i
  let code : ∀ i : α, (α → Option (c i).ord.ToType) ↪ (Order.succ (c i)).ord.ToType :=
    fun i => Classical.choice ((Cardinal.le_def _ _).mp (hcode i))
  let restr : X → ∀ i : α, α → Option (c i).ord.ToType := fun f i a =>
    if h : (f a : Ordinal.{u}) < (c i).ord then
      some (Ordinal.ToType.mk ⟨(f a : Ordinal.{u}), h⟩) else none
  let e : X → ∀ i : α, (Order.succ (c i)).ord.ToType := fun f i => code i (restr f i)
  have hsep : ∀ f g : X, f ≠ g → ¬ IsStationary {i | e f i = e g i} := by
    intro f g hfg hstat
    have hex : ∃ a, f a ≠ g a := by
      by_contra! h
      exact hfg (funext h)
    obtain ⟨a, ha⟩ := hex
    have hfa : Ordinal.card (f a : Ordinal.{u}) < κ := by
      rw [← Cardinal.lt_ord]
      exact (f a).toOrd.property
    obtain ⟨j, hj⟩ := hcco _ hfa
    obtain ⟨i, hi, hji⟩ := hstat.isCofinal j
    have hfai : (f a : Ordinal.{u}) < (c i).ord := by
      rw [Cardinal.lt_ord]
      exact hj.trans_le (hcm hji)
    have hrestr : restr f i a = restr g i a := congrFun ((code i).injective hi) a
    change (if h : (f a : Ordinal.{u}) < (c i).ord then
        some (Ordinal.ToType.mk ⟨(f a : Ordinal.{u}), h⟩) else none) =
      (if h : (g a : Ordinal.{u}) < (c i).ord then
        some (Ordinal.ToType.mk ⟨(g a : Ordinal.{u}), h⟩) else none) at hrestr
    rw [dite_eq_left hfai] at hrestr
    split_ifs at hrestr with hga
    have ho := congrArg (fun z : (c i).ord.ToType => z.toOrd.val) (Option.some.inj hrestr)
    apply ha
    apply Ordinal.ToType.mk.symm.injective
    apply Subtype.ext
    simpa only [OrderIso.symm_apply_apply] using ho
  have hcofα : Order.cof α ≠ ℵ₀ := by simpa [α, hτreg.cof_ord] using hcf.ne'
  have hbound : #X ≤ Order.succ κ := stationary_function_family_bound hcofα κ hκ
    (by simpa [α] using Ordinal.cof_ord_le κ) c hcinf
    (fun i => by
      rw [Cardinal.mk_ord_toType]
      exact (hcpow i).trans (Order.succ_le_of_lt (hclt i)))
    {i : α | Order.IsSuccLimit i}
    (Order.isClub_setOf_isSuccLimit (by simpa [α, hτreg.cof_ord] using hcf)) hccont e hsep
  apply le_antisymm _ (sch_lower_bound hκ)
  calc
    κ ^ κ.ord.cof = #X := by simp [X, α, β, τ]
    _ ≤ Order.succ κ := hbound
    _ ≤ Order.succ κ + (2 : Cardinal.{u}) ^ κ.ord.cof := self_le_add_right _ _

end Cardinal

end

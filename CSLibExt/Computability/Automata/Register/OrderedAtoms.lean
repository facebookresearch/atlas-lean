/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.SupportedSynthesis
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.CountableDenseLinearOrder

import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.NodupEquivFin
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Order.WellFoundedSet

/-!
# Dense order atoms: WQO, oligomorphicity, orbit guards, and least supports

This module verifies, for every nonempty countable dense linear order without endpoints `(α, ≤)`
(in particular the dense rational order `(ℚ, ≤)`), the structural conditions used by the syntactic
synthesis theorem of `SupportedSynthesis`, and instantiates Theorems 2 and 3 of Klin, Lasota, and
Toruńczyk (FoSSaCS 2021) for ordered atoms over a finite set of input labels with syntactic
deterministic register automata.

## Main results

* `exists_relAut_of_cmp`: homogeneity — two finite tuples with the same order type are related by
  an automorphism (back-and-forth extension of finite partial isomorphisms).
* `oligomorphic_orderStructure`: dense order atoms are oligomorphic.
* `qfOrbitGuards_orderStructure`: orbits of tuples are defined by quantifier-free order-type
  formulas.
* `admitsWQO_orderStructure`: dense order atoms admit WQO (Higman's lemma on sorted label words).
* `supportIntersection_orderStructure`: finite supports are closed under intersection, so every
  element admitting a finite support has a least finite support.
* `oneNra_and_coOneNra_imp_dra_orderStructure`, `oneNra_and_coOneNra_imp_dra_rat`: **Theorem 2**
  over ordered atoms — `1-NRA ∩ co-1-NRA ⊆ DRA`, with syntactic deterministic register automata for
  both the language and its complement.
* `draRecognizable_iff_orbitFinite_nerodeClass_orderStructure`: **Theorem 3** over ordered atoms.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Sections 2, 4, 5, and 8.
* M. Bojańczyk, B. Klin, and S. Lasota, *Automata theory in nominal sets*, Log. Methods Comput.
  Sci. 10(3), 2014.
-/

@[expose] public section

namespace Cslib.Automata.Register

open Cslib.Nominal

/-! ### Automorphisms of ordered atoms -/

section Order

variable {α : Type*} [LinearOrder α]

/-- The automorphism of `orderStructure α` induced by an order automorphism. -/
def RelAut.ofOrderIso (e : α ≃o α) : RelAut (orderStructure α) :=
  (RelAut.orderAutEquivOrderIso α).symm e

@[simp]
theorem RelAut.ofOrderIso_smul (e : α ≃o α) (a : α) : RelAut.ofOrderIso e • a = e a := rfl

/-- Automorphisms of ordered atoms preserve comparisons. -/
theorem RelAut.cmp_smul (π : RelAut (orderStructure α)) (a b : α) :
    cmp (π • a) (π • b) = cmp a b :=
  ((RelAut.orderAutEquivOrderIso α) π).strictMono.cmp_map_eq a b

/-- Automorphisms of ordered atoms preserve the order. -/
theorem RelAut.smul_le_smul_iff (π : RelAut (orderStructure α)) (a b : α) :
    π • a ≤ π • b ↔ a ≤ b :=
  ((RelAut.orderAutEquivOrderIso α) π).le_iff_le

end Order

/-! ### Homogeneity of countable dense linear orders -/

section Dense

variable {α : Type*} [LinearOrder α] [Countable α] [DenselyOrdered α] [NoMinOrder α]
  [NoMaxOrder α] [Nonempty α]

/-- Every finite partial order isomorphism of a countable dense linear order without endpoints
extends to an order automorphism (back and forth). -/
theorem exists_orderIso_extend_partialIso (p : Order.PartialIso α α) :
    ∃ e : α ≃o α, ∀ q ∈ p.val, e q.1 = q.2 := by
  cases nonempty_encodable α
  let toCofinal : α ⊕ α → Order.Cofinal (Order.PartialIso α α) := fun x =>
    Sum.recOn x (Order.PartialIso.definedAtLeft α) (Order.PartialIso.definedAtRight α)
  let I : Order.Ideal (Order.PartialIso α α) := Order.idealOfCofinals p toCofinal
  let F a := Order.PartialIso.funOfIdeal a I
    (Order.cofinal_meets_idealOfCofinals p toCofinal (Sum.inl a))
  let G b := Order.PartialIso.invOfIdeal b I
    (Order.cofinal_meets_idealOfCofinals p toCofinal (Sum.inr b))
  refine ⟨OrderIso.ofCmpEqCmp (fun a => (F a).val) (fun b => (G b).val) fun a b => ?_, ?_⟩
  · rcases (F a).prop with ⟨f, hf, ha⟩
    rcases (G b).prop with ⟨g, hg, hb⟩
    rcases I.directed _ hf _ hg with ⟨m, _, fm, gm⟩
    exact m.prop (a, _) (fm ha) (_, b) (gm hb)
  · rintro ⟨a, b⟩ hq
    rcases (F a).prop with ⟨f, hf, ha⟩
    rcases I.directed _ hf _ (Order.mem_idealOfCofinals p toCofinal) with ⟨m, _, fm, pm⟩
    have h := m.prop (a, _) (fm ha) (a, b) (pm hq)
    rw [cmp_self_eq_eq, eq_comm, cmp_eq_eq_iff] at h
    exact h

/-- **Homogeneity of countable dense order atoms.** Over a nonempty countable dense linear order
without endpoints, two finite tuples of atoms with the same pairwise order comparisons are related
by an automorphism of `orderStructure α`. -/
theorem exists_relAut_of_cmp {ι : Type*} [Finite ι] (v w : ι → α)
    (h : ∀ i j, cmp (v i) (v j) = cmp (w i) (w j)) :
    ∃ π : RelAut (orderStructure α), ∀ i, π • v i = w i := by
  classical
  let _ := Fintype.ofFinite ι
  let p : Order.PartialIso α α :=
    ⟨Finset.univ.image fun i => (v i, w i), by
      intro x hx y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      exact h i j⟩
  obtain ⟨e, he⟩ := exists_orderIso_extend_partialIso p
  exact ⟨RelAut.ofOrderIso e, fun i =>
    he (v i, w i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩

/-- Over a nonempty countable dense linear order without endpoints, `orderStructure α` is
oligomorphic. -/
theorem oligomorphic_orderStructure : Oligomorphic (orderStructure α) := by
  intro n
  let pat : MulAction.orbitRel.Quotient (RelAut (orderStructure α)) (Fin n → α) →
      (Fin n → Fin n → Ordering) :=
    Quotient.lift (fun v i j => cmp (v i) (v j)) (by
      rintro v w ⟨π, hπ⟩
      funext i j
      rw [← hπ]
      exact RelAut.cmp_smul π (w i) (w j))
  refine Finite.of_injective pat ?_
  intro x y hxy
  induction x using Quotient.inductionOn with
  | _ v =>
    induction y using Quotient.inductionOn with
    | _ w =>
      have hxy' : (fun i j => cmp (v i) (v j)) = fun i j => cmp (w i) (w j) := hxy
      obtain ⟨π, hπ⟩ := exists_relAut_of_cmp w v
        (fun i j => (congrFun (congrFun hxy' i) j).symm)
      exact Quotient.sound ⟨π, funext hπ⟩

/-! ### Quantifier-free orbit guards -/

/-- The quantifier-free literal over the order signature asserting `cmp u v = o`. -/
def cmpLit {n : ℕ} (u v : Option (Fin n)) : Ordering → QFFormula OrderSig n
  | .lt => .and (.rel OrderSig.le ![u, v]) (.neg (.eq u v))
  | .eq => .eq u v
  | .gt => .and (.rel OrderSig.le ![v, u]) (.neg (.eq u v))

omit [Countable α] [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α] [Nonempty α] in
theorem evalTotal_cmpLit {n : ℕ} (reg : Fin n → α) (x : α) (u v : Option (Fin n))
    (o : Ordering) :
    QFFormula.evalTotal (orderStructure α) reg x (cmpLit u v o) ↔
      cmp (QFFormula.evalVar reg x u) (QFFormula.evalVar reg x v) = o := by
  cases o with
  | lt =>
    change (QFFormula.evalVar reg x u ≤ QFFormula.evalVar reg x v ∧
      ¬QFFormula.evalVar reg x u = QFFormula.evalVar reg x v) ↔ _
    rw [cmp_eq_lt_iff, lt_iff_le_and_ne]
  | eq =>
    change QFFormula.evalVar reg x u = QFFormula.evalVar reg x v ↔ _
    rw [cmp_eq_eq_iff]
  | gt =>
    change (QFFormula.evalVar reg x v ≤ QFFormula.evalVar reg x u ∧
      ¬QFFormula.evalVar reg x u = QFFormula.evalVar reg x v) ↔ _
    rw [cmp_eq_gt_iff, lt_iff_le_and_ne, ne_comm]

/-- The quantifier-free order type of the tuple `(reg, x)`: the conjunction, over all pairs of
variables, of the literal recording their comparison. -/
noncomputable def orderTypeFormula {n : ℕ} (reg : Fin n → α) (x : α) : QFFormula OrderSig n :=
  QFFormula.bigAnd ((Finset.univ : Finset (Option (Fin n) × Option (Fin n))).toList.map fun p =>
    cmpLit p.1 p.2 (cmp (QFFormula.evalVar reg x p.1) (QFFormula.evalVar reg x p.2)))

omit [Countable α] [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α] [Nonempty α] in
theorem evalTotal_orderTypeFormula {n : ℕ} (reg reg' : Fin n → α) (x x' : α) :
    QFFormula.evalTotal (orderStructure α) reg' x' (orderTypeFormula reg x) ↔
      ∀ u v : Option (Fin n), cmp (QFFormula.evalVar reg' x' u) (QFFormula.evalVar reg' x' v) =
        cmp (QFFormula.evalVar reg x u) (QFFormula.evalVar reg x v) := by
  rw [orderTypeFormula, QFFormula.evalTotal_bigAnd]
  constructor
  · intro h u v
    have hmem : cmpLit u v (cmp (QFFormula.evalVar reg x u) (QFFormula.evalVar reg x v)) ∈
        ((Finset.univ : Finset (Option (Fin n) × Option (Fin n))).toList.map fun p =>
          cmpLit p.1 p.2 (cmp (QFFormula.evalVar reg x p.1) (QFFormula.evalVar reg x p.2))) :=
      List.mem_map.mpr ⟨(u, v), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
    exact (evalTotal_cmpLit reg' x' u v _).mp (h _ hmem)
  · intro h φ hφ
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hφ
    exact (evalTotal_cmpLit reg' x' p.1 p.2 _).mpr (h p.1 p.2)

/-- Over a nonempty countable dense linear order without endpoints, `orderStructure α` has
quantifier-free orbit guards. -/
theorem qfOrbitGuards_orderStructure : QFOrbitGuards (orderStructure α) := by
  intro n reg x
  refine ⟨orderTypeFormula reg x, fun reg' x' => ?_⟩
  rw [evalTotal_orderTypeFormula]
  constructor
  · intro h
    obtain ⟨π, hπ⟩ := exists_relAut_of_cmp (QFFormula.evalVar reg x)
      (QFFormula.evalVar reg' x') fun u v => (h u v).symm
    exact ⟨π, funext fun i => hπ (some i), hπ none⟩
  · rintro ⟨π, rfl, rfl⟩ u v
    have hvar : ∀ w, QFFormula.evalVar (π • reg) (π • x) w = π • QFFormula.evalVar reg x w := by
      intro w
      cases w <;> rfl
    rw [hvar, hvar, RelAut.cmp_smul]

/-! ### Well-quasi-ordering of finite labeled substructures (Higman's lemma) -/

omit [Countable α] [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α] [Nonempty α] in
/-- The word of labels of a finite labeled substructure, read in increasing order of atoms. -/
def labelWord {X : Type*} (B : LabeledSubstructure α X) : List X :=
  List.ofFn fun i : Fin B.carrier.card => B.label (B.carrier.orderIsoOfFin rfl i)

/-- **Countable dense order atoms admit WQO.** Over a nonempty countable dense linear order without
endpoints, for every fixed finite label set `X`, the finite `X`-labeled substructures of
`orderStructure α` are well-quasi-ordered (via Higman's lemma on sorted label words). -/
theorem admitsWQO_orderStructure : AdmitsWQO (orderStructure α) := by
  classical
  intro X _ seq
  have hpwo : {l : List X | ∀ x ∈ l, x ∈ (Set.univ : Set X)}.PartiallyWellOrderedOn
      (List.SublistForall₂ (· = ·)) :=
    Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ _
      (Set.partiallyWellOrderedOn_of_wellQuasiOrdered (Finite.wellQuasiOrdered _) _)
  obtain ⟨i, j, hij, hsub⟩ := hpwo.exists_lt (f := fun n => labelWord (seq n))
    (fun n x _ => Set.mem_univ x)
  refine ⟨i, j, hij, ?_⟩
  rw [List.sublistForall₂_iff] at hsub
  obtain ⟨l, hl, hsl⟩ := hsub
  rw [List.forall₂_eq_eq_eq] at hl
  subst hl
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsl
  have hlenB : (labelWord (seq i)).length = (seq i).carrier.card := List.length_ofFn
  have hlenC : (labelWord (seq j)).length = (seq j).carrier.card := List.length_ofFn
  let eB := (seq i).carrier.orderIsoOfFin rfl
  let eC := (seq j).carrier.orderIsoOfFin rfl
  let g : Fin (seq i).carrier.card → Fin (seq j).carrier.card := fun k =>
    Fin.cast hlenC (f (Fin.cast hlenB.symm k))
  have hg : StrictMono g := fun a b hab => by
    have : Fin.cast hlenB.symm a < Fin.cast hlenB.symm b := hab
    exact f.strictMono this
  let v : Fin (seq i).carrier.card → α := fun k => (eB k).1
  let w : Fin (seq i).carrier.card → α := fun k => (eC (g k)).1
  have hv : StrictMono v := fun a b hab => eB.strictMono hab
  have hw : StrictMono w := fun a b hab => eC.strictMono (hg hab)
  obtain ⟨π, hπ⟩ := exists_relAut_of_cmp v w fun k k' => by rw [hv.cmp_map_eq, hw.cmp_map_eq]
  have hidx : ∀ b (hb : b ∈ (seq i).carrier), v (eB.symm ⟨b, hb⟩) = b := fun b hb => by
    simp [v]
  have hmem : ∀ b ∈ (seq i).carrier, π • b ∈ (seq j).carrier := by
    intro b hb
    rw [← hidx b hb, hπ]
    exact (eC (g (eB.symm ⟨b, hb⟩))).2
  refine ⟨π, hmem, fun b hb => ?_⟩
  let k := eB.symm ⟨b, hb⟩
  have hlab := hf (Fin.cast hlenB.symm k)
  simp only [labelWord, List.get_ofFn] at hlab
  have h1 : (seq i).label (eB (Fin.cast List.length_ofFn (Fin.cast hlenB.symm k))) =
      (seq i).label ⟨b, hb⟩ := by
    have hcast : Fin.cast List.length_ofFn (Fin.cast hlenB.symm k) = k := Fin.ext rfl
    rw [hcast]
    simp [k]
  have h2 : (seq j).label (eC (Fin.cast List.length_ofFn (f (Fin.cast hlenB.symm k)))) =
      (seq j).label ⟨π • b, hmem b hb⟩ := by
    congr 1
    apply Subtype.ext
    change w k = π • b
    rw [← hπ k]
    exact congrArg (π • ·) (hidx b hb)
  rw [← h1, ← h2]
  exact hlab

/-! ### Least supports for dense order atoms -/

omit [Countable α] [Nonempty α] in
/-- In a dense linear order without endpoints, for any finite set `F` and atom `a`, there is `c`
strictly on side `o` (`o ≠ .eq`) of `a` such that every `s ∈ F` with `s ≠ a` compares to `c` in
the same way as to `a`. -/
theorem exists_cmp_same_gap (F : Finset α) (a : α) {o : Ordering} (ho : o ≠ .eq) :
    ∃ c : α, cmp a c = o ∧ ∀ s ∈ F, s ≠ a → cmp s a = cmp s c := by
  classical
  cases o with
  | eq => exact absurd rfl ho
  | lt =>
    let Fa := F.filter (a < ·)
    by_cases hne : Fa.Nonempty
    · have hmin : a < Fa.min' hne := (Finset.mem_filter.mp (Fa.min'_mem hne)).2
      obtain ⟨c, hac, hcm⟩ := exists_between hmin
      refine ⟨c, (cmp_eq_lt_iff _ _).mpr hac, fun s hs hsa => ?_⟩
      rcases lt_or_gt_of_ne hsa with hlt | hgt
      · rw [(cmp_eq_lt_iff _ _).mpr hlt, (cmp_eq_lt_iff _ _).mpr (hlt.trans hac)]
      · have hsF : s ∈ Fa := Finset.mem_filter.mpr ⟨hs, hgt⟩
        rw [(cmp_eq_gt_iff _ _).mpr hgt, (cmp_eq_gt_iff _ _).mpr (hcm.trans_le (Fa.min'_le s hsF))]
    · obtain ⟨c, hac⟩ := exists_gt a
      refine ⟨c, (cmp_eq_lt_iff _ _).mpr hac, fun s hs hsa => ?_⟩
      rcases lt_or_gt_of_ne hsa with hlt | hgt
      · rw [(cmp_eq_lt_iff _ _).mpr hlt, (cmp_eq_lt_iff _ _).mpr (hlt.trans hac)]
      · exact absurd ⟨s, Finset.mem_filter.mpr ⟨hs, hgt⟩⟩ hne
  | gt =>
    let Fa := F.filter (· < a)
    by_cases hne : Fa.Nonempty
    · have hmax : Fa.max' hne < a := (Finset.mem_filter.mp (Fa.max'_mem hne)).2
      obtain ⟨c, hmc, hca⟩ := exists_between hmax
      refine ⟨c, (cmp_eq_gt_iff _ _).mpr hca, fun s hs hsa => ?_⟩
      rcases lt_or_gt_of_ne hsa with hlt | hgt
      · have hsF : s ∈ Fa := Finset.mem_filter.mpr ⟨hs, hlt⟩
        rw [(cmp_eq_lt_iff _ _).mpr hlt, (cmp_eq_lt_iff _ _).mpr ((Fa.le_max' s hsF).trans_lt hmc)]
      · rw [(cmp_eq_gt_iff _ _).mpr hgt, (cmp_eq_gt_iff _ _).mpr (hca.trans hgt)]
    · obtain ⟨c, hca⟩ := exists_lt a
      refine ⟨c, (cmp_eq_gt_iff _ _).mpr hca, fun s hs hsa => ?_⟩
      rcases lt_or_gt_of_ne hsa with hlt | hgt
      · exact absurd ⟨s, Finset.mem_filter.mpr ⟨hs, hlt⟩⟩ hne
      · rw [(cmp_eq_gt_iff _ _).mpr hgt, (cmp_eq_gt_iff _ _).mpr (hca.trans hgt)]

/-- Over a nonempty countable dense linear order without endpoints, if `a` and `c` compare in the
same way to every atom of a finite set `F`, some automorphism fixes `F` pointwise and sends `a` to
`c`. -/
theorem exists_relAut_fix_move (F : Finset α) (a c : α) (h : ∀ s ∈ F, cmp s a = cmp s c) :
    ∃ ρ : RelAut (orderStructure α), (∀ s ∈ F, ρ • s = s) ∧ ρ • a = c := by
  let v : Option ↥F → α := fun i => i.elim a Subtype.val
  let w : Option ↥F → α := fun i => i.elim c Subtype.val
  obtain ⟨ρ, hρ⟩ := exists_relAut_of_cmp v w fun i j => by
    rcases i with _ | ⟨s, hs⟩ <;> rcases j with _ | ⟨t, ht⟩
    · simp [v, w]
    · change cmp a t = cmp c t
      rw [← cmp_swap, h t ht, cmp_swap]
    · exact h s hs
    · rfl
  exact ⟨ρ, fun s hs => hρ (some ⟨s, hs⟩), hρ none⟩

section Supports

variable {X : Type*} [MulAction (RelAut (orderStructure α)) X]

omit [Countable α] [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α] [Nonempty α] in
/-- Moving one atom of a support within its gap: if `insert a F` supports `x` and `ρ` fixes `F`
and `x` and sends `a` to `c`, then `insert c F` supports `x`. -/
theorem supports_insert_of_move [DecidableEq α] {x : X} {F : Finset α} {a c : α}
    (hx : MulAction.Supports (RelAut (orderStructure α)) ((insert a F : Finset α) : Set α) x)
    {ρ : RelAut (orderStructure α)} (hρF : ∀ s ∈ F, ρ • s = s) (hρa : ρ • a = c)
    (hρx : ρ • x = x) :
    MulAction.Supports (RelAut (orderStructure α)) ((insert c F : Finset α) : Set α) x := by
  have h := supports_image_smul hx ρ
  rw [hρx] at h
  refine MulAction.Supports.mono ?_ h
  intro y hy
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  rcases Finset.mem_insert.mp hz with rfl | hzF
  · exact Finset.mem_coe.mpr (hρa ▸ Finset.mem_insert_self _ _)
  · exact Finset.mem_coe.mpr (by rw [hρF z hzF]; exact Finset.mem_insert_of_mem hzF)

/-- **Removing one support atom over countable dense order atoms.** Over a nonempty countable dense
linear order without endpoints, if finite sets `S` and `T` both support `x` and `a ∈ S \ T`, then
`S.erase a` supports `x`. Given `π` fixing `S.erase a` pointwise, the proof transports the support
across gaps via two auxiliary automorphisms and then matches `π` on `a` using a third automorphism
that fixes the transported support. -/
theorem supports_erase_of_supports [DecidableEq α] {x : X} {S T : Finset α}
    (hS : MulAction.Supports (RelAut (orderStructure α)) (S : Set α) x)
    (hT : MulAction.Supports (RelAut (orderStructure α)) (T : Set α) x)
    {a : α} (haS : a ∈ S) (haT : a ∉ T) :
    MulAction.Supports (RelAut (orderStructure α)) ((S.erase a : Finset α) : Set α) x := by
  intro π hπ
  let S' := S.erase a
  have haS' : a ∉ S' := Finset.notMem_erase a S
  have hS_eq : insert a S' = S := Finset.insert_erase haS
  have hSins : MulAction.Supports (RelAut (orderStructure α)) ((insert a S' : Finset α) : Set α)
      x := by rw [hS_eq]; exact hS
  let b := π • a
  have hgapπ : ∀ s ∈ S', cmp s a = cmp s b := fun s hs => by
    have h := RelAut.cmp_smul π s a
    rw [hπ (Finset.mem_coe.mpr hs)] at h
    exact h.symm
  -- It suffices to find `ρ` fixing `S'` and `x` with `ρ • a = b`.
  have key : ∀ ρ : RelAut (orderStructure α), (∀ s ∈ S', ρ • s = s) → ρ • a = b →
      ρ • x = x → π • x = x := by
    intro ρ hρS hρa hρx
    have hfix : (ρ⁻¹ * π) • x = x := by
      refine hS _ fun s hs => ?_
      by_cases hsa : s = a
      · rw [hsa, mul_smul, inv_smul_eq_iff]
        exact hρa.symm
      · have hs' : s ∈ S' := Finset.mem_erase.mpr ⟨hsa, Finset.mem_coe.mp hs⟩
        rw [mul_smul, hπ (Finset.mem_coe.mpr hs'), inv_smul_eq_iff, hρS s hs']
    rw [mul_smul, inv_smul_eq_iff, hρx] at hfix
    exact hfix
  by_cases hab : cmp a b = .eq
  · exact key 1 (fun s _ => one_smul _ s) ((one_smul _ a).trans ((cmp_eq_eq_iff _ _).mp hab))
      (one_smul _ x)
  -- Step 1: move `a` to `c` inside its gap of `S' ∪ T`.
  obtain ⟨c, hac, hcgap⟩ := exists_cmp_same_gap (S' ∪ T) a hab
  have haST : a ∉ S' ∪ T := by
    rw [Finset.mem_union]
    exact fun h => h.elim haS' haT
  obtain ⟨σ₁, hσ₁F, hσ₁a⟩ := exists_relAut_fix_move (S' ∪ T) a c fun s hs =>
    hcgap s hs fun h => haST (h ▸ hs)
  have hσ₁x : σ₁ • x = x :=
    hT σ₁ fun s hs => hσ₁F s (Finset.mem_union_right _ (Finset.mem_coe.mp hs))
  have hSc := supports_insert_of_move hSins
    (fun s hs => hσ₁F s (Finset.mem_union_left _ hs)) hσ₁a hσ₁x
  -- Step 2: move `c` to `c'` beyond `b` inside the gap of `S' ∪ {a}`.
  obtain ⟨c', hbc', hc'gap⟩ := exists_cmp_same_gap (insert a S') b hab
  have hbS' : ∀ s ∈ S', s ≠ b := by
    intro s hs hsb
    have h := hgapπ s hs
    rw [hsb, cmp_self_eq_eq, cmp_eq_eq_iff] at h
    exact haS' (h ▸ hsb ▸ hs)
  have hab' : a ≠ b := fun h => hab (by rw [h, cmp_self_eq_eq])
  obtain ⟨σ₂, hσ₂F, hσ₂c⟩ := exists_relAut_fix_move (insert a S') c c' fun s hs => by
    rcases Finset.mem_insert.mp hs with hsa | hs'
    · rw [hsa, hac]
      exact hc'gap a (Finset.mem_insert_self _ _) hab'
    · rw [← hcgap s (Finset.mem_union_left _ hs') (fun h => haS' (h ▸ hs')), hgapπ s hs',
        hc'gap s (Finset.mem_insert_of_mem hs') (hbS' s hs')]
  have hσ₂x : σ₂ • x = x := hSins σ₂ fun s hs => hσ₂F s (Finset.mem_coe.mp hs)
  have hSc' := supports_insert_of_move hSc
    (fun s hs => hσ₂F s (Finset.mem_insert_of_mem hs)) hσ₂c hσ₂x
  -- Step 3: move `a` to `b` inside the gap of `S' ∪ {c'}`.
  obtain ⟨σ₃, hσ₃F, hσ₃a⟩ := exists_relAut_fix_move (insert c' S') a b fun s hs => by
    rcases Finset.mem_insert.mp hs with hsc | hs'
    · rw [hsc, ← cmp_swap a c', ← cmp_swap b c', hbc',
        ← hc'gap a (Finset.mem_insert_self _ _) hab']
    · exact hgapπ s hs'
  have hσ₃x : σ₃ • x = x := hSc' σ₃ fun s hs => hσ₃F s (Finset.mem_coe.mp hs)
  exact key σ₃ (fun s hs => hσ₃F s (Finset.mem_insert_of_mem hs)) hσ₃a hσ₃x

/-- Over a nonempty countable dense linear order without endpoints, finite supports are closed
under intersection. -/
theorem supports_inter_orderStructure [DecidableEq α] {x : X} {S T : Finset α}
    (hS : MulAction.Supports (RelAut (orderStructure α)) (S : Set α) x)
    (hT : MulAction.Supports (RelAut (orderStructure α)) (T : Set α) x) :
    MulAction.Supports (RelAut (orderStructure α)) ((S ∩ T : Finset α) : Set α) x := by
  induction h : (S \ T).card generalizing S with
  | zero =>
    have hsub : S ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h)
    rwa [Finset.inter_eq_left.mpr hsub]
  | succ n ih =>
    obtain ⟨a, ha⟩ : (S \ T).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨haS, haT⟩ := Finset.mem_sdiff.mp ha
    have hS' := supports_erase_of_supports hS hT haS haT
    have hcard : (S.erase a \ T).card = n := by
      rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem ha, h]
      rfl
    have heq : S.erase a ∩ T = S ∩ T := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hy⟩, hyT⟩ => ⟨hy, hyT⟩,
        fun ⟨hy, hyT⟩ => ⟨⟨fun hya => haT (hya ▸ hyT), hy⟩, hyT⟩⟩
    have := ih hS' hcard
    rwa [heq] at this

end Supports

/-- **Support intersection over countable dense order atoms.** Over a nonempty countable dense
linear order without endpoints, for all finite sets `S` and `T` of atoms, the pointwise stabilizer
of `S ∩ T` is generated by the pointwise stabilizers of `S` and of `T`; consequently every element
admitting a finite support has a least finite support. -/
theorem supportIntersection_orderStructure : SupportIntersection (RelAut (orderStructure α)) α := by
  classical
  intro S T π hπ
  let H : Subgroup (RelAut (orderStructure α)) := Subgroup.closure
    ({σ | ∀ a ∈ S, σ • a = a} ∪ {σ | ∀ a ∈ T, σ • a = a})
  let x : RelAut (orderStructure α) ⧸ H := ((1 : RelAut (orderStructure α)) : _ ⧸ H)
  have hfixH : ∀ σ : RelAut (orderStructure α), σ • x = x ↔ σ ∈ H := by
    intro σ
    rw [MulAction.Quotient.smul_mk, QuotientGroup.eq, smul_eq_mul, mul_one, mul_one, inv_mem_iff]
  have hS : MulAction.Supports (RelAut (orderStructure α)) (S : Set α) x := fun σ hσ =>
    (hfixH σ).mpr (Subgroup.subset_closure (Or.inl fun a ha => hσ (Finset.mem_coe.mpr ha)))
  have hT : MulAction.Supports (RelAut (orderStructure α)) (T : Set α) x := fun σ hσ =>
    (hfixH σ).mpr (Subgroup.subset_closure (Or.inr fun a ha => hσ (Finset.mem_coe.mpr ha)))
  refine (hfixH π).mp (supports_inter_orderStructure hS hT π fun a ha => ?_)
  obtain ⟨haS, haT⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp ha)
  exact hπ a haS haT

/-! ### Theorems 2 and 3 over dense order atoms -/

/-- **Syntactic deterministic synthesis over countable dense order atoms.** Over a nonempty
countable dense linear order `α` without endpoints, every equivariant data language over `S × α`
with `S` finite whose Myhill–Nerode quotient is orbit-finite is recognized by a syntactic
deterministic register automaton. -/
theorem draRecognizable_of_orbitFinite_nerodeClass_orderStructure {S : Type*} [Finite S]
    {L : Language (S × α)} (hL : IsEquivariantLang (RelAut (orderStructure α)) L)
    (hOF : OrbitFinite (RelAut (orderStructure α)) α (Set.univ : Set (DataNerodeClass L hL))) :
    IsDRARecognizable (orderStructure α) L :=
  draRecognizable_of_orbitFinite_nerodeClass_of_supportIntersection oligomorphic_orderStructure
    qfOrbitGuards_orderStructure supportIntersection_orderStructure hL hOF

/-- **Myhill–Nerode characterization over countable dense order atoms.** Over a nonempty countable
dense linear order `α` without endpoints, an equivariant data language over `S × α` with `S`
finite is recognized by a deterministic register automaton if and only if its Myhill–Nerode
quotient is orbit-finite.

Source: B. Klin, S. Lasota and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
Deterministic, for Data Languages* (FoSSaCS 2021), Theorem 3. -/
theorem draRecognizable_iff_orbitFinite_nerodeClass_orderStructure {S : Type*} [Finite S]
    {L : Language (S × α)} (hL : IsEquivariantLang (RelAut (orderStructure α)) L) :
    IsDRARecognizable (orderStructure α) L ↔
      OrbitFinite (RelAut (orderStructure α)) α (Set.univ : Set (DataNerodeClass L hL)) :=
  draRecognizable_iff_orbitFinite_nerodeClass_of_supportIntersection oligomorphic_orderStructure
    qfOrbitGuards_orderStructure supportIntersection_orderStructure hL

/-- **One-register deterministic collapse over countable dense order atoms.** Over a nonempty
countable dense linear order `α` without endpoints, if a data language `L` over `S × α` with `S`
finite and its complement are both recognized by one-register nondeterministic automata, then both
are recognized by syntactic deterministic register automata.

Source: B. Klin, S. Lasota and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
Deterministic, for Data Languages* (FoSSaCS 2021), Theorem 2. -/
theorem oneNra_and_coOneNra_imp_dra_orderStructure {S : Type*} [Finite S]
    {L : Language (S × α)} (hL : IsOneNRARecognizable (orderStructure α) L)
    (hLc : IsOneNRARecognizable (orderStructure α) Lᶜ) :
    IsDRARecognizable (orderStructure α) L ∧ IsDRARecognizable (orderStructure α) Lᶜ :=
  oneNra_and_coOneNra_imp_dra_of_supportIntersection admitsWQO_orderStructure
    oligomorphic_orderStructure qfOrbitGuards_orderStructure supportIntersection_orderStructure
    hL hLc

end Dense

/-! ### The dense rational order `(ℚ, ≤)` -/

/-- **One-register deterministic collapse over `(ℚ, ≤)`.** If a data language over `S × ℚ` with `S`
finite and its complement are both recognized by one-register nondeterministic automata over
`(ℚ, ≤)`, then both are recognized by syntactic deterministic register automata.

Source: B. Klin, S. Lasota and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
Deterministic, for Data Languages* (FoSSaCS 2021), Theorem 2. -/
theorem oneNra_and_coOneNra_imp_dra_rat {S : Type*} [Finite S] {L : Language (S × ℚ)}
    (hL : IsOneNRARecognizable (orderStructure ℚ) L)
    (hLc : IsOneNRARecognizable (orderStructure ℚ) Lᶜ) :
    IsDRARecognizable (orderStructure ℚ) L ∧ IsDRARecognizable (orderStructure ℚ) Lᶜ :=
  oneNra_and_coOneNra_imp_dra_orderStructure hL hLc

/-- **Myhill–Nerode characterization over `(ℚ, ≤)`.** An equivariant data language over `S × ℚ`
with `S` finite is deterministically recognizable over `(ℚ, ≤)` if and only if its Myhill–Nerode
quotient is orbit-finite.

Source: B. Klin, S. Lasota and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
Deterministic, for Data Languages* (FoSSaCS 2021), Theorem 3. -/
theorem draRecognizable_iff_orbitFinite_nerodeClass_rat {S : Type*} [Finite S]
    {L : Language (S × ℚ)} (hL : IsEquivariantLang (RelAut (orderStructure ℚ)) L) :
    IsDRARecognizable (orderStructure ℚ) L ↔
      OrbitFinite (RelAut (orderStructure ℚ)) ℚ (Set.univ : Set (DataNerodeClass L hL)) :=
  draRecognizable_iff_orbitFinite_nerodeClass_orderStructure hL

end Cslib.Automata.Register

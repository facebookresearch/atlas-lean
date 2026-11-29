/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Poset.LinearExtension
public import MathlibExt.Order.HassePath
public import Mathlib.Order.UpperLower.CompleteLattice
import Mathlib.Data.List.ChainOfFn

/-!
# Linear extensions as paths in the lattice of lower sets

A linear extension of a partial order `P` is written here as a list in which every element of `P`
occurs exactly once and after every element below it (`linearExtensionLists P`); for finite `P`
these lists correspond to the rank functions of `FinPoset.linearExtensions`. A cover in the
lattice `LowerSet P` adds exactly one element, so the directed paths from `⊥` to `⊤` in its Hasse
diagram add the elements of `P` one at a time and correspond to the linear extensions of `P` as
lists (for infinite `P` there is no such finite list and no such finite path). Together with
`Flag.equivHassePaths`, the maximal chains of `LowerSet P` for finite `P` correspond to the linear
extensions of `P`. If `P` has a greatest element `r`, the linear extensions of `P` are those of `P`
with `r` removed, followed by `r`.

## Main results

* `linearExtensionLists P`: the linear extensions of `P`, as lists.
* `linearExtensionListsEquivLinearExtensions`: for finite `P`, the same as the rank functions of
  `FinPoset.linearExtensions`.
* `LowerSet.covBy_iff_exists_insert`: a cover in the lattice of lower sets adds exactly one
  element, as `Set.covBy_iff_exists_insert` does for sets.
* `LowerSet.linearExtensionListsEquivHassePaths`: linear extensions of a partial order `P`
  correspond to the directed paths from `⊥` to `⊤` in the Hasse diagram of `LowerSet P`; the path
  of a linear extension lists the lower sets formed by its first `0, 1, 2, …` entries.
* `linearExtensionListsEquivOfIsTop`: removing a greatest element.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, 2nd ed., Cambridge University Press,
  2012, Section 3.5 (maximal chains of the lattice of order ideals and linear extensions).
-/

@[expose] public section

open List

variable {P : Type*} [PartialOrder P]

/-- **Linear extensions of a partial order, as lists.** Let $P$ be a partially ordered set. A
linear extension of $P$ is a listing $(p_1, \dots, p_n)$ of the elements of $P$ in which every
element occurs exactly once and no element occurs before an element strictly below it: if
$i < j$, then $p_j < p_i$ fails. (These are finite lists: for infinite $P$ there is none, although
the order of $P$ still extends to a linear order.) -/
def linearExtensionLists (P : Type*) [PartialOrder P] : Set (List P) :=
  {m | m.Nodup ∧ (∀ x, x ∈ m) ∧ m.Pairwise fun a b => ¬ b < a}

theorem mem_linearExtensionLists {m : List P} :
    m ∈ linearExtensionLists P ↔ m.Nodup ∧ (∀ x, x ∈ m) ∧ m.Pairwise fun a b => ¬ b < a :=
  Iff.rfl

instance [Fintype P] [DecidableEq P] [DecidableLT P] : DecidablePred (· ∈ linearExtensionLists P) :=
  fun m => inferInstanceAs (Decidable (m.Nodup ∧ (∀ x, x ∈ m) ∧ m.Pairwise fun a b => ¬ b < a))

section FinPoset

variable [Fintype P] [DecidableEq P]

omit [DecidableEq P] in
theorem length_eq_card_of_mem_linearExtensionLists {m : List P}
    (hm : m ∈ linearExtensionLists P) : m.length = Fintype.card P := by
  classical
  rw [← List.toFinset_card_of_nodup hm.1, ← Finset.card_univ]
  congr 1
  ext x
  simp [hm.2.1 x]

/-- **Linear extensions as lists and as rank functions.** Let $P$ be a finite partially ordered
set with $n$ elements. Sending a linear extension $(p_0, \dots, p_{n-1})$ of $P$, as a list, to
the rank function $p_i \mapsto i$ is a bijection onto the linear extensions of
`FinPoset.linearExtensions`: the bijective monotone maps $P \to \{0, \dots, n - 1\}$. -/
noncomputable def linearExtensionListsEquivLinearExtensions :
    linearExtensionLists P ≃ {σ // σ ∈ FinPoset.linearExtensions P} where
  toFun m := ⟨fun x => ⟨m.1.idxOf x, by
      rw [← length_eq_card_of_mem_linearExtensionLists m.2]
      exact idxOf_lt_length_of_mem (m.2.2.1 x)⟩, by
    obtain ⟨m, hnd, hall, hpw⟩ := m
    rw [FinPoset.mem_linearExtensions]
    refine ⟨(Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => ?_, by simp⟩, ?_⟩
    · exact (idxOf_inj (hall x)).1 (congrArg Fin.val h)
    · intro x y hxy
      refine Fin.mk_le_mk.2 (not_lt.1 fun hlt => ?_)
      have hx := idxOf_lt_length_of_mem (hall x)
      have hy := idxOf_lt_length_of_mem (hall y)
      have h := pairwise_iff_getElem.1 hpw _ _ hy hx hlt
      rw [getElem_idxOf hx, getElem_idxOf hy] at h
      rcases hxy.lt_or_eq with hxy' | rfl
      · exact h hxy'
      · exact lt_irrefl _ hlt⟩
  invFun σ := ⟨List.ofFn fun i =>
      (Equiv.ofBijective σ.1 ((FinPoset.mem_linearExtensions _ _).1 σ.2).1).symm i, by
    obtain ⟨σ, hσ⟩ := σ
    rw [FinPoset.mem_linearExtensions] at hσ
    set e := Equiv.ofBijective σ hσ.1
    refine ⟨nodup_ofFn.2 e.symm.injective, fun x => mem_ofFn.2 ⟨e x, e.symm_apply_apply x⟩, ?_⟩
    refine pairwise_ofFn.2 fun i j hij hlt => ?_
    have := hσ.2 hlt.le
    rw [show σ (e.symm j) = j from e.apply_symm_apply j,
      show σ (e.symm i) = i from e.apply_symm_apply i] at this
    exact absurd hij (not_lt.2 this)⟩
  left_inv m := by
    obtain ⟨m, hnd, hall, hpw⟩ := m
    have hlen := length_eq_card_of_mem_linearExtensionLists ⟨hnd, hall, hpw⟩
    refine Subtype.ext (ext_getElem (by simp [hlen]) fun i hi hi' => ?_)
    rw [List.getElem_ofFn, Equiv.symm_apply_eq]
    exact Fin.ext (hnd.idxOf_getElem i hi').symm
  right_inv σ := by
    obtain ⟨σ, hσ⟩ := σ
    rw [FinPoset.mem_linearExtensions] at hσ
    set e := Equiv.ofBijective σ hσ.1
    refine Subtype.ext (funext fun x => Fin.ext ?_)
    have hnd : (List.ofFn fun i => e.symm i).Nodup := nodup_ofFn.2 e.symm.injective
    have hx : (List.ofFn fun i => e.symm i)[(σ x : ℕ)]'(by simp) = x := by
      rw [List.getElem_ofFn]
      exact e.symm_apply_apply x
    change (List.ofFn fun i => e.symm i).idxOf x = σ x
    conv_lhs => rw [← hx]
    exact hnd.idxOf_getElem _ _

end FinPoset

namespace LowerSet

/-- **Covers of lower sets add one element.** Let $P$ be a partially ordered set and $s$, $t$
lower sets of $P$. Then $t$ covers $s$ in the lattice of lower sets of $P$ if and only if
$t = s \cup \{x\}$ for some $x \notin s$. -/
theorem covBy_iff_exists_insert {s t : LowerSet P} :
    s ⋖ t ↔ ∃ x ∉ s, insert x (s : Set P) = t := by
  constructor
  · intro h
    have hst : (s : Set P) ⊂ t := LowerSet.coe_ssubset_coe.2 h.lt
    obtain ⟨x, hxt, hxs⟩ := Set.exists_of_ssubset hst
    -- The elements of `t` not above `x` form a lower set between `s` and `t`, hence `s`.
    let u : LowerSet P := ⟨{y | y ∈ t ∧ ¬ x ≤ y}, fun a b hba ha =>
      ⟨t.lower hba ha.1, fun hxb => ha.2 (hxb.trans hba)⟩⟩
    have hsu : s ≤ u := LowerSet.coe_subset_coe.1 fun y hy =>
      ⟨LowerSet.coe_subset_coe.2 h.le hy, fun hxy => hxs (s.lower hxy hy)⟩
    have hut : u < t := LowerSet.coe_ssubset_coe.1
      ⟨fun _ hy => hy.1, fun hsub => (hsub hxt).2 le_rfl⟩
    have hsu' : s = u := eq_of_le_of_not_lt hsu fun hlt => h.2 hlt hut
    have hins : IsLowerSet (insert x (s : Set P)) := by
      intro a b hba ha
      rcases ha with rfl | ha
      · by_cases hb : b ∈ s
        · exact Or.inr hb
        · refine Or.inl (le_antisymm hba (not_not.1 fun hxb => hb ?_))
          rw [hsu']
          exact ⟨t.lower hba hxt, hxb⟩
      · exact Or.inr (s.lower hba ha)
    let v : LowerSet P := ⟨insert x s, hins⟩
    have hsv : s < v := LowerSet.coe_ssubset_coe.1 (Set.ssubset_insert hxs)
    have hvt : v ≤ t := LowerSet.coe_subset_coe.1 (Set.insert_subset hxt hst.subset)
    exact ⟨x, hxs, congrArg SetLike.coe (eq_of_le_of_not_lt hvt (h.2 hsv))⟩
  · rintro ⟨x, hx, h⟩
    exact CovBy.of_image (⟨⟨SetLike.coe, SetLike.coe_injective⟩, Iff.rfl⟩ : LowerSet P ↪o Set P)
      (show (s : Set P) ⋖ t from h ▸ Set.covBy_insert hx)

end LowerSet

/-- **Initial segments of a linear extension are lower sets.** Let $P$ be a partially ordered
set and $(p_1, \dots, p_n)$ a list in which every element of $P$ occurs and no element occurs
before an element strictly below it. Then for every $i \in \mathbb{N}$, the set
$\{p_j : j \le i\}$ of its first $i$ entries is a lower set of $P$. -/
theorem isLowerSet_setOf_mem_take {m : List P} (hall : ∀ x, x ∈ m)
    (hm : m.Pairwise fun a b => ¬ b < a) (i : ℕ) : IsLowerSet {x | x ∈ m.take i} := by
  intro a b hba ha
  have hb := hall b
  rw [← take_append_drop i m, mem_append] at hb
  rcases hb with hb | hb
  · exact hb
  · rw [← take_append_drop i m, pairwise_append] at hm
    rcases hba.lt_or_eq with hlt | rfl
    · exact absurd hlt (hm.2.2 a ha b hb)
    · exact ha

/-- **The lower set of the first entries of a linear extension.** Let $P$ be a partially ordered
set, $(p_1, \dots, p_n)$ a linear extension of $P$ and $i \in \mathbb{N}$. This is the lower set
$\{p_j : j \le i\}$ of $P$ formed by its first $i$ entries. -/
def prefixLowerSet (m : linearExtensionLists P) (i : ℕ) : LowerSet P :=
  ⟨{x | x ∈ m.1.take i}, isLowerSet_setOf_mem_take m.2.2.1 m.2.2.2 i⟩

theorem coe_prefixLowerSet (m : linearExtensionLists P) (i : ℕ) :
    (prefixLowerSet m i : Set P) = {x | x ∈ m.1.take i} :=
  rfl

/-- **The Hasse path of a linear extension.** Let $P$ be a partially ordered set and
$(p_1, \dots, p_n)$ a linear extension of $P$. This is the list of lower sets
$(\emptyset, \{p_1\}, \{p_1, p_2\}, \dots, \{p_1, \dots, p_n\})$ of $P$, a directed path from
$\bot$ to $\top$ in the Hasse diagram of the lattice of lower sets of $P$
(`LowerSet.hassePathOfLinearExtension_mem_hassePaths`). -/
def LowerSet.hassePathOfLinearExtension (m : linearExtensionLists P) : List (LowerSet P) :=
  List.ofFn fun i : Fin (m.1.length + 1) => prefixLowerSet m i

namespace LowerSet

theorem length_hassePathOfLinearExtension (m : linearExtensionLists P) :
    (hassePathOfLinearExtension m).length = m.1.length + 1 :=
  length_ofFn

theorem getElem_hassePathOfLinearExtension (m : linearExtensionLists P) {i : ℕ}
    (hi : i < (hassePathOfLinearExtension m).length) :
    (hassePathOfLinearExtension m)[i] = prefixLowerSet m i :=
  List.getElem_ofFn hi

omit [PartialOrder P] in
-- The first `i + 1` entries of a list are its first `i` entries and its entry at position `i`.
private theorem take_succ_eq {m : List P} {i : ℕ} (hi : i < m.length) :
    m.take (i + 1) = m.take i ++ [m[i]] := by
  rw [take_add_one, getElem?_eq_getElem hi, Option.toList_some]

omit [PartialOrder P] in
-- Position `i` of a list without repetitions is not among its first `i` entries.
private theorem getElem_notMem_take {m : List P} (hm : m.Nodup) {i : ℕ} (hi : i < m.length) :
    m[i] ∉ m.take i := by
  have := hm.sublist (take_sublist (i + 1) m)
  rw [take_succ_eq hi, nodup_append] at this
  exact fun h => this.2.2 _ h _ (mem_singleton_self _) rfl

theorem hassePathOfLinearExtension_mem_hassePaths (m : linearExtensionLists P) :
    hassePathOfLinearExtension m ∈ hassePaths (LowerSet P) := by
  have hlen := length_hassePathOfLinearExtension m
  refine ⟨isChain_ofFn.2 fun i hi => ?_, ?_, ?_⟩
  · have hi' : i < m.1.length := by omega
    refine covBy_iff_exists_insert.2 ⟨m.1[i], getElem_notMem_take m.2.1 hi', Eq.symm ?_⟩
    ext x
    simp only [coe_prefixLowerSet, take_succ_eq hi', Set.mem_ofPred_eq, mem_append,
      mem_singleton, Set.mem_insert_iff]
    exact Or.comm
  · rw [head?_eq_getElem?, getElem?_eq_getElem (by omega), getElem_hassePathOfLinearExtension]
    congr 1
    exact SetLike.ext fun x => by simp [← SetLike.mem_coe, coe_prefixLowerSet]
  · rw [getLast?_eq_getElem?, getElem?_eq_getElem (by omega), getElem_hassePathOfLinearExtension]
    congr 1
    refine SetLike.ext fun x => ?_
    simp [← SetLike.mem_coe, coe_prefixLowerSet, hlen, m.2.2.1 x]

theorem hassePathOfLinearExtension_injective :
    Function.Injective (hassePathOfLinearExtension (P := P)) := by
  intro m m' h
  have hlen : m.1.length = m'.1.length := by
    have := congrArg List.length h
    rw [length_hassePathOfLinearExtension, length_hassePathOfLinearExtension] at this
    omega
  have hpre : ∀ i ≤ m.1.length, {x | x ∈ m.1.take i} = {x | x ∈ m'.1.take i} := by
    intro i hi
    have h1 : i < (hassePathOfLinearExtension m).length := by
      rw [length_hassePathOfLinearExtension]; omega
    have h2 : i < (hassePathOfLinearExtension m').length := by
      rw [length_hassePathOfLinearExtension]; omega
    have := getElem_hassePathOfLinearExtension m h1
    rw [getElem_congr_coll h, getElem_hassePathOfLinearExtension m' h2] at this
    rw [← coe_prefixLowerSet, ← coe_prefixLowerSet, this]
  refine Subtype.ext (ext_getElem hlen fun i hi hi' => ?_)
  have hmem : m.1[i] ∈ {x | x ∈ m'.1.take (i + 1)} := by
    rw [← hpre (i + 1) hi]
    simp only [Set.mem_ofPred_eq, take_succ_eq hi, mem_append, mem_singleton, or_true]
  have hnot : m.1[i] ∉ {x | x ∈ m'.1.take i} := by
    rw [← hpre i hi.le]
    exact getElem_notMem_take m.2.1 hi
  simp only [Set.mem_ofPred_eq, take_succ_eq hi', mem_append, mem_singleton] at hmem hnot
  exact hmem.resolve_left hnot

-- A covering chain of lower sets starting at `a` adds the entries of a list one at a time.
private theorem exists_list_of_isChain_covBy :
    ∀ (L : List (LowerSet P)) (a : LowerSet P), (a :: L).IsChain (· ⋖ ·) →
      ∃ m : List P, m.Nodup ∧ (∀ x ∈ m, x ∉ a) ∧ L.length = m.length ∧
        ∀ (i) (hi : i < (a :: L).length),
          (((a :: L)[i] : LowerSet P) : Set P) = (a : Set P) ∪ {x | x ∈ m.take i}
  | [], a, _ => ⟨[], nodup_nil, by simp, rfl, fun i hi => by
      obtain rfl : i = 0 := by simpa using hi
      simp⟩
  | c :: L, a, h => by
      rw [isChain_cons_cons] at h
      obtain ⟨x, hxa, hc⟩ := covBy_iff_exists_insert.1 h.1
      replace hc := hc.symm
      obtain ⟨m, hm, hmc, hlen, hL⟩ := exists_list_of_isChain_covBy L c h.2
      have hxc : x ∈ c := by rw [← SetLike.mem_coe, hc]; exact Set.mem_insert _ _
      refine ⟨x :: m, nodup_cons.2 ⟨fun hx => hmc x hx hxc, hm⟩, ?_, by simp [hlen], ?_⟩
      · intro y hy
        rcases mem_cons.1 hy with rfl | hy
        · exact hxa
        · exact fun hya => hmc y hy (by
            rw [← SetLike.mem_coe, hc]; exact Set.mem_insert_of_mem _ hya)
      · intro i hi
        cases i with
        | zero => simp
        | succ i =>
          rw [getElem_cons_succ, hL i (by simpa using hi), hc, take_succ_cons]
          ext y
          simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, mem_cons]
          tauto

theorem hassePathOfLinearExtension_surjective :
    ∀ L ∈ hassePaths (LowerSet P), ∃ m, hassePathOfLinearExtension m = L := by
  rintro L ⟨hc, hb, ht⟩
  cases L with
  | nil => simp at hb
  | cons a L =>
  simp only [head?_cons, Option.some.injEq] at hb
  subst hb
  obtain ⟨m, hm, -, hlen, hL⟩ := exists_list_of_isChain_covBy L ⊥ hc
  have hL' : ∀ (i) (hi : i < (⊥ :: L).length),
      (((⊥ :: L)[i] : LowerSet P) : Set P) = {x | x ∈ m.take i} := fun i hi => by
    simp [hL i hi]
  have hall : ∀ x, x ∈ m := by
    intro x
    have hlast := hL' m.length (by simp [hlen])
    rw [getLast?_eq_getElem?, getElem?_eq_getElem (by simp)] at ht
    simp only [length_cons, hlen, Nat.add_sub_cancel, Option.some.injEq] at ht
    rw [ht, LowerSet.coe_top, take_length] at hlast
    exact (Set.ext_iff.1 hlast x).1 trivial
  have hpw : m.Pairwise fun a b => ¬ b < a := by
    refine pairwise_iff_getElem.2 fun i j hi hj hij hlt => ?_
    have hmem : m[i] ∈ (((⊥ :: L)[i + 1]'(by simp; omega) : LowerSet P) : Set P) := by
      rw [hL' (i + 1) (by simp; omega)]
      simp only [Set.mem_ofPred_eq, take_succ_eq hi, mem_append, mem_singleton, or_true]
    have hj' := ((⊥ :: L)[i + 1]'(by simp; omega)).lower hlt.le hmem
    rw [hL' (i + 1) (by simp; omega)] at hj'
    obtain ⟨k, hk, hkj⟩ := mem_take_iff_getElem.1 hj'
    have := (hm.getElem_inj_iff (hi := by omega) (hj := hj)).1 hkj
    omega
  refine ⟨⟨m, hm, hall, hpw⟩, ext_getElem (by simp [length_hassePathOfLinearExtension, hlen])
    fun i hi hi' => ?_⟩
  rw [getElem_hassePathOfLinearExtension]
  exact SetLike.coe_injective (by rw [hL' i hi', coe_prefixLowerSet])

/-- **Linear extensions are Hasse paths of the lattice of lower sets.** Let $P$ be a partially
ordered set. The linear extensions $(p_1, \dots, p_n)$ of $P$ are in bijection with the directed
paths from $\bot$ to $\top$ in the Hasse diagram of the lattice of lower sets of $P$: a linear
extension corresponds to the path $(\emptyset, \{p_1\}, \{p_1, p_2\}, \dots, \{p_1, \dots, p_n\})$,
and each step of a path adds one element of $P$. (For infinite $P$ there is no such finite list and
no such finite path.) -/
noncomputable def linearExtensionListsEquivHassePaths :
    linearExtensionLists P ≃ hassePaths (LowerSet P) :=
  Equiv.ofBijective (fun m => ⟨hassePathOfLinearExtension m,
      hassePathOfLinearExtension_mem_hassePaths m⟩)
    ⟨fun _ _ h => hassePathOfLinearExtension_injective (congrArg Subtype.val h),
      fun L => (hassePathOfLinearExtension_surjective L.1 L.2).imp fun _ h => Subtype.ext h⟩

theorem coe_linearExtensionListsEquivHassePaths (m : linearExtensionLists P) :
    (linearExtensionListsEquivHassePaths m : List (LowerSet P)) =
      hassePathOfLinearExtension m :=
  rfl

end LowerSet

section IsTop

variable {r : P} (hr : IsTop r) (p : P → Prop) (hp : ∀ x, p x ↔ x ≠ r)
include hr hp

omit [PartialOrder P] hr hp in
private theorem val_eq_of_dite_eq_some [DecidablePred p] {x : P} {b : {x // p x}}
    (h : (if hx : p x then some (⟨x, hx⟩ : {x // p x}) else none) = some b) : b.1 = x := by
  by_cases hx : p x
  · rw [dite_eq_left hx, Option.some.injEq] at h
    rw [← h]
  · rw [dite_eq_right hx] at h
    exact absurd h (by simp)

omit [PartialOrder P] hr hp in
-- Keeping the entries of a list that all satisfy `p`, as elements of the subtype, and forgetting
-- the subtype gives the list back.
private theorem map_val_filterMap_of_forall [DecidablePred p] :
    ∀ {l : List P}, (∀ x ∈ l, p x) →
      (l.filterMap fun x => if hx : p x then some (⟨x, hx⟩ : {x // p x}) else none).map
        Subtype.val = l
  | [], _ => rfl
  | a :: l, h => by
      rw [filterMap_cons, dite_eq_left (h a mem_cons_self), map_cons,
        map_val_filterMap_of_forall fun x hx => h x (mem_cons_of_mem _ hx)]

/-- **Linear extensions and a greatest element.** Let $P$ be a partially ordered set with a
greatest element $r$. The linear extensions of $P$ are exactly the lists $(p_1, \dots, p_n, r)$
with $(p_1, \dots, p_n)$ a linear extension of $P \setminus \{r\}$; here $P \setminus \{r\}$ is
given as the subtype of a predicate $p$ that holds exactly away from $r$. -/
noncomputable def linearExtensionListsEquivOfIsTop :
    linearExtensionLists {x // p x} ≃ linearExtensionLists P := by
  classical
  have hpr : ¬ p r := fun h => (hp r).1 h rfl
  exact
  { toFun m := ⟨m.1.map Subtype.val ++ [r], by
      obtain ⟨m, hnd, hall, hpw⟩ := m
      refine ⟨nodup_append.2 ⟨hnd.map Subtype.val_injective, nodup_singleton r, ?_⟩, ?_, ?_⟩
      · intro a ha b hb hab
        obtain ⟨y, -, rfl⟩ := mem_map.1 ha
        rw [mem_singleton] at hb
        subst hb
        exact hpr (hab ▸ y.2)
      · intro x
        by_cases hx : p x
        · exact mem_append_left _ (mem_map.2 ⟨⟨x, hx⟩, hall _, rfl⟩)
        · exact mem_append_right _ (mem_singleton.2 (not_not.1 (mt (hp x).2 hx)))
      · refine pairwise_append.2 ⟨pairwise_map.2 hpw, pairwise_singleton _ r, ?_⟩
        intro a _ b hb
        rw [mem_singleton] at hb
        exact hb ▸ (hr a).not_gt⟩
    invFun h := ⟨h.1.filterMap fun x => if hx : p x then some ⟨x, hx⟩ else none, by
      obtain ⟨h, hnd, hall, hpw⟩ := h
      refine ⟨hnd.filterMap fun a a' b hb hb' => ?_, fun y => ?_, ?_⟩
      · rw [← val_eq_of_dite_eq_some p hb, ← val_eq_of_dite_eq_some p hb']
      · exact mem_filterMap.2 ⟨y.1, hall _, by simp [y.2]⟩
      · refine pairwise_filterMap.2 (hpw.imp fun {a c} hac b hb b' hb' => ?_)
        change ¬ b'.1 < b.1
        rwa [val_eq_of_dite_eq_some p hb, val_eq_of_dite_eq_some p hb']⟩
    left_inv m := by
      refine Subtype.ext ?_
      simp only [filterMap_append, filterMap_map, filterMap_cons, filterMap_nil, dite_eq_right hpr,
        append_nil]
      conv_rhs => rw [← filterMap_some (l := m.1)]
      congr 1
      funext y
      simp [y.2]
    right_inv h := by
      obtain ⟨h, hnd, hall, hpw⟩ := h
      refine Subtype.ext ?_
      obtain ⟨h₁, h₂, rfl⟩ := append_of_mem (hall r)
      have hr₁ : r ∉ h₁ := ((nodup_append.1 hnd).2.2 r · r mem_cons_self rfl)
      have h₂nil : h₂ = [] := by
        rw [eq_nil_iff_forall_not_mem]
        intro y hy
        have hyr : ¬ y < r := (pairwise_cons.1 (pairwise_append.1 hpw).2.1).1 y hy
        have hry : y = r := ((hr y).lt_or_eq).resolve_left hyr
        exact (nodup_cons.1 (nodup_append.1 hnd).2.1).1 (hry ▸ hy)
      subst h₂nil
      simp only [filterMap_append, filterMap_cons, filterMap_nil, dite_eq_right hpr, append_nil]
      rw [map_val_filterMap_of_forall p fun x hx => (hp x).2 fun hxr => hr₁ (hxr ▸ hx)] }

end IsTop

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.AcyclicSchema
public import Mathlib.Data.List.TFAE
import Mathlib.Algebra.Field.ZMod

/-!
# Characterizations of acyclic database schemas

Beeri, Fagin, Maier and Yannakakis, *On the Desirability of Acyclic Database Schemes*,
J. ACM 30 (1983), Theorem 3.4 (p. 488), characterize acyclicity by, among other conditions,
pairwise-to-global consistency, full reducers, join trees and the success of Graham's algorithm.
The formulation below follows Abiteboul, Hull and Vianu, *Foundations of Databases*, §6.4,
Theorem 6.4.5, properties (1)–(4), using their ear-deletion Algorithm 6.4.4. The book's
fifth property uses articulation sets of restricted, reduced hypergraphs.

`acyclicSchema_characterizations` proves that the four properties are equivalent: every pairwise
consistent instance is globally consistent (1), there is a full semijoin reducer (2), there is a
join tree (3), and every maximal GYO ear-removal run ends with no scheme left (4).

## Proof

* (1) ⇒ (4). Suppose a maximal run from all schemes stops at a nonempty family $F$ with no ear.
  Fix a prime $p > |F|$ and let every value range over $\{0, \dots, p-1\}$, read in
  $\mathbb{Z}/p$. Each relation of $F$ is the set of solutions of one linear equation in the
  values of its attributes. For each attribute, the coefficients of the schemes of $F$
  containing it sum to zero, while the right-hand sides sum to one, so no tuple restricts into
  every relation of $F$. Because $F$ has no ear, each scheme of $F$ has, outside any other
  scheme of $F$, an attribute shared with a third scheme; its coefficient is nonzero, which
  makes the instance pairwise consistent. The removed ears are added back in reverse order of
  removal: an ear $e$ with witness $j$ (any remaining scheme if $e$ meets none of them) gets
  the rows of $j$ on the attributes common to $e$ and $j$, with the value $0$ on the other
  attributes of $e$. This keeps the instance pairwise consistent, and still no tuple restricts
  into every relation. Hence (1) fails.
* (4) ⇒ (2) and (4) ⇒ (3). A maximal run from all schemes exists
  (`exists_terminal_earRemoval`), so by (4) some run reaches the empty family. Adding the ears
  back in reverse order, with an ear $e$ attached to a witness $j$ (any remaining scheme if
  $e$ meets none of them), one builds a semijoin program — semijoin $j$ by $e$, run the program
  of the remaining family, then semijoin $e$ by $j$ — after which every tuple of every relation
  extends to a tuple of the full join, and a join tree, obtained by adding the edge $\{e, j\}$.
* (3) ⇒ (1). Given a join tree and a pairwise consistent instance, pick a local tuple and take a
  largest set of schemes that contains its scheme, is connected in the tree, and carries
  pairwise compatible tuples from the relations. A tree neighbour outside the set receives a
  tuple compatible with its neighbour inside, by pairwise consistency; the join-tree condition
  on the path through that neighbour makes it compatible with every tuple of the set. So the
  set contains all schemes, and the tuples combine into a tuple of the full join.
* (2) ⇒ (1) is `globallyConsistent_of_hasFullReducer`.

The hypotheses that the schemes are distinct and nonempty are not needed in the proof.
-/

public section

namespace Cslib.Databases.AcyclicSchema

section Counterexample

variable {N A : Type*} [DecidableEq N] [DecidableEq A] {sch : N → Finset A}

/-- An instance on the family `X` that is conforming, nonempty and pairwise consistent on `X`,
while no tuple restricts into every relation of `X`. -/
private def Bad (sch : N → Finset A) (X : Finset N) (I : N → Finset (Tuple A ℕ)) : Prop :=
  X.Nonempty ∧ (∀ i ∈ X, IsOver (sch i) (I i)) ∧ (∀ i ∈ X, (I i).Nonempty) ∧
    (∀ i ∈ X, ∀ j ∈ X, ∀ t ∈ I i, ∃ u ∈ I j, t.Compatible u) ∧
    ¬ ∃ t : Tuple A ℕ, ∀ i ∈ X, t.restrict (sch i) ∈ I i

private theorem bad_core [Finite A] (F : Finset N) (hF : F.Nonempty)
    (hstop : ∀ i, ¬ IsEar sch F i) : ∃ I, Bad sch F I := by
  classical
  have := Fintype.ofFinite A
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (F.card + 1)
  have := Fact.mk hp
  have hs : ∀ a, ∃ i, (∃ k ∈ F, a ∈ sch k) → i ∈ F ∧ a ∈ sch i := fun a => by
    by_cases h : ∃ k ∈ F, a ∈ sch k
    · obtain ⟨k, hk, hak⟩ := h
      exact ⟨k, fun _ => ⟨hk, hak⟩⟩
    · exact ⟨hF.choose, fun h' => absurd h' h⟩
  choose s hs using hs
  obtain ⟨i0, hi0⟩ := hF
  obtain ⟨w, hw⟩ : ∃ w : N → A → ZMod p, ∀ i a, w i a = if a ∈ sch i then
      1 - (if i = s a then (((F.filter fun k => a ∈ sch k).card : ℕ) : ZMod p) else 0) else 0 :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : N → ZMod p, ∀ i, c i = if i = i0 then 1 else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨enc, henc⟩ : ∃ enc : N → (A → ZMod p) → Tuple A ℕ,
      ∀ i f a, enc i f a = if a ∈ sch i then some (f a).val else none := ⟨_, fun _ _ _ => rfl⟩
  have wzero : ∀ i a, a ∉ sch i → w i a = 0 := fun i a h => by simp [hw, h]
  have colsum : ∀ a, ∑ i ∈ F, w i a = 0 := by
    intro a
    by_cases h : ∃ k ∈ F, a ∈ sch k
    · obtain ⟨hsF, hsa⟩ := hs a h
      have hmem : s a ∈ F.filter fun k => a ∈ sch k := Finset.mem_filter.2 ⟨hsF, hsa⟩
      rw [← Finset.sum_filter_of_ne (p := fun k => a ∈ sch k) (fun i _ h0 => by
        by_contra hn; exact h0 (wzero i a hn))]
      rw [Finset.sum_congr rfl (fun i hi => by rw [hw, ite_eq_left (Finset.mem_filter.1 hi).2]),
        Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left hmem]
      simp
    · push Not at h
      exact Finset.sum_eq_zero fun i hi => wzero i a (h i hi)
  have wne : ∀ j ∈ F, ∀ b ∈ sch j, ∀ k ∈ F, k ≠ j → b ∈ sch k → w j b ≠ 0 := by
    intro j hj b hb k hk hkj hbk
    rw [hw, ite_eq_left hb]
    split_ifs with hjs
    · set n := (F.filter fun k => b ∈ sch k).card
      have h2 : 1 < n := Finset.one_lt_card.2 ⟨j, Finset.mem_filter.2 ⟨hj, hb⟩, k,
        Finset.mem_filter.2 ⟨hk, hbk⟩, hkj.symm⟩
      have hlt : n < p := lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.card_filter_le _ _)) hpN
      intro h0
      have h1 : ((n : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
        rw [Nat.cast_one]; exact (sub_eq_zero.1 h0).symm
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt hp.one_lt] at h1
      omega
    · simp
  have solve : ∀ j ∈ F, ∀ b ∈ sch j, ∀ k ∈ F, k ≠ j → b ∈ sch k → ∀ f : A → ZMod p,
      ∃ g : A → ZMod p, ∑ a, w j a * g a = c j ∧ ∀ a, a ≠ b → g a = f a := by
    intro j hj b hb k hk hkj hbk f
    set x := (c j - ∑ a ∈ Finset.univ.erase b, w j a * f a) / w j b
    refine ⟨Function.update f b x, ?_, fun a hab => Function.update_of_ne hab _ _⟩
    have hsum : ∑ a ∈ Finset.univ.erase b, w j a * Function.update f b x a =
        ∑ a ∈ Finset.univ.erase b, w j a * f a :=
      Finset.sum_congr rfl fun a ha => by rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), hsum, Function.update_self,
      mul_div_cancel₀ _ (wne j hj b hb k hk hkj hbk), sub_add_cancel]
  let I : N → Finset (Tuple A ℕ) := fun i =>
    ((Finset.univ : Finset (A → ZMod p)).filter fun f => ∑ a, w i a * f a = c i).image (enc i)
  have memI : ∀ i t, t ∈ I i ↔ ∃ f, ∑ a, w i a * f a = c i ∧ enc i f = t := by
    intro i t
    simp [I]
  refine ⟨I, ⟨i0, hi0⟩, ?_, ?_, ?_, ?_⟩
  · intro i _ t ht
    obtain ⟨f, -, rfl⟩ := (memI i t).1 ht
    intro a
    by_cases ha : a ∈ sch i <;> simp [henc, ha]
  · intro j hj
    have h := hstop j
    simp only [IsEar, not_and, not_or] at h
    obtain ⟨h1, -⟩ := h hj
    push Not at h1
    obtain ⟨k, hk, hdis⟩ := h1
    obtain ⟨b, hbj, hbk⟩ := Finset.not_disjoint_iff.1 hdis
    obtain ⟨g, hg, -⟩ := solve j hj b hbj k (Finset.mem_of_mem_erase hk)
      (Finset.ne_of_mem_erase hk) hbk 0
    exact ⟨enc j g, (memI j _).2 ⟨g, hg, rfl⟩⟩
  · intro i hi j hj t ht
    by_cases hij : i = j
    · subst hij
      exact ⟨t, ht, Tuple.compatible_self t⟩
    obtain ⟨f, -, rfl⟩ := (memI i t).1 ht
    have h := hstop j
    simp only [IsEar, not_and, not_or] at h
    obtain ⟨-, h2⟩ := h hj
    push Not at h2
    obtain ⟨k, hk, hsub⟩ := h2 i (Finset.mem_erase.2 ⟨hij, hi⟩)
    obtain ⟨b, hb, hbi⟩ := Finset.not_subset.1 hsub
    rw [Finset.mem_inter] at hb
    obtain ⟨g, hg, hgf⟩ := solve j hj b hb.1 k (Finset.mem_of_mem_erase hk)
      (Finset.ne_of_mem_erase hk) hb.2 f
    refine ⟨enc j g, (memI j _).2 ⟨g, hg, rfl⟩, fun a => ?_⟩
    by_cases hai : a ∈ sch i
    · by_cases haj : a ∈ sch j
      · have hab : a ≠ b := fun h => hbi (h ▸ hai)
        simp [henc, hai, haj, hgf a hab]
      · simp [henc, haj]
    · simp [henc, hai]
  · rintro ⟨t, ht⟩
    have key : ∀ i ∈ F, ∑ a, w i a * (((t a).getD 0 : ℕ) : ZMod p) = c i := by
      intro i hi
      obtain ⟨f, hf, hft⟩ := (memI i _).1 (ht i hi)
      rw [← hf]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a ∈ sch i
      · have h := congrFun hft a
        simp only [henc, ha, ite_true, Tuple.restrict_apply] at h
        rw [← h]
        simp
      · simp [wzero i a ha]
    have h1 : ∑ i ∈ F, c i = 1 := by simp [hc, hi0]
    have h0 : ∑ i ∈ F, ∑ a, w i a * (((t a).getD 0 : ℕ) : ZMod p) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [← Finset.sum_mul, colsum a, zero_mul]
    rw [Finset.sum_congr rfl key, h1] at h0
    exact one_ne_zero h0

private theorem bad_ear {X Y : Finset N} {I : N → Finset (Tuple A ℕ)} (hstep : EarStep sch X Y)
    (hY : Bad sch Y I) : ∃ I', Bad sch X I' := by
  classical
  obtain ⟨e, ⟨heX, hear⟩, rfl⟩ := hstep
  obtain ⟨hne, hconf, hnon, hpc, hbad⟩ := hY
  obtain ⟨j, hjY, hRI⟩ : ∃ j ∈ X.erase e, ∀ k ∈ X.erase e, sch e ∩ sch k ⊆ sch j := by
    rcases hear with hdis | hw
    · obtain ⟨j, hj⟩ := hne
      exact ⟨j, hj, fun k hk => by
        rw [Finset.disjoint_iff_inter_eq_empty.1 (hdis k hk)]
        exact Finset.empty_subset _⟩
    · exact hw
  let ext : Tuple A ℕ → Tuple A ℕ := fun v a => if a ∈ sch e then some ((v a).getD 0) else none
  have hext : ∀ k ∈ X.erase e, ∀ v u : Tuple A ℕ, v.IsOver (sch j) → u.IsOver (sch k) →
      v.Compatible u → (ext v).Compatible u := by
    intro k hk v u hv hu hc a
    by_cases hae : a ∈ sch e
    · rcases hua : u a with _ | y
      · exact Or.inr (Or.inl rfl)
      · have hak : a ∈ sch k := (hu a).1 (by simp [hua])
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 ((hv a).2 (hRI k hk
          (Finset.mem_inter.2 ⟨hae, hak⟩)))
        refine Or.inr (Or.inr ?_)
        rcases hc a with h | h | h
        · simp [hz] at h
        · simp [hua] at h
        · rw [hz, hua] at h
          simp [ext, hae, hz, h]
    · exact Or.inl (by simp [ext, hae])
  have heY : e ∉ X.erase e := Finset.notMem_erase e X
  let I' := Function.update I e ((I j).image ext)
  have hI'Y : ∀ k ∈ X.erase e, I' k = I k := fun k hk =>
    Function.update_of_ne (by rintro rfl; exact heY hk) _ _
  have hI'e : I' e = (I j).image ext := Function.update_self _ _ _
  have hX : ∀ i ∈ X, i = e ∨ i ∈ X.erase e := fun i hi => by
    by_cases h : i = e
    · exact Or.inl h
    · exact Or.inr (Finset.mem_erase.2 ⟨h, hi⟩)
  refine ⟨I', ⟨e, heX⟩, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases hX i hi with rfl | hiY
    · rw [hI'e]
      intro t ht
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 ht
      intro a
      by_cases h : a ∈ sch i <;> simp [ext, h]
    · rw [hI'Y i hiY]
      exact hconf i hiY
  · intro i hi
    rcases hX i hi with rfl | hiY
    · rw [hI'e]
      exact (hnon j hjY).image _
    · rw [hI'Y i hiY]
      exact hnon i hiY
  · intro i hi i' hi' t ht
    rcases hX i hi with rfl | hiY <;> rcases hX i' hi' with rfl | hi'Y
    · exact ⟨t, ht, Tuple.compatible_self t⟩
    · rw [hI'e] at ht
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨u, hu, hc⟩ := hpc j hjY i' hi'Y v hv
      exact ⟨u, by rw [hI'Y i' hi'Y]; exact hu,
        hext i' hi'Y v u (hconf j hjY v hv) (hconf i' hi'Y u hu) hc⟩
    · rw [hI'Y i hiY] at ht
      obtain ⟨v, hv, hc⟩ := hpc i hiY j hjY t ht
      exact ⟨ext v, by rw [hI'e]; exact Finset.mem_image_of_mem _ hv,
        (hext i hiY v t (hconf j hjY v hv) (hconf i hiY t ht) hc.symm).symm⟩
    · rw [hI'Y i hiY] at ht
      rw [hI'Y i' hi'Y]
      exact hpc i hiY i' hi'Y t ht
  · rintro ⟨t, ht⟩
    exact hbad ⟨t, fun i hi => by
      rw [← hI'Y i hi]
      exact ht i (Finset.mem_of_mem_erase hi)⟩

private theorem gyoEmpties_of_consistent [Fintype N] [Fintype A]
    (h : ∀ I, Expr.Conforms sch I → PairwiseConsistent sch I → GloballyConsistent sch I) :
    GYOEmpties sch := by
  intro F hrun hstop
  by_contra hne
  have hF : F.Nonempty := Finset.nonempty_iff_ne_empty.2 hne
  have key : ∀ X, Relation.ReflTransGen (EarStep sch) X F → ∃ I, Bad sch X I := by
    intro X hX
    induction hX using Relation.ReflTransGen.head_induction_on with
    | refl => exact bad_core F hF hstop
    | head hstep _ ih =>
      obtain ⟨I, hI⟩ := ih
      exact bad_ear hstep hI
  obtain ⟨I, ⟨i0, -⟩, hconf, hnon, hpc, hbad⟩ := key _ hrun
  have hconf' : Expr.Conforms sch I := fun i => hconf i (Finset.mem_univ i)
  have hgc := h I hconf' fun i j => by
    ext t
    rw [mem_project_join_iff (hconf' i)]
    exact ⟨fun h => h.1, fun ht => ⟨ht, hpc i (Finset.mem_univ _) j (Finset.mem_univ _) t ht⟩⟩
  obtain ⟨t0, ht0⟩ := hnon i0 (Finset.mem_univ _)
  have hmem : t0 ∈ Tuple.restrict (sch i0) '' fullJoin sch I := by
    rw [hgc i0]
    exact ht0
  obtain ⟨g, ⟨-, hg⟩, -⟩ := hmem
  exact hbad ⟨g, fun i _ => hg i⟩

end Counterexample

section Runs

variable {N A : Type*} [DecidableEq N] [DecidableEq A] {sch : N → Finset A}

private theorem ear_decomp {X Y : Finset N} (h : EarStep sch X Y) :
    ∃ e, e ∉ Y ∧ X = insert e Y ∧ (Y = ∅ ∨ ∃ j ∈ Y, ∀ k ∈ Y, sch e ∩ sch k ⊆ sch j) := by
  obtain ⟨e, ⟨heX, hear⟩, rfl⟩ := h
  refine ⟨e, Finset.notMem_erase e X, (Finset.insert_erase heX).symm, ?_⟩
  rcases (X.erase e).eq_empty_or_nonempty with h | ⟨j, hj⟩
  · exact Or.inl h
  · refine Or.inr ?_
    rcases hear with hdis | hw
    · exact ⟨j, hj, fun k hk => by
        rw [Finset.disjoint_iff_inter_eq_empty.1 (hdis k hk)]
        exact Finset.empty_subset _⟩
    · exact hw

private theorem glue {Y : Finset N} {e j : N}
    (hRI : ∀ k ∈ Y, sch e ∩ sch k ⊆ sch j) {g u : Tuple A ℕ} (hg : g.IsOver (Y.biUnion sch))
    (hu : u.IsOver (sch e)) (hc : (g.restrict (sch j)).Compatible u) :
    (Tuple.merge g u).IsOver ((insert e Y).biUnion sch) ∧
      (∀ k ∈ Y, (Tuple.merge g u).restrict (sch k) = g.restrict (sch k)) ∧
      (Tuple.merge g u).restrict (sch e) = u := by
  refine ⟨?_, fun k hk => ?_, ?_⟩
  · rw [Finset.biUnion_insert, Finset.union_comm]
    exact Tuple.isOver_merge hg hu
  · funext a
    by_cases hak : a ∈ sch k
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 ((hg a).2 (Finset.mem_biUnion.2 ⟨k, hk, hak⟩))
      simp [Tuple.merge, hak, hz]
    · simp [hak]
  · funext a
    by_cases hae : a ∈ sch e
    · by_cases haU : a ∈ Y.biUnion sch
      · obtain ⟨k, hk, hak⟩ := Finset.mem_biUnion.1 haU
        have haj := hRI k hk (Finset.mem_inter.2 ⟨hae, hak⟩)
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 ((hg a).2 haU)
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((hu a).2 hae)
        rcases hc a with h | h | h
        · simp [haj, hz] at h
        · simp [hy] at h
        · simp only [Tuple.restrict_apply, haj, ite_true, hz, hy] at h
          simp [Tuple.merge, hae, hz, hy, h]
      · simp [Tuple.merge, hae, hg.eq_none haU]
    · simp [hae, hu.eq_none hae]

/-- Every tuple of a relation of the family `X` extends to a tuple over the union of the
schemes of `X` that restricts into every relation of `X`. -/
private def ExtendsOn (sch : N → Finset A) (X : Finset N) (I : N → Finset (Tuple A ℕ)) : Prop :=
  ∀ i ∈ X, ∀ t ∈ I i, ∃ g : Tuple A ℕ, g.IsOver (X.biUnion sch) ∧
    (∀ k ∈ X, g.restrict (sch k) ∈ I k) ∧ g.restrict (sch i) = t

variable [Fintype A]

private theorem conforms_runSemijoins {I : N → Finset (Tuple A ℕ)} (hI : Expr.Conforms sch I)
    (P : List (N × N)) : Expr.Conforms sch (runSemijoins sch P I) := by
  induction P generalizing I with
  | nil => exact hI
  | cons ij P ih => exact ih (conforms_semijoinStep hI ij)

private theorem runSemijoins_subset {I : N → Finset (Tuple A ℕ)} (hI : Expr.Conforms sch I)
    (P : List (N × N)) (k : N) : runSemijoins sch P I k ⊆ I k := by
  induction P generalizing I with
  | nil => exact Finset.Subset.refl _
  | cons ij P ih =>
    refine (ih (conforms_semijoinStep hI ij)).trans fun t ht => ?_
    by_cases hk : k = ij.1
    · subst hk
      rw [semijoinStep, Function.update_self] at ht
      exact ((mem_project_join_iff (hI _)).1 ht).1
    · rwa [semijoinStep, Function.update_of_ne hk] at ht

private theorem reducer_of_run {X : Finset N} (h : Relation.ReflTransGen (EarStep sch) X ∅) :
    ∃ P : List (N × N), (∀ I, Expr.Conforms sch I → ExtendsOn sch X (runSemijoins sch P I)) ∧
      ∀ I i, i ∉ X → runSemijoins sch P I i = I i := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], fun _ _ i hi => absurd hi (Finset.notMem_empty i), fun _ _ _ => rfl⟩
  | @head X Y hstep _ ih =>
    obtain ⟨P, hP, hPu⟩ := ih
    obtain ⟨e, heY, rfl, hcase⟩ := ear_decomp hstep
    rcases hcase with hY | ⟨j, hj, hRI⟩
    · subst hY
      refine ⟨P, fun I hI i hi t ht => ?_, fun I i hi => hPu I i (Finset.notMem_empty i)⟩
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hi
      subst hi
      rw [hPu I i (Finset.notMem_empty i)] at ht
      refine ⟨t, by simpa using hI i t ht, fun k hk => ?_, (hI i t ht).restrict_self⟩
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hk
      subst hk
      rw [(hI k t ht).restrict_self, hPu I k (Finset.notMem_empty k)]
      exact ht
    have hej : e ≠ j := fun h => heY (h ▸ hj)
    refine ⟨(j, e) :: (P ++ [(e, j)]), fun I hI => ?_, fun I i hi => ?_⟩
    · have hrun : runSemijoins sch ((j, e) :: (P ++ [(e, j)])) I =
          semijoinStep sch (runSemijoins sch P (semijoinStep sch I (j, e))) (e, j) := by
        simp only [runSemijoins, List.foldl_cons, List.foldl_append, List.foldl_nil]
      rw [hrun]
      set I1 := semijoinStep sch I (j, e)
      set I2 := runSemijoins sch P I1
      have hI1 : Expr.Conforms sch I1 := conforms_semijoinStep hI (j, e)
      have hI2 : Expr.Conforms sch I2 := conforms_runSemijoins hI1 P
      have hext2 := hP I1 hI1
      have hI2e : I2 e = I e := (hPu I1 e heY).trans (Function.update_of_ne hej _ _)
      have hI3e : semijoinStep sch I2 (e, j) e = project (sch e) (join (I2 e) (I2 j)) :=
        Function.update_self _ _ _
      have hI3k : ∀ k ∈ Y, semijoinStep sch I2 (e, j) k = I2 k := fun k hk =>
        Function.update_of_ne (by rintro rfl; exact heY hk) _ _
      intro i hi t ht
      rcases Finset.mem_insert.1 hi with rfl | hiY
      · rw [hI3e] at ht
        obtain ⟨htI2, w, hw, hc⟩ := (mem_project_join_iff (hI2 i)).1 ht
        obtain ⟨g, hg, hgk, hgj⟩ := hext2 j hj w hw
        obtain ⟨h1, h2, h3⟩ := glue hRI hg (hI2 i t htI2) (by rw [hgj]; exact hc.symm)
        refine ⟨Tuple.merge g t, h1, fun k hk => ?_, h3⟩
        rcases Finset.mem_insert.1 hk with rfl | hkY
        · rw [h3, hI3e]
          exact ht
        · rw [h2 k hkY, hI3k k hkY]
          exact hgk k hkY
      · rw [hI3k i hiY] at ht
        obtain ⟨g, hg, hgk, hgi⟩ := hext2 i hiY t ht
        have hgj : g.restrict (sch j) ∈ I1 j := runSemijoins_subset hI1 P j (hgk j hj)
        rw [show I1 j = project (sch j) (join (I j) (I e)) from Function.update_self _ _ _]
          at hgj
        obtain ⟨-, u, hu, hc⟩ := (mem_project_join_iff (hI j)).1 hgj
        have hu3 : u ∈ semijoinStep sch I2 (e, j) e := by
          rw [hI3e, mem_project_join_iff (hI2 e)]
          exact ⟨hI2e ▸ hu, _, hgk j hj, hc.symm⟩
        obtain ⟨h1, h2, h3⟩ := glue hRI hg (hI e u hu) hc
        refine ⟨Tuple.merge g u, h1, fun k hk => ?_, by rw [h2 i hiY]; exact hgi⟩
        rcases Finset.mem_insert.1 hk with rfl | hkY
        · rw [h3]
          exact hu3
        · rw [h2 k hkY, hI3k k hkY]
          exact hgk k hkY
    · rw [Finset.mem_insert, not_or] at hi
      have hij : i ≠ j := fun h => hi.2 (h ▸ hj)
      simp only [runSemijoins, List.foldl_cons, List.foldl_append, List.foldl_nil]
      rw [semijoinStep, Function.update_of_ne hi.1]
      change runSemijoins sch P (semijoinStep sch I (j, e)) i = I i
      rw [hPu _ i hi.2, semijoinStep, Function.update_of_ne hij]

private theorem hasFullReducer_of_run [Fintype N]
    (h : Relation.ReflTransGen (EarStep sch) Finset.univ ∅) : HasFullReducer sch := by
  obtain ⟨P, hP, -⟩ := reducer_of_run h
  refine ⟨P, fun I hI i => ?_⟩
  ext t
  constructor
  · rintro ⟨g, ⟨-, hg⟩, rfl⟩
    exact hg i
  · intro ht
    obtain ⟨g, hg, hgk, hgi⟩ := hP I hI i (Finset.mem_univ _) t ht
    exact ⟨g, ⟨hg, fun k => hgk k (Finset.mem_univ _)⟩, hgi⟩

end Runs

section Trees

variable {N A : Type*} [DecidableEq A] {sch : N → Finset A}

/-- Every attribute shared by the endpoints of a path of `T` lies in every scheme on it. -/
private def PathProp (sch : N → Finset A) (T : SimpleGraph N) : Prop :=
  ∀ i j (p : T.Walk i j), p.IsPath → ∀ k ∈ p.support, sch i ∩ sch j ⊆ sch k

private theorem walk_mem {G : SimpleGraph N} {X : Finset N} (hG : ∀ u v, G.Adj u v → u ∈ X)
    {u w : N} (q : G.Walk u w) (hu : u ∈ X) : w ∈ X := by
  induction q with
  | nil => exact hu
  | cons h q ih => exact ih (hG _ _ h.symm)

private theorem path_end {T : SimpleGraph N} {e j : N} (hiso : ∀ v, ¬ T.Adj e v)
    (adj_e : ∀ x, (T ⊔ SimpleGraph.edge e j).Adj e x → x = j) {i i' : N}
    (p : (T ⊔ SimpleGraph.edge e j).Walk i i') (hp : p.IsPath) (hi : i ≠ e)
    (he : e ∈ p.support) : i' = e := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at he
    exact absurd he.symm hi
  | @cons u v w h q ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at he
    rcases he with he | he
    · exact absurd he.symm hi
    by_cases hv : v = e
    · subst hv
      cases q with
      | nil => rfl
      | @cons _ x _ h2 q2 =>
        exfalso
        have hux : u = x := (adj_e _ h.symm).trans (adj_e _ h2).symm
        subst hux
        apply hp.2
        rw [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ q2.start_mem_support
    · exact ih hp.1 hv he

private theorem pathProp_step {T : SimpleGraph N} {Y : Finset N} {e j : N}
    (hTY : ∀ u v, T.Adj u v → u ∈ Y) (heY : e ∉ Y) (hj : j ∈ Y)
    (hRI : ∀ k ∈ Y, sch e ∩ sch k ⊆ sch j) (hP : PathProp sch T) :
    PathProp sch (T ⊔ SimpleGraph.edge e j) := by
  classical
  have hiso : ∀ v, ¬ T.Adj e v := fun v h => heY (hTY _ _ h)
  have adj_e : ∀ x, (T ⊔ SimpleGraph.edge e j).Adj e x → x = j := by
    intro x h
    rcases (SimpleGraph.sup_adj _ _ _ _).1 h with h | h
    · exact absurd h (hiso x)
    · rw [SimpleGraph.edge_adj] at h
      rcases h.1 with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · rfl
      · exact absurd rfl h.2
  have hX : ∀ u v, (T ⊔ SimpleGraph.edge e j).Adj u v → u ∈ insert e Y := by
    intro u v h
    rcases (SimpleGraph.sup_adj _ _ _ _).1 h with h | h
    · exact Finset.mem_insert_of_mem (hTY u v h)
    · rw [SimpleGraph.edge_adj] at h
      rcases h.1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem hj
  have transfer : ∀ {u w : N} (q : (T ⊔ SimpleGraph.edge e j).Walk u w), q.IsPath →
      e ∉ q.support → ∀ k ∈ q.support, sch u ∩ sch w ⊆ sch k := by
    intro u w q hq he k hk
    have hedges : ∀ x ∈ q.edges, x ∈ T.edgeSet := by
      intro x
      refine Sym2.ind (fun a b hx => ?_) x
      rcases (SimpleGraph.sup_adj _ _ _ _).1 (q.adj_of_mem_edges hx) with h | h
      · exact h
      · rw [SimpleGraph.edge_adj] at h
        rcases h.1 with ⟨rfl, -⟩ | ⟨-, rfl⟩
        · exact absurd (q.fst_mem_support_of_mem_edges hx) he
        · exact absurd (q.snd_mem_support_of_mem_edges hx) he
    exact hP u w (q.transfer T hedges) (hq.transfer hedges) k
      (by rw [SimpleGraph.Walk.support_transfer]; exact hk)
  have from_e : ∀ {w : N} (p : (T ⊔ SimpleGraph.edge e j).Walk e w), p.IsPath →
      ∀ k ∈ p.support, sch e ∩ sch w ⊆ sch k := by
    intro w p hp k hk
    cases p with
    | nil =>
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hk
      subst hk
      exact Finset.inter_subset_left
    | cons h q =>
      obtain rfl := adj_e _ h
      rw [SimpleGraph.Walk.cons_isPath_iff] at hp
      have hwY : w ∈ Y := by
        rcases Finset.mem_insert.1 (walk_mem hX q (Finset.mem_insert_of_mem hj)) with h | h
        · exact absurd (h ▸ q.end_mem_support) hp.2
        · exact h
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hk
      rcases hk with rfl | hk
      · exact Finset.inter_subset_left
      · exact (Finset.subset_inter (hRI w hwY) Finset.inter_subset_right).trans
          (transfer q hp.1 hp.2 k hk)
  intro i i' p hp k hk
  by_cases he : e ∈ p.support
  · by_cases hi : i = e
    · subst hi
      exact from_e p hp k hk
    · obtain rfl := path_end hiso adj_e p hp hi he
      rw [Finset.inter_comm]
      exact from_e p.reverse hp.reverse k
        (by rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]; exact hk)
  · exact transfer p hp he k hk

private theorem tree_of_run [DecidableEq N] {X : Finset N}
    (h : Relation.ReflTransGen (EarStep sch) X ∅) :
    ∃ T : SimpleGraph N, (∀ u v, T.Adj u v → u ∈ X) ∧ (∀ u ∈ X, ∀ v ∈ X, T.Reachable u v) ∧
      T.IsAcyclic ∧ PathProp sch T := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨⊥, fun _ _ h => h.elim, fun u hu => absurd hu (Finset.notMem_empty u),
      SimpleGraph.isAcyclic_bot, fun i j p _ k hk => ?_⟩
    cases p with
    | nil =>
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hk
      subst hk
      exact Finset.inter_subset_left
    | cons h _ => exact h.elim
  | @head X Y hstep _ ih =>
    obtain ⟨T, hTY, hreach, hacyc, hpath⟩ := ih
    obtain ⟨e, heY, rfl, hcase⟩ := ear_decomp hstep
    rcases hcase with hY | ⟨j, hj, hRI⟩
    · subst hY
      refine ⟨T, fun u v h => absurd (hTY u v h) (Finset.notMem_empty u), ?_, hacyc, hpath⟩
      intro u hu v hv
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hu hv
      subst hu hv
      rfl
    have hej : e ≠ j := fun h => heY (h ▸ hj)
    have hiso : ∀ v, ¬ T.Adj e v := fun v h => heY (hTY _ _ h)
    have hadj : (T ⊔ SimpleGraph.edge e j).Adj e j :=
      (SimpleGraph.sup_adj _ _ _ _).2 (Or.inr ((SimpleGraph.edge_adj _ _ _ _).2
        ⟨Or.inl ⟨rfl, rfl⟩, hej⟩))
    have mono : ∀ a b, T.Reachable a b → (T ⊔ SimpleGraph.edge e j).Reachable a b :=
      fun a b h => h.mono le_sup_left
    refine ⟨T ⊔ SimpleGraph.edge e j, ?_, ?_, hacyc.sup_edge_of_not_reachable ?_,
      pathProp_step hTY heY hj hRI hpath⟩
    · intro u v h
      rcases (SimpleGraph.sup_adj _ _ _ _).1 h with h | h
      · exact Finset.mem_insert_of_mem (hTY u v h)
      · rw [SimpleGraph.edge_adj] at h
        rcases h.1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem hj
    · intro u hu v hv
      rcases Finset.mem_insert.1 hu with rfl | huY <;> rcases Finset.mem_insert.1 hv with rfl | hvY
      · rfl
      · exact hadj.reachable.trans (mono _ _ (hreach j hj v hvY))
      · exact (mono _ _ (hreach u huY j hj)).trans hadj.reachable.symm
      · exact mono _ _ (hreach u huY v hvY)
    · rintro ⟨q⟩
      cases q with
      | nil => exact hej rfl
      | cons h _ => exact hiso _ h

private theorem hasJoinTree_of_run [Fintype N] [Nonempty N] [DecidableEq N]
    (h : Relation.ReflTransGen (EarStep sch) Finset.univ ∅) : HasJoinTree sch := by
  obtain ⟨T, -, hreach, hacyc, hpath⟩ := tree_of_run h
  exact ⟨T, ⟨⟨fun u v => hreach u (Finset.mem_univ _) v (Finset.mem_univ _)⟩, hacyc⟩, hpath⟩

private theorem consistent_of_hasJoinTree [Fintype N] [Fintype A] (h : HasJoinTree sch)
    (I : N → Finset (Tuple A ℕ)) (hI : Expr.Conforms sch I) (hp : PairwiseConsistent sch I) :
    GloballyConsistent sch I := by
  classical
  obtain ⟨T, htree, hpath⟩ := h
  intro i0
  ext t0
  constructor
  · rintro ⟨g, ⟨-, hg⟩, rfl⟩
    exact hg i0
  intro ht0
  rw [Finset.mem_coe] at ht0
  let Good : Finset N → Prop := fun S => ∃ τ : N → Tuple A ℕ, i0 ∈ S ∧ τ i0 = t0 ∧
    (∀ v ∈ S, τ v ∈ I v) ∧ (∀ v ∈ S, ∀ w ∈ S, (τ v).Compatible (τ w)) ∧
    ∀ w ∈ S, ∃ q : T.Walk i0 w, ∀ x ∈ q.support, x ∈ S
  have hgood0 : Good {i0} := by
    refine ⟨fun _ => t0, Finset.mem_singleton_self _, rfl, fun v hv => ?_,
      fun _ _ _ _ => Tuple.compatible_self t0, fun w hw => ?_⟩
    · rw [Finset.mem_singleton.1 hv]
      exact ht0
    · rw [Finset.mem_singleton.1 hw]
      exact ⟨SimpleGraph.Walk.nil, by simp⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image (Finset.univ.filter Good) Finset.card
    ⟨{i0}, Finset.mem_filter.2 ⟨Finset.mem_univ _, hgood0⟩⟩
  obtain ⟨τ, hi0S, hτ0, hτI, hτc, hτw⟩ := (Finset.mem_filter.1 hS).2
  have hall : ∀ x, x ∈ S := by
    by_contra hne
    push Not at hne
    obtain ⟨x, hx⟩ := hne
    obtain ⟨q⟩ := htree.connected.preconnected i0 x
    obtain ⟨d, -, hdS, hdS'⟩ := q.exists_boundary_dart (↑S) (by simpa using hi0S)
      (by simpa using hx)
    have hu : d.fst ∈ S := by simpa using hdS
    have hvS : d.snd ∉ S := by simpa using hdS'
    have huv : T.Adj d.fst d.snd := d.adj
    obtain ⟨-, w, hw, hcw⟩ := (mem_project_join_iff (hI d.fst)).1
      (by rw [hp d.fst d.snd]; exact hτI _ hu)
    have key : ∀ y ∈ S, (τ y).Compatible w := by
      intro y hy a
      rcases hya : τ y a with _ | z
      · exact Or.inl rfl
      rcases hwa : w a with _ | z'
      · exact Or.inr (Or.inl rfl)
      refine Or.inr (Or.inr ?_)
      have hay : a ∈ sch y := (hI y _ (hτI y hy) a).1 (by simp [hya])
      have hav : a ∈ sch d.snd := (hI d.snd _ hw a).1 (by simp [hwa])
      obtain ⟨qu, hqu⟩ := hτw _ hu
      obtain ⟨qy, hqy⟩ := hτw y hy
      have hrS : ∀ z ∈ (qu.reverse.append qy).bypass.support, z ∈ S := by
        intro z hz
        have hz' := SimpleGraph.Walk.support_bypass_subset_support _ hz
        rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_reverse, List.mem_append,
          List.mem_reverse] at hz'
        rcases hz' with h | h
        · exact hqu z h
        · exact hqy z (List.mem_of_mem_tail h)
      have hpr : (SimpleGraph.Walk.cons huv.symm (qu.reverse.append qy).bypass).IsPath :=
        (SimpleGraph.Walk.cons_isPath_iff _ _).2
          ⟨SimpleGraph.Walk.bypass_isPath _, fun h => hvS (hrS _ h)⟩
      have hau : a ∈ sch d.fst := hpath _ _ _ hpr d.fst
        (by simp [SimpleGraph.Walk.support_cons]) (Finset.mem_inter.2 ⟨hav, hay⟩)
      obtain ⟨z0, hz0⟩ := Option.isSome_iff_exists.1 ((hI _ _ (hτI _ hu) a).2 hau)
      have e1 : τ d.fst a = w a := by
        rcases hcw a with h | h | h
        · simp [hz0] at h
        · simp [hwa] at h
        · exact h
      have e2 : τ d.fst a = τ y a := by
        rcases hτc _ hu y hy a with h | h | h
        · simp [hz0] at h
        · simp [hya] at h
        · exact h
      rw [← hya, ← hwa, ← e2, e1]
    have hτ'S : ∀ y ∈ S, Function.update τ d.snd w y = τ y := fun y hy =>
      Function.update_of_ne (by rintro rfl; exact hvS hy) _ _
    have hgood' : Good (insert d.snd S) := by
      refine ⟨Function.update τ d.snd w, Finset.mem_insert_of_mem hi0S,
        by rw [hτ'S i0 hi0S]; exact hτ0, ?_, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy
        · rw [Function.update_self]
          exact hw
        · rw [hτ'S y hy]
          exact hτI y hy
      · intro y hy z hz
        rcases Finset.mem_insert.1 hy with rfl | hy <;>
          rcases Finset.mem_insert.1 hz with rfl | hz
        · exact Tuple.compatible_self _
        · rw [Function.update_self, hτ'S z hz]
          exact (key z hz).symm
        · rw [Function.update_self, hτ'S y hy]
          exact key y hy
        · rw [hτ'S y hy, hτ'S z hz]
          exact hτc y hy z hz
      · intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · obtain ⟨qu, hqu⟩ := hτw _ hu
          refine ⟨qu.concat huv, fun x hx => ?_⟩
          rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hx
          rcases hx with h | rfl
          · exact Finset.mem_insert_of_mem (hqu x h)
          · exact Finset.mem_insert_self _ _
        · obtain ⟨q, hq⟩ := hτw z hz
          exact ⟨q, fun x hx => Finset.mem_insert_of_mem (hq x hx)⟩
    have hle := hmax _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgood'⟩)
    rw [Finset.card_insert_of_notMem hvS] at hle
    omega
  have hover : ∀ v, (τ v).IsOver (sch v) := fun v => hI v _ (hτI v (hall v))
  let g : Tuple A ℕ := fun a => if h : ∃ v, a ∈ sch v then τ h.choose a else none
  have hgr : ∀ v, g.restrict (sch v) = τ v := by
    intro v
    funext a
    by_cases hav : a ∈ sch v
    · have h : ∃ v, a ∈ sch v := ⟨v, hav⟩
      simp only [Tuple.restrict_apply, hav, ite_true, g, dite_eq_left h]
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 ((hover h.choose a).2 h.choose_spec)
      rcases hτc h.choose (hall _) v (hall v) a with h' | h' | h'
      · simp [hz] at h'
      · have := (hover v a).2 hav
        simp [h'] at this
      · exact h'
    · simp [hav, (hover v).eq_none hav]
  refine ⟨g, ⟨fun a => ?_, fun v => by rw [hgr v]; exact hτI v (hall v)⟩, by rw [hgr i0, hτ0]⟩
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  by_cases h : ∃ v, a ∈ sch v
  · simp only [g, dite_eq_left h]
    exact iff_of_true ((hover h.choose a).2 h.choose_spec) h
  · simp only [g, dite_eq_right h]
    simp [h]

end Trees

-- The proof uses neither `distinct` nor `nonempty`.
set_option linter.unusedVariables false in
/-- **Characterizations of acyclic database schemas.** Let a nonempty finite family of distinct
nonempty sets of attributes be the relation schemes. For finite relations over these schemes
with values in the natural numbers, the following are equivalent: every pairwise consistent
instance is globally consistent; there is a single semijoin program that fully reduces every
instance; there is a join tree (each attribute shared by two schemes occurs throughout the path
between them); every maximal GYO ear-removal run ends with no scheme left.
This is the acyclicity characterization of Beeri–Fagin–Maier–Yannakakis, Theorem 3.4,
in the ear-removal formulation of Abiteboul–Hull–Vianu, Theorem 6.4.5. -/
public theorem acyclicSchema_characterizations {N A : Type*} [Fintype N] [Nonempty N]
    [DecidableEq N] [Fintype A] [DecidableEq A] (sch : N → Finset A)
    (distinct : Function.Injective sch) (nonempty : ∀ i, (sch i).Nonempty) :
    List.TFAE [∀ I, Expr.Conforms sch I → PairwiseConsistent sch I → GloballyConsistent sch I,
      HasFullReducer sch, HasJoinTree sch, GYOEmpties sch] := by
  have run : GYOEmpties sch → Relation.ReflTransGen (EarStep sch) Finset.univ ∅ := fun h => by
    obtain ⟨G, hG, hstop⟩ := exists_terminal_earRemoval sch Finset.univ
    rwa [h G hG hstop] at hG
  tfae_have 1 → 4 := gyoEmpties_of_consistent
  tfae_have 4 → 2 := fun h => hasFullReducer_of_run (run h)
  tfae_have 4 → 3 := fun h => hasJoinTree_of_run (run h)
  tfae_have 2 → 1 := fun h _ hI hp => globallyConsistent_of_hasFullReducer h hI hp
  tfae_have 3 → 1 := fun h I hI hp => consistent_of_hasJoinTree h I hI hp
  tfae_finish

end Cslib.Databases.AcyclicSchema

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Exp
public import MathlibExt.Probability.Concentration.BoundedDifferences

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The uniform product space of colour assignments

The random colourings of the naive colouring procedure are uniform random maps `x : V → α` from
a finite vertex set to a finite set of states. This file collects the facts about this uniform
product space that the procedure uses, all stated for finite sums.

## Main definitions

* `uexp f`: the mean of `f : (V → α) → ℝ` under the uniform distribution.
* `uprob P`: the probability of the event `P` under the uniform distribution.

## Main results

* `uexp_mul_of_dependsOn`, `uexp_prod_of_dependsOn`: functions depending on pairwise disjoint sets
  of coordinates are independent: the mean of their product is the product of their means.
* `uprob_coord_eq`, `uprob_forall_eq`: one coordinate takes a given value with probability
  `1 / |α|`, and `s` given coordinates take given values with probability `|α|^{-|s|}`.
* `uprob_mul_factorial_le_of_disjoint_witnesses`: if the event `P` forces `τ` distinct
  occurring witnesses with pairwise disjoint supports, then `P(P) · τ! ≤ (∑_w P(E_w))^τ`.
* `uprob_le_uexp_sub_le`: McDiarmid's lower tail for a function with bounded differences.
-/

@[expose] public section

open Finset

namespace MathlibExt.Combinatorics.SimpleGraph.LocallySparse

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α]

-- **Uniform mean.** Let $V$ and $\alpha$ be finite sets and $f$ a real function on the maps
-- $x : V \to \alpha$. The mean of $f$ when $x$ is a uniformly random map $V \to \alpha$ is
-- $$\mathbb{E}[f] = \frac{1}{|\alpha|^{|V|}} \sum_{x : V \to \alpha} f(x).$$
-- When there are no such maps ($\alpha$ empty and $V$ nonempty), $\mathbb{E}[f] = 0$.
noncomputable def uexp (f : (V → α) → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card (V → α)

-- **Uniform probability.** Let $V$ and $\alpha$ be finite sets and $P$ a property of the maps
-- $x : V \to \alpha$. The probability of $P$ when $x$ is a uniformly random map $V \to \alpha$ is
-- $$\mathbb{P}[P] = \frac{|\{x : V \to \alpha : P(x)\}|}{|\alpha|^{|V|}}.$$
-- When there are no such maps ($\alpha$ empty and $V$ nonempty), $\mathbb{P}[P] = 0$.
noncomputable def uprob (P : (V → α) → Prop) [DecidablePred P] : ℝ :=
  ((univ.filter P).card : ℝ) / Fintype.card (V → α)

theorem uprob_eq_uexp (P : (V → α) → Prop) [DecidablePred P] :
    uprob P = uexp fun x => if P x then (1 : ℝ) else 0 := by
  simp [uprob, uexp, Finset.sum_boole]

theorem uprob_nonneg (P : (V → α) → Prop) [DecidablePred P] : 0 ≤ uprob P := by
  unfold uprob
  positivity

theorem uprob_mono {P Q : (V → α) → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ x, P x → Q x) : uprob P ≤ uprob Q := by
  unfold uprob
  rw [div_eq_mul_inv, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast card_le_card fun x hx => by
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact h x hx

theorem uprob_or_le (P Q : (V → α) → Prop) [DecidablePred P] [DecidablePred Q] :
    uprob (fun x => P x ∨ Q x) ≤ uprob P + uprob Q := by
  classical
  unfold uprob
  rw [← add_div, filter_or]
  gcongr
  exact_mod_cast card_union_le _ _

theorem uprob_congr {P Q : (V → α) → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ x, P x ↔ Q x) : uprob P = uprob Q :=
  le_antisymm (uprob_mono fun x => (h x).1) (uprob_mono fun x => (h x).2)

theorem uprob_not (P : (V → α) → Prop) [DecidablePred P] [Nonempty α] :
    uprob (fun x => ¬P x) = 1 - uprob P := by
  classical
  have hc : (0 : ℝ) < Fintype.card (V → α) := by exact_mod_cast Fintype.card_pos
  unfold uprob
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hc.ne']
  rw [filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ]
  have := card_le_univ (univ.filter P)
  push_cast [this]
  ring

theorem uexp_add (f g : (V → α) → ℝ) : uexp (fun x => f x + g x) = uexp f + uexp g := by
  simp [uexp, sum_add_distrib, add_div]

theorem uexp_sub (f g : (V → α) → ℝ) : uexp (fun x => f x - g x) = uexp f - uexp g := by
  simp [uexp, sum_sub_distrib, sub_div]

theorem uexp_const_mul (a : ℝ) (f : (V → α) → ℝ) : uexp (fun x => a * f x) = a * uexp f := by
  simp [uexp, ← mul_sum, mul_div_assoc]

theorem uexp_sum {ι : Type*} (s : Finset ι) (f : ι → (V → α) → ℝ) :
    uexp (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, uexp (f i) := by
  simp only [uexp]
  rw [sum_comm, sum_div]

theorem uexp_mono {f g : (V → α) → ℝ} (h : ∀ x, f x ≤ g x) : uexp f ≤ uexp g := by
  unfold uexp
  gcongr with x
  exact h x

theorem card_fun_pos [Nonempty α] : (0 : ℝ) < Fintype.card (V → α) := by
  exact_mod_cast Fintype.card_pos

-- Functions of two disjoint sets of coordinates are independent (summed form).
theorem sum_mul_mul_card_of_dependsOn [Nonempty α] {f g : (V → α) → ℝ} {S T : Set V}
    (hf : DependsOn f S) (hg : DependsOn g T) (hST : Disjoint S T) :
    (∑ x, f x * g x) * Fintype.card (V → α) = (∑ x, f x) * ∑ x, g x := by
  classical
  obtain ⟨a0⟩ := (inferInstance : Nonempty α)
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => α)
  let f' : ({i // i ∈ S} → α) → ℝ := fun a => f (e.symm (a, fun _ => a0))
  let g' : ({i // i ∉ S} → α) → ℝ := fun b => g (e.symm (fun _ => a0, b))
  have hf' : ∀ p, f (e.symm p) = f' p.1 := by
    intro p
    apply hf
    intro i hi
    simp [e, hi]
  have hg' : ∀ p, g (e.symm p) = g' p.2 := by
    intro p
    apply hg
    intro i hi
    have : i ∉ S := Set.disjoint_right.mp hST hi
    simp [e, this]
  have hsum : ∀ F : (V → α) → ℝ, ∑ x, F x = ∑ p, F (e.symm p) :=
    fun F => (e.symm.sum_comp F).symm
  have hcard : (Fintype.card (V → α) : ℝ) =
      Fintype.card ({i // i ∈ S} → α) * Fintype.card ({i // i ∉ S} → α) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
  rw [hsum (fun x => f x * g x), hsum f, hsum g, hcard]
  simp only [hf', hg', Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul]
  rw [← sum_mul_sum]
  simp only [sum_mul, mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

-- **Independence of disjoint coordinates.** Let $V$ and $\alpha$ be finite sets with $\alpha$
-- nonempty, and let $S, T \subseteq V$ be disjoint. Let $f$ and $g$ be real functions on the maps
-- $x : V \to \alpha$ such that $f(x)$ depends only on the restriction of $x$ to $S$ and $g(x)$ only
-- on the restriction of $x$ to $T$. Then, for a uniformly random map $x : V \to \alpha$,
-- $$\mathbb{E}[f g] = \mathbb{E}[f] \, \mathbb{E}[g].$$
theorem uexp_mul_of_dependsOn [Nonempty α] {f g : (V → α) → ℝ} {S T : Set V}
    (hf : DependsOn f S) (hg : DependsOn g T) (hST : Disjoint S T) :
    uexp (fun x => f x * g x) = uexp f * uexp g := by
  have h := sum_mul_mul_card_of_dependsOn hf hg hST
  have hc := (card_fun_pos (V := V) (α := α)).ne'
  unfold uexp
  field_simp
  linarith [h]

theorem uexp_const_one [Nonempty α] : uexp (fun _ : V → α => (1 : ℝ)) = 1 := by
  simp [uexp]

-- **Independence of pairwise disjoint coordinate sets.** Let $V$ and $\alpha$ be finite sets
-- with $\alpha$ nonempty and let $s$ be a finite set of indices. For each $j \in s$ let
-- $S_j \subseteq V$ and let $f_j$ be a real function on the maps $x : V \to \alpha$ such that
-- $f_j(x)$ depends only on the restriction of $x$ to $S_j$. If the sets $S_j$, $j \in s$, are
-- pairwise disjoint, then for a uniformly random map $x : V \to \alpha$,
-- $$\mathbb{E}\Big[\prod_{j \in s} f_j\Big] = \prod_{j \in s} \mathbb{E}[f_j].$$
-- For $s = \emptyset$ both sides equal $1$.
theorem uexp_prod_of_dependsOn [Nonempty α] {ι : Type*} (s : Finset ι)
    (f : ι → (V → α) → ℝ) (S : ι → Set V) (hf : ∀ j ∈ s, DependsOn (f j) (S j))
    (hS : (s : Set ι).PairwiseDisjoint S) :
    uexp (fun x => ∏ j ∈ s, f j x) = ∏ j ∈ s, uexp (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using uexp_const_one
  | insert a s ha ih =>
    have hf' : ∀ j ∈ s, DependsOn (f j) (S j) := fun j hj => hf j (mem_insert_of_mem hj)
    have hS' : (s : Set ι).PairwiseDisjoint S :=
      hS.subset (by simp [Set.subset_insert])
    simp only [prod_insert ha]
    rw [← ih hf' hS']
    refine uexp_mul_of_dependsOn (hf a (mem_insert_self a s))
      (T := ⋃ j ∈ s, S j) ?_ ?_
    · intro x y hxy
      exact prod_congr rfl fun j hj =>
        hf' j hj fun i hi => hxy i (Set.mem_biUnion hj hi)
    · rw [Set.disjoint_iUnion₂_right]
      intro j hj
      exact hS (by simp) (by simp [hj]) (by rintro rfl; exact ha hj)

-- **A coordinate takes a given value.** Let $V$ and $\alpha$ be finite sets, $i \in V$ and
-- $a \in \alpha$. For a uniformly random map $x : V \to \alpha$,
-- $$\mathbb{P}[x(i) = a] = \frac{1}{|\alpha|}.$$
theorem uprob_coord_eq [DecidableEq α] (i : V) (a : α) :
    uprob (fun x : V → α => x i = a) = (Fintype.card α : ℝ)⁻¹ := by
  classical
  have hall : ∀ b, (univ.filter fun x : V → α => x i = b).card =
      (univ.filter fun x : V → α => x i = a).card := by
    intro b
    refine card_equiv (Equiv.piCongrRight fun _ => Equiv.swap a b) fun x => ?_
    simp only [mem_filter, mem_univ, true_and, Equiv.piCongrRight_apply]
    constructor
    · rintro rfl
      simp
    · intro h
      simpa using congrArg (Equiv.swap a b) h
  have htot : (Fintype.card (V → α)) =
      Fintype.card α * (univ.filter fun x : V → α => x i = a).card := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := fun x : V → α => x i) (t := univ)
      (by simp)]
    simp only [hall, sum_const, card_univ, smul_eq_mul]
  have hα : (0 : ℝ) < Fintype.card α := by
    have : Nonempty α := ⟨a⟩
    exact_mod_cast Fintype.card_pos
  unfold uprob
  rw [htot, Nat.cast_mul]
  have hpos : (0 : ℝ) < (univ.filter fun x : V → α => x i = a).card := by
    exact_mod_cast card_pos.mpr ⟨fun _ => a, by simp⟩
  field_simp

-- **Prescribed values on a set of coordinates.** Let $V$ and $\alpha$ be finite sets with
-- $\alpha$ nonempty, let $s \subseteq V$ and let $a : V \to \alpha$. For a uniformly random map
-- $x : V \to \alpha$,
-- $$\mathbb{P}[x(i) = a(i) \text{ for all } i \in s] = |\alpha|^{-|s|}.$$
theorem uprob_forall_eq [Nonempty α] [DecidableEq α] (s : Finset V) (a : V → α) :
    uprob (fun x : V → α => ∀ i ∈ s, x i = a i) = ((Fintype.card α : ℝ)⁻¹) ^ s.card := by
  have h := uexp_prod_of_dependsOn s (fun i (x : V → α) => if x i = a i then (1 : ℝ) else 0)
    (fun i => {i}) (fun j _ x y hxy => by simp [hxy j rfl])
    (fun i _ j _ hij => by simpa using hij)
  have hpt : (fun x : V → α => if (∀ i ∈ s, x i = a i) then (1 : ℝ) else 0) =
      fun x => ∏ i ∈ s, if x i = a i then (1 : ℝ) else 0 := by
    funext x
    by_cases hx : ∀ i ∈ s, x i = a i
    · rw [ite_eq_left hx, prod_eq_one fun i hi => ite_eq_left (hx i hi)]
    · rw [ite_eq_right hx]
      obtain ⟨i, hi, hne⟩ : ∃ i ∈ s, x i ≠ a i := by simpa using hx
      exact (prod_eq_zero hi (ite_eq_right hne)).symm
  rw [uprob_eq_uexp, hpt, h, ← prod_const]
  refine prod_congr rfl fun i _ => ?_
  rw [← uprob_coord_eq i (a i), uprob_eq_uexp]

-- **Disjoint witnesses.** Let $V$ and $\alpha$ be finite sets with $\alpha$ nonempty and let
-- $W$ be a finite set of indices. For each $w \in W$ let $S_w \subseteq V$ and let $E_w$ be an
-- event on the maps $x : V \to \alpha$ that depends only on the restriction of $x$ to $S_w$. Let
-- $\tau \in \mathbb{N}$ and let $P$ be an event such that for every $x \in P$ there are $\tau$
-- distinct indices $w_1, \dots, w_\tau \in W$ with $S_{w_1}, \dots, S_{w_\tau}$ pairwise disjoint
-- and $x \in E_{w_j}$ for every $j$. Then, for a uniformly random map $x : V \to \alpha$,
-- $$\mathbb{P}[P] \cdot \tau! \le \Big(\sum_{w \in W} \mathbb{P}[E_w]\Big)^{\tau}.$$
theorem uprob_mul_factorial_le_of_disjoint_witnesses [Nonempty α] {ι : Type*} (W : Finset ι)
    (S : ι → Set V) (E : ι → (V → α) → Prop) [∀ w, DecidablePred (E w)]
    (hE : ∀ w ∈ W, DependsOn (E w) (S w)) (τ : ℕ) (P : (V → α) → Prop) [DecidablePred P]
    (hP : ∀ x, P x → ∃ f : Fin τ → ι, Function.Injective f ∧ (∀ j, f j ∈ W) ∧
      (∀ j j', j ≠ j' → Disjoint (S (f j)) (S (f j'))) ∧ ∀ j, E (f j) x) :
    uprob P * τ.factorial ≤ (∑ w ∈ W, uprob (E w)) ^ τ := by
  classical
  set Fs := (Fintype.piFinset fun _ : Fin τ => W).filter
    fun f => ∀ j j', j ≠ j' → Disjoint (S (f j)) (S (f j')) with hFs
  -- pointwise: an occurring injective witness tuple gives `τ!` occurring tuples
  have hpt : ∀ x, (if P x then (τ.factorial : ℝ) else 0) ≤
      ∑ f ∈ Fs, if ∀ j, E (f j) x then (1 : ℝ) else 0 := by
    intro x
    split_ifs with hx
    · obtain ⟨f0, hinj, hW, hdisj, hocc⟩ := hP x hx
      rw [sum_boole]
      have hle : (univ : Finset (Equiv.Perm (Fin τ))).card ≤
          (Fs.filter fun f => ∀ j, E (f j) x).card := by
        refine card_le_card_of_injOn (fun σ => f0 ∘ σ) ?_ ?_
        · intro σ _
          simp only [coe_filter, Set.mem_ofPred_eq, hFs, mem_filter, Fintype.mem_piFinset,
            Function.comp_apply]
          refine ⟨⟨fun j => hW _, fun j j' hjj' => hdisj _ _ (σ.injective.ne hjj')⟩,
            fun j => hocc _⟩
        · intro σ _ σ' _ h
          ext j
          exact congrArg Fin.val (hinj (congrFun h j))
      simp only [card_univ, Fintype.card_perm, Fintype.card_fin] at hle
      exact_mod_cast hle
    · exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
  -- each disjoint tuple occurs with the product probability
  have hprod : ∀ f ∈ Fs, uexp (fun x => if ∀ j, E (f j) x then (1 : ℝ) else 0) =
      ∏ j, uprob (E (f j)) := by
    intro f hf
    simp only [hFs, mem_filter, Fintype.mem_piFinset] at hf
    have h := uexp_prod_of_dependsOn univ (fun j (x : V → α) => if E (f j) x then (1 : ℝ) else 0)
      (fun j => S (f j))
      (fun j _ x y hxy => by
        have := hE (f j) (hf.1 j) hxy
        simp only [this])
      (fun j _ j' _ hjj' => hf.2 j j' hjj')
    simp only [prod_boole, mem_univ, true_imp_iff] at h
    rw [h]
    simp only [uprob_eq_uexp]
  have hc := card_fun_pos (V := V) (α := α)
  calc uprob P * τ.factorial
      = uexp fun x => if P x then (τ.factorial : ℝ) else 0 := by
        rw [uprob_eq_uexp]
        unfold uexp
        rw [div_mul_eq_mul_div, sum_mul]
        congr 1
        refine sum_congr rfl fun x _ => ?_
        by_cases hx : P x <;> simp [hx]
    _ ≤ uexp fun x => ∑ f ∈ Fs, if ∀ j, E (f j) x then (1 : ℝ) else 0 := by
        unfold uexp
        gcongr with x
        exact hpt x
    _ = ∑ f ∈ Fs, uexp fun x => if ∀ j, E (f j) x then (1 : ℝ) else 0 := by
        unfold uexp
        rw [sum_comm, sum_div]
    _ = ∑ f ∈ Fs, ∏ j, uprob (E (f j)) := sum_congr rfl hprod
    _ ≤ ∑ f ∈ Fintype.piFinset (fun _ : Fin τ => W), ∏ j, uprob (E (f j)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun f _ _ => prod_nonneg fun j _ => uprob_nonneg _
    _ = (∑ w ∈ W, uprob (E w)) ^ τ := by
        rw [← prod_univ_sum (fun _ : Fin τ => W) (fun _ w => uprob (E w)), prod_const,
          card_univ, Fintype.card_fin]

/-- **McDiarmid's lower tail on the uniform product space.** Let $V$ and $\alpha$ be finite
sets with $\alpha$ nonempty, let $f$ be a real function on the maps $x : V \to \alpha$, and let
$c_i \ge 0$ for $i \in V$ be such that $|f(x) - f(y)| \le c_i$ whenever $x$ and $y$ agree
outside $i$. Then for every real $t > 0$ and a uniformly random map $x : V \to \alpha$,
$$\mathbb{P}\big[f(x) \le \mathbb{E}[f] - t\big] \le
\exp\Big(-\frac{2 t^2}{\sum_{i \in V} c_i^2}\Big),$$
where the right side is $1$ when every $c_i = 0$ (division by $0$ gives $0$).

Derived here as a corollary of the bounded-differences inequality on finite product spaces.

Source: [C. McDiarmid, *On the method of bounded differences*][mcdiarmid1989bounded]
(not read; unverified).
-/
theorem uprob_le_uexp_sub_le [Nonempty α] (f : (V → α) → ℝ) (c : V → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hbd : ∀ i (x y : V → α), (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i) {t : ℝ}
    (ht : 0 < t) :
    uprob (fun x => f x ≤ uexp f - t) ≤ Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
  classical
  set n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let Φ : (Fin n → α) ≃ (V → α) := Equiv.arrowCongr e.symm (Equiv.refl α)
  have hΦ : ∀ y v, Φ y v = y (e v) := fun y v => by simp [Φ]
  set q : ℝ := (Fintype.card α : ℝ)⁻¹ with hq
  have hα : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hcard : (Fintype.card (V → α) : ℝ) = (Fintype.card α : ℝ) ^ n := by
    rw [Fintype.card_fun, Nat.cast_pow]
  let g : (Fin n → α) → ℝ := fun y => -f (Φ y)
  have h := mcdiarmid_product_general (α := fun _ => α)
    (fun _ _ => q) (fun _ _ => by positivity)
    (fun _ => by simp [hq, hα.ne']) g (fun i => c (e.symm i)) (fun i => hc _) t ht
    (by
      intro i y y' hyy'
      have := hbd (e.symm i) (Φ y) (Φ y') (by
        intro v hv
        rw [hΦ, hΦ]
        exact hyy' (e v) (by rintro h; exact hv (by simp [← h])))
      have hneg : -f (Φ y) - -f (Φ y') = f (Φ y') - f (Φ y) := by ring
      simpa only [g, hneg, abs_sub_comm] using this)
  have hsq : ∑ i, c (e.symm i) ^ 2 = ∑ v, c v ^ 2 := e.symm.sum_comp fun v => c v ^ 2
  have hmean : ∑ y, (∏ _i : Fin n, q) * g y = -uexp f := by
    simp only [prod_const, card_univ, Fintype.card_fin, g, mul_neg, sum_neg_distrib, ← mul_sum]
    rw [Φ.sum_comp f]
    unfold uexp
    rw [hcard, hq, inv_pow, inv_mul_eq_div]
  simp only [hsq, hmean] at h
  refine le_trans (le_of_eq ?_) h
  rw [sum_const, prod_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcount : (univ.filter fun x : V → α => f x ≤ uexp f - t).card =
      (univ.filter fun y : Fin n → α => t ≤ g y - -uexp f).card := by
    refine (card_equiv Φ fun y => ?_).symm
    simp only [mem_filter, mem_univ, true_and, g]
    constructor <;> intro hy <;> linarith
  unfold uprob
  rw [hcount, hcard, hq, inv_pow, div_eq_mul_inv]

end MathlibExt.Combinatorics.SimpleGraph.LocallySparse

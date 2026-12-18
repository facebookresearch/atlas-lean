/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.FiniteAbelian.Basic
import MathlibExt.Combinatorics.Additive.WeightedCubePebbling
import MathlibExt.Combinatorics.Additive.ConsecutiveZeroSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Zero sums with cross number at most one in finite abelian groups

Use the prime-power layers of the cyclic factors to place the terms on a weighted cube.
A move on a layer of rank $r$ consumes $p^r$ payloads but uses at most $p$ of them:
this is the short zero-sum property of an elementary abelian group. Keeping original
indices as payloads prevents repetitions when the selected terms are combined.

Sources: Bushaw–Hurlbert, *Thresholds for Zero-Sums with Small Cross Numbers in Abelian
Groups*, Theorem 3, p. 2, <https://math.colgate.edu/~integers/y93/y93.pdf#page=2>;
Elledge–Hurlbert, *An Application of Graph Pebbling to Zero-Sum Sequences in Abelian
Groups*, Theorem 2, Lemma 4 and §§2–3, <https://math.colgate.edu/~integers/f17/f17.pdf#page=3>.
-/

namespace MetaMathlibExt
namespace CrossNumberCube
open Finset WeightedCubePebbling

-- A prime line contains p−1 nonzero points. If no term is zero, some line gets at
-- least p terms. Apply the ordinary zero - sum bound within this line.

private lemma prime_step {p : ℕ} (hp : p.Prime) {G : Type*} [AddCommGroup G] [Fintype G]
    (kill : ∀ x : G, p • x = 0) {n : ℕ} (size : n = Fintype.card G) (f : Fin n → G) :
    ∃ s : Finset (Fin n), s.Nonempty ∧ s.card ≤ p ∧ ∑ i ∈ s, f i = 0 := by
  classical
  by_cases z : ∃ i, f i = 0
  · obtain ⟨i, hi⟩ := z
    exact ⟨{i}, by simp, by simpa using (show 1 ≤ p from hp.pos), by simpa using hi⟩
  push Not at z
  let line (x : G) := AddSubgroup.zmultiples x
  have cardline {x : G} (hx : x ≠ 0) : Nat.card (line x) = p := by
    let : Fact p.Prime := ⟨hp⟩
    rw [Nat.card_zmultiples]; exact addOrderOf_eq_prime (kill _) hx
  let pts := (univ : Finset G).erase 0
  let lines := pts.image line
  let occ (L : AddSubgroup G) := univ.filter fun i => line (f i) = L
  have large : ∃ L ∈ lines, p ≤ (occ L).card := by
    by_contra! small
    have eqn (L) (hl : L ∈ lines) : (pts.filter (fun x => line x = L)).card = p - 1 := by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hl
      have x0 : x ≠ 0 := (mem_erase.mp hx).1
      have eqset : pts.filter (fun y => line y = line x) =
          (line x).carrier.toFinite.toFinset.erase 0 := by
        ext y; simp only [pts, mem_filter, mem_erase, mem_univ, and_true, Set.Finite.mem_toFinset]
        constructor
        · rintro ⟨nz, eq⟩; exact ⟨nz, eq ▸ AddSubgroup.mem_zmultiples y⟩
        · rintro ⟨nz, mem⟩
          exact ⟨nz, AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le.mpr mem)
            ((cardline x0).trans (cardline nz).symm).le⟩
      rw [eqset, card_erase_of_mem (by simp), Set.Finite.card_toFinset, ← Nat.card_eq_fintype_card]
      exact congrArg (· - 1) (cardline x0)
    have partition := card_eq_sum_card_fiberwise (s := univ) (t := lines) (f := fun i => line (f i))
      (fun i _ => mem_image_of_mem line (mem_erase.mpr ⟨z i, mem_univ _⟩))
    have partition' := card_eq_sum_card_fiberwise (s := pts) (t := lines) (f := line)
      (fun x hx => mem_image_of_mem _ hx)
    have le : (univ : Finset (Fin n)).card ≤ pts.card := by
      rw [partition, partition']; apply sum_le_sum; intro L hL
      rw [eqn L hL]; exact Nat.le_sub_one_of_lt (small L hL)
    simp [pts, size] at le; have := Fintype.card_pos (α := G); omega
  obtain ⟨L, hl, hs⟩ := large
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hl
  obtain ⟨U, hU, sz⟩ := exists_subset_card_eq hs
  let emb := U.orderEmbOfFin sz
  have vals (i : Fin p) : f (emb i) ∈ line x := by
    have eq := (mem_filter.mp (hU (U.orderEmbOfFin_mem sz i))).2
    exact eq ▸ AddSubgroup.mem_zmultiples _
  let G' := line x
  have inst : Fintype G' := Fintype.ofFinite _
  have c : Fintype.card G' = p := by
    rw [← Nat.card_eq_fintype_card]
    exact cardline (mem_erase.mp hx).1
  let ff (i : Fin (Fintype.card G')) : G' := ⟨f (emb (Fin.cast c i)), vals _⟩
  obtain ⟨s, t, st, a, one, sum⟩ := (consecutive_constant_eq_card G').1.2 ff
  let J := Icc s t; let e := (finCongr c).toEmbedding.trans emb.toEmbedding
  refine ⟨J.map e, ⟨_, mem_map_of_mem e (left_mem_Icc.mpr st)⟩,
    by rw [card_map, ← c]; exact (card_le_univ J).trans_eq (by simp), ?_⟩
  have eq := congrArg (line x).subtype sum
  simp only [map_sum, map_zsmul, map_zero] at eq; rw [sum_map]
  exact (sum_congr rfl
    (fun i hi => by rw [show a i = 1 from one i hi, one_zsmul]; rfl) : _).trans eq

-- One row for each cyclic prime - power summand. Equal (prime, height) pairs across
-- rows form a single layer; its weight is the size of its elementary quotient.

private abbrev Layer := ℕ × ℕ

private def row (p e : ℕ) : Finset Layer := (range e).image (Prod.mk p)

private lemma in_row {s : Layer} {p e : ℕ} : s ∈ row p e ↔ s.1 = p ∧ s.2 < e := by
  obtain ⟨u, v⟩ := s; simp [row, eq_comm, and_comm]

private lemma row_prod (p e : ℕ) : ∏ s ∈ row p e, s.1 = p ^ e := by
  rw [row, prod_image (by intro _ _ _ _ h; exact (Prod.mk.inj h).2)]; simp

section Rows
variable {ι : Type*} [Fintype ι] (p e : ι → ℕ)

private def layers := univ.biUnion fun i => row (p i) (e i)

private def active (s : Layer) := univ.filter fun i => s ∈ row (p i) (e i)

private def weight (s : Layer) := s.1 ^ (active p e s).card

private lemma mem_layer {s : Layer} : s ∈ layers p e ↔ ∃ i, s ∈ row (p i) (e i) := by simp [layers]

private lemma row_sub (i : ι) : row (p i) (e i) ⊆ layers p e := fun _ h => (mem_layer ..).mpr ⟨i, h⟩

private lemma weight_pos (hp : ∀ i, (p i).Prime) {s} (hs : s ∈ layers p e) : 2 ≤ weight p e s := by
  obtain ⟨i, hi⟩ := (mem_layer ..).mp hs
  have prime := (in_row.mp hi).1 ▸ hp i
  have pos : 0 < (active p e s).card := card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  exact Nat.one_lt_pow (by omega) prime.one_lt

private lemma weight_prod : ∏ s ∈ layers p e, weight p e s = ∏ i, p i ^ e i := by
  have factors (s : Layer) : weight p e s = ∏ i, if s ∈ row (p i) (e i) then s.1 else 1 := by
    rw [← prod_filter]; simp [weight, active]
  simp only [factors]; rw [prod_comm]; apply prod_congr rfl; intro i _
  rw [← prod_filter, show (layers p e).filter (fun s => s ∈ row (p i) (e i)) = row (p i) (e i) by
    ext s; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => row_sub p e i h]
  exact row_prod ..

private lemma initial_row (k : ℕ) (i : ι) :
    (∏ s ∈ layers p e, if k.factorization s.1 ≤ s.2 ∧ s ∈ row (p i) (e i) then s.1 else 1) =
      p i ^ (e i - k.factorization (p i)) := by
  let r := row (p i) (e i)
  have eqn : (layers p e).filter (fun s => k.factorization s.1 ≤ s.2 ∧ s ∈ r) =
      (Ico (k.factorization (p i)) (e i)).image (Prod.mk (p i)) := by
    ext s; obtain ⟨u, v⟩ := s
    simp only [mem_filter, mem_image, mem_Ico, Prod.mk.injEq, r, in_row]
    constructor
    · rintro ⟨_, le, rfl, lt⟩; exact ⟨v, ⟨le, lt⟩, rfl, rfl⟩
    · rintro ⟨_, ⟨le, lt⟩, rfl, rfl⟩; exact ⟨row_sub p e i (in_row.mpr ⟨rfl, lt⟩), le, rfl, lt⟩
  rw [← prod_filter, eqn, prod_image (by intro _ _ _ _ h; exact (Prod.mk.inj h).2)]; simp

private lemma initial_budget (hp : ∀ i, (p i).Prime) (k : ℕ) (hk : 0 < k) :
    (∏ s ∈ layers p e, if k.factorization s.1 ≤ s.2 then 1 else s.1) ≤ k := by
  let all := k.primeFactors.biUnion fun q => row q (k.factorization q)
  have sub : ((layers p e).filter (fun s => ¬ k.factorization s.1 ≤ s.2)) ⊆ all := by
    intro s hs; obtain ⟨layer, h⟩ := mem_filter.mp hs; obtain ⟨i, hi⟩ := (mem_layer ..).mp layer
    have prime : s.1.Prime := (in_row.mp hi).1 ▸ hp i
    exact mem_biUnion.mpr ⟨s.1, Nat.mem_primeFactors.mpr ⟨prime,
        Nat.dvd_of_factorization_pos (by omega), hk.ne'⟩,
      in_row.mpr ⟨rfl, by omega⟩⟩
  have prod : ∏ s ∈ all, s.1 = k := by
    rw [prod_biUnion (by
      intro a _ b _ ne
      apply disjoint_left.mpr
      intro s ha hb
      exact ne ((in_row.mp ha).1.symm.trans (in_row.mp hb).1))]
    simp_rw [row_prod]
    exact (Nat.prod_primeFactors_pow_factorization hk.ne').symm
  have rewrite_ite (s : Layer) : (if k.factorization s.1 ≤ s.2 then 1 else s.1) =
      if ¬ k.factorization s.1 ≤ s.2 then s.1 else 1 := by split_ifs <;> rfl
  simp_rw [rewrite_ite]; rw [← prod_filter]; apply Nat.le_of_dvd hk
  have hb := prod_dvd_prod_of_subset _ _ Prod.fst sub; rw [prod] at hb; exact hb

-- Sorting changes neither the coordinate products nor their total weight.

private noncomputable def sorted :=
  (layers p e).toList.mergeSort (fun a b => weight p e a ≤ weight p e b)

private lemma sorted_prod (w : Layer → ℕ) : ((sorted p e).map w).prod = ∏ s ∈ layers p e, w s := by
  classical
  have perm := List.mergeSort_perm (layers p e).toList
    (fun a b => decide (weight p e a ≤ weight p e b))
  unfold sorted; rw [(perm.map w).prod_eq, ← List.prod_toFinset w (layers p e).nodup_toList]; simp

private lemma sorted_mem {s : Layer} : s ∈ sorted p e ↔ s ∈ layers p e := by
  unfold sorted; rw [(List.mergeSort_perm ..).mem_iff]; simp

private lemma sorted_weights : ((sorted p e).map (weight p e)).Pairwise (· ≤ ·) := by
  apply List.pairwise_map.mpr
  apply (List.pairwise_mergeSort
    (le := fun a b => decide (weight p e a ≤ weight p e b)) ?_ ?_ _).imp
    (fun h => of_decide_eq_true h)
  · intro a b c; simp; omega
  · intro a b; simp; omega

-- Fold a list of layer values over the bits of its cube vertex.

private def labelProduct (f : Layer → Bool → ℕ) : (l : List Layer) → Vertex (l.map (weight p e)) → ℕ
  | [], _ => 1
  | s :: ss, (v, vs) => f s v * labelProduct f ss vs

private def byRule (f : Layer → Bool) : (l : List Layer) → Vertex (l.map (weight p e))
  | [] => ()
  | s :: ss => (f s, byRule f ss)

private lemma lab_rule (f : Layer → Bool → ℕ) (r : Layer → Bool) (l : List Layer) :
    labelProduct p e f l (byRule p e r l) = (l.map fun s => f s (r s)).prod := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact congrArg (_ * ·) ih

private lemma rule_top (l : List Layer) :
    byRule p e (fun _ => true) l = top (l.map (weight p e)) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact congrArg (fun v => (true, v)) ih

private def den (s : Layer) (b : Bool) := if b then 1 else s.1

private def scale (i : ι) (s : Layer) (b : Bool) :=
  if b = true ∧ s ∈ row (p i) (e i) then s.1 else 1

end Rows

section Payloads
variable {ι κ : Type*} [Fintype ι]

private def mass {M : Type*} [AddCommMonoid M] (f : κ → M) : Multiset κ →+ M :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom f)

private lemma singleton_mass {M : Type*} [AddCommMonoid M] (f : κ → M) (i : κ) :
    mass f {i} = f i := by simp [mass]

-- A payload is nonempty, its coordinate sums are multiples of the selected layer
-- products, and its cross number is at most the reciprocal of the remaining prime product.
private def Good (a : κ → ι → ℕ) (c : κ → ℚ) (D : ι → ℕ) (m : ℕ) (b : Multiset κ) :=
  b ≠ 0 ∧ (∀ i, D i ∣ mass (fun t => a t i) b) ∧ mass c b * (m : ℚ) ≤ 1

-- For each active row, divide its sum by the old divisor and reduce modulo p.
-- A short zero sum in this vector space clears the whole layer simultaneously.
private lemma combine (p e : ι → ℕ) (s : Layer) (prime : s.1.Prime)
    (a : κ → ι → ℕ) (c : κ → ℚ) (D : ι → ℕ) (m : ℕ) (S : Multiset (Multiset κ))
    (size : S.card = weight p e s) (ok : ∀ b ∈ S, Good a c D (s.1 * m) b) :
    ∃ b, Good a c (fun i => scale p e i s true * D i) m b ∧ b ≤ S.sum := by
  classical
  let : NeZero s.1 := ⟨prime.ne_zero⟩
  let F := S.toList.get
  let V := ↥(active p e s) → ZMod s.1
  let f (j : Fin S.toList.length) (i : ↥(active p e s)) : ZMod s.1 :=
    ((mass (fun t => a t i.val) (F j) / D i.val : ℕ) : ZMod s.1)
  have sz : S.toList.length = Fintype.card V := by simp [V, ZMod.card, weight, size]
  have member (j) : F j ∈ S := Multiset.mem_toList.mp (List.get_mem ..)
  have kill (v : V) : s.1 • v = 0 := by funext i; change s.1 • v i = 0; simp [nsmul_eq_mul]
  obtain ⟨J, ne, card, sum⟩ := prime_step prime kill sz f
  have all : ∑ j, F j = S.sum := by rw [← Multiset.sum_toList, ← List.sum_ofFn, List.ofFn_get]
  refine ⟨∑ j ∈ J, F j, ⟨?_, ?_, ?_⟩, all ▸ Finset.sum_le_sum_of_subset (Finset.subset_univ J)⟩
  · intro zero; obtain ⟨j, hj⟩ := ne; exact (ok _ (member j)).1 ((sum_eq_zero_iff.mp zero) j hj)
  · intro i; rw [map_sum]
    have dvd (j) := (ok _ (member j)).2.1 i
    by_cases hi : s ∈ row (p i) (e i)
    · let u : ↥(active p e s) := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
      have eqn := (Finset.sum_apply u J f).symm.trans (congrFun sum u)
      have div : s.1 ∣ ∑ j ∈ J, mass (fun t => a t i) (F j) / D i := by
        apply (ZMod.natCast_eq_zero_iff ..).mp; rw [Nat.cast_sum]; exact eqn
      have eqsum : ∑ j ∈ J, mass (fun t => a t i) (F j) =
          D i * ∑ j ∈ J, mass (fun t => a t i) (F j) / D i := by
        rw [Finset.mul_sum]; exact sum_congr rfl fun j _ => (Nat.mul_div_cancel' (dvd j)).symm
      simp only [scale, hi, and_self, ite_true]; rw [eqsum, mul_comm s.1]
      exact Nat.mul_dvd_mul_left _ div
    · simp only [scale, hi, and_false, ite_false, one_mul]; exact Finset.dvd_sum fun j _ => dvd j
  · rw [map_sum]; have total : (∑ j ∈ J, mass c (F j)) * (s.1 * m : ℕ) ≤ (J.card : ℚ) := by
      rw [Finset.sum_mul]; exact (sum_le_sum (fun j _ => (ok _ (member j)).2.2)).trans_eq (by simp)
    have pos : (0 : ℚ) < s.1 := by exact_mod_cast prime.pos
    have le : (J.card : ℚ) ≤ s.1 := by exact_mod_cast card
    push_cast at total
    exact le_of_mul_le_mul_left (a := (s.1 : ℚ)) (by linarith only [total, le]) pos

private lemma payload_adm (p e : ι → ℕ) (a : κ → ι → ℕ) (c : κ → ℚ) (l : List Layer)
    (hp : ∀ s ∈ l, s.1.Prime) (base : ι → ℕ) (k : ℕ) :
    Adm (l.map (weight p e)) (fun v => Good a c
      (fun i => base i * labelProduct p e (scale p e i) l v) (k * labelProduct p e den l v)) := by
  induction l generalizing base k with
  | nil => trivial
  | cons s ss ih =>
    have pr := hp s List.mem_cons_self
    have tail := fun t ht => hp t (List.mem_cons_of_mem s ht)
    refine ⟨?_, ?_, ?_⟩
    · intro v S size ok
      let D (i : ι) := base i * labelProduct p e (scale p e i) ss v
      let m := k * labelProduct p e den ss v
      have ok' (b) (hb : b ∈ S) : Good a c D (s.1 * m) b := by
        simpa only [D, m, labelProduct, scale, den, Bool.false_eq_true, false_and, ite_false,
          one_mul, mul_left_comm] using ok b hb
      obtain ⟨b, good, sub⟩ := combine p e s pr a c D m S size ok'
      refine ⟨b, ?_, sub⟩
      simpa only [D, m, labelProduct, den, ite_true, one_mul, mul_left_comm] using good
    · simpa only [labelProduct, den, scale, Bool.false_eq_true, false_and, ite_false, one_mul,
        mul_assoc] using ih tail base (k * s.1)
    · simpa only [labelProduct, den, ite_true, one_mul, mul_assoc] using ih tail
        (fun i => base i * scale p e i s true) k

end Payloads

private lemma coordinate_dvd {p e n x : ℕ} (hp : p.Prime) (hn : 0 < n) (div : p ^ e ∣ n * x) :
    p ^ (e - n.factorization p) ∣ x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · exact dvd_zero _
  · apply (hp.pow_dvd_iff_le_factorization hx.ne').mpr
    have le := (hp.pow_dvd_iff_le_factorization (Nat.mul_pos hn hx).ne').mp div
    rw [Nat.factorization_mul hn.ne' hx.ne', Finsupp.add_apply] at le; omega

-- Forget the pebble history at the top. The charge in a payload counts original
-- indices with multiplicity; domination by the starting payload makes it a subset.

private lemma support_sum {κ M : Type*} [DecidableEq κ] [AddCommMonoid M]
    (b : Multiset κ) (hb : b.Nodup) (f : κ → M) : ∑ i ∈ b.toFinset, f i = mass f b := by
  rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hb]; rfl

end CrossNumberCube
open CrossNumberCube WeightedCubePebbling Finset

/-- **Zero-sum subsequences of cross number at most one (Geroldinger; Elledge–Hurlbert).** Let
$\Gamma$ be a finite abelian group of order $|\Gamma|$. Every sequence $g_1, \dots, g_{|\Gamma|}$
of $|\Gamma|$ elements of $\Gamma$ has a nonempty zero-sum subsequence with cross number at most
one: there is a nonempty set $S \subseteq \{1, \dots, |\Gamma|\}$ of indices with
$\sum_{i \in S} g_i = 0$ and $\sum_{i \in S} 1/\operatorname{ord}(g_i) \le 1$, where
$\operatorname{ord}(g_i)$ is the order of $g_i$.

Source: Neal Bushaw and Glenn Hurlbert, *Thresholds for Zero-Sums with Small
Cross Numbers in Abelian Groups*, INTEGERS 24 (2024), Article A93, Theorem 3
(`integers-2024-A93-thm-3`). -/
public theorem exists_zero_sum_cross_number_le_one {Γ : Type*} [AddCommGroup Γ]
    [Fintype Γ] (g : Fin (Fintype.card Γ) → Γ) :
    ∃ s : Finset (Fin (Fintype.card Γ)), s.Nonempty ∧ ∑ i ∈ s, g i = 0 ∧
      ∑ i ∈ s, (1 : ℚ) / addOrderOf (g i) ≤ 1 := by
  classical
  obtain ⟨ι, fi, p, prime, e, ⟨φ⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite Γ
  let : Fintype ι := fi
  let ψ := φ.trans (DirectSum.addEquivProd _)
  let pow (i : ι) := p i ^ e i
  let (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (prime i).ne_zero⟩
  let κ := Fin (Fintype.card Γ)
  let a (j : κ) (i : ι) := (ψ (g j) i).val
  let order (j : κ) := addOrderOf (g j)
  let c (j : κ) := (1 : ℚ) / order j
  let L := sorted p e
  let ws := L.map (weight p e)
  have primeL (s) (hs : s ∈ L) : s.1.Prime := by
    obtain ⟨i, hi⟩ := (mem_layer ..).mp ((sorted_mem ..).mp hs)
    exact (in_row.mp hi).1 ▸ prime i
  have sz : ws.prod = Fintype.card Γ := by
    rw [show ws.prod = _ from sorted_prod p e _, weight_prod, Fintype.card_congr ψ.toEquiv,
      Fintype.card_pi]; simp [ZMod.card]
  -- Mark a layer as already cleared when its height is at least the valuation of the order.
  let placed (j : κ) := byRule p e (fun s => decide ((order j).factorization s.1 ≤ s.2)) L
  let good (v : Vertex ws) := Good a c (fun i => labelProduct p e (scale p e i) L v)
    (labelProduct p e den L v)
  have init (j) : good (placed j) {j} := by
    have ordpos := addOrderOf_pos (g j)
    refine ⟨Multiset.singleton_ne_zero _, fun i => ?_, ?_⟩
    · change labelProduct p e (scale p e i) L (placed j) ∣ mass (fun j => a j i) {j}
      simp only [placed, lab_rule, L, sorted_prod, singleton_mass, scale,
        decide_eq_true_eq, initial_row]
      apply coordinate_dvd (prime i) ordpos
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      have eq := congrArg (fun x : Γ => ψ x i) (addOrderOf_nsmul_eq_zero (g j))
      simp only [map_nsmul, Pi.smul_apply, map_zero, Pi.zero_apply] at eq
      simpa only [a, Nat.cast_mul, ZMod.natCast_zmod_val, nsmul_eq_mul, order] using eq
    · simp only [singleton_mass, placed, lab_rule, L, sorted_prod, den, decide_eq_true_eq, c]
      have le := initial_budget p e prime (order j) ordpos
      rw [one_div, inv_mul_eq_div, div_le_one (by exact_mod_cast ordpos : 0 < (order j : ℚ))]
      exact_mod_cast le
  let C : Cfg (Vertex ws) κ := fun x => ((univ.filter fun j => placed j = x).val.map fun j => {j})
  have valid : AllGood good C := by
    intro x b hb; obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hb
    have hix : placed j = x := by simpa using hj
    subst x; exact init j
  have sizeC : size C = Fintype.card Γ := by
    simp only [size, C, Multiset.card_map, Finset.card_val]
    rw [← card_eq_sum_card_fiberwise (fun i _ => mem_univ (placed i)), card_univ, Fintype.card_fin]
  have payload : pay C = (univ : Finset κ).val := by
    simp only [pay, C]
    rw [← Multiset.sum_map_singleton (univ : Finset κ).val, ← Finset.sum_eq_multiset_sum,
      ← Finset.sum_fiberwise univ placed]; exact sum_congr rfl fun x _ => rfl
  have adm : Adm ws good := by
    simpa only [one_mul, good] using payload_adm p e a c L primeL (fun _ => 1) 1
  obtain ⟨R, one, atTop, sub⟩ := hasGoodPayloads_top_of_prod_le_size (sorted_weights p e)
    (fun w hw => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
      exact weight_pos p e prime ((sorted_mem ..).mp hs))
    adm valid (by rw [sz, sizeC])
  obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp one
  obtain ⟨bn, div, cost⟩ := atTop b (Multiset.mem_singleton_self _)
  rw [Multiset.sum_singleton, payload] at sub
  have nodup := Multiset.nodup_of_le sub (univ : Finset κ).nodup
  refine ⟨b.toFinset, Multiset.toFinset_nonempty.mpr bn, ?_, ?_⟩
  · apply ψ.injective; rw [map_sum, map_zero]; funext i
    have topScale : labelProduct p e (scale p e i) L (top ws) = pow i := by
      rw [← rule_top p e L, lab_rule, show L = sorted p e from rfl, sorted_prod]
      have row_eq : (layers p e).filter (fun s => s ∈ row (p i) (e i)) = row (p i) (e i) := by
        ext s
        simp only [mem_filter, and_iff_right_iff_imp]
        exact fun h => row_sub p e i h
      simp only [scale, true_and]; rw [← prod_filter, row_eq, row_prod]
    have d : labelProduct p e (scale p e i) L (top ws) ∣ mass (fun t => a t i) b := div i
    rw [topScale, ← support_sum b nodup] at d
    have val := (ZMod.natCast_eq_zero_iff _ _).mpr d
    rw [Finset.sum_apply i b.toFinset (fun x => ψ (g x))]
    rw [Nat.cast_sum] at val; simpa only [a, ZMod.natCast_zmod_val, Pi.zero_apply] using val
  · have topDen : labelProduct p e den L (top ws) = 1 := by
      rw [← rule_top p e L, lab_rule]; simp [den]
    rw [topDen, Nat.cast_one, mul_one, ← support_sum b nodup] at cost; exact cost

end MetaMathlibExt

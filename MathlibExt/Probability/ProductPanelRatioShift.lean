/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Inclusion stability in a fixed-quota product panel

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Algorithm 2.24, p. 24. Vadhan samples independent uniform oracle locations. This comparison
of inclusion changes in fixed-size weighted panels is local.
-/

@[expose] public section

namespace MathlibExt.Probability.ProductPanelRatioShift

open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Product weight of a named panel.**
Multiply the positive weights of the labels in the panel. For sampling at a fixed
quota $k$, these are unnormalized masses on all $k$-subsets; the denominator is their
sum on that layer, not the product of the individual inclusion probabilities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Algorithm 2.24, p. 24. Vadhan samples uniform oracle locations independently. This
fixed-quota design is defined here. -/
def weight (w : I → ℝ) (s : Finset I) : ℝ := ∏ i ∈ s, w i

private def layer (k : ℕ) := (univ : Finset I).powersetCard k
private def space (k : ℕ) := (layer (I := I) k) ×ˢ (layer (I := I) k)
private def cost (p q : I → ℝ) (v : Finset I × Finset I) := weight p v.1 * weight q v.2
private def cells (k : ℕ) (a b : I) := (space k).filter fun v ↦ a ∈ v.1 \ v.2 ∧ b ∈ v.2 \ v.1
private noncomputable def flow (p q : I → ℝ) (k : ℕ) (a b : I) :=
  ∑ v ∈ cells k a b, cost p q v / (v.2 \ v.1).card

omit [Fintype I] in
private theorem relabel (w : I → ℝ) (s : Finset I) (a b : I) (ha : a ∈ s) (hb : b ∉ s) :
    weight w ((Equiv.swap a b).finsetCongr s) * w a = weight w s * w b := by
  let f := Equiv.swap a b
  have rem : (∏ j ∈ s.erase a, w (f j)) = ∏ j ∈ s.erase a, w j := by
    apply prod_congr rfl; intro j hj; obtain ⟨ne,mem⟩ := mem_erase.mp hj
    rw [show f j = j from Equiv.swap_apply_of_ne_of_ne ne (fun h ↦ hb (h ▸ mem))]
  have h := mul_prod_erase s (fun j ↦ w (f j)) ha
  rw [rem,show f a = b from Equiv.swap_apply_left a b] at h
  unfold weight; rw [Equiv.finsetCongr_apply,prod_map]; change (∏ j ∈ s, w (f j))*w a = _
  rw [← h,← mul_prod_erase s w ha]; ring

private theorem balance (p q : I → ℝ) (k : ℕ) (a b : I) :
    flow p q k a b * (p b*q a) = flow p q k b a * (p a*q b) := by
  classical
  let e := Equiv.swap a b; let f := e.finsetCongr; let g := f.prodCongr f
  have ma (s : Finset I) : b ∈ f s ↔ a ∈ s := by simp [f,e,Equiv.finsetCongr_apply,mem_map_equiv]
  have mb (s : Finset I) : a ∈ f s ↔ b ∈ s := by simp [f,e,Equiv.finsetCongr_apply,mem_map_equiv]
  have mc (s : Finset I) : (f s).card = s.card := Finset.card_map _
  have hst (v : Finset I × Finset I) : v ∈ cells k a b ↔ g v ∈ cells k b a := by
    change v ∈ cells k a b ↔ (f v.1, f v.2) ∈ cells k b a
    simp only [cells,space,layer,mem_filter,mem_product,mem_powersetCard,subset_univ,true_and,
      mem_sdiff,ma,mb,mc]
  unfold flow; rw [sum_mul,sum_mul]; apply sum_equiv g hst; intro v hv
  obtain ⟨aa,ab⟩ := mem_sdiff.mp (mem_filter.mp hv).2.1
  obtain ⟨bb,ba⟩ := mem_sdiff.mp (mem_filter.mp hv).2.2
  have m₁ := relabel p v.1 a b aa ba; have m₂ := relabel q v.2 b a bb ab
  rw [Equiv.swap_comm b a] at m₂; change weight p (f v.1)*p a = _ at m₁
  change weight q (f v.2)*q b = _ at m₂
  have cd : (f v.2 \ f v.1).card = (v.2 \ v.1).card := by
    dsimp [f,Equiv.finsetCongr_apply]; rw [← Finset.map_sdiff,Finset.card_map]
  change weight p v.1 * weight q v.2 / _ * _ =
    weight p (f v.1) * weight q (f v.2) / (f v.2 \ f v.1).card * _
  rw [cd]; calc
    _ = (weight p v.1 * p b)*(weight q v.2 * q a) / (v.2 \ v.1).card := by ring
    _ = _ := by rw [← m₁,← m₂]; ring

private theorem parts (V : Finset (Finset I × Finset I)) (c : Finset I × Finset I → ℝ)
    (n : Finset I × Finset I → Finset I) (P : Finset I × Finset I → Prop) [DecidablePred P]
    (nz : ∀ v ∈ V, P v → (n v).Nonempty) :
    (∑ j : I, ∑ v ∈ V.filter (fun v ↦ P v ∧ j ∈ n v), c v / (n v).card) =
      ∑ v ∈ V.filter P, c v := by
  simp only [sum_filter]; rw [sum_comm]; apply sum_congr rfl; intro v hv
  by_cases h : P v
  · simp only [h,true_and,ite_true,sum_ite_mem_eq,sum_const,nsmul_eq_mul]
    have pos : (0:ℝ) < (n v).card := by exact_mod_cast card_pos.mpr (nz v hv h)
    field_simp [pos.ne']
  · simp [h]

private theorem decompose (p q : I → ℝ) (k : ℕ) (a : I) :
    (∑ j, (flow p q k a j - flow p q k j a)) =
      (∑ v ∈ (space k).filter (fun v ↦ a ∈ v.1 \ v.2), cost p q v) -
      ∑ v ∈ (space k).filter (fun v ↦ a ∈ v.2 \ v.1), cost p q v := by
  have cd (v : Finset I × Finset I) (hv : v ∈ space k) :
      (v.1 \ v.2).card = (v.2 \ v.1).card := by
    obtain ⟨l,r⟩ := mem_product.mp hv
    exact card_sdiff_comm ((mem_powersetCard.mp l).2.trans (mem_powersetCard.mp r).2.symm)
  rw [sum_sub_distrib]; congr 1
  · apply parts (space k) (cost p q) (fun v ↦ v.2 \ v.1) (fun v ↦ a ∈ v.1 \ v.2)
    intro v hv h; apply card_pos.mp; rw [← cd v hv]; exact card_pos.mpr ⟨a,h⟩
  · rw [← parts (space k) (cost p q) (fun v ↦ v.1 \ v.2) (fun v ↦ a ∈ v.2 \ v.1) (by
        intro v hv h; apply card_pos.mp; rw [cd v hv]; exact card_pos.mpr ⟨a,h⟩)]
    apply sum_congr rfl; intro j _; unfold flow cells
    simp only [sum_filter]; apply sum_congr rfl; intro v hv; rw [cd v hv]; simp only [and_comm]

/-- **An observed inclusion gain limits exchanges into an entire lower-ratio band.**
Take positive product weights $p,q$ on a finite set and independent size-$k$ panels
$S,T$, respectively, with $2≤k$ below the roster size. Suppose label $a$ maximizes
$p_i/q_i$ and its inclusion probability has a known positive gain $G$ under $p$.
On at least two designated labels $j$ the ratio $p_j/q_j$ is at most
$(1-δ)p_a/q_a$ with $δ>0$. When $a$ lies in $S$ but not $T$, draw one label uniformly
from $T$ outside $S$. The joint chance that this draw lands in the designated band is
at most $G/δ$. The formula uses unnormalized panel masses on both sides.
The proof does not use $2≤k$, $k$ below the roster size, or the two-label count;
they record the intended regime.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Algorithm 2.24, p. 24. Vadhan describes independent uniform queries. The shared exchange
budget across several disadvantaged labels is proved here. -/
theorem shift {k : ℕ} (_two : 2 ≤ k) (_room : k < Fintype.card I) (p q : I → ℝ)
    (pp : ∀ i, 0 < p i) (pq : ∀ i, 0 < q i) (a : I) (B : Finset I) (_many : 2 ≤ B.card)
    (top : ∀ j, p j * q a ≤ p a * q j) (δ : ℝ) (pos : 0 < δ)
    (band : ∀ j ∈ B, p j * q a ≤ (1 - δ) * (p a * q j)) :
    let L := (univ : Finset I).powersetCard k
    let M := fun v : Finset I × Finset I ↦ weight p v.1 * weight q v.2
    let gain := (∑ v ∈ (L ×ˢ L).filter (fun v ↦ a ∈ v.1 \ v.2), M v) -
      ∑ v ∈ (L ×ˢ L).filter (fun v ↦ a ∈ v.2 \ v.1), M v
    let used := ∑ j ∈ B, ∑ v ∈ (L ×ˢ L).filter (fun v ↦ a ∈ v.1 \ v.2 ∧ j ∈ v.2 \ v.1),
      M v / (v.2 \ v.1).card
    0 < gain → used ≤ gain / δ := by
  dsimp only; intro _observed
  have nn (v : Finset I × Finset I) : 0 ≤ cost p q v := mul_nonneg
    (prod_nonneg (fun i _ ↦ (pp i).le)) (prod_nonneg (fun i _ ↦ (pq i).le))
  have fn (i j) : 0 ≤ flow p q k i j := sum_nonneg (fun v _ ↦ div_nonneg (nn v) (by positivity))
  let net := fun j ↦ flow p q k a j - flow p q k j a
  have id (j) : net j = (1 - p j * q a / (p a * q j)) * flow p q k a j := by
    have h := balance p q k a j; dsimp [net]; field_simp [(pp a).ne', (pq j).ne']; linarith only [h]
  have good (j) : 0 ≤ net j := by
    rw [id]; apply mul_nonneg _ (fn _ _)
    exact sub_nonneg.mpr ((div_le_one (mul_pos (pp a) (pq j))).2 (top j))
  apply (le_div_iff₀ pos).2
  change (∑ j ∈ B, flow p q k a j) * δ ≤ _
  calc
    _ = ∑ j ∈ B, δ * flow p q k a j := by rw [mul_comm, mul_sum]
    _ ≤ ∑ j ∈ B, net j := by
      apply sum_le_sum; intro j hj; rw [id]; apply mul_le_mul_of_nonneg_right _ (fn _ _)
      have price := (div_le_iff₀ (mul_pos (pp a) (pq j))).2 (band j hj); linarith only [price]
    _ ≤ ∑ j, net j := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ ↦ good j)
    _ = _ := decompose p q k a

end MathlibExt.Probability.ProductPanelRatioShift

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! # Settling envy with cash and a single indexed security -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.OneSecurityEnvy
open Finset

/-- **Statewise envy protection with one portfolio agreed before the price is known.**
At price $i$, the parties' signed rival-minus-own gaps are $a(i),b(i)$. The first
receives cash $p_1+p_2i$ from the second: positive and negative holdings are both
allowed. Both value transfers linearly, so their gaps change by opposite amounts
of twice this payment. One portfolio $p$ must work at every price in the finite set
$S$: the tolerance $e$ is nonnegative, and at every price $i \in S$ both adjusted gaps
$a(i)-2(p_1+p_2 i)$ and $b(i)+2(p_1+p_2 i)$ are at most $e$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.1.6, p. 195, compares the value of
one's allocation to another's. The common hedge and statewise comparisons are specified here. -/
def Protected (S : Finset ℝ) (a b : ℝ → ℝ) (p : ℝ × ℝ) (e : ℝ) :=
  0≤e ∧ ∀ i ∈ S, a i - 2 * (p.1 + p.2 * i)≤e ∧ b i + 2 * (p.1 + p.2 * i)≤e

private def val (p : ℝ × ℝ) (i : ℝ) := 2 * (p.1 + p.2 * i)
private def strip (a b : ℝ → ℝ) (e i : ℝ) : Set (ℝ × ℝ) :=
  {p | a i - e≤val p i ∧ val p i≤e - b i}
private def cut (a b : ℝ → ℝ) (i j k : ℝ) :=
  let w := (j - i) / (k - i); (a j + (1 - w) * b i + w * b k) / 2

private theorem flip {a b : ℝ → ℝ} {p : ℝ × ℝ} {e i : ℝ} (h : p ∈ strip a b e i) :
    -p ∈ strip b a e i := by
  obtain ⟨l, u⟩ := h; change a i - e≤2 * (p.1 + p.2 * i) at l
  change 2 * (p.1 + p.2 * i)≤e - b i at u
  change b i - e≤2 * (-p.1+ -p.2 * i) ∧ 2 * (-p.1+ -p.2 * i)≤e - a i
  constructor <;> linarith

private theorem chord {a b : ℝ → ℝ} {e i j k : ℝ} {p : ℝ × ℝ} (ij : i < j) (jk : j < k)
    (pi : p ∈ strip a b e i) (pj : p ∈ strip a b e j) (pk : p ∈ strip a b e k) :
    cut a b i j k≤e ∧ (cut a b i j k=e → val p i=e - b i ∧ val p k=e - b k) := by
  let w := (j - i) / (k - i); have d := sub_pos.mpr (ij.trans jk)
  have wp : 0<w := div_pos (sub_pos.mpr ij) d
  have wm : 0<1 - w := sub_pos.mpr ((div_lt_one d).2 (by linarith))
  have q := div_mul_cancel₀ (j - i) d.ne'; change w * (k - i)=j - i at q
  have interp : val p j=(1 - w) * val p i + w * val p k := by
    dsimp [val]; nlinarith only [congrArg (fun t : ℝ => t * p.2) q]
  have id : 2 * (e - cut a b i j k)=(val p j - (a j - e))+
      (1 - w) * (e - b i - val p i) + w * (e - b k - val p k) := by
    change 2 * (e - (a j + (1 - w) * b i + w * b k) / 2)=_; rw [interp]; ring
  have mid := sub_nonneg.mpr pj.1; have l := sub_nonneg.mpr pi.2; have r := sub_nonneg.mpr pk.2
  have lp := mul_nonneg wm.le l; have rp := mul_nonneg wp.le r
  refine ⟨by linarith only [id, mid, lp, rp], ?_⟩; intro eq; constructor
  · by_contra! ne; have gap := lt_of_le_of_ne pi.2 ne
    nlinarith only [id, eq, mid, rp, mul_pos wm (sub_pos.mpr gap)]
  · by_contra! ne; have gap := lt_of_le_of_ne pk.2 ne
    nlinarith only [id, eq, mid, lp, mul_pos wp (sub_pos.mpr gap)]

private theorem triple (a b : ℝ → ℝ) (e i j k : ℝ) (ij : i < j) (jk : j < k)
    (di : a i + b i ≤ 2 * e) (dj : a j + b j ≤ 2 * e) (dk : a k + b k ≤ 2 * e)
    (one : cut a b i j k ≤ e) (two : cut b a i j k ≤ e) :
    ∃ p, p ∈ strip a b e i ∧ p ∈ strip a b e j ∧ p ∈ strip a b e k := by
  let w := (j - i) / (k - i); have d := sub_pos.mpr (ij.trans jk)
  have wn : 0≤w := (div_pos (sub_pos.mpr ij) d).le
  have wm : 0≤1 - w := sub_nonneg.mpr ((div_le_one d).2 (by linarith))
  let f := fun (s t : ℝ) => (1 - t) * (a s - e) + t * (e - b s)
  let g := fun t => (1 - w) * f i t + w * f k t
  have bounds s (ds : a s + b s≤2 * e) t (it : t ∈ Set.Icc (0 : ℝ) 1) :
      f s t ∈ Set.Icc (a s - e) (e - b s) := by
    dsimp [f]; constructor
    · nlinarith only [mul_nonneg it.1 (show 0≤2 * e - (a s + b s) by linarith only [ds])]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr it.2)
        (show 0≤2 * e - (a s + b s) by linarith only [ds])]
  have g0 : g 0=(1 - w) * (a i - e) + w * (a k - e) := by simp [g, f]
  have g1 : g 1=(1 - w) * (e - b i) + w * (e - b k) := by simp [g, f]
  have ord : g 0≤g 1 := by
    rw [g0, g1]; apply add_le_add
    · exact mul_le_mul_of_nonneg_left (by linarith only [di]) wm
    · exact mul_le_mul_of_nonneg_left (by linarith only [dk]) wn
  change (a j + (1 - w) * b i + w * b k) / 2≤e at one
  change (b j + (1 - w) * a i + w * a k) / 2≤e at two
  let target := max (g 0) (a j - e)
  have top : target≤e - b j := max_le (by nlinarith only [two, g0]) (by linarith only [dj])
  have it : target ∈ Set.Icc (g 0) (g 1) :=
    ⟨le_max_left .., max_le ord (by nlinarith only [one, g1])⟩
  have cont : Continuous g := by dsimp [g, f]; fun_prop
  obtain ⟨t, ht, hit⟩ := intermediate_value_Icc zero_le_one cont.continuousOn it
  let q := (f k t - f i t) / (k - i); let p : ℝ × ℝ := ((f i t - q * i) / 2, q / 2)
  have sec : q * (k - i)=f k t - f i t := div_mul_cancel₀ _ d.ne'
  have pos : w * (k - i)=j - i := div_mul_cancel₀ _ d.ne'
  have l : val p i=f i t := by dsimp [val, p]; ring
  have r : val p k=f k t := by dsimp only [val, p]; linarith only [sec]
  have m : val p j=g t := by
    dsimp only [val, p, g]; nlinarith only [congrArg (fun z : ℝ => q * z) pos,
      congrArg (fun z : ℝ => w * z) sec]
  refine ⟨p, ?_, ?_, ?_⟩
  · change val p i ∈ Set.Icc _ _; rw [l]; exact bounds i di t ht
  · change val p j ∈ Set.Icc _ _; rw [m, hit]; exact ⟨le_max_right .., top⟩
  · change val p k ∈ Set.Icc _ _; rw [r]; exact bounds k dk t ht

private theorem ordered {A : Finset ℝ} (c : A.card = 3) :
    ∃ i j k : ℝ, i<j ∧ j<k ∧ A={i, j, k} := by
  obtain ⟨i, j, k, ij, ik, jk, rfl⟩ := card_eq_three.mp c
  rcases lt_or_gt_of_ne ij with a|a
  · rcases lt_or_gt_of_ne jk with b|b
    · exact ⟨i, j, k, a, b, rfl⟩
    · rcases lt_or_gt_of_ne ik with h | h
      · exact ⟨i, k, j, h, b, by ext; simp; tauto⟩
      · exact ⟨k, i, j, h, a, by ext; simp; tauto⟩
  · rcases lt_or_gt_of_ne ik with b|b
    · exact ⟨j, i, k, a, b, by ext; simp; tauto⟩
    · rcases lt_or_gt_of_ne jk with h | h
      · exact ⟨j, k, i, h, b, by ext; simp; tauto⟩
      · exact ⟨k, j, i, h, a, by ext; simp; tauto⟩

private theorem stripsConvex (a b : ℝ → ℝ) (e i : ℝ) : Convex ℝ (strip a b e i) := by
  intro x hx y hy s t sn tn unit
  have id : val (s • x + t • y) i=s * val x i + t * val y i := by
    change 2 * ((s * x.1 + t * y.1) + (s * x.2 + t * y.2) * i)=_; dsimp [val]; ring
  change a i - e≤val _ i ∧ val _ i≤e - b i; rw [id]; constructor
  · nlinarith only [mul_le_mul_of_nonneg_left hx.1 sn, mul_le_mul_of_nonneg_left hy.1 tn,
      congrArg (fun z : ℝ => z * (a i - e)) unit]
  · nlinarith only [mul_le_mul_of_nonneg_left hx.2 sn, mul_le_mul_of_nonneg_left hy.2 tn,
      congrArg (fun z : ℝ => z * (e - b i)) unit]

/-- **Three-price obstructions and rigidity of an optimal envy hedge.** Let $S$ be a
finite set of at least three possible prices, and let $a(i),b(i)$ be the two parties'
signed gaps at price $i$, as in `Protected`. In addition to zero and the single-price
floors $(a_i+b_i)/2$ for $i \in S$, inspect every triple $i<j<k$ of prices in $S$. Let
$w=(j-i)/(k-i)$. Include half of $a_j+(1-w)b_i+wb_k$, and the same quantity with the
parties exchanged. Let $M$ be the greatest of these numbers. Then for every $e$, some
portfolio $p$ satisfies `Protected` with tolerance $e$ if and only if $M \le e$. If
$M$ is positive and exceeds every single-price floor, exactly one portfolio satisfies
`Protected` with tolerance $M$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.1.6, p. 195, gives the tolerance
comparison. The triple obstructions, sufficiency and portfolio rigidity are derived here. -/
theorem hedge (S : Finset ℝ) (many : 3 ≤ S.card) (a b : ℝ → ℝ) :
    let T := (S ×ˢ (S ×ˢ S)).filter fun t => t.1<t.2.1 ∧ t.2.1<t.2.2
    let D := fun (f g : ℝ → ℝ) (t : ℝ × ℝ × ℝ) => let w := (t.2.1 - t.1) / (t.2.2 - t.1)
      (f t.2.1 + (1 - w) * g t.1 + w * g t.2.2) / 2
    let C := insert 0 ((S.image fun i => (a i + b i) / 2) ∪
      T.image fun t => max (D a b t) (D b a t))
    let M := C.max' (by exact insert_nonempty ..)
    (∀ e, (∃ p, Protected S a b p e) ↔ M≤e) ∧
      (0<M → (∀ i ∈ S, (a i + b i) / 2<M) → ∃! p, Protected S a b p M) := by
  classical
  intro T D C M
  have indices (i j k : ℝ) : (i, j, k) ∈ T ↔ i ∈ S ∧ j ∈ S ∧ k ∈ S ∧ i<j ∧ j<k := by
    simp [T, and_assoc]
  have test (e : ℝ) : M≤e ↔ 0≤e ∧ (∀ i ∈ S, a i + b i≤2 * e) ∧
      ∀ i ∈ S,∀ j ∈ S,∀ k ∈ S, i<j → j<k → cut a b i j k≤e ∧ cut b a i j k≤e := by
    change C.max' _≤e ↔ _; rw [max'_le_iff]; dsimp only [C]
    simp only [forall_mem_insert, forall_mem_union, forall_mem_image, max_le_iff]
    constructor
    · rintro ⟨nn, h, t⟩; refine ⟨nn, fun i hi => by linarith only [h hi], ?_⟩
      intro i hi j hj k hk ij jk; exact t ((indices i j k).2 ⟨hi, hj, hk, ij, jk⟩)
    · rintro ⟨nn, h, t⟩; refine ⟨nn, fun i hi => by linarith only [h i hi], ?_⟩
      rintro ⟨i, j, k⟩ ht; obtain ⟨hi, hj, hk, ij, jk⟩ := (indices i j k).1 ht
      exact t i hi j hj k hk ij jk
  have equiv e p : Protected S a b p e ↔ 0≤e ∧ ∀ i ∈ S, p ∈ strip a b e i := by
    dsimp [Protected, strip, val]; constructor <;> rintro ⟨nn, h⟩ <;>
      refine ⟨nn, fun i hi => ?_⟩ <;> obtain ⟨l, u⟩ := h i hi <;> constructor <;> linarith
  have characterize e : (∃ p, Protected S a b p e) ↔ M≤e := by
    rw [test]; constructor
    · rintro ⟨p, ok⟩; obtain ⟨nn, h⟩ := (equiv ..).1 ok; refine ⟨nn, ?_, ?_⟩
      · intro i hi; obtain ⟨l, u⟩ := h i hi; linarith only [l, u]
      · intro i hi j hj k hk ij jk
        exact ⟨(chord ij jk (h i hi) (h j hj) (h k hk)).1,
          (chord ij jk (flip (h i hi)) (flip (h j hj)) (flip (h k hk))).1⟩
    · rintro ⟨nn, d, t⟩; have dim : Module.finrank ℝ (ℝ × ℝ)=2 := by simp [Module.finrank_prod]
      have inter := Convex.helly_theorem (F := strip a b e) (s := S)
        (by simpa [dim] using many : Module.finrank ℝ (ℝ × ℝ) + 1≤S.card)
        (fun i _ => stripsConvex a b e i)
      obtain ⟨p, hp⟩ := inter (by
        intro A sub num; rw [dim] at num; obtain ⟨i, j, k, ij, jk, rfl⟩ := ordered num
        have hi := sub (show i ∈ ({i, j, k}:Finset ℝ) by simp)
        have hj := sub (show j ∈ ({i, j, k}:Finset ℝ) by simp)
        have hk := sub (show k ∈ ({i, j, k}:Finset ℝ) by simp)
        obtain ⟨p, x, y, z⟩ := triple a b e i j k ij jk (d i hi) (d j hj) (d k hk)
          (t i hi j hj k hk ij jk).1 (t i hi j hj k hk ij jk).2
        refine ⟨p, Set.mem_iInter₂.mpr ?_⟩; intro l hl
        simp only [mem_insert, mem_singleton] at hl; rcases hl with rfl|rfl|rfl <;> assumption)
      exact ⟨p, (equiv ..).2 ⟨nn, Set.mem_iInter₂.mp hp⟩⟩
  refine ⟨characterize, ?_⟩; intro pos strict
  have mem : M ∈ C := C.max'_mem _
  dsimp only [C] at mem
  rcases mem_insert.mp mem with zero|more
  · exact False.elim (pos.ne' zero)
  rcases mem_union.mp more with one|three
  · obtain ⟨i, hi, e⟩ := mem_image.mp one; exact False.elim ((strict _ hi).ne e)
  obtain ⟨⟨i, j, k⟩, h, eq⟩ := mem_image.mp three
  obtain ⟨ins, ij, jk⟩ := mem_filter.mp h
  obtain ⟨hi, hjk⟩ := mem_product.mp ins; obtain ⟨hj, hk⟩ := mem_product.mp hjk
  obtain ⟨p, ok⟩ := (characterize M).2 le_rfl; refine ⟨p, ok, ?_⟩; intro q yes
  have unique (f g : ℝ → ℝ) (x y : ℝ × ℝ) (hx : ∀ l ∈ S, x ∈ strip f g M l)
      (hy : ∀ l ∈ S, y ∈ strip f g M l) (tight : cut f g i j k=M) : x=y := by
    obtain ⟨xl, xr⟩ := (chord ij jk (hx _ hi) (hx _ hj) (hx _ hk)).2 tight
    obtain ⟨yl, yr⟩ := (chord ij jk (hy _ hi) (hy _ hj) (hy _ hk)).2 tight
    have l := xl.trans yl.symm; have r := xr.trans yr.symm; dsimp [val] at l r
    have eqs : (x.2 - y.2) * (k - i)=0 := by nlinarith only [l, r]
    have slope := sub_eq_zero.mp
      ((mul_eq_zero.mp eqs).resolve_right (sub_ne_zero.mpr (ij.trans jk).ne'))
    refine Prod.ext ?_ slope; rw [slope] at l; linarith only [l]
  have hx := ((equiv ..).1 yes).2; have hy := ((equiv ..).1 ok).2
  change max (cut a b i j k) (cut b a i j k)=M at eq
  rcases le_total (cut a b i j k) (cut b a i j k) with l|l
  · rw [max_eq_right l] at eq
    exact neg_inj.mp (unique b a (-q) (-p) (fun x h => flip (hx x h)) (fun x h => flip (hy x h)) eq)
  · rw [max_eq_left l] at eq; exact unique a b q p hx hy eq

end MathlibExt.GameTheory.OneSecurityEnvy

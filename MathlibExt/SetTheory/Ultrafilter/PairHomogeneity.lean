/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.SetTheory.Ultrafilter.Ramsey
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic

/-! # The pair-coloring characterization of a Ramsey ultrafilter -/

public section

open Set Filter Function

namespace MetaMathlibExt

variable {p : Ultrafilter ℕ}

private lemma selector (hp : IsRamseyUltrafilter p) (f : ℕ → ℕ)
    (h : ∀ k : ℕ, f ⁻¹' {k} ∉ p) : ∃ H ∈ p, InjOn f H := by
  have hd : Pairwise (Disjoint on fun k : ℕ ↦ f ⁻¹' {k}) :=
    fun _ _ hn ↦ (disjoint_singleton.mpr hn).preimage f
  obtain ⟨H,hH,hs⟩ := hp (fun k ↦ f ⁻¹' {k}) hd (by ext; simp) h
  exact ⟨H,hH,fun a ha b hb he ↦ hs (f a) ⟨ha,rfl⟩ ⟨hb,he.symm⟩⟩

private lemma from_selector (h : ∀ f : ℕ → ℕ, (∀ k : ℕ, f ⁻¹' {k} ∉ p) →
    ∃ H ∈ p, InjOn f H) : IsRamseyUltrafilter p := by
  intro A hA hc hn
  choose f hf using fun i ↦ mem_iUnion.mp (show i ∈ ⋃ n, A n from hc ▸ mem_univ i)
  have unique {i n : ℕ} (hi : i ∈ A n) : f i = n := by
    by_contra ne; exact disjoint_left.mp (hA ne) (hf i) hi
  obtain ⟨H,hH, hinj⟩ := h f fun k hk ↦
    hn k (mem_of_superset hk fun x hx ↦ (show f x = k from hx) ▸ hf x)
  exact ⟨H,hH,fun _ _ ha _ hb ↦ hinj ha.1 hb.1 ((unique ha.2).trans (unique hb.2).symm)⟩

-- Choose one point per finite interval, then keep only intervals of one parity.
-- The interval following the one containing x already ends above b x.
private lemma skip (hp : IsRamseyUltrafilter p) (hf : (p : Filter ℕ) ≤ cofinite) (b : ℕ → ℕ) :
    ∃ H ∈ p, ∀ x ∈ H, ∀ y ∈ H, x < y → b x < y := by
  classical
  let bump (x : ℕ) := x + 1 + (Finset.range (x+1)).sup b
  let c : ℕ → ℕ := Nat.rec 0 (fun _ z ↦ bump z)
  have grow (k : ℕ) : k ≤ c k := by
    induction k with
    | zero => simp [c]
    | succ k ih => change k+1 ≤ c k + 1 + _; omega
  have ex (y : ℕ) : ∃ k, y < c k := ⟨y+1, by have := grow (y+1); omega⟩
  let dec (y : ℕ) : DecidablePred (fun k : ℕ ↦ y < c k) := fun k ↦ Nat.decLt y (c k)
  let r (y : ℕ) := @Nat.find _ (dec y) (ex y)
  have hr (y : ℕ) : y < c (r y) := @Nat.find_spec _ (dec y) (ex y)
  have hm : Monotone r := fun x y he ↦ @Nat.find_min' _ (dec x) (ex x) _ (he.trans_lt (hr y))
  have small (k : ℕ) : r ⁻¹' {k} ∉ p := by
    have hs : (r ⁻¹' {k}).Finite := (finite_lt_nat (c k)).subset fun y hy ↦
      (show r y = k from hy) ▸ hr y
    exact fun h ↦ compl_notMem h (hf hs.compl_mem_cofinite)
  obtain ⟨K,hK,hk⟩ := selector hp r small
  obtain ⟨B,hB,par⟩ : ∃ B ∈ p, ∀ x ∈ B, ∀ y ∈ B, r x % 2 = r y % 2 := by
    rcases p.em (fun x ↦ r x % 2 = 0) with he | ho
    · exact ⟨_,he,fun x hx y hy ↦ hx.trans hy.symm⟩
    · exact ⟨_,ho,fun x (hx : r x % 2 ≠ 0) y (hy : r y % 2 ≠ 0) ↦ by omega⟩
  refine ⟨K ∩ B, inter_mem hK hB, ?_⟩
  intro x hx y hy hxy
  have hle := hm hxy.le
  have hne : r x ≠ r y := fun h ↦ hxy.ne (hk hx.1 hy.1 h)
  have he := par x hx.2 y hy.2
  have gap : r x + 1 < r y := by omega
  have lower : c (r x + 1) ≤ y := not_lt.mp (@Nat.find_min _ (dec y) (ex y) _ gap)
  have mem : x ∈ Finset.range (c (r x)+1) := Finset.mem_range.mpr (by have := hr x; omega)
  have hh := Finset.le_sup (f := b) mem
  change c (r x) + 1 + (Finset.range (c (r x) + 1)).sup b ≤ y at lower
  omega

-- On a selector for the first failed row, only finitely many points fail any of the
-- first k rows. Skip beyond all their bounds before taking the next point.
private lemma diagonalize (hp : IsRamseyUltrafilter p) (hf : (p : Filter ℕ) ≤ cofinite)
    (A : ℕ → Set ℕ) (hA : ∀ n, A n ∈ p) :
    ∃ H ∈ p, ∀ x ∈ H, ∀ y ∈ H, x < y → y ∈ A x := by
  classical
  have ex (y : ℕ) : ∃ i : ℕ, y ∉ A i ∨ y ≤ i := ⟨y,.inr le_rfl⟩
  let f (y : ℕ) := Nat.find (ex y)
  have small (k : ℕ) : f ⁻¹' {k} ∉ p := by
    intro hk
    have tail : Set.Ioi k ∈ p := hf (by rw [Nat.cofinite_eq_atTop]; exact Ioi_mem_atTop k)
    obtain ⟨y, hy, ha, ht⟩ := p.nonempty_of_mem (inter_mem hk (inter_mem (hA k) tail))
    have he := Nat.find_spec (ex y); change y ∉ A (f y) ∨ y ≤ f y at he
    rw [show f y = k from hy] at he; exact he.elim (fun h ↦ h ha) (not_le.mpr ht)
  obtain ⟨K,hK,hi⟩ := selector hp f small
  have bound (k : ℕ) : ∃ b : ℕ, ∀ y ∈ K, f y ≤ k → y ≤ b := by
    have hs : (K ∩ f ⁻¹' Set.Iic k).Finite := by
      apply Finite.of_finite_image _ (hi.mono inter_subset_left)
      exact (finite_Iic k).subset (image_subset_iff.mpr inter_subset_right)
    exact hs.bddAbove.imp fun b hb y hy hle ↦ hb ⟨hy,hle⟩
  choose b hb using bound
  obtain ⟨L,hL,hsep⟩ := skip hp hf b
  refine ⟨K ∩ L, inter_mem hK hL, fun x hx y hy hxy ↦ ?_⟩
  have hh := hsep x hx.2 y hy.2 hxy
  have lt : x < f y := lt_of_not_ge fun hn ↦ hh.not_ge (hb x y hy.1 hn)
  exact not_not.mp fun ha ↦ Nat.find_min (ex y) lt (.inl ha)

/-- **Pair homogeneity and partition selectors for ultrafilters on the natural numbers.**

Let $p$ be an ultrafilter on the natural numbers. It is a Ramsey ultrafilter in the
partition-selector sense if and only if, for every relation $R$ on the natural numbers, some
$H\in p$ has either all its strictly increasing pairs in $R$ or none of them in $R$.

Source: L. J. Halbeisen, *Combinatorial Set Theory: with a gentle introduction to forcing*,
Springer, 2012, Chapter 10, the definition of a Ramsey ultrafilter and Proposition 10.7, with its
proof, which shows that Ramsey ultrafilters are exactly the selective ones. See also Booth,
"Ultrafilters on a countable set", Ann. Math. Logic 2 (1970), 1–24, Theorem 4.9
(not read; unverified). The Ramsey homogeneous-set formulation is also recalled in N. Dobrinen and
S. Navarro Flores, [*Ramsey degrees of ultrafilters, pseudointersection numbers, and the tools
of topological Ramsey spaces*](https://arxiv.org/pdf/1911.09225v1), arXiv:1911.09225v1 (2019),
§1, p. 1, equation (1). -/
theorem isRamseyUltrafilter_iff_pairs (p : Ultrafilter ℕ) : IsRamseyUltrafilter p ↔
    ∀ R : Set (ℕ × ℕ), ∃ H ∈ p, (∀ x ∈ H, ∀ y ∈ H, x < y → (x,y) ∈ R) ∨
      (∀ x ∈ H, ∀ y ∈ H, x < y → (x,y) ∉ R) := by
  classical
  constructor
  · intro hp R
    rcases p.le_cofinite_or_eq_pure with hf | ⟨a,rfl⟩
    case inr =>
      refine ⟨{a}, rfl, .inl ?_⟩
      intro x hx y hy hxy
      exact (hxy.ne ((show x = a from hx).trans (show y = a from hy).symm)).elim
    let A (x : ℕ) := {y : ℕ | (x,y) ∈ R}
    let B (x : ℕ) := if A x ∈ p then A x else (A x)ᶜ
    have hB (x : ℕ) : B x ∈ p := by
      dsimp [B]; split_ifs with h
      · exact h
      · exact Ultrafilter.compl_mem_iff_notMem.mpr h
    obtain ⟨H,hH,h⟩ := diagonalize hp hf B hB
    rcases p.em (fun x ↦ A x ∈ p) with hy | hn
    · refine ⟨H ∩ {x | A x ∈ p}, inter_mem hH hy, .inl ?_⟩
      intro x hx y hY hxy; have hh := h x hx.1 y hY.1 hxy
      change y ∈ A x; simpa only [B, ite_eq_left (show A x ∈ p from hx.2)] using hh
    · refine ⟨H ∩ {x | A x ∉ p}, inter_mem hH hn, .inr ?_⟩
      intro x hx y hY hxy; have hh := h x hx.1 y hY.1 hxy
      change y ∈ (A x)ᶜ; simpa only [B, ite_eq_right (show A x ∉ p from hx.2)] using hh
  · intro h; apply from_selector; intro f small
    obtain ⟨H,hH,he | hn⟩ := h {z | f z.1 = f z.2}
    · obtain ⟨a,ha⟩ := p.nonempty_of_mem hH
      apply False.elim; apply small (f a); apply mem_of_superset hH; intro x hx
      rcases lt_trichotomy x a with hl | rfl | hl
      · exact he x hx a ha hl
      · rfl
      · exact (he a ha x hx hl).symm
    · refine ⟨H,hH,fun x hx y hy he ↦ ?_⟩
      rcases lt_trichotomy x y with hl | h | hl
      · exact (hn x hx y hy hl he).elim
      · exact h
      · exact (hn y hy x hx hl he.symm).elim

end MetaMathlibExt

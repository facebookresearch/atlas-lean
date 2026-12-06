/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Finset.Sort

/-!
# Differentiation of the interpolating polynomial

At an interpolation node, the derivative of the interpolant differs from that of the
function by an explicit remainder involving a higher derivative at a point strictly
between the extreme nodes. Derivatives within the closed hull include one-sided
derivatives at its endpoints.

## References

* Doron Levy, *Introduction to Numerical Analysis*, lecture notes, 4 January 2021,
  §3.7, Theorem 3.9, p. 31, and §5.2, (5.7)–(5.10), pp. 92–93.
  https://www.math.umd.edu/~dlevy/resources/notes.pdf

The proof uses repeated Rolle's theorem on an auxiliary function with a fixed
coefficient, not differentiation of a point-dependent remainder witness.
-/

open Set Polynomial
open scoped BigOperators Topology

namespace MetaMathlibExt

/-- Taking one Rolle point in each consecutive gap gives distinct roots of the derivative,
all in the open interval and none in the original finite set. -/
private theorem exists_rolle_roots {a b : ℝ} {f : ℝ → ℝ} {m : ℕ}
    (s : Finset ℝ) (hcard : s.card = m + 1)
    (hs : ∀ x ∈ s, x ∈ Icc a b) (hz : ∀ x ∈ s, f x = 0)
    (hf : DifferentiableOn ℝ f (Icc a b)) :
    ∃ t : Finset ℝ, t.card = m ∧
      ∀ x ∈ t, x ∈ Ioo a b ∧ x ∉ s ∧ derivWithin f (Icc a b) x = 0 := by
  classical
  let e := s.orderEmbOfFin hcard
  have he (i : Fin (m + 1)) : e i ∈ s := s.orderEmbOfFin_mem hcard i
  have hgap (i : Fin m) :
      ∃ x ∈ Ioo (e i.castSucc) (e i.succ), derivWithin f (Icc a b) x = 0 := by
    have hleft := hs _ (he i.castSucc)
    have hright := hs _ (he i.succ)
    have hi : i.castSucc < i.succ := by
      change i.val < i.val + 1
      exact Nat.lt_succ_self _
    have hsub : Icc (e i.castSucc) (e i.succ) ⊆ Icc a b :=
      fun _ h => ⟨hleft.1.trans h.1, h.2.trans hright.2⟩
    refine exists_hasDerivAt_eq_zero (e.strictMono hi) (hf.continuousOn.mono hsub)
      ((hz _ (he i.castSucc)).trans (hz _ (he i.succ)).symm) ?_
    intro x hx
    have hx' : x ∈ Ioo a b := ⟨hleft.1.trans_lt hx.1, hx.2.trans_le hright.2⟩
    have hnhds : Icc a b ∈ 𝓝 x :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx') Ioo_subset_Icc_self
    exact (hf x (Ioo_subset_Icc_self hx')).hasDerivWithinAt.hasDerivAt hnhds
  choose r hr hdr using hgap
  have hrmono : StrictMono r := by
    intro i j hij
    have hstep : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact Nat.succ_le_of_lt hij
    exact ((hr i).2.trans_le (e.strictMono.monotone hstep)).trans (hr j).1
  refine ⟨Finset.univ.image r, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hrmono.injective, Finset.card_univ, Fintype.card_fin]
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨⟨(hs _ (he i.castSucc)).1.trans_lt (hr i).1,
      (hr i).2.trans_le (hs _ (he i.succ)).2⟩, ?_, hdr i⟩
    intro hri
    have hrange : r i ∈ Set.range e := by
      simpa only [e, Finset.range_orderEmbOfFin, Finset.mem_coe] using hri
    obtain ⟨j, hj⟩ := hrange
    rcases le_or_gt j i.castSucc with hle | hgt
    · apply (not_le_of_gt (hr i).1)
      rw [← hj]
      exact e.strictMono.monotone hle
    · have hstep : i.succ ≤ j := by
        change i.val + 1 ≤ j.val
        exact Nat.succ_le_of_lt hgt
      apply (not_le_of_gt (hr i).2)
      rw [← hj]
      exact e.strictMono.monotone hstep

/-- Starting at derivative order `k`, `m + 2` roots yield an open-interval root at
order `k + m + 1`. Only the starting roots can include endpoints. -/
private theorem exists_iteratedDerivWithin_zero {a b : ℝ} {f : ℝ → ℝ} {N : ℕ}
    (hd : ∀ j < N, DifferentiableOn ℝ (iteratedDerivWithin j f (Icc a b)) (Icc a b)) (m : ℕ) :
    ∀ (k : ℕ) (s : Finset ℝ), k + m + 1 ≤ N → s.card = m + 2 →
      (∀ x ∈ s, x ∈ Icc a b) → (∀ x ∈ s, iteratedDerivWithin k f (Icc a b) x = 0) →
      ∃ ξ ∈ Ioo a b, iteratedDerivWithin (k + m + 1) f (Icc a b) ξ = 0 := by
  induction m with
  | zero =>
    intro k s hk hcard hs hz
    obtain ⟨t, ht, hrt⟩ := exists_rolle_roots (m := 1) s hcard hs hz (hd k (by omega))
    obtain ⟨ξ, hξ⟩ := Finset.card_pos.mp (show 0 < t.card by omega)
    refine ⟨ξ, (hrt _ hξ).1, ?_⟩
    simpa only [Nat.add_zero, iteratedDerivWithin_succ] using (hrt _ hξ).2.2
  | succ m ih =>
    intro k s hk hcard hs hz
    obtain ⟨t, ht, hrt⟩ :=
      exists_rolle_roots (m := m + 2) s (by omega) hs hz (hd k (by omega))
    obtain ⟨ξ, hξ, hzero⟩ := ih (k + 1) t (by omega) ht
      (fun x hx => Ioo_subset_Icc_self (hrt x hx).1)
      (fun x hx => by rw [iteratedDerivWithin_succ]; exact (hrt x hx).2.2)
    exact ⟨ξ, hξ, by rwa [show k + (m + 1) + 1 = (k + 1) + m + 1 by omega]⟩

private theorem iteratedDerivWithin_polynomial_eval {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    (p : ℝ[X]) (k : ℕ) :
    Set.EqOn (iteratedDerivWithin k (fun x => p.eval x) I)
      (fun x => (derivative^[k] p).eval x) I := by
  induction k with
  | zero =>
    intro x hx
    simp
  | succ k ih =>
    intro x hx
    rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih hx), Function.iterate_succ_apply']
    exact (derivative^[k] p).derivWithin (hI x hx)

private theorem contDiffOn_polynomial_eval {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    (p : ℝ[X]) (N : ℕ) : ContDiffOn ℝ N (fun x => p.eval x) I := by
  rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hI]
  constructor
  · intro k _
    exact (derivative^[k] p).differentiable.continuous.continuousOn.congr
      (iteratedDerivWithin_polynomial_eval hI p k)
  · intro k _
    exact (derivative^[k] p).differentiableOn.congr
      (iteratedDerivWithin_polynomial_eval hI p k)

private theorem iterate_derivative_nodal_at_card (s : Finset ℝ) :
    derivative^[s.card] (Lagrange.nodal s (id : ℝ → ℝ)) = (s.card.factorial : ℝ[X]) := by
  classical
  simp only [Lagrange.nodal_eq, id_eq]
  rw [iterate_derivative_prod_X_sub_C (S := s) le_rfl, Nat.sub_self]
  simp

/-- **Derivative remainder for Lagrange interpolation at a node.** For a set `s` of `n + 1`
real nodes with `n ≥ 1`, let `[a, b]` be their closed hull (both endpoints are nodes).
For a function of class `C^(n+1)` on this hull, its derivative within the hull at any
node `x` equals the sum of the sampled values times the corresponding Lagrange basis
derivatives, plus the `(n + 1)`-st derivative at some `ξ ∈ (a, b)` divided by `(n + 1)!`
and multiplied by the product of `x - y` over all other nodes `y`. -/
public theorem derivWithin_eq_sum_lagrange_basis_derivative_add_remainder
    {n : ℕ} (hn : 1 ≤ n) {s : Finset ℝ} (hcard : s.card = n + 1)
    {a b : ℝ} (hab : a < b) (ha : IsLeast (↑s : Set ℝ) a) (hb : IsGreatest (↑s : Set ℝ) b)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Icc a b))
    {x : ℝ} (hx : x ∈ s) :
    ∃ ξ ∈ Ioo a b,
      derivWithin f (Icc a b) x =
        (∑ y ∈ s, f y * (Lagrange.basis s id y).derivative.eval x) +
        (iteratedDerivWithin (n + 1) f (Icc a b) ξ / ((n + 1).factorial : ℝ)) *
          ∏ y ∈ s.erase x, (x - y) := by
  classical
  let I := Icc a b
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab
  have hs (y : ℝ) (hy : y ∈ s) : y ∈ I := ⟨ha.2 hy, hb.2 hy⟩
  have hxI : x ∈ I := hs x hx
  let q := Lagrange.interpolate s id f
  let w := Lagrange.nodal s (id : ℝ → ℝ)
  have hinj : Set.InjOn (id : ℝ → ℝ) (↑s : Set ℝ) := Function.injective_id.injOn
  have hw' : w.derivative.eval x = ∏ y ∈ s.erase x, (x - y) := by
    change (Lagrange.nodal s id).derivative.eval (id x) = _
    rw [Lagrange.eval_nodal_derivative_eval_node_eq hx, Lagrange.eval_nodal]
    rfl
  have hwn : w.derivative.eval x ≠ 0 := by
    rw [hw', Finset.prod_ne_zero_iff]
    intro y hy
    exact sub_ne_zero.mpr (Finset.mem_erase.mp hy).1.symm
  let c := (derivWithin f I x - q.derivative.eval x) / w.derivative.eval x
  have hcancel : c * w.derivative.eval x = derivWithin f I x - q.derivative.eval x :=
    div_mul_cancel₀ _ hwn
  have hvalue : derivWithin f I x = q.derivative.eval x + c * w.derivative.eval x :=
    sub_eq_iff_eq_add'.mp hcancel.symm
  let p := q + C c * w
  let g : ℝ → ℝ := f - (fun y => p.eval y)
  have hp : ContDiffOn ℝ (n + 1 : ℕ) (fun y => p.eval y) I :=
    contDiffOn_polynomial_eval hI p (n + 1)
  have hg : ContDiffOn ℝ (n + 1 : ℕ) g I := hf.sub hp
  have hgz : ∀ y ∈ s, g y = 0 := by
    intro y hy
    have hqy : q.eval y = f y := Lagrange.eval_interpolate_at_node f hinj hy
    have hwy : w.eval y = 0 := Lagrange.eval_nodal_at_node (v := id) hy
    change f y - p.eval y = 0
    simp only [p, eval_add, eval_mul, eval_C, hqy, hwy, mul_zero, add_zero, sub_self]
  have hgd : derivWithin g I x = 0 := by
    have hd : DifferentiableOn ℝ f I := by
      simpa only [iteratedDerivWithin_zero] using
        ((contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hI).mp hf).2 0 (by omega)
    have h := ((hd x hxI).hasDerivWithinAt.sub (p.hasDerivWithinAt x I)).derivWithin (hI x hxI)
    change derivWithin g I x = derivWithin f I x - p.derivative.eval x at h
    rw [h, hvalue]
    simp only [p, derivative_add, derivative_C_mul, eval_add, eval_mul, eval_C, sub_self]
  have hgDiff := ((contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hI).mp hg).2
  have hgDiff₀ : DifferentiableOn ℝ g I := by
    simpa only [iteratedDerivWithin_zero] using hgDiff 0 (by omega)
  -- Keep the chosen node as an extra derivative root, even when it is an endpoint.
  obtain ⟨r, hr, hroots⟩ := exists_rolle_roots s hcard hs hgz hgDiff₀
  have hxr : x ∉ r := fun h => (hroots _ h).2.1 hx
  let t := insert x r
  have ht : t.card = n + 1 := by
    change (insert x r).card = n + 1
    rw [Finset.card_insert_of_notMem hxr, hr]
  have htmem : ∀ y ∈ t, y ∈ I := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hxI
    · exact Ioo_subset_Icc_self (hroots _ hy).1
  have htz : ∀ y ∈ t, iteratedDerivWithin 1 g I y = 0 := by
    intro y hy
    rw [iteratedDerivWithin_one]
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hgd
    · exact (hroots _ hy).2.2
  obtain ⟨ξ, hξ, hzero⟩ := exists_iteratedDerivWithin_zero hgDiff (n - 1) 1 t
    (by omega) (by omega) htmem htz
  have hzero' : iteratedDerivWithin (n + 1) g I ξ = 0 := by
    rwa [show n + 1 = 1 + (n - 1) + 1 by omega]
  have hqtop : derivative^[n + 1] q = 0 := by
    apply iterate_derivative_eq_zero_of_degree_lt
    rw [← hcard]
    exact Lagrange.degree_interpolate_lt f hinj
  have hwtop : derivative^[n + 1] w = ((n + 1).factorial : ℝ[X]) := by
    simpa only [hcard] using iterate_derivative_nodal_at_card s
  have hpξ : (derivative^[n + 1] p).eval ξ = c * ((n + 1).factorial : ℝ) := by
    change (derivative^[n + 1] (q + C c * w)).eval ξ = _
    rw [iterate_map_add derivative, iterate_derivative_C_mul, hqtop, hwtop]
    simp only [zero_add, eval_mul, eval_C, eval_natCast]
  have hξI : ξ ∈ I := Ioo_subset_Icc_self hξ
  have htop : iteratedDerivWithin (n + 1) f I ξ = c * ((n + 1).factorial : ℝ) := by
    have h := iteratedDerivWithin_sub hξI hI (hf ξ hξI) (hp ξ hξI)
    change iteratedDerivWithin (n + 1) g I ξ =
      iteratedDerivWithin (n + 1) f I ξ - iteratedDerivWithin (n + 1) (fun y => p.eval y) I ξ at h
    simp only [hzero', iteratedDerivWithin_polynomial_eval hI p (n + 1) hξI, hpξ] at h
    exact sub_eq_zero.mp h.symm
  have hfac : ((n + 1).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (n + 1)
  have hcoeff : iteratedDerivWithin (n + 1) f I ξ / ((n + 1).factorial : ℝ) = c :=
    (div_eq_iff hfac).2 htop
  have hq' : q.derivative.eval x = ∑ y ∈ s, f y * (Lagrange.basis s id y).derivative.eval x := by
    simp only [q, Lagrange.interpolate_apply, derivative_sum, derivative_C_mul,
      eval_finsetSum, eval_mul, eval_C]
  refine ⟨ξ, hξ, ?_⟩
  change derivWithin f I x = _
  rw [← hq', ← hw', hcoeff]
  exact hvalue

end MetaMathlibExt

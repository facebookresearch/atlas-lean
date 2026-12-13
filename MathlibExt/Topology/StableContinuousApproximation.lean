/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.TietzeExtension
public import MathlibExt.Topology.BaireOnePopcornDirichlet
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.UnitInterval

/-!
# Eventual equality in continuous approximation

Pointwise convergence does not require any term to equal the limit. If equality eventually
holds at a point, the limit there is already given by one continuous map on a closed set.
Tietze extension gives a converse on a countable closed cover.
-/

public section

open Set Function Filter
open scoped Topology

namespace MathlibExt.StableApproximation

universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

/-- **The points of eventual exactness have an increasing closed exhaustion.**
Let continuous maps $u_n:X\to Y$ tend pointwise to $f$, with $X$ a topological space and $Y$
Hausdorff. There are increasing closed sets $C_n$ whose union consists exactly of the points
where $u_n(x)=f(x)$ eventually. On $C_n$, the limit agrees with $u_n$.

Source: proved here. -/
theorem closed_exhaustion_of_stability_locus {f : X → Y} (s : ℕ → X → Y)
    (hc : ∀ n, Continuous (s n)) (hl : ∀ x, Tendsto (fun n ↦ s n x) atTop (𝓝 (f x))) :
    ∃ C : ℕ → Set X, Monotone C ∧ (∀ n, IsClosed (C n) ∧ EqOn f (s n) (C n)) ∧
      (⋃ n, C n) = {x | ∀ᶠ n in atTop, s n x = f x} := by
  let C (n : ℕ) : Set X := ⋂ m ≥ n, {x | s m x = s n x}
  have tail {x : X} {n : ℕ} (hx : x ∈ C n) : ∀ m ≥ n, s m x = s n x := mem_iInter₂.mp hx
  have eqn (n : ℕ) : EqOn f (s n) (C n) := by
    intro x hx
    exact tendsto_nhds_unique (hl x) (tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨n, fun m hm ↦ (tail hx m hm).symm⟩))
  refine ⟨C, ?_, fun n ↦ ⟨isClosed_iInter fun m ↦ isClosed_iInter fun _ ↦
    isClosed_eq (hc m) (hc n), eqn n⟩, ?_⟩
  · intro n m hnm x hx; apply mem_iInter₂.mpr; intro k hk
    exact (tail hx k (hnm.trans hk)).trans (tail hx m hnm).symm
  · ext x; constructor
    · intro hx; obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact eventually_atTop.mpr ⟨n, fun k hk ↦ (tail hn k hk).trans (eqn n hn).symm⟩
    · intro h; obtain ⟨n, hn⟩ := eventually_atTop.mp h
      exact mem_iUnion.mpr ⟨n, mem_iInter₂.mpr fun k hk ↦ (hn k hk).trans (hn n le_rfl).symm⟩

/-- **Stable continuous approximation is equivalent to continuity on a countable closed cover.**
Suppose $X$ is normal and $Y$ is Hausdorff and admits continuous extension from closed subsets
of normal spaces (in particular, $Y=\mathbb R$ suffices). A map $f:X\to Y$ is the eventual
pointwise value of a sequence of continuous maps if and only if $X$ has a countable closed
cover on each member of which $f$ is continuous.

Source: proved here. -/
theorem stable_approximation_iff_closed_cover [NormalSpace X] [TietzeExtension.{u, v} Y]
    (f : X → Y) :
    (∃ s : ℕ → X → Y, (∀ n, Continuous (s n)) ∧ ∀ x, ∀ᶠ n in atTop, s n x = f x) ↔
      ∃ C : ℕ → Set X, (∀ n, IsClosed (C n) ∧ ContinuousOn f (C n)) ∧ (⋃ n, C n) = univ := by
  constructor
  · rintro ⟨s, hc, hs⟩
    obtain ⟨C, _, he, hU⟩ := closed_exhaustion_of_stability_locus s hc
      (fun x ↦ tendsto_const_nhds.congr' ((hs x).mono fun n h ↦ h.symm))
    exact ⟨C, fun n ↦ ⟨(he n).1, (hc n).continuousOn.congr (he n).2⟩,
      hU.trans (eq_univ_of_forall hs)⟩
  · rintro ⟨C, hc, hU⟩
    have hD (n : ℕ) : IsClosed (accumulate C n) ∧ ContinuousOn f (accumulate C n) := by
      induction n with
      | zero => simpa only [accumulate_zero_nat] using hc 0
      | succ n ih =>
        rw [accumulate_succ]
        exact ⟨ih.1.union (hc _).1, ih.2.union_of_isClosed (hc _).2 ih.1 (hc _).1⟩
    let t (n : ℕ) : C(accumulate C n, Y) :=
      ⟨(accumulate C n).domRestrict f, continuousOn_iff_continuous_domRestrict.mp (hD n).2⟩
    choose s he using fun n ↦ (t n).exists_restrict_eq (hD n).1
    refine ⟨fun n ↦ s n, fun n ↦ (s n).continuous, fun x ↦ ?_⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hU.symm ▸ mem_univ x : x ∈ ⋃ n, C n)
    filter_upwards [eventually_ge_atTop n] with m hm
    exact ContinuousMap.congr_fun (he m) ⟨x, mem_accumulate.mpr ⟨n, hm, hn⟩⟩

/-- **Dense discontinuities make eventual exactness meagre for every continuous approximation.**
Let $u_n:X\to Y$ be continuous maps with pointwise limit $f$ and Hausdorff target $Y$.
If the discontinuities of $f$ are dense in $X$, the points at which the sequence eventually
equals $f$ form a meagre set. No Baire-space hypothesis on $X$ is needed for this conclusion.

Source: proved here. -/
theorem isMeagre_stability_locus {f : X → Y} (hd : Dense {x | ¬ ContinuousAt f x})
    (s : ℕ → X → Y) (hc : ∀ n, Continuous (s n))
    (hl : ∀ x, Tendsto (fun n ↦ s n x) atTop (𝓝 (f x))) :
    IsMeagre {x | ∀ᶠ n in atTop, s n x = f x} := by
  obtain ⟨C, _, he, hU⟩ := closed_exhaustion_of_stability_locus s hc hl
  rw [← hU]; apply isMeagre_iUnion; intro n
  apply IsNowhereDense.isMeagre; apply (he n).1.isNowhereDense_iff.mpr
  apply eq_empty_iff_forall_notMem.mpr; intro x hx
  obtain ⟨z, hz, hz'⟩ := hd.exists_mem_open isOpen_interior ⟨x, hx⟩
  exact hz (((hc n).continuousOn.congr (he n).2).continuousAt (mem_interior_iff_mem_nhds.mp hz'))

/-- **Continuous maps can approximate popcorn pointwise but stabilize only on a meagre set.**
On $[0,1]$ let $f$ vanish on the irrationals and take the reciprocal of the reduced denominator
at every rational. It is of Baire class one. For any sequence of continuous maps converging to
$f$ pointwise, the points of eventual equality with $f$ form a meagre subset of $[0,1]$.

Source: the ordinary pointwise approximation is posed in Jiří Lebl, *Basic Analysis I*,
v6.3, §6.2, Exercise 6.2.16, p. 244, https://www.jirka.org/ra/. The assertion about eventual
equality for every approximating sequence is proved here. -/
theorem popcorn_baireOne_and_meagre_stability (f : ℝ → ℝ)
    (hrat : ∀ q : ℚ, 0 ≤ q → q ≤ 1 → f q = 1 / q.den)
    (hirr : ∀ x ∈ Icc (0 : ℝ) 1, Irrational x → f x = 0) :
    IsBaireOne (fun x : Icc (0 : ℝ) 1 ↦ f x) ∧
      ∀ s : ℕ → Icc (0 : ℝ) 1 → ℝ, (∀ n, Continuous (s n)) →
        (∀ x, Tendsto (fun n ↦ s n x) atTop (𝓝 (f x))) →
        IsMeagre {x | ∀ᶠ n in atTop, s n x = f x} := by
  refine ⟨Real.isBaireOne_popcorn_Icc f hrat hirr, isMeagre_stability_locus ?_⟩
  have di : Dense {x : Icc (0 : ℝ) 1 | Irrational (x : ℝ)} := by
    apply dense_of_exists_between; intro a b hab
    obtain ⟨z, hz, ha, hb⟩ := exists_irrational_btwn (show (a : ℝ) < b from hab)
    exact ⟨⟨z, a.2.1.trans ha.le, hb.le.trans b.2.2⟩, hz, ha, hb⟩
  apply dense_of_exists_between; intro a b hab
  obtain ⟨q, ha, hb⟩ := exists_rat_btwn (show (a : ℝ) < b from hab)
  have h0 : (0 : ℝ) ≤ q := a.2.1.trans ha.le
  have h1 : (q : ℝ) ≤ 1 := hb.le.trans b.2.2
  let z : Icc (0 : ℝ) 1 := ⟨q, h0, h1⟩
  refine ⟨z, ?_, ha, hb⟩; intro hc
  have nonzero : f z ≠ 0 := by
    change f (q : ℝ) ≠ 0; rw [hrat q (by exact_mod_cast h0) (by exact_mod_cast h1)]; positivity
  have H := hc.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds nonzero)
  obtain ⟨w, hw, hw'⟩ := di.inter_nhds_nonempty H
  exact hw' (hirr w w.property hw)

end MathlibExt.StableApproximation

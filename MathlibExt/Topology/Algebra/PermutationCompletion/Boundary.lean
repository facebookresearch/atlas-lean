/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.PermutationCompletion.Uniformities
import Mathlib.Tactic

/-!
# Detecting precisely which inverse coordinates escape
-/

public noncomputable section
open Set Function Filter Topology UniformSpace
namespace Topology.PermutationCompletion

local notation "P" => Equiv.Perm ℕ
local notation "B" => ℕ → ℕ
local notation "J" => {f : ℕ → ℕ // Injective f}
attribute [local instance] PiNat.metricSpaceNatNat forward

lemma hit_coordinate {s : ℕ → P} {f : B} (lim : Tendsto (fun n => feed (s n)) atTop (𝓝 f))
    (i : ℕ) : ∀ᶠ n in atTop, (s n).symm (f i) = i := by
  have h := (tendsto_pi_nhds.mp lim i) ((isOpen_discrete {f i}).mem_nhds rfl)
  filter_upwards [h] with n hn; exact (s n).symm_apply_eq.mpr hn.symm

/-- **An inverse coordinate escapes exactly when its output is missing from the forward limit.**
Suppose a sequence of permutations of the naturals converges pointwise, as functions, to $f$.
For every $i$ the inverse image of $f(i)$ is eventually $i$. For an output $y$, its inverse
images tend to infinity exactly when $y$ is outside the range of $f$.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28′6x, 28.Wx–Xx, printed p. 155, for the map and inverse topologies on homeomorphism groups;
§27x, 27.19x, p. 150, for invariant metrization context. The result here is derived. -/
theorem inverse_escape {s : ℕ → P} {f : B} (lim : Tendsto (fun n => feed (s n)) atTop (𝓝 f))
    (y : ℕ) : Tendsto (fun n => (s n).symm y) atTop atTop ↔ y ∉ range f := by
  constructor
  · rintro esc ⟨i,rfl⟩; have eq := hit_coordinate lim i
    obtain ⟨n,hn,gt⟩ := (eq.and (esc (Ioi_mem_atTop i))).exists
    exact (show i < (s n).symm (f i) from gt).ne hn.symm
  · intro miss; apply tendsto_atTop.mpr; intro m
    have each (i : ℕ) : ∀ᶠ n in atTop, (s n).symm y ≠ i := by
      have hi := (tendsto_pi_nhds.mp lim i) ((isOpen_discrete {f i}).mem_nhds rfl)
      filter_upwards [hi] with n hn; intro eq; apply miss; refine ⟨i,?_⟩
      exact (show s n i = f i from hn).symm.trans ((s n).symm_apply_eq.mp eq).symm
    have all := (Finset.range m).eventually_all.mpr fun i _ => each i
    filter_upwards [all] with n hn; by_contra! lt
    exact hn _ (Finset.mem_range.mpr lt) rfl

lemma finitary_approx (f : J) : ∃ s : ℕ → P, (∀ n, {i | s n i ≠ i}.Finite) ∧
    Tendsto (fun n => mark (s n)) atTop (𝓝 f) := by
  classical
  choose s h using fun n => finite_match f.val f.property (Finset.range n) (Finset.finite_toSet _)
  refine ⟨s,?_,?_⟩
  · intro n; have fin := (Finset.range n).finite_toSet
    refine (fin.union (fin.image f.val)).subset ?_
    intro i hi; by_contra outside; exact hi ((h n).2 i outside)
  · apply tendsto_subtype_rng.mpr; apply tendsto_pi_nhds.mpr; intro i
    apply tendsto_const_nhds.congr'; filter_upwards [eventually_gt_atTop i] with n hn
    exact ((h n).1 (Finset.mem_range.mpr hn)).symm

/-- **Inversion extends continuously at precisely the bijective points of the forward completion.**
At an injective self-map $f$ of the naturals, there exists a map from the whole injection
space to Baire space agreeing with inversion on every permutation and continuous at $f$
exactly when $f$ is surjective. Continuity elsewhere is not required. The inverses of
permutations are read as their actual underlying functions.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28′6x, 28.Wx–Xx, printed p. 155, for the map and inverse topologies on homeomorphism groups;
§27x, 27.19x, p. 150, for invariant metrization context. The result here is derived. -/
theorem extension_at (f : J) :
    (∃ g : J → B, (∀ p, g (mark p) = feed p.symm) ∧ ContinuousAt g f) ↔ Surjective f.val := by
  constructor
  · rintro ⟨g,hg,c⟩ y; by_contra miss
    obtain ⟨s,_,lim⟩ := finitary_approx f
    have cf := ((continuous_apply y).continuousAt (x := g f)).comp c
    have atValue := (cf.tendsto.comp lim) ((isOpen_discrete {g f y}).mem_nhds rfl)
    have ev : ∀ᶠ n in atTop, (s n).symm y = g f y := by
      filter_upwards [atValue] with n hn; change g (mark (s n)) y = g f y at hn; rwa [hg] at hn
    have lt := (inverse_escape (tendsto_subtype_rng.mp lim) y).mpr miss (Ioi_mem_atTop (g f y))
    obtain ⟨n,eq,gt⟩ := (ev.and lt).exists; exact gt.ne' eq
  · intro onto
    let g (k : J) := invFun k.val
    refine ⟨g,fun p => funext fun y => ?_,?_⟩
    · exact p.injective ((rightInverse_invFun p.surjective y).trans (p.apply_symm_apply y).symm)
    · apply continuousAt_pi.mpr; intro y; obtain ⟨i,rfl⟩ := onto y
      have eval : Continuous (fun k : J => k.val i) :=
        (continuous_apply i).comp continuous_subtype_val
      have ev := eval.continuousAt.preimage_mem_nhds (x := f) (t := {f.val i})
        ((isOpen_discrete _).mem_nhds rfl)
      change Tendsto (fun k : J => g k (f.val i)) (𝓝 f) (𝓝 (g f (f.val i)))
      rw [show g f (f.val i) = i from leftInverse_invFun f.property i]
      apply tendsto_const_nhds.congr'; filter_upwards [ev] with k hk
      change k.val i = f.val i at hk; rw [← hk]; exact (leftInverse_invFun k.property i).symm

end Topology.PermutationCompletion

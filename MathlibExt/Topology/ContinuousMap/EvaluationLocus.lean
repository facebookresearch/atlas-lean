/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Instances.RatLemmas
public import Mathlib.Topology.Sequences

/-! # The continuity locus of joint compact-open evaluation -/

public section
open Set Filter Topology OnePoint
namespace ContinuousMap.EvaluationLocus
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Joint evaluation at the zero interval map detects compact neighborhoods.**
Let $X$ be completely regular and Hausdorff, let $x\in X$, and give $C(X,[0,1])$ the compact-open
topology. Joint evaluation $(g,y)\mapsto g(y)$ is continuous at $(0,x)$ if and only if $x$ has
a compact neighborhood in $X$. Here $0$ denotes the constant zero map, and both arguments vary.

Source: The question of necessity for joint evaluation is posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, Problem 25.16x, p. 138. The criterion at a single pair with this fixed target is
derived here. -/
theorem at_zero_iff [T35Space X] (x : X) :
    ContinuousAt (fun p : C(X, unitInterval) × X => p.1 p.2) (const X 0, x) ↔
      ∃ K : Set X, IsCompact K ∧ K ∈ 𝓝 x := by
  constructor
  · intro h
    let ev := fun p : C(X, unitInterval) × X => p.1 p.2
    have hn : ev ⁻¹' ({1} : Set unitInterval)ᶜ ∈ 𝓝 (const X 0, x) :=
      h (isClosed_singleton.isOpen_compl.mem_nhds (zero_ne_one : (0 : unitInterval) ≠ 1))
    obtain ⟨A, hA, U, hU, sub⟩ := mem_nhds_prod_iff.mp hn
    obtain ⟨⟨K, V⟩, ⟨hK, hV⟩, hKV⟩ :=
      ((𝓝 (0 : unitInterval)).basis_sets.nhds_continuousMapConst (X := X)).mem_iff.mp hA
    refine ⟨K, hK, mem_of_superset hU ?_⟩
    intro y hy; by_contra hout
    obtain ⟨f, hf, fy, fK⟩ := CompletelyRegularSpace.completely_regular y K hK.isClosed hout
    let g : C(X, unitInterval) := ⟨unitInterval.symm ∘ f, unitInterval.continuous_symm.comp hf⟩
    have hg : MapsTo g K V := by
      intro k hk; change unitInterval.symm (f k) ∈ V
      rw [fK hk]; exact unitInterval.symm_one ▸ mem_of_mem_nhds hV
    have gy : g y = 1 := by change unitInterval.symm (f y) = 1; rw [fy, unitInterval.symm_zero]
    exact sub (show (g, y) ∈ A ×ˢ U from ⟨hKV hg, hy⟩) gy
  · rintro ⟨K, hK, hx⟩
    apply (nhds_basis_opens (0 : unitInterval)).tendsto_right_iff.mpr
    rintro U ⟨hzero, op⟩
    have maps := eventually_mapsTo (f := const X (0 : unitInterval)) hK op (fun _ _ => hzero)
    exact mem_of_superset (prod_mem_nhds maps hx) (fun p hp => hp.1 hp.2)

/-- **One interval-valued evaluation test characterizes local compactness.**
For a completely regular Hausdorff space $X$, the evaluation map $C(X,[0,1])\times X\to[0,1]$
for the compact-open topology is continuous if and only if $X$ is locally compact.

Source: Derived here for the necessity question posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, Problem 25.16x, p. 138. The sufficient direction is stated in 25.Ux. -/
theorem continuous_iff_locallyCompact [T35Space X] :
    Continuous (fun p : C(X, unitInterval) × X => p.1 p.2) ↔ LocallyCompactSpace X := by
  constructor
  · intro h
    have : WeaklyLocallyCompactSpace X := ⟨fun x => (at_zero_iff x).mp (h.continuousAt)⟩
    infer_instance
  · intro h; exact continuous_eval

/-- **Joint compact-open evaluation preserves convergent sequences of pairs.**
Let $X$ and $Y$ be topological spaces. If $f_n\to f$ in the compact-open space
$C(X,Y)$ and $x_n\to x$ in $X$, then $f_n(x_n)\to f(x)$ in $Y$. No local compactness or
separation assumption is required.

Source: Derived here in connection with the evaluation question posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, Problem 25.16x, p. 138. The exercise asks about continuity, not sequential continuity. -/
theorem seqContinuous : SeqContinuous (fun p : C(X, Y) × X => p.1 p.2) := by
  intro u p hu
  let k := OnePoint.continuousMapMkNat (fun n => (u n).2) p.2 ((continuous_snd.tendsto p).comp hu)
  have hf := ((continuous_precomp k).tendsto p.1).comp ((continuous_fst.tendsto p).comp hu)
  have hnat : Tendsto ((↑) : ℕ → OnePoint ℕ) atTop (𝓝 (∞ : OnePoint ℕ)) :=
    (OnePoint.continuous_iff_from_nat id).mp continuous_id
  exact (continuous_eval.tendsto (p.1.comp k, (∞ : OnePoint ℕ))).comp (hf.prodMk_nhds hnat)

/-- **Evaluation on the rational line is sequentially continuous but not continuous.**
On $C(\mathbb Q,[0,1])\times\mathbb Q$ with the compact-open topology on the first factor,
joint evaluation preserves the limits of all convergent sequences. It fails to be continuous
at $(0,q)$ for every rational $q$, where $0$ denotes the constant zero function.

Source: Derived here as a counterexample for O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, Problem 25.16x, p. 138. The question, not this example, is posed as an exercise. -/
theorem rational : SeqContinuous (fun p : C(ℚ, unitInterval) × ℚ => p.1 p.2) ∧
    ∀ q : ℚ, ¬ ContinuousAt (fun p : C(ℚ, unitInterval) × ℚ => p.1 p.2) (const ℚ 0, q) := by
  refine ⟨seqContinuous, fun q h => ?_⟩
  obtain ⟨K, hK, hq⟩ := (at_zero_iff q).mp h
  have e := mem_interior_iff_mem_nhds.mpr hq
  rw [Rat.interior_compact_eq_empty hK] at e; exact e

end ContinuousMap.EvaluationLocus

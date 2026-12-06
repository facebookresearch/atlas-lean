/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Consumer.ExpenditureDuality
public import Mathlib.Analysis.Calculus.FDeriv.Add
import Domains.Economics.Envelope
import MathlibExt.Analysis.Calculus.DotProductGradient
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Roy's identity

Keep a maximizing bundle affordable while varying prices by adjusting wealth by the change
in its cost. Along this curve indirect utility is at least the utility of that bundle, with
equality at the original prices. Differentiating there gives Roy's identity without
differentiating a demand function or requiring utility itself to be differentiable.

## Main results

* `Economics.Consumer.roys_identity`: demand for a good is minus the corresponding price
  derivative of indirect utility divided by its nonzero wealth derivative.
* `Economics.Consumer.isMarshallianDemand_unique_of_hasFDerivAt`: under these hypotheses,
  any two maximizing bundles coincide.

## References

* R. Roy, *La distribution du revenu entre les divers biens*, Econometrica 15 (1947), 205–225.
* J. G. Riley, *Essential Microeconomics*, [online chapter on consumer choice, §4.3](http://www.econ.ucla.edu/riley/ESSMICRO/R4/R4-3.pdf),
  Proposition 4.3-3, gives the identity via the Lagrangian envelope theorem. The argument above
  instead uses a price and wealth curve along which the chosen bundle remains affordable.
-/

@[expose] public section

open Filter Topology

namespace Economics.Consumer

/-- **Roy's identity.** Let `x` maximize utility at prices `p` and wealth `w`. Suppose that
attainable utilities are locally bounded above, indirect utility has derivative `D` at
`(p, w)`, and its wealth derivative is nonzero. Demand for good `i` is minus the price
derivative divided by the wealth derivative. This includes nonnegative bundles at positive
prices; no convexity of the consumption set `X` or differentiability of utility is needed. -/
theorem roys_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)} {p x : ι → ℝ} {w : ℝ}
    {D : ((ι → ℝ) × ℝ) →L[ℝ] ℝ}
    (hbdd : ∀ᶠ z : (ι → ℝ) × ℝ in 𝓝 (p, w), BddAbove (u '' budgetSet X z.1 z.2))
    (hx : IsMarshallianDemand u X p w x)
    (hd : HasFDerivAt (fun z : (ι → ℝ) × ℝ => indirectUtility u X z.1 z.2) D (p, w))
    (hw : D (0, 1) ≠ 0) (i : ι) :
    x i = -D (Pi.single i 1, 0) / D (0, 1) := by
  -- Carry the original budget slack along the touching price/wealth curve.
  let s := w - p ⬝ᵥ x
  have hs : 0 ≤ s := sub_nonneg.mpr hx.1.2
  have hbase : p ⬝ᵥ x + s = w := by dsimp [s]; ring
  let L := (ContinuousLinearMap.id ℝ (ι → ℝ)).prod (Real.dotL x)
  have hL : HasFDerivAt (fun q : ι → ℝ => (q, q ⬝ᵥ x + s)) L p :=
    (hasFDerivAt_id p).prodMk ((Real.hasFDerivAt_dotProduct x p).add_const s)
  have hcont : Tendsto (fun q : ι → ℝ => (q, q ⬝ᵥ x + s)) (𝓝 p) (𝓝 (p, w)) := by
    simpa only [hbase] using hL.continuousAt.tendsto
  have hle : ∀ᶠ q in 𝓝 p, u x ≤ indirectUtility u X q (q ⬝ᵥ x + s) := by
    filter_upwards [hcont.eventually hbdd] with q hq
    exact le_csSup hq ⟨x, ⟨hx.1.1, le_add_of_nonneg_right hs⟩, rfl⟩
  have heq : u x = indirectUtility u X p (p ⬝ᵥ x + s) := by
    rw [hbase, indirectUtility_eq_of_isMarshallianDemand hx]
  have hd' : HasFDerivAt (fun z : (ι → ℝ) × ℝ => indirectUtility u X z.1 z.2) D
      (p, p ⬝ᵥ x + s) := by simpa only [hbase] using hd
  have hcomp := hd'.comp p hL
  have hz := Economics.hasFDerivAt_eq_of_eventually_le_of_eq hle heq
    (hasFDerivAt_const (u x) p) hcomp
  have hdir := DFunLike.congr_fun hz (Pi.single i 1)
  have hdot : (Pi.single i (1 : ℝ)) ⬝ᵥ x = x i := by rw [dotProduct_comm, dotProduct_single_one]
  have hsum : ((Pi.single i 1 : ι → ℝ), x i) =
      ((Pi.single i 1 : ι → ℝ), (0 : ℝ)) + x i • ((0 : ι → ℝ), (1 : ℝ)) := by simp
  change 0 = D (Pi.single i 1, Real.dotL x (Pi.single i 1)) at hdir
  rw [Real.dotL_apply, hdot, hsum, map_add, map_smul, smul_eq_mul] at hdir
  apply (eq_div_iff hw).2
  linarith only [hdir]

/-- Any two Marshallian demands coincide under the hypotheses of Roy's identity: their
coordinates are determined by the same price and wealth derivatives. -/
theorem isMarshallianDemand_unique_of_hasFDerivAt {ι : Type*} [Fintype ι]
    {u : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)} {p x y : ι → ℝ} {w : ℝ}
    {D : ((ι → ℝ) × ℝ) →L[ℝ] ℝ}
    (hbdd : ∀ᶠ z : (ι → ℝ) × ℝ in 𝓝 (p, w), BddAbove (u '' budgetSet X z.1 z.2))
    (hx : IsMarshallianDemand u X p w x) (hy : IsMarshallianDemand u X p w y)
    (hd : HasFDerivAt (fun z : (ι → ℝ) × ℝ => indirectUtility u X z.1 z.2) D (p, w))
    (hw : D (0, 1) ≠ 0) : x = y := by
  classical
  funext i
  exact (roys_identity hbdd hx hd hw i).trans (roys_identity hbdd hy hd hw i).symm

end Economics.Consumer

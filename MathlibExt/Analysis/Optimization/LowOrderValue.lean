/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Optimization.LineSearch
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Low order value optimization

Let `f₁, …, fₘ` be finitely many real functions on a set `E`. *Low order value optimization*
(LOVO) maximizes their upper envelope `f(x) = max {f₁(x), …, fₘ(x)}`, or equivalently, after
negation, minimizes their lower envelope `fmin(x) = min {f₁(x), …, fₘ(x)}`. The active indices
at `x` are `Imin(x) = {i | fᵢ(x) = fmin(x)}` (and the maximizing indices for the upper
envelope), and `x` is *critical* if `∇fᵢ(x) = 0` for some active `i`.

This file defines the two envelopes (`lovoMin`, `lovoMax`), their active index sets
(`activeMin`, `activeMax`), critical points (`IsCritical`, `IsMaxCritical`), Clarke's generalized
directional derivative and generalized gradient (`clarkeDirDeriv`, `clarkeGradient`), Clarke
stationarity (`IsClarkeStationary`), and the two-step ascent scheme (`IsTwoStepAscent`): choose
an active index, then strictly improve that function.

## Main results

* `lovoMin_neg`, `activeMin_neg`, `isCritical_neg_iff`: minimizing the lower envelope of the
  `-fᵢ` is maximizing the upper envelope of the `fᵢ`, with the same active indices and the same
  critical points.
* `IsCritical.isClarkeStationary`, `IsMaxCritical.isClarkeStationary`: critical points are Clarke
  stationary points of the envelope.
* `lovoMax_eventuallyEq_of_activeMax_eq`, `contDiffAt_lovoMax_of_activeMax_eq`: where the active
  index is unique and the functions are continuous, the upper envelope agrees near `x` with the
  active function, so it is as smooth there as that function.
* `lovoMax_lt_of_mem_activeMax`, `IsTwoStepAscent.strictMono`: a step that strictly improves an
  active function strictly improves the upper envelope, so the two-step scheme increases it
  strictly.
* `lovoMin_armijo`, `lovoMin_lt_of_armijo`: an Armijo step (`ArmijoCondition`) for an active
  function satisfies the sufficient-decrease test for the lower envelope, and along a descent
  direction it decreases the envelope strictly.

The convergence theorems for Algorithm A1 of the source (Theorems 1 and 2) are not formalized
here.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
sections "Results and Discussion" and "Methods".
Clarke's generalized derivative: F. H. Clarke, *Optimization and Nonsmooth Analysis*, Wiley, New
York, 1983, Section 2.1.
-/

@[expose] public section

namespace MathlibExt.Analysis.Optimization.LowOrderValue

open Filter Topology
open scoped RealInnerProductSpace

section Envelope

variable {ι E : Type*} [Fintype ι] [Nonempty ι]

/-- **Lower envelope.** For finitely many real functions $f_i$ on a set $E$, the lower envelope at
$x$ is $f_{\min}(x) = \min \{f_i(x) \mid i\}$, the objective of the minimization form of low
order value optimization.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Methods". -/
noncomputable def lovoMin (f : ι → E → ℝ) (x : E) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i => f i x

/-- **Upper envelope.** For finitely many real functions $f_i$ on a set $E$, the upper envelope at
$x$ is $f(x) = \max \{f_i(x) \mid i\}$, the objective that low order value optimization
maximizes.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Results and Discussion", subsection "Protein Alignment as a Low Order Value Optimization
Problem". -/
noncomputable def lovoMax (f : ι → E → ℝ) (x : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => f i x

/-- **Active indices of the lower envelope.** The indices $i$ with $f_i(x) = f_{\min}(x)$, the
set $I_{\min}(x)$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Methods". -/
def activeMin (f : ι → E → ℝ) (x : E) : Set ι :=
  {i | f i x = lovoMin f x}

/-- **Active indices of the upper envelope.** The indices $i$ with $f_i(x) = \max_j f_j(x)$; in
protein alignment, the correspondences with the best score at the displacement $x$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Results and Discussion", subsection "Protein Alignment as a Low Order Value Optimization
Problem". -/
def activeMax (f : ι → E → ℝ) (x : E) : Set ι :=
  {i | f i x = lovoMax f x}

/-- **The lower envelope is below every function.** $f_{\min}(x) \le f_i(x)$ for every $i$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Methods". -/
theorem lovoMin_le (f : ι → E → ℝ) (x : E) (i : ι) : lovoMin f x ≤ f i x :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- **The upper envelope is above every function.** $f_i(x) \le \max_j f_j(x)$ for every $i$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Results and Discussion", subsection "Protein Alignment as a Low Order Value Optimization
Problem". -/
theorem le_lovoMax (f : ι → E → ℝ) (x : E) (i : ι) : f i x ≤ lovoMax f x :=
  Finset.le_sup' (fun j => f j x) (Finset.mem_univ i)

/-- **Active indices of the lower envelope minimize.** $i \in I_{\min}(x)$ if and only if
$f_i(x) \le f_j(x)$ for every $j$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Methods". -/
theorem mem_activeMin_iff {f : ι → E → ℝ} {x : E} {i : ι} :
    i ∈ activeMin f x ↔ ∀ j, f i x ≤ f j x := by
  refine ⟨fun h j => h ▸ lovoMin_le f x j, fun h => le_antisymm ?_ (lovoMin_le f x i)⟩
  exact Finset.le_inf' _ _ fun j _ => h j

/-- **Active indices of the upper envelope maximize.** $i$ is active for the upper envelope at $x$
if and only if $f_j(x) \le f_i(x)$ for every $j$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Results and Discussion", subsection "Protein Alignment as a Low Order Value Optimization
Problem". -/
theorem mem_activeMax_iff {f : ι → E → ℝ} {x : E} {i : ι} :
    i ∈ activeMax f x ↔ ∀ j, f j x ≤ f i x := by
  refine ⟨fun h j => h ▸ le_lovoMax f x j, fun h => le_antisymm (le_lovoMax f x i) ?_⟩
  exact Finset.sup'_le _ _ fun j _ => h j

/-- **Some index is active for the lower envelope.** For functions $f_i$ indexed by a nonempty
finite type, $I_{\min}(x)$ is nonempty.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Methods". -/
theorem exists_mem_activeMin (f : ι → E → ℝ) (x : E) : ∃ i, i ∈ activeMin f x := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun j => f j x
  exact ⟨i, hi.symm⟩

/-- **Some index is active for the upper envelope.** For functions $f_i$ indexed by a nonempty
finite type, some $f_i$ attains $\max_j f_j(x)$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Results and Discussion", subsection "Protein Alignment as a Low Order Value Optimization
Problem". -/
theorem exists_mem_activeMax (f : ι → E → ℝ) (x : E) : ∃ i, i ∈ activeMax f x := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun j => f j x
  exact ⟨i, hi.symm⟩

/-- **Minimization form of the upper envelope.** The lower envelope of the functions $-f_i$ is
minus the upper envelope of the functions $f_i$: $\min_i (-f_i(x)) = -\max_i f_i(x)$, so
maximizing the maximum is minimizing the minimum of the negated functions.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Methods". -/
theorem lovoMin_neg (f : ι → E → ℝ) (x : E) :
    lovoMin (fun i y => -f i y) x = -lovoMax f x := by
  obtain ⟨i, hi⟩ := exists_mem_activeMax f x
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun j _ => neg_le_neg (le_lovoMax f x j))
  have h := lovoMin_le (fun i y => -f i y) x i
  rw [show f i x = lovoMax f x from hi] at h
  exact h

/-- **Active indices of the minimization form.** The active indices of the lower envelope of the
functions $-f_i$ are the active indices of the upper envelope of the functions $f_i$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Methods". -/
theorem activeMin_neg (f : ι → E → ℝ) (x : E) :
    activeMin (fun i y => -f i y) x = activeMax f x := by
  ext i
  change -f i x = lovoMin (fun i y => -f i y) x ↔ f i x = lovoMax f x
  rw [lovoMin_neg, neg_inj]

end Envelope

section Smooth

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [TopologicalSpace E]

/-- **Away from ties the upper envelope is the active function.** If $i$ is the only active index
at $x$ and every $f_j$ is continuous at $x$, then $\max_j f_j$ agrees with $f_i$ on a
neighbourhood of $x$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Results and Discussion", subsection "Protein Alignment as a Low Order Value Optimization
Problem". -/
theorem lovoMax_eventuallyEq_of_activeMax_eq {f : ι → E → ℝ} {x : E} {i : ι}
    (hi : activeMax f x = {i}) (hc : ∀ j, ContinuousAt (f j) x) :
    lovoMax f =ᶠ[𝓝 x] f i := by
  have hmem : i ∈ activeMax f x := hi ▸ rfl
  have hlt : ∀ j, j ≠ i → f j x < f i x := by
    intro j hj
    have hnot : j ∉ activeMax f x := by rw [hi]; exact hj
    have hle := le_lovoMax f x j
    rw [← (show f i x = lovoMax f x from hmem)] at hle
    refine lt_of_le_of_ne hle fun heq => hnot ?_
    change f j x = lovoMax f x
    rw [heq]; exact hmem
  have hev : ∀ᶠ y in 𝓝 x, ∀ j, j ≠ i → f j y < f i y := by
    rw [eventually_all]
    intro j
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ h => absurd hj h
    · exact (((hc j).prodMk_nhds (hc i)).eventually
        (isOpen_lt continuous_fst continuous_snd |>.mem_nhds (hlt j hj))).mono
        fun y hy _ => hy
  filter_upwards [hev] with y hy
  refine le_antisymm (Finset.sup'_le _ _ fun j _ => ?_) (le_lovoMax f y i)
  by_cases hj : j = i
  · rw [hj]
  · exact (hy j hj).le

end Smooth

section Critical

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Critical point of the lower envelope.** $x$ is critical when some active $f_i$, with
$i \in I_{\min}(x)$, has derivative $0$ at $x$: $\nabla f_i(x) = 0$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Methods". -/
def IsCritical (f : ι → E → ℝ) (x : E) : Prop :=
  ∃ i ∈ activeMin f x, HasFDerivAt (f i) (0 : E →L[ℝ] ℝ) x

/-- **Critical point of the upper envelope.** $x$ is critical for maximizing $\max_i f_i$ when some
active $f_i$, with $f_i(x) = \max_j f_j(x)$, has derivative $0$ at $x$. By
`isCritical_neg_iff` these are the critical points of the minimization form for the $-f_i$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Methods". -/
def IsMaxCritical (f : ι → E → ℝ) (x : E) : Prop :=
  ∃ i ∈ activeMax f x, HasFDerivAt (f i) (0 : E →L[ℝ] ℝ) x

/-- **Critical points of the two forms agree.** $x$ is critical for minimizing the lower envelope
of the functions $-f_i$ if and only if it is critical for maximizing the upper envelope of the
functions $f_i$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Methods". -/
theorem isCritical_neg_iff {f : ι → E → ℝ} {x : E} :
    IsCritical (fun i y => -f i y) x ↔ IsMaxCritical f x := by
  simp only [IsCritical, IsMaxCritical, activeMin_neg]
  refine exists_congr fun i => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · simpa using h.fun_neg
  · simpa using h.fun_neg

/-- **Clarke generalized directional derivative.** For $F : E \to \mathbb{R}$, a point $x$ and a
direction $v$, $F^\circ(x; v) = \limsup (F(y + t v) - F(y)) / t$ as $y \to x$ and $t \to 0^+$,
taken in the extended reals.

Source: F. H. Clarke, *Optimization and Nonsmooth Analysis*, Wiley, New York, 1983, Section 2.1. -/
noncomputable def clarkeDirDeriv (F : E → ℝ) (x v : E) : EReal :=
  limsup (fun p : E × ℝ => (((F (p.1 + p.2 • v) - F p.1) / p.2 : ℝ) : EReal))
    (𝓝 x ×ˢ 𝓝[>] 0)

/-- **Clarke generalized gradient.** The continuous linear functionals $\xi$ on $E$ with
$\xi(v) \le F^\circ(x; v)$ for every direction $v$.

Source: F. H. Clarke, *Optimization and Nonsmooth Analysis*, Wiley, New York, 1983, Section 2.1. -/
def clarkeGradient (F : E → ℝ) (x : E) : Set (E →L[ℝ] ℝ) :=
  {ξ | ∀ v, ((ξ v : ℝ) : EReal) ≤ clarkeDirDeriv F x v}

/-- **Clarke stationary point.** $0$ belongs to the Clarke generalized gradient of $F$ at $x$.

Source: F. H. Clarke, *Optimization and Nonsmooth Analysis*, Wiley, New York, 1983, Section 2.1. -/
def IsClarkeStationary (F : E → ℝ) (x : E) : Prop :=
  (0 : E →L[ℝ] ℝ) ∈ clarkeGradient F x

/-- **Clarke stationarity through directional derivatives.** $x$ is a Clarke stationary point of
$F$ if and only if $F^\circ(x; v) \ge 0$ for every direction $v$.

Source: F. H. Clarke, *Optimization and Nonsmooth Analysis*, Wiley, New York, 1983, Section 2.1. -/
theorem isClarkeStationary_iff {F : E → ℝ} {x : E} :
    IsClarkeStationary F x ↔ ∀ v, 0 ≤ clarkeDirDeriv F x v := by
  simp [IsClarkeStationary, clarkeGradient]

/-- A lower bound for the Clarke derivative along a curve `t ↦ (y t, t)` with `y t → x`: if
`g t ≤ (F (y t + t v) - F (y t)) / t` for `t > 0` and `g t → 0`, then `F°(x; v) ≥ 0`. -/
private theorem le_clarkeDirDeriv {F : E → ℝ} {x v : E} {y : ℝ → E}
    (hy : Tendsto y (𝓝[>] 0) (𝓝 x)) {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] 0) (𝓝 0))
    (hle : ∀ t > 0, g t ≤ (F (y t + t • v) - F (y t)) / t) :
    0 ≤ clarkeDirDeriv F x v := by
  have hφ : Tendsto (fun t : ℝ => (y t, t)) (𝓝[>] 0) (𝓝 x ×ˢ 𝓝[>] 0) :=
    hy.prodMk tendsto_id
  have h0 : limsup (fun t => ((g t : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) = 0 := by
    have := (EReal.tendsto_coe.2 hg).limsup_eq
    simpa using this
  calc (0 : EReal) = limsup (fun t => ((g t : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) := h0.symm
    _ ≤ limsup (fun t => (((F (y t + t • v) - F (y t)) / t : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) := by
        refine limsup_le_limsup ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact EReal.coe_le_coe_iff.2 (hle t ht)
    _ ≤ clarkeDirDeriv F x v := by
        unfold clarkeDirDeriv
        have := limsup_le_limsup_of_le (u := fun p : E × ℝ =>
          (((F (p.1 + p.2 • v) - F p.1) / p.2 : ℝ) : EReal)) hφ
        simpa [limsup, Filter.map_map, Function.comp_def] using this

/-- **Critical points are Clarke stationary.** Let $f_i : E \to \mathbb{R}$ be finitely many
functions, at least one, on a real normed space $E$; write $f_{\min}(x) = \min_i f_i(x)$ for their
lower envelope and $I_{\min}(x)$ for the set of indices $i$ that attain it, $f_i(x) = f_{\min}(x)$.
If some active $f_i$, with $i \in I_{\min}(x)$, has derivative $0$ at $x$, then $x$ is a Clarke
stationary point of $f_{\min}$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Methods". -/
theorem IsCritical.isClarkeStationary {f : ι → E → ℝ} {x : E} (h : IsCritical f x) :
    IsClarkeStationary (lovoMin f) x := by
  obtain ⟨i, hi, hd⟩ := h
  refine isClarkeStationary_iff.2 fun v => ?_
  have hs := (hd.hasLineDerivAt (-v)).tendsto_slope_zero_right
  change Tendsto _ _ (𝓝 0) at hs
  have hg : Tendsto (fun t : ℝ => (f i x - f i (x - t • v)) / t) (𝓝[>] 0) (𝓝 0) := by
    refine (neg_zero (G := ℝ) ▸ hs.neg).congr fun t => ?_
    simp only [smul_neg, ← sub_eq_add_neg, smul_eq_mul, div_eq_inv_mul]
    ring
  have hy : Tendsto (fun t : ℝ => x - t • v) (𝓝 0) (𝓝 x) := by
    have h0 : Tendsto (fun t : ℝ => x - t • v) (𝓝 0) (𝓝 (x - (0 : ℝ) • v)) :=
      tendsto_const_nhds.sub (tendsto_id.smul_const v)
    rwa [zero_smul, sub_zero] at h0
  refine le_clarkeDirDeriv (hy.mono_left nhdsWithin_le_nhds) hg fun t ht => ?_
  have h1 : f i x = lovoMin f x := hi
  have h2 := lovoMin_le f (x - t • v) i
  rw [sub_add_cancel]
  exact div_le_div_of_nonneg_right (by linarith) ht.le

/-- **Critical points of the upper envelope are Clarke stationary.** Let $f_i : E \to \mathbb{R}$
be finitely many functions, at least one, on a real normed space $E$. If some active $f_i$, with
$f_i(x) = \max_j f_j(x)$, has derivative $0$ at $x$, then $x$ is a Clarke stationary point of
$\max_j f_j$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Methods". -/
theorem IsMaxCritical.isClarkeStationary {f : ι → E → ℝ} {x : E} (h : IsMaxCritical f x) :
    IsClarkeStationary (lovoMax f) x := by
  obtain ⟨i, hi, hd⟩ := h
  refine isClarkeStationary_iff.2 fun v => ?_
  have hs := (hd.hasLineDerivAt v).tendsto_slope_zero_right
  change Tendsto _ _ (𝓝 0) at hs
  have hg : Tendsto (fun t : ℝ => (f i (x + t • v) - f i x) / t) (𝓝[>] 0) (𝓝 0) :=
    hs.congr fun t => by rw [smul_eq_mul, div_eq_inv_mul]
  refine le_clarkeDirDeriv (y := fun _ => x) tendsto_const_nhds hg fun t ht => ?_
  have h1 : f i x = lovoMax f x := hi
  have h2 := le_lovoMax f (x + t • v) i
  exact div_le_div_of_nonneg_right (by linarith) ht.le

/-- **Away from ties the upper envelope is smooth.** If $i$ is the only active index at $x$, every
$f_j$ is continuous at $x$ and $f_i$ is $C^n$ at $x$, then $\max_j f_j$ is $C^n$ at $x$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Results and Discussion", subsection "Protein Alignment as a Low Order Value Optimization
Problem". -/
theorem contDiffAt_lovoMax_of_activeMax_eq {f : ι → E → ℝ} {x : E} {i : ι}
    {n : WithTop ℕ∞} (hi : activeMax f x = {i}) (hc : ∀ j, ContinuousAt (f j) x)
    (hd : ContDiffAt ℝ n (f i) x) : ContDiffAt ℝ n (lovoMax f) x :=
  hd.congr_of_eventuallyEq (lovoMax_eventuallyEq_of_activeMax_eq hi hc)

end Critical

section Ascent

variable {ι E : Type*} [Fintype ι] [Nonempty ι]

/-- **Improving an active function does not decrease the upper envelope.** If $\nu$ is active at
$x$ and $f_\nu(x) \le f_\nu(y)$, then $\max_i f_i(x) \le \max_i f_i(y)$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Results and Discussion", subsection "Convergent LOVO algorithms for protein alignment" and
Figure 1(c). -/
theorem lovoMax_le_of_mem_activeMax {f : ι → E → ℝ} {x y : E} {ν : ι}
    (hν : ν ∈ activeMax f x) (h : f ν x ≤ f ν y) : lovoMax f x ≤ lovoMax f y := by
  have : f ν x = lovoMax f x := hν
  linarith [le_lovoMax f y ν]

/-- **Strictly improving an active function strictly improves the upper envelope.** If $\nu$ is
active at $x$ and $f_\nu(x) < f_\nu(y)$, then $\max_i f_i(x) < \max_i f_i(y)$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Results and Discussion", subsection "Convergent LOVO algorithms for protein alignment" and
Figure 1(c). -/
theorem lovoMax_lt_of_mem_activeMax {f : ι → E → ℝ} {x y : E} {ν : ι}
    (hν : ν ∈ activeMax f x) (h : f ν x < f ν y) : lovoMax f x < lovoMax f y := by
  have : f ν x = lovoMax f x := hν
  linarith [le_lovoMax f y ν]

/-- **Strictly decreasing an active function strictly decreases the lower envelope.** If
$\nu \in I_{\min}(x)$ and $f_\nu(y) < f_\nu(x)$, then $f_{\min}(y) < f_{\min}(x)$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Methods". -/
theorem lovoMin_lt_of_mem_activeMin {f : ι → E → ℝ} {x y : E} {ν : ι}
    (hν : ν ∈ activeMin f x) (h : f ν y < f ν x) : lovoMin f y < lovoMin f x := by
  have : f ν x = lovoMin f x := hν
  linarith [lovoMin_le f y ν]

/-- **Two-step ascent.** Iterates $x_k$ with indices $\nu_k$ such that, for every $k$, (A)
$\nu_k$ is active for the upper envelope at $x_k$, and (B) the step to $x_{k+1}$ strictly
improves $f_{\nu_k}$: $f_{\nu_k}(x_k) < f_{\nu_k}(x_{k+1})$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Results and Discussion", subsection "Convergent LOVO algorithms for protein alignment" and
Figure 1(c). -/
def IsTwoStepAscent (f : ι → E → ℝ) (x : ℕ → E) (ν : ℕ → ι) : Prop :=
  ∀ k, ν k ∈ activeMax f (x k) ∧ f (ν k) (x k) < f (ν k) (x (k + 1))

/-- **The two-step scheme strictly increases the objective.** Along a two-step ascent the upper
envelope $k \mapsto \max_i f_i(x_k)$ is strictly increasing.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Results and Discussion", subsection "Convergent LOVO algorithms for protein alignment" and
Figure 1(c). -/
theorem IsTwoStepAscent.strictMono {f : ι → E → ℝ} {x : ℕ → E} {ν : ℕ → ι}
    (h : IsTwoStepAscent f x ν) : StrictMono fun k => lovoMax f (x k) :=
  strictMono_nat_of_lt_succ fun k => lovoMax_lt_of_mem_activeMax (h k).1 (h k).2

end Ascent

section Armijo

open MathlibExt.Analysis.Optimization.LineSearch

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

/-- **Armijo steps for an active function satisfy the sufficient-decrease test for the envelope.**
If $\nu \in I_{\min}(x)$ and the step $\alpha$ along $d$ satisfies the Armijo condition with
constant $\delta$ for $f_\nu$, then
$f_{\min}(x + \alpha d) \le f_{\min}(x) + \delta \alpha \langle \nabla f_\nu(x), d \rangle$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Methods", proof of Theorem 1, inequality (8). -/
theorem lovoMin_armijo {f : ι → E → ℝ} {x d : E} {ν : ι} {δ α : ℝ}
    (hν : ν ∈ activeMin f x) (h : ArmijoCondition (f ν) δ x d α) :
    lovoMin f (x + α • d) ≤ lovoMin f x + δ * α * ⟪gradient (f ν) x, d⟫ := by
  have : f ν x = lovoMin f x := hν
  have hA : f ν (x + α • d) ≤ f ν x + δ * α * ⟪gradient (f ν) x, d⟫ := h
  linarith [lovoMin_le f (x + α • d) ν]

/-- **Armijo steps along descent directions decrease the envelope.** If $\nu \in I_{\min}(x)$,
$\delta > 0$, $\alpha > 0$, $\langle \nabla f_\nu(x), d \rangle < 0$ and the step $\alpha$
along $d$ satisfies the Armijo condition with constant $\delta$ for $f_\nu$, then
$f_{\min}(x + \alpha d) < f_{\min}(x)$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Methods", proof of Theorem 1, inequality (8). -/
theorem lovoMin_lt_of_armijo {f : ι → E → ℝ} {x d : E} {ν : ι} {δ α : ℝ}
    (hν : ν ∈ activeMin f x) (h : ArmijoCondition (f ν) δ x d α) (hδ : 0 < δ) (hα : 0 < α)
    (hd : ⟪gradient (f ν) x, d⟫ < 0) : lovoMin f (x + α • d) < lovoMin f x := by
  have h1 := lovoMin_armijo hν h
  have h2 : δ * α * ⟪gradient (f ν) x, d⟫ < 0 := mul_neg_of_pos_of_neg (mul_pos hδ hα) hd
  linarith

end Armijo

end MathlibExt.Analysis.Optimization.LowOrderValue

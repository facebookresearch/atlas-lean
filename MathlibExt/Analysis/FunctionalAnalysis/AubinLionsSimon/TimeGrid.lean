/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FunctionalAnalysis.AubinLionsSimon.CellAverages
public import MathlibExt.Analysis.FunctionalAnalysis.AubinLionsSimon.TimeDerivative

/-!
# Approximation by time-grid averages
-/

@[expose] public section

namespace AubinLionsSimon

section

open Set MeasureTheory Filter
open scoped Function

/-- **Width of the uniform time grid.** For $T \in \mathbb{R}$ and $n \in \mathbb{N}$, the number
$T/(n+1)$. For $T>0$ this is the width of each of the $n+1$ cells of the uniform grid of
$(0,T]$. For $T=0$ it is zero, and for $T<0$ it is negative.

Derived here.
-/
noncomputable def timeGridWidth (T : ℝ) (n : ℕ) : ℝ := T / (n + 1 : ℕ)

/-- **Points of the uniform time grid.** For $T \in \mathbb{R}$ and $n, j \in \mathbb{N}$, the
number $jT/(n+1)$.

Derived here.
-/
noncomputable def timeGridPoint (T : ℝ) (n j : ℕ) : ℝ := j * timeGridWidth T n

/-- **Cells of the uniform time grid.** For $T \in \mathbb{R}$, $n \in \mathbb{N}$ and $j \in \{0,
\dots, n\}$, the half-open interval $(jT/(n+1), (j+1)T/(n+1)]$, interpreted as the empty
set when $T\le0$.

Derived here.
-/
noncomputable def timeGridCell (T : ℝ) (n : ℕ) (j : Fin (n + 1)) : Set ℝ :=
  Ioc (timeGridPoint T n j) (timeGridPoint T n (j + 1 : ℕ))

theorem timeGridWidth_pos {T : ℝ} (hT : 0 < T) (n : ℕ) : 0 < timeGridWidth T n :=
  div_pos hT (by positivity)

theorem timeGridPoint_mono {T : ℝ} (hT : 0 < T) (n : ℕ) :
    Monotone (timeGridPoint T n) := by
  intro j k h
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (timeGridWidth_pos hT n).le

theorem timeGridPoint_zero (T : ℝ) (n : ℕ) : timeGridPoint T n 0 = 0 := by
  simp [timeGridPoint]

theorem timeGridPoint_last (T : ℝ) (n : ℕ) : timeGridPoint T n (n + 1) = T := by
  unfold timeGridPoint timeGridWidth
  rw [mul_div_cancel₀]
  positivity

theorem timeGridPoint_succ_sub (T : ℝ) (n j : ℕ) :
    timeGridPoint T n (j + 1) - timeGridPoint T n j = timeGridWidth T n := by
  simp only [timeGridPoint, Nat.cast_add, Nat.cast_one]
  ring

theorem timeGridPoint_left_nonneg {T : ℝ} (hT : 0 < T) (n : ℕ) (j : Fin (n + 1)) :
    0 ≤ timeGridPoint T n j := by
  rw [← timeGridPoint_zero T n]
  exact timeGridPoint_mono hT n (Nat.zero_le _)

theorem timeGridPoint_right_le {T : ℝ} (hT : 0 < T) (n : ℕ) (j : Fin (n + 1)) :
    timeGridPoint T n (j + 1 : ℕ) ≤ T := by
  exact (timeGridPoint_mono hT n (Nat.succ_le_of_lt j.isLt)).trans_eq (timeGridPoint_last T n)

theorem measurableSet_timeGridCell (T : ℝ) (n : ℕ) (j : Fin (n + 1)) :
    MeasurableSet (timeGridCell T n j) := measurableSet_Ioc

theorem pairwise_disjoint_timeGridCell {T : ℝ} (hT : 0 < T) (n : ℕ) :
    Pairwise (Disjoint on timeGridCell T n) := by
  intro j k hjk
  rw [Function.onFun, Set.disjoint_left]
  intro t ht ht'
  have hne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact ht'.1.not_ge (ht.2.trans (timeGridPoint_mono hT n (Nat.succ_le_of_lt h)))
  · exact ht.1.not_ge (ht'.2.trans (timeGridPoint_mono hT n (Nat.succ_le_of_lt h)))

private theorem exists_Ioc_of_mem_Ioc {a : ℕ → ℝ} (ha : Monotone a) {t : ℝ} :
    ∀ N : ℕ, t ∈ Ioc (a 0) (a N) → ∃ j < N, t ∈ Ioc (a j) (a (j + 1))
  | 0, ht => (ht.1.not_ge ht.2).elim
  | N + 1, ht => by
    by_cases h : t ≤ a N
    · obtain ⟨j, hj, hjt⟩ := exists_Ioc_of_mem_Ioc ha N ⟨ht.1, h⟩
      exact ⟨j, Nat.lt_succ_of_lt hj, hjt⟩
    · exact ⟨N, Nat.lt_succ_self N, lt_of_not_ge h, ht.2⟩

theorem iUnion_timeGridCell {T : ℝ} (hT : 0 < T) (n : ℕ) :
    (⋃ j, timeGridCell T n j) = Ioc 0 T := by
  apply subset_antisymm
  · refine iUnion_subset fun j => Ioc_subset_Ioc (timeGridPoint_left_nonneg hT n j)
      (timeGridPoint_right_le hT n j)
  · intro t ht
    have ht' : t ∈ Ioc (timeGridPoint T n 0) (timeGridPoint T n (n + 1)) := by
      rwa [timeGridPoint_zero, timeGridPoint_last]
    obtain ⟨j, hj, hjt⟩ := exists_Ioc_of_mem_Ioc (timeGridPoint_mono hT n) (n + 1) ht'
    exact mem_iUnion.mpr ⟨⟨j, hj⟩, hjt⟩

theorem restrict_timeGridCell {T : ℝ} (hT : 0 < T) (n : ℕ) (j : Fin (n + 1)) :
    (volume.restrict (Ioo 0 T)).restrict (timeGridCell T n j) =
      volume.restrict (timeGridCell T n j) := by
  rw [restrict_Ioo_eq_restrict_Ioc]
  apply Measure.restrict_restrict_of_subset
  exact Ioc_subset_Ioc (timeGridPoint_left_nonneg hT n j) (timeGridPoint_right_le hT n j)

theorem real_measure_timeGridCell {T : ℝ} (hT : 0 < T) (n : ℕ) (j : Fin (n + 1)) :
    ((volume.restrict (Ioo 0 T)).restrict (timeGridCell T n j)).real univ =
      timeGridWidth T n := by
  rw [restrict_timeGridCell hT]
  simp [measureReal_def, timeGridCell, Real.volume_Ioc, timeGridPoint_succ_sub,
    (timeGridWidth_pos hT n).le]

end

section

open Set MeasureTheory Filter
open scoped Function ENNReal

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [NormedSpace ℝ Y] [CompleteSpace Y] in
/-- **Oscillation on a grid cell.**
Let $T>0$, $n\in\mathbb N$, $j\in\{0,\dots,n\}$, $Y$ an additive normed group, and
$g,v:\mathbb R\to Y$ with $v$ integrable on $(0,T)$. If $\Vert
g(t)-g(s)\Vert\le\int_{(s,t)}\Vert v(r)\Vert\,dr$ for $0\le s\le t\le T$, then for any $s,t$
in the closed $j$th grid cell, $\Vert g(t)-g(s)\Vert\le\int_{C_j\cap(0,T)}\Vert
v(r)\Vert\,dr$, where $C_j=(jT/(n+1),(j+1)T/(n+1)]$.

Derived here.
-/
theorem norm_timeGrid_oscillation_le {T : ℝ} (hT : 0 < T) {v : ℝ → Y}
    (hv : Integrable v (volume.restrict (Ioo 0 T))) {g : ℝ → Y}
    (h : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ‖g t - g s‖ ≤ ∫ r in Ioo s t, ‖v r‖)
    {n : ℕ} {j : Fin (n + 1)}
    {s t : ℝ} (hs : s ∈ Icc (timeGridPoint T n j) (timeGridPoint T n (j + 1 : ℕ)))
    (ht : t ∈ Icc (timeGridPoint T n j) (timeGridPoint T n (j + 1 : ℕ))) :
    ‖g t - g s‖ ≤ ∫ r in timeGridCell T n j, ‖v r‖ ∂volume.restrict (Ioo 0 T) := by
  rw [restrict_timeGridCell hT]
  have him : IntegrableOn (fun r => ‖v r‖) (timeGridCell T n j) volume := by
    change Integrable (fun r => ‖v r‖) (volume.restrict (timeGridCell T n j))
    rw [← restrict_timeGridCell hT]
    exact hv.norm.restrict
  have hlocal (s t : ℝ) (hs : timeGridPoint T n j ≤ s)
      (ht : t ≤ timeGridPoint T n (j + 1 : ℕ)) :
      (∫ r in Ioo s t, ‖v r‖) ≤ ∫ r in timeGridCell T n j, ‖v r‖ := by
    exact setIntegral_mono_set him (ae_of_all _ fun _ => norm_nonneg _)
      (ae_of_all _ fun _ hr => Ioo_subset_Ioc_self (Ioo_subset_Ioo hs ht hr))
  rcases le_total s t with hst | hts
  · exact (h s t ((timeGridPoint_left_nonneg hT n j).trans hs.1) hst
      (ht.2.trans (timeGridPoint_right_le hT n j))).trans (hlocal s t hs.1 ht.2)
  · rw [norm_sub_rev]
    exact (h t s ((timeGridPoint_left_nonneg hT n j).trans ht.1) hts
      (hs.2.trans (timeGridPoint_right_le hT n j))).trans (hlocal t s ht.1 hs.2)

/-- **Distance to the cell mean is bounded by the variation.**
Let $T>0$, $n\in\mathbb N$, $j\in\{0,\dots,n\}$, and $i:X\to Y$ a continuous linear map
between real normed spaces, both complete. Let $f:\mathbb R\to X$ and $v:\mathbb R\to Y$ be
integrable on $(0,T)$. Suppose $g=i\circ f$ almost everywhere on $(0,T)$ and $\Vert
g(t)-g(s)\Vert\le\int_{(s,t)}\Vert v(r)\Vert\,dr$ for $0\le s\le t\le T$. For almost every $t$
in $C_j\cap(0,T)$, $\Vert i(f(t))-i(\operatorname{mean}_{C_j\cap(0,T)}
f)\Vert\le\int_{C_j\cap(0,T)}\Vert v(r)\Vert\,dr$, where $C_j=(jT/(n+1),(j+1)T/(n+1)]$.

Derived here.
-/
theorem ae_norm_sub_cellMean_le_variation {T : ℝ} (hT : 0 < T)
    (i : X →L[ℝ] Y) {f : ℝ → X} (hf : Integrable f (volume.restrict (Ioo 0 T)))
    {v : ℝ → Y} (hv : Integrable v (volume.restrict (Ioo 0 T)))
    {g : ℝ → Y} (hg : ∀ᵐ t ∂volume.restrict (Ioo 0 T), i (f t) = g t)
    (h : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ‖g t - g s‖ ≤ ∫ r in Ioo s t, ‖v r‖)
    (n : ℕ) (j : Fin (n + 1)) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)).restrict (timeGridCell T n j),
      ‖i (f t) - i (cellMean ((volume.restrict (Ioo 0 T)).restrict (timeGridCell T n j)) f)‖ ≤
        ∫ r in timeGridCell T n j, ‖v r‖ ∂volume.restrict (Ioo 0 T) := by
  let ν := (volume.restrict (Ioo 0 T)).restrict (timeGridCell T n j)
  let : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp [Real.volume_Ioo]⟩
  let : IsFiniteMeasure ν := isFiniteMeasureRestrict _ _
  have hν : 0 < ν.real univ := by rw [real_measure_timeGridCell hT]; exact timeGridWidth_pos hT n
  have hae : ∀ᵐ t ∂ν, i (f t) = g t := ae_restrict_of_ae hg
  have hmem : ∀ᵐ t ∂ν, t ∈ timeGridCell T n j := ae_restrict_mem (measurableSet_timeGridCell T n j)
  filter_upwards [hae, hmem] with t ht htC
  rw [map_cellMean hf.restrict i, ht]
  apply norm_sub_cellMean_le hν (i.integrable_comp hf.restrict)
  filter_upwards [hae, hmem] with s hs hsC
  rw [hs]
  exact norm_timeGrid_oscillation_le hT hv h (Ioc_subset_Icc_self hsC) (Ioc_subset_Icc_self htC)

end

section

open Set MeasureTheory Filter
open scoped ENNReal ContDiff

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μT" => volume.restrict (Ioo 0 T)

/-- **Grid average of a trajectory.** For $T\in\mathbb R$, $n\in\mathbb N$, $0\le p\le\infty$,
a real normed space $X$ and $u\in L^p((0,T);X)$, the $L^p$ class of the sum of the indicator
functions of the cells $C_j=(jT/(n+1),(j+1)T/(n+1)]$ multiplied by the means of $u$ with
respect to Lebesgue measure restricted to $C_j\cap(0,T)$. The means use the conventions of
the mean above (zero for zero mass or when the integral is zero by convention). For $T\le0$ all
cells are empty and the class is zero. For $T>0$ the sum equals the corresponding mean
on each cell almost everywhere on $(0,T)$.

Derived here.
-/
noncomputable def gridAverage (n : ℕ) (u : Lp X p μT) : Lp X p μT :=
  let : IsFiniteMeasure μT := ⟨by simp [Real.volume_Ioo]⟩
  cellStep (measurableSet_timeGridCell T n)
    (fun j => cellMean ((μT).restrict (timeGridCell T n j)) u)

theorem ae_mem_timeGrid (hT : 0 < T) (n : ℕ) : ∀ᵐ t ∂μT, t ∈ ⋃ j, timeGridCell T n j := by
  rw [iUnion_timeGridCell hT]
  exact (ae_restrict_mem measurableSet_Ioo).mono fun _ ht => Ioo_subset_Ioc_self ht

omit [CompleteSpace X] in
/-- **Grid averaging does not increase the norm.**
Let $T>0$, $1\le p<\infty$, $n\in\mathbb N$, $X$ a real normed space, and $u\in L^p((0,T);X)$.
Then $\Vert A_nu\Vert_{L^p}\le\Vert u\Vert_{L^p}$, where $A_n$ averages on the $n+1$ uniform
time cells.

Derived here.
-/
theorem norm_gridAverage_le (hT : 0 < T) (hp : p ≠ ⊤) (n : ℕ) (u : Lp X p μT) :
    ‖gridAverage n u‖ ≤ ‖u‖ := by
  let : IsFiniteMeasure μT := ⟨by simp [Real.volume_Ioo]⟩
  exact norm_cellStep_cellMean_le hp (measurableSet_timeGridCell T n)
    (pairwise_disjoint_timeGridCell hT n) (ae_mem_timeGrid hT n)
    (fun j => (real_measure_timeGridCell hT n j).symm ▸ timeGridWidth_pos hT n) u

omit [CompleteSpace Y] in
/-- **Compactness of grid averages under a compact map.**
Let $T>0$, $1\le p\le\infty$, $n\in\mathbb N$ and $i:X\to Y$ a compact continuous linear map
of real normed spaces, with $X$ complete. For bounded $F\subset L^p((0,T);X)$, the set
$\{i\circ A_nu:u\in F\}$ has compact closure in $L^p((0,T);Y)$, where $A_n$ averages on the
$n+1$ uniform time cells.

Derived here.
-/
theorem isCompact_closure_compLp_gridAverage (hT : 0 < T) (n : ℕ)
    (i : X →L[ℝ] Y) (hi : IsCompactOperator (i : X → Y))
    {F : Set (Lp X p μT)} (hF : Bornology.IsBounded F) :
    IsCompact (closure ((fun u : Lp X p μT => i.compLp (gridAverage n u)) '' F)) := by
  let : IsFiniteMeasure μT := ⟨by simp [Real.volume_Ioo]⟩
  let m (u : Lp X p μT) (j : Fin (n + 1)) := cellMean ((μT).restrict (timeGridCell T n j)) u
  have he (u : Lp X p μT) : i.compLp (gridAverage n u) =
      cellStep (measurableSet_timeGridCell T n) (fun j => i (m u j)) := by
    apply Lp.ext
    filter_upwards [ae_mem_timeGrid hT n, i.coeFn_compLp (gridAverage n u),
      ae_cellStep_eq (μ := μT) (p := p) (measurableSet_timeGridCell T n)
        (pairwise_disjoint_timeGridCell hT n) (m u),
      ae_cellStep_eq (μ := μT) (p := p) (measurableSet_timeGridCell T n)
        (pairwise_disjoint_timeGridCell hT n) (fun j => i (m u j))] with t ht hi' hs hs'
    obtain ⟨j, hj⟩ := mem_iUnion.mp ht
    exact (hi'.trans (congrArg i (hs j hj))).trans (hs' j hj).symm
  simpa only [he] using
    isCompact_closure_cellAverages (measurableSet_timeGridCell T n) i hi hF

/-- **Error of grid averaging under a weak time derivative.**
Let $T>0$, $1\le p<\infty$, $n\in\mathbb N$, $i:X\to Y$ a continuous linear map of real Banach
spaces and $u\in L^p((0,T);X)$. If $v$ is integrable on $(0,T)$ and
$\int_{(0,T)}\varphi'(i\circ u)=-\int_{(0,T)}\varphi v$ for all smooth compactly supported
$\varphi$ vanishing outside $(0,T)$, then $\Vert
i\circ(u-A_nu)\Vert_{L^p}\le(T/(n+1))^{1/p}\int_{(0,T)}\Vert v(t)\Vert\,dt$, where $A_n$
averages on the uniform grid.

Derived here.
-/
theorem norm_compLp_sub_gridAverage_le (hT : 0 < T) (hp : p ≠ ⊤) (n : ℕ)
    (i : X →L[ℝ] Y) (u : Lp X p μT) {v : ℝ → Y} (hv : Integrable v μT)
    (hw : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Function.support φ ⊆ Ioo 0 T →
      (∫ t, deriv φ t • i (u t) ∂μT) = -(∫ t, φ t • v t ∂μT)) :
    ‖i.compLp (u - gridAverage n u)‖ ≤
      (timeGridWidth T n) ^ (1 / p.toReal) * ∫ t, ‖v t‖ ∂μT := by
  let : IsFiniteMeasure μT := ⟨by simp [Real.volume_Ioo]⟩
  let w : Lp X p μT := gridAverage n u
  have hu : Integrable u μT := (Lp.memLp u).integrable Fact.out
  obtain ⟨g, hg, hgmod⟩ :=
    exists_continuous_of_weak_time_derivative hT (i.integrable_comp hu) hv hw
  refine norm_Lp_le_of_cellwise_integral hp (measurableSet_timeGridCell T n)
    (pairwise_disjoint_timeGridCell hT n) (ae_mem_timeGrid hT n) (timeGridWidth_pos hT n).le
    (fun j => (real_measure_timeGridCell hT n j).le) hv.norm
    (ae_of_all _ fun t => norm_nonneg (v t)) (i.compLp (u - w)) ?_
  intro j
  have he := ae_norm_sub_cellMean_le_variation hT i hu hv hg hgmod n j
  have h' := ae_cellStep_eq (μ := μT) (p := p) (measurableSet_timeGridCell T n)
    (pairwise_disjoint_timeGridCell hT n) (fun j => cellMean ((μT).restrict (timeGridCell T n j)) u)
  filter_upwards [he, ae_restrict_of_ae h', ae_restrict_of_ae (i.coeFn_compLp (u - w)),
    ae_restrict_of_ae (Lp.coeFn_sub u w), ae_restrict_mem (measurableSet_timeGridCell T n j)]
    with t ht hc hi' hs hj
  rw [hi', hs]
  change ‖i (u t - w t)‖ ≤ _
  have hc' : w t = cellMean ((μT).restrict (timeGridCell T n j)) u := hc j hj
  rw [map_sub, hc']
  exact ht

end

end AubinLionsSimon

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.LinearMultistep
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Ring

/-!
# Convergence of linear multistep methods

Convergence concerns the ordinary scalar multistep trace on a finite interval. The positive mesh
size tends to zero while the observation point stays fixed. All the starting samples may vary
with the mesh size.

## References

* Endre Süli, *Numerical Solution of Ordinary Differential Equations*,
  <https://people.maths.ox.ac.uk/suli/nsodes.pdf>,
  2 March 2022, §3, equation (37); §3.4, Definition 7, equation (51) and the following paragraph,
  pp. 29–30. We use fields globally Lipschitz in the state on the time interval so that the
  scalar implicit update is well-posed for sufficiently small steps.
-/

@[expose] public section

namespace MathlibExt.Analysis.Numerical.LinearMultistepData

open Filter Set
open scoped Topology NNReal

/-- **Unique scalar implicit update.** For real $a,b,h$ with $h>0$, let $g : ℝ → ℝ$ be
$L$-Lipschitz, where $L≥0$. If $h|b|L<|a|$, then for every $A,B∈ℝ$ there is a unique
$z∈ℝ$ satisfying $az=h(B+b g(z))-A$.

Source: Endre Süli, *Numerical Solution of Ordinary Differential Equations*, 2 March 2022, §3.8,
p. 48, states this for the step equation of an implicit multistep method, with $L$ the Lipschitz
constant of Picard's theorem (on a rectangle) and without proof. The hypothesis that $g$ is
Lipschitz on all of $ℝ$, and the proof, are derived here. -/
theorem existsUnique_implicit_step {a b h : ℝ} {L : ℝ≥0} {g : ℝ → ℝ}
    (hh : 0 < h) (hg : LipschitzWith L g) (hsmall : h * |b| * L < |a|)
    (A B : ℝ) : ∃! z : ℝ, a * z = h * (B + b * g z) - A := by
  have ha : a ≠ 0 := abs_pos.mp ((by positivity : 0 ≤ h * |b| * (L : ℝ)).trans_lt hsmall)
  let F (z : ℝ) := (h * (B + b * g z) - A) / a
  let K : ℝ≥0 := ⟨h * |b| * L / |a|, by positivity⟩
  have hc : ContractingWith K F := by
    refine ⟨show (K : ℝ) < 1 from (div_lt_one (abs_pos.mpr ha)).mpr hsmall, ?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro u v
    have he : F u - F v = h * b * (g u - g v) / a := by dsimp [F]; ring
    simp only [Real.dist_eq, he, abs_div, abs_mul, abs_of_pos hh]
    calc
      h * |b| * |g u - g v| / |a| ≤ h * |b| * (L * |u - v|) / |a| := by
        gcongr
        simpa only [Real.dist_eq] using hg.dist_le_mul u v
      _ = (K : ℝ) * |u - v| := by
        change _ = (h * |b| * L / |a|) * |u - v|
        ring
  have hiff (z : ℝ) : Function.IsFixedPt F z ↔ a * z = h * (B + b * g z) - A := by
    change (_ / a = z) ↔ _
    rw [div_eq_iff ha, mul_comm z a, eq_comm]
  exact ⟨_, (hiff _).mp hc.fixedPoint_isFixedPt, fun z hz ↦ hc.fixedPoint_unique ((hiff z).mpr hz)⟩

/-- **Convergence of a scalar multistep method.** For every $x₀≤X$ and $y₀∈ℝ$, let $I=[x₀,X]$.
Let $f$ be continuous on $I×ℝ$ and $f(t,·)$ be $L$-Lipschitz for all $t∈I$ for some common
$L≥0$. Let $y(x₀)=y₀$ and $y′(t)=f(t,y(t))$ within $I$ for every $t∈I$. For each of the
$k$ starting samples suppose $η_s(h)→y₀$ as $h→0^+$. The method is convergent if, for
every such choice, every fixed $x∈I$ and every $ε>0$, all sufficiently small $h>0$ satisfy
$|u_n-y(x)|<ε$ for every trace $u$ of the method with starts $η(h)$ and every $n∈ℕ$ with
$nh=x-x₀$.

Source: Endre Süli, *Numerical Solution of Ordinary Differential Equations*, 2 March 2022, §3.4,
Definition 7, equation (51) and the following paragraph, pp. 29–30; G. Dahlquist, *Math. Scand.*
4 (1956), 33–53. The strip-wide Lipschitz hypothesis is used here. -/
def IsConvergent {k : ℕ} (m : LinearMultistepData k) : Prop :=
  ∀ (x₀ X y₀ : ℝ), x₀ ≤ X → ∀ f : ℝ → ℝ → ℝ,
    ContinuousOn (Function.uncurry f) (Icc x₀ X ×ˢ univ) →
    (∃ L : ℝ≥0, ∀ t ∈ Icc x₀ X, LipschitzWith L (f t)) →
    ∀ y : ℝ → ℝ, y x₀ = y₀ → IsIntegralCurveOn y f (Icc x₀ X) →
    ∀ η : ℝ → Fin k → ℝ, (∀ s, Tendsto (fun h ↦ η h s) (𝓝[>] 0) (𝓝 y₀)) →
    ∀ x ∈ Icc x₀ X, ∀ ε > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∀ u : ℕ → ℝ, m.IsTrace f x₀ X h (η h) u →
      ∀ n : ℕ, (n : ℝ) * h = x - x₀ → |u n - y x| < ε

private def IsUpdate {k : ℕ} (α β : Fin (k + 1) → ℝ) (f : ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (n : ℕ) (v : Fin k → ℝ) (z : ℝ) : Prop :=
  α (Fin.last k) * z = h * ((∑ j, β j.castSucc * f (x₀ + ((n + j.val : ℕ) : ℝ) * h) (v j)) +
    β (Fin.last k) * f (x₀ + ((n + k : ℕ) : ℝ) * h) z) - ∑ j, α j.castSucc * v j

variable {k : ℕ} {hk : 0 < k} {α β : Fin (k + 1) → ℝ} {hα : α (Fin.last k) ≠ 0}
  {h₀ : α 0 ≠ 0 ∨ β 0 ≠ 0} {f : ℝ → ℝ → ℝ} {x₀ X h : ℝ} {L : ℝ≥0}
  {start : Fin k → ℝ}

private theorem existsUnique_update (hh : 0 < h)
    (hf : ∀ t ∈ Icc x₀ X, LipschitzWith L (f t))
    (hs : h * |β (Fin.last k)| * L < |α (Fin.last k)|) (n : ℕ)
    (hn : x₀ + ((n + k : ℕ) : ℝ) * h ≤ X) (v : Fin k → ℝ) :
    ∃! z, IsUpdate α β f x₀ h n v z :=
  existsUnique_implicit_step hh (hf _ ⟨le_add_of_nonneg_right (by positivity), hn⟩) hs _ _

private def fromSteps (start : Fin k → ℝ) (next : ℕ → (Fin k → ℝ) → ℝ) (m : ℕ) : ℝ :=
  if hm : m < k then start ⟨m, hm⟩ else
    next (m - k) (fun j ↦ fromSteps start next (m - k + j.val))
termination_by m
decreasing_by have := j.isLt; omega

/-- **Existence of a multistep trace.** Let $k>0$, $α_k≠0$, and $α_0,β_0$ not both be zero.
Suppose $x₀≤X$, $h>0$, $f(t,·)$ is $L$-Lipschitz for every $t∈[x₀,X]$, and $h|β_k|L<|α_k|$.
For every choice of $k$ starts there is a sequence $u$ with those first $k$ values such that,
with $x_j=x₀+jh$, $∑_{j=0}^k α_j u_{n+j}=h∑_{j=0}^k β_j f(x_{n+j},u_{n+j})$ whenever
$n∈ℕ$ and $x_{n+k}≤X$.

Source: derived here. -/
theorem exists_isTrace (hx : x₀ ≤ X) (hh : 0 < h) (hf : ∀ t ∈ Icc x₀ X, LipschitzWith L (f t))
    (hs : h * |β (Fin.last k)| * L < |α (Fin.last k)|) (start : Fin k → ℝ) :
    ∃ u, (linearMultistepMethod k hk α β hα h₀).IsTrace f x₀ X h start u := by
  classical
  let next (n : ℕ) (v : Fin k → ℝ) : ℝ := if hn : x₀ + ((n + k : ℕ) : ℝ) * h ≤ X then
    (existsUnique_update hh hf hs n hn v).exists.choose else 0
  refine ⟨fromSteps start next, isTrace_iff.mpr ⟨hx, hh, ?_, ?_⟩⟩
  · intro i
    rw [fromSteps, dite_eq_left i.isLt]
  · intro n hn
    let v (j : Fin k) := fromSteps start next (n + j.val)
    have hz : fromSteps start next (n + k) = next n v := by
      rw [fromSteps, dite_eq_right (show ¬n + k < k by omega)]
      simp only [Nat.add_sub_cancel, v]
    change IsUpdate α β f x₀ h n v (fromSteps start next (n + k))
    rw [hz]
    simpa only [next, dite_eq_left hn] using
      (existsUnique_update hh hf hs n hn v).exists.choose_spec

/-- **Uniqueness on the mesh.** Let $u,v$ be traces of the same coefficient method
($k>0$, $α_k≠0$, $α_0,β_0$ not both zero), with the same $k$ starts, field $f$, interval
$[x₀,X]$ and positive step $h$. If $f(t,·)$ is $L$-Lipschitz for every $t∈[x₀,X]$ and
$h|β_k|L<|α_k|$, then $u_m=v_m$ for every $m∈ℕ$ with $x₀+mh≤X$.

Source: derived here. -/
theorem isTrace_eq_on_mesh {u v : ℕ → ℝ}
    (hu : (linearMultistepMethod k hk α β hα h₀).IsTrace f x₀ X h start u)
    (hv : (linearMultistepMethod k hk α β hα h₀).IsTrace f x₀ X h start v)
    (hf : ∀ t ∈ Icc x₀ X, LipschitzWith L (f t))
    (hs : h * |β (Fin.last k)| * L < |α (Fin.last k)|) (m : ℕ)
    (hm : x₀ + (m : ℝ) * h ≤ X) : u m = v m := by
  obtain ⟨_, hh, hu₀, hurec⟩ := isTrace_iff.mp hu
  obtain ⟨_, _, hv₀, hvrec⟩ := isTrace_iff.mp hv
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hmk : m < k
    · exact (hu₀ ⟨m, hmk⟩).trans (hv₀ ⟨m, hmk⟩).symm
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hmk)
      have heq : (fun j : Fin k ↦ u (n + j.val)) = (fun j : Fin k ↦ v (n + j.val)) := by
        funext j
        have hj : n + j.val < n + k := Nat.add_lt_add_left j.isLt n
        apply ih _ hj
        exact le_trans (by gcongr) hm
      have hzu : IsUpdate α β f x₀ h n (fun j ↦ u (n + j.val)) (u (n + k)) := hurec n hm
      rw [heq] at hzu
      exact (existsUnique_update hh hf hs n hm _).unique hzu (hvrec n hm)

end MathlibExt.Analysis.Numerical.LinearMultistepData

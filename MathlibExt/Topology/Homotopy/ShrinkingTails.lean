/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.ProjIcc

/-! # Pasting based homotopies in shrinking tails -/

public noncomputable section
open Set Filter Function unitInterval
open scoped Topology

namespace ShrinkingTails

variable {X K : Type*} [TopologicalSpace X] [TopologicalSpace K]

private abbrev clip := Set.projIcc (0 : ℝ) 1 zero_le_one

private def stage (F : ℕ → C(I × K, X)) (n : ℕ) (w : ℝ × K) := F n (clip (w.1 - n), w.2)
private def run (F : ℕ → C(I × K, X)) (w : ℝ × K) := stage F ⌊w.1⌋₊ w

private theorem run_on (F : ℕ → C(I × K, X)) (seam : ∀ n z, F n (1, z) = F (n + 1) (0, z))
    (n : ℕ) (w : ℝ × K) (hw : w.1 ∈ Icc (n : ℝ) (n + 1)) : run F w = stage F n w := by
  obtain h | h := lt_or_eq_of_le hw.2
  · simp [run, Nat.floor_eq_on_Ico n w.1 ⟨hw.1, h⟩]
  · have hn : ⌊w.1⌋₊ = n + 1 := by rw [h, ← Nat.cast_add_one, Nat.floor_natCast]
    unfold run; rw [hn]; simp only [stage, h, Nat.cast_add_one, sub_self, add_sub_cancel_left]
    rw [show clip 0 = 0 by simp [clip], show clip 1 = 1 by simp [clip]]
    exact (seam n w.2).symm

private theorem continuous_run (F : ℕ → C(I × K, X))
    (seam : ∀ n z, F n (1, z) = F (n + 1) (0, z)) : Continuous (run F) := by
  let S (n : ℕ) : Set (ℝ × K) := {w | w.1 ≤ n}
  have st (n : ℕ) : Continuous (stage F n) :=
    (F n).continuous.comp ((continuous_projIcc.comp (continuous_fst.sub continuous_const)).prodMk
      continuous_snd)
  have pref (n : ℕ) : ContinuousOn (run F) (S n) := by
    induction n with
    | zero =>
      refine (st 0).continuousOn.congr fun w hw ↦ ?_
      have h : w.1 ≤ 0 := by simpa [S] using hw
      simp [run, Nat.floor_of_nonpos h]
    | succ n ih =>
      let B : Set (ℝ × K) := Prod.fst ⁻¹' Icc (n : ℝ) (n + 1)
      have eq : S (n + 1) = S n ∪ B := by
        ext w; change w.1 ≤ ((n + 1 : ℕ) : ℝ) ↔ w.1 ≤ n ∨ (n : ℝ) ≤ w.1 ∧ w.1 ≤ n + 1
        push_cast; constructor <;> intro h
        · exact (le_total w.1 n).elim Or.inl fun hn ↦ Or.inr ⟨hn, h⟩
        · rcases h with h | h
          · linarith
          · exact h.2
      rw [eq]; exact ih.union_of_isClosed ((st n).continuousOn.congr (run_on F seam n))
        (isClosed_le continuous_fst continuous_const) (isClosed_Icc.preimage continuous_fst)
  apply continuous_iff_continuousAt.mpr; intro w
  obtain ⟨n, hn⟩ := exists_nat_gt w.1
  apply (pref n).continuousAt
  exact (continuous_fst.tendsto w).eventually (ge_mem_nhds hn)

private def finish (F : ℕ → C(I × K, X)) (x : X) (w : I × K) :=
  if w.1 = 1 then x else run F ((w.1 : ℝ) / (1 - w.1), w.2)

private theorem continuous_finish (F : ℕ → C(I × K, X)) (x : X)
    (seam : ∀ n z, F n (1, z) = F (n + 1) (0, z))
    (small : ∀ U ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ s, F n s ∈ U) : Continuous (finish F x) := by
  apply continuous_iff_continuousAt.mpr; intro w
  have ct : Continuous (fun t : I × K ↦ (t.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  by_cases h : w.1 = 1
  · rw [ContinuousAt, show finish F x w = x by simp [finish, h]]
    apply tendsto_def.mpr; intro U hU
    obtain ⟨N, hN⟩ := eventually_atTop.mp (small U hU)
    have cut : (N : ℝ) / (N + 1) < (w.1 : ℝ) := by
      rw [h]; change _ < 1; rw [div_lt_one (by positivity)]; linarith
    filter_upwards [(ct.tendsto w).eventually (lt_mem_nhds cut)] with z hz
    by_cases h1 : z.1 = 1
    · simpa [finish, h1] using mem_of_mem_nhds hU
    · have pos : 0 < 1 - (z.1 : ℝ) := sub_pos.mpr
          (lt_of_le_of_ne z.1.2.2 fun eq ↦ h1 (Subtype.ext eq))
      have hle : (N : ℝ) ≤ (z.1 : ℝ)/(1 - z.1) := by
        apply (le_div_iff₀ pos).mpr; have ht := (div_lt_iff₀ (by positivity : (0 : ℝ)<N + 1)).mp hz
        nlinarith
      change finish F x z ∈ U; rw [finish, ite_eq_right h1]; exact hN _ (Nat.le_floor hle) _
  · have near : ∀ᶠ z : I × K in 𝓝 w, z.1 ≠ 1 :=
      continuous_fst.continuousAt.eventually_ne h
    let g (z : I × K) : ℝ × K := ((z.1 : ℝ) / (1 - z.1), z.2)
    have hg : ContinuousAt g w := (ct.continuousAt.div (continuous_const.sub ct).continuousAt
      (sub_ne_zero.mpr fun eq ↦ h (Subtype.ext eq.symm))).prodMk continuous_snd.continuousAt
    have eq : finish F x =ᶠ[𝓝 w] run F ∘ g := near.mono fun z hz ↦ ite_eq_right hz
    exact ((continuous_run F seam).continuousAt.comp hg).congr_of_eventuallyEq eq

/-- **Based homotopies confined to successive shrinking tails concatenate to a nullhomotopy.**
Suppose a sequence of based loops starts with $p$ and each is homotopic to the next by a
based homotopy. If every neighborhood of the basepoint contains the entire images of all
sufficiently late homotopies, then $p$ is nullhomotopic with endpoints fixed. Smallness of
the endpoint loops alone is not assumed to control the chosen homotopies.

Source: Derived for the shrinking-sphere problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 19, p. 55. -/
theorem null_of_small_tracks {x : X} (p : ℕ → Path x x) (H : ∀ n, (p n).Homotopy (p (n + 1)))
    (small : ∀ U ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ s, H n s ∈ U) : (p 0).Homotopic (Path.refl x) := by
  let F (n : ℕ) := (H n).toHomotopy.toContinuousMap
  have seam (n : ℕ) (z : I) : F n (1, z) = F (n + 1) (0, z) :=
    ((H n).apply_one z).trans ((H (n + 1)).apply_zero z).symm
  refine ⟨⟨⟨⟨finish F x, continuous_finish F x seam small⟩, ?_, ?_⟩, ?_⟩⟩
  · intro z; simp [finish, run, stage, clip, F]
  · intro z; simp [finish]
  · intro s t ht; rcases ht with h | h <;> subst t
    · by_cases hs : s = 1 <;> simp [finish, hs, run, stage, F]
    · by_cases hs : s = 1 <;> simp [finish, hs, run, stage, F]

/-- **A shrinking pointed self-map surjective on loop classes forces trivial loop classes.**
Let $d$ be a continuous self-map fixing $x$. Suppose each based loop is homotopic to the
image under $d$ of some based loop, and the images $d^n(X)$ eventually lie in every
neighborhood of $x$. Then every loop at $x$ is nullhomotopic relative to its endpoints.
No local contractibility or semilocal simple connectedness is required.

Source: Derived for the example posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 19, p. 55. -/
theorem null_of_shrinking_image {x : X} (d : C(X, X)) (hx : d x = x)
    (step : ∀ p : Path x x, ∃ q : Path x x, p.Homotopic ((q.map d.continuous).cast hx.symm hx.symm))
    (small : ∀ U ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ z, d^[n] z ∈ U) (p : Path x x) :
    p.Homotopic (Path.refl x) := by
  classical
  choose next move using step
  let q (n : ℕ) := next^[n] p
  have fixed (n : ℕ) : d^[n] x = x := Function.IsFixedPt.iterate hx n
  let v (n : ℕ) : Path x x :=
    ((q n).map (d.continuous.iterate n)).cast (fixed n).symm (fixed n).symm
  let H (n : ℕ) : (v n).Homotopy (v (n + 1)) :=
    { toFun := fun z ↦ d^[n] ((move (q n)).some z)
      continuous_toFun := (d.continuous.iterate n).comp (map_continuous _)
      map_zero_left := fun t ↦ congrArg d^[n] ((move (q n)).some.apply_zero t)
      map_one_left := fun t ↦ by
        rw [(move (q n)).some.apply_one]; change d^[n] (d (next (q n) t)) = d^[n + 1] (q (n + 1) t)
        rw [show q (n + 1) = next (q n) from Function.iterate_succ_apply' ..]; rfl
      prop' := fun s t ht ↦ congrArg d^[n] ((move (q n)).some.eq_fst s ht) }
  have h := null_of_small_tracks v H (fun U hU ↦ (small U hU).mono fun n hn s ↦ hn _)
  exact ⟨h.some.cast (by ext; rfl) rfl⟩

/-- **A convergent sequence of small successive paths concatenates including its limit endpoint.**
Let $p_n$ join $a_n$ to $a_{n + 1}$. Suppose every neighborhood of $x$ contains the images of
all sufficiently late paths. There is a path from $a_0$ to $x$ which traverses each $p_n$
in order: at time $(n+t)/(n+t+1)$ it has value $p_n(t)$. This also applies to excursions
that all begin and end at $x$, even if their union meets infinitely many different spheres.

Source: Derived for loops in the shrinking bouquet posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 19, p. 55. -/
theorem path_through {x : X} (a : ℕ → X) (p : ∀ n, Path (a n) (a (n + 1)))
    (small : ∀ U ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ t, p n t ∈ U) :
    ∃ q : Path (a 0) x, ∀ (n : ℕ) (t : I), ∃ s : I,
      (s : ℝ) = (n + (t : ℝ)) / (n + (t : ℝ) + 1) ∧ q s = p n t := by
  let F (n : ℕ) : C(I × Unit, X) := (p n).toContinuousMap.comp .fst
  have seam (n : ℕ) (z : Unit) : F n (1, z) = F (n + 1) (0, z) :=
    (p n).target.trans (p (n + 1)).source.symm
  let q : Path (a 0) x := ⟨⟨fun t ↦ finish F x (t, ()), (continuous_finish F x seam
    (fun U hU ↦ (small U hU).mono fun n hn w ↦ hn w.1)).comp
      (continuous_id.prodMk continuous_const)⟩, by simp [finish, run, stage, clip, F],
      by simp [finish]⟩
  refine ⟨q, fun n t ↦ ?_⟩
  let v : ℝ := n + (t : ℝ)
  have hv : 0 ≤ v := add_nonneg (Nat.cast_nonneg _) t.2.1
  have hd : 0 < v + 1 := by linarith
  have lt : v / (v + 1) < 1 := (div_lt_one hd).mpr (by linarith)
  let s : I := ⟨v / (v + 1), div_nonneg hv hd.le, lt.le⟩
  have ns : s ≠ 1 := fun h ↦ lt.ne (congrArg Subtype.val h)
  refine ⟨s, rfl, ?_⟩
  change finish F x (s, ()) = _; rw [finish, ite_eq_right ns]
  have time : (s : ℝ) / (1 - s) = v := by
    change v / (v + 1) / (1 - v / (v + 1)) = v; field_simp; ring
  rw [time, run_on F seam n _ (show v ∈ Icc (n : ℝ) (n + 1) from
    ⟨le_add_of_nonneg_right t.2.1, by dsimp [v]; linarith [t.2.2]⟩)]
  change p n (clip (v - n)) = _; rw [show v - n = t by dsimp [v]; ring]
  exact congrArg (p n) (Set.projIcc_of_mem _ t.2)

end ShrinkingTails
end

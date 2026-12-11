/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.MeasureTheory.Integral.TorusIntegral
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Coefficient integrals on a local algebraic branch

`MathlibExt.Combinatorics.CoefficientIntegralsWanted.branchHypersurface` defines the
polynomial zero set, and
`MathlibExt.Combinatorics.CoefficientIntegralsWanted.branchCoefficient` defines the
normalized mixed derivatives of a branch.

## Main results

MathlibExt.Combinatorics.CoefficientIntegralsWanted.coefficient_integrals_on_local_algebraic_branch
states the local analytic graph and its coefficient integral formula.

Source: Robin Pemantle, Mark C. Wilson and Stephen Melczer,
*Analytic Combinatorics in Several Variables*, expanded second edition,
Cambridge University Press, 2024, §13.5, printed p. 448, simple-root projection and
the passage from (13.2) to (13.3).
[Author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf).
-/

public section

@[expose] public noncomputable section

open scoped BigOperators Topology ContDiff

namespace MathlibExt.Combinatorics.CoefficientIntegralsWanted

def branchHypersurface (d : ℕ) (P : MvPolynomial (Option (Fin d)) ℂ) :
    Set ((Fin d → ℂ) × ℂ) :=
  {p | MvPolynomial.eval (fun i => i.elim p.2 p.1) P = 0}

def branchCoefficient (d : ℕ) (f : (Fin d → ℂ) → ℂ) (n : Fin d → ℕ) : ℂ :=
  ((List.finRange d).foldr (fun j g =>
    Nat.iterate (fun h : (Fin d → ℂ) → ℂ =>
      fun z => fderiv ℂ h z (Pi.single j 1)) (n j) g) f) 0 /
    ∏ j, (Nat.factorial (n j) : ℂ)

private theorem polynomial_analytic (d : ℕ) (P : MvPolynomial (Option (Fin d)) ℂ)
    (p : (Fin d → ℂ) × ℂ) :
    AnalyticAt ℂ (fun q : (Fin d → ℂ) × ℂ =>
      MvPolynomial.eval (fun i => i.elim q.2 q.1) P) p := by
  simpa only [MvPolynomial.aeval_eq_eval] using
    (AnalyticAt.aeval_mvPolynomial (𝕜 := ℂ)
      (f := fun q : (Fin d → ℂ) × ℂ => fun i : Option (Fin d) => i.elim q.2 q.1)
      (fun i => by
        cases i with
        | none => exact analyticAt_snd
        | some j =>
            exact ((ContinuousLinearMap.proj j : (Fin d → ℂ) →L[ℂ] ℂ).analyticAt p.1).comp
              analyticAt_fst)
      P)

private theorem polynomial_slice_derivative (d : ℕ)
    (P : MvPolynomial (Option (Fin d)) ℂ) (z : Fin d → ℂ) (c : ℂ) :
    HasDerivAt (fun y => MvPolynomial.eval (fun i => i.elim y z) P)
      (MvPolynomial.eval (fun i => i.elim c z) (MvPolynomial.pderiv none P)) c := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const c a
  | add P Q hP hQ => convert hP.add hQ using 1 <;> simp [Pi.add_def]
  | mul_X P i hP =>
      cases i with
      | none => convert hP.mul (hasDerivAt_id c) using 1 <;> simp [Pi.mul_def, mul_comm, add_comm]
      | some j => simpa [MvPolynomial.pderiv_mul, mul_comm] using hP.mul_const (z j)

private theorem branch_torus_integrable (d : ℕ) (U : Set (Fin d → ℂ))
    (f : (Fin d → ℂ) → ℂ) (hf : AnalyticOnNhd ℂ f U)
    (r : Fin d → ℝ) (hr : ∀ j, 0 < r j)
    (hpolydisk : ∀ z : Fin d → ℂ, (∀ j, ‖z j‖ ≤ r j) → z ∈ U)
    (n : Fin d → ℕ) :
    TorusIntegrable (fun z => f z * ∏ j, (z j) ^ (-((n j : ℤ) + 1))) 0 r := by
  have hnorm (θ : Fin d → ℝ) (j : Fin d) : ‖torusMap 0 r θ j‖ = r j := by
    simp [torusMap, abs_of_pos (hr j)]
  have hmem (θ : Fin d → ℝ) : torusMap 0 r θ ∈ U :=
    hpolydisk _ (fun j => (hnorm θ j).le)
  have hne (θ : Fin d → ℝ) (j : Fin d) : torusMap 0 r θ j ≠ 0 := by
    exact norm_pos_iff.mp ((hnorm θ j).symm ▸ hr j)
  have hmap : Continuous (torusMap (0 : Fin d → ℂ) r) := by
    unfold torusMap
    fun_prop
  have hcomp : Continuous (fun θ : Fin d → ℝ => f (torusMap 0 r θ)) := by
    exact continuous_iff_continuousAt.mpr fun θ =>
      (hf _ (hmem θ)).continuousAt.comp hmap.continuousAt
  have hprod : Continuous (fun θ : Fin d → ℝ =>
      ∏ j, (torusMap 0 r θ j) ^ (-((n j : ℤ) + 1))) := by
    exact continuous_finsetProd _ fun j _ =>
      ((continuous_apply j).comp hmap).zpow₀ _ (fun θ => Or.inl (hne θ j))
  exact (hcomp.mul hprod).continuousOn.integrableOn_Icc

private theorem polynomial_jacobian_invertible (d : ℕ)
    (P : MvPolynomial (Option (Fin d)) ℂ) (c : ℂ)
    (hsimple : MvPolynomial.eval (fun i => i.elim c (0 : Fin d → ℂ))
      (MvPolynomial.pderiv none P) ≠ 0) :
    (fderiv ℂ (fun q : (Fin d → ℂ) × ℂ =>
      MvPolynomial.eval (fun i => i.elim q.2 q.1) P) (0, c) ∘L
        ContinuousLinearMap.inr ℂ (Fin d → ℂ) ℂ).IsInvertible := by
  have hfull := (polynomial_analytic d P ((0 : Fin d → ℂ), c)).differentiableAt
  have hcomp := hfull.hasFDerivAt.comp c
    (ContinuousLinearMap.inr ℂ (Fin d → ℂ) ℂ).hasFDerivAt
  have hslice := polynomial_slice_derivative d P 0 c
  have heq := hcomp.unique hslice.hasFDerivAt
  rw [heq]
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := (ContinuousLinearMap.id ℂ ℂ).smulRight
      (MvPolynomial.eval (fun i => i.elim c (0 : Fin d → ℂ))
        (MvPolynomial.pderiv none P))⁻¹)
  · ext
    simp [ContinuousLinearMap.comp_apply, hsimple]
  · ext
    simp [ContinuousLinearMap.comp_apply, hsimple]

private theorem analytic_local_graph (d : ℕ) (F : ((Fin d → ℂ) × ℂ) → ℂ)
    (c : ℂ) (f : (Fin d → ℂ) → ℂ) (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = c)
    (heq : ∀ᶠ p in 𝓝 ((0 : Fin d → ℂ), c), F p = 0 ↔ f p.1 = p.2) :
    ∃ (U : Set (Fin d → ℂ)) (V : Set ((Fin d → ℂ) × ℂ)),
      IsOpen U ∧ (0 : Fin d → ℂ) ∈ U ∧
      IsOpen V ∧ ((0 : Fin d → ℂ), c) ∈ V ∧
      AnalyticOnNhd ℂ f U ∧
      ∃ e : ↥(V ∩ {p | F p = 0}) ≃ₜ ↥U,
        (∀ p, (e p : Fin d → ℂ) = (p : (Fin d → ℂ) × ℂ).1) ∧
        (∀ z, (e.symm z : (Fin d → ℂ) × ℂ) = ((z : Fin d → ℂ), f z)) := by
  obtain ⟨W, hWrel, hWopen, hW0⟩ := eventually_nhds_iff.mp heq
  let A : Set (Fin d → ℂ) := {z | AnalyticAt ℂ f z}
  have hA : IsOpen A := isOpen_analyticAt ℂ f
  have hfA : ContinuousOn f A := fun z hz => hz.continuousAt.continuousWithinAt
  let U : Set (Fin d → ℂ) := A ∩ (fun z => (z, f z)) ⁻¹' W
  have hU : IsOpen U := continuousOn_id.prodMk hfA |>.isOpen_inter_preimage hA hWopen
  have hU0 : (0 : Fin d → ℂ) ∈ U := ⟨hf, by simpa [hf0] using hW0⟩
  let V : Set ((Fin d → ℂ) × ℂ) := W ∩ Prod.fst ⁻¹' U
  have hV : IsOpen V := hWopen.inter (hU.preimage continuous_fst)
  have hV0 : ((0 : Fin d → ℂ), c) ∈ V := ⟨hW0, hU0⟩
  have hgraph (z : ↥U) : ((z : Fin d → ℂ), f z) ∈ V ∩ {p | F p = 0} := by
    exact ⟨⟨z.property.2, z.property⟩, (hWrel _ z.property.2).mpr rfl⟩
  let e : ↥(V ∩ {p | F p = 0}) ≃ₜ ↥U :=
    { toFun := fun p => ⟨p.val.1, p.property.1.2⟩
      invFun := fun z => ⟨(z.val, f z), hgraph z⟩
      left_inv := fun p => by
        apply Subtype.ext
        exact Prod.ext rfl ((hWrel _ p.property.1.1).mp p.property.2)
      right_inv := fun z => rfl
      continuous_toFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.prodMk
          ((hfA.mono Set.inter_subset_left).comp_continuous continuous_subtype_val
            (fun z => z.property))).subtype_mk _ }
  refine ⟨U, V, hU, hU0, hV, hV0, (fun z hz => hz.1), e, ?_, ?_⟩
  · intro p
    rfl
  · intro z
    rfl

private theorem polynomial_local_branch (d : ℕ) (P : MvPolynomial (Option (Fin d)) ℂ)
    (c : ℂ) (hroot : MvPolynomial.eval (fun i => i.elim c (0 : Fin d → ℂ)) P = 0)
    (hsimple : MvPolynomial.eval (fun i => i.elim c (0 : Fin d → ℂ))
      (MvPolynomial.pderiv none P) ≠ 0) :
    ∃ (U : Set (Fin d → ℂ)) (V : Set ((Fin d → ℂ) × ℂ))
      (f : (Fin d → ℂ) → ℂ),
      IsOpen U ∧ (0 : Fin d → ℂ) ∈ U ∧
      IsOpen V ∧ ((0 : Fin d → ℂ), c) ∈ V ∧
      AnalyticOnNhd ℂ f U ∧ f 0 = c ∧
      ∃ e : ↥(V ∩ {p | MvPolynomial.eval (fun i => i.elim p.2 p.1) P = 0}) ≃ₜ ↥U,
        (∀ p, (e p : Fin d → ℂ) = (p : (Fin d → ℂ) × ℂ).1) ∧
        (∀ z, (e.symm z : (Fin d → ℂ) × ℂ) = ((z : Fin d → ℂ), f z)) := by
  let F : ((Fin d → ℂ) × ℂ) → ℂ :=
    fun p => MvPolynomial.eval (fun i => i.elim p.2 p.1) P
  have hc : ContDiffAt ℂ ω F ((0 : Fin d → ℂ), c) :=
    (polynomial_analytic d P _).contDiffAt
  have hJ := polynomial_jacobian_invertible d P c hsimple
  let f := hc.implicitFunction (by simp) hJ
  have hf0 : f 0 = c := hc.implicitFunction_apply_self (by simp) hJ
  have hf : AnalyticAt ℂ f 0 :=
    (hc.contDiffAt_implicitFunction (by simp) hJ).analyticAt
  have heq : ∀ᶠ p in 𝓝 ((0 : Fin d → ℂ), c), F p = 0 ↔ f p.1 = p.2 := by
    simpa only [F, hroot] using hc.eventually_apply_eq_iff_implicitFunction (by simp) hJ
  obtain ⟨U, V, hU, hU0, hV, hV0, hfU, e, he, hei⟩ :=
    analytic_local_graph d F c f hf hf0 heq
  exact ⟨U, V, f, hU, hU0, hV, hV0, hfU, hf0, e, he, hei⟩

private def dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (f : E → ℂ) : E → ℂ := fun z => fderiv ℂ f z v

private theorem dir_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : Set E) (f : E → ℂ) (hf : AnalyticOnNhd ℂ f U) (v : E) (m : ℕ) :
    AnalyticOnNhd ℂ (Nat.iterate (dir v) m f) U := by
  induction m with
  | zero => exact hf
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      intro z hz
      change AnalyticAt ℂ (fun z => fderiv ℂ (Nat.iterate (dir v) m f) z v) z
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
        ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (ih.fderiv z hz)

private theorem dir_iterate_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (m : ℕ) (f g : E → ℂ) (x : E) (h : f =ᶠ[𝓝 x] g) :
    Nat.iterate (dir v) m f =ᶠ[𝓝 x] Nat.iterate (dir v) m g := by
  induction m with
  | zero => exact h
  | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (ih.fderiv (𝕜 := ℂ)).mono fun z hz => congrArg (fun L : E →L[ℂ] ℂ => L v) hz

private theorem dir_iterate_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (U : Set F) (hU : IsOpen U) (f : F → ℂ) (hf : AnalyticOnNhd ℂ f U)
    (A : E → F) (L : E →L[ℂ] F) (hA : ∀ x, HasFDerivAt A L x)
    (v : E) (m : ℕ) (x : E) (hx : A x ∈ U) :
    (Nat.iterate (dir v) m (f ∘ A)) x =
      (Nat.iterate (dir (L v)) m f) (A x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hlocal : Nat.iterate (dir v) m (f ∘ A) =ᶠ[𝓝 x]
          (Nat.iterate (dir (L v)) m f) ∘ A := by
        filter_upwards [(hA x).continuousAt.preimage_mem_nhds (hU.mem_nhds hx)] with y hy
        exact ih y hy
      have hder := ((dir_analytic U f hf (L v) m) _ hx).differentiableAt.hasFDerivAt
        |>.comp x (hA x)
      exact congrArg (fun M : E →L[ℂ] ℂ => M v) (hlocal.fderiv_eq.trans hder.fderiv)

private theorem fold_analytic (d : ℕ) (U : Set (Fin d → ℂ))
    (f : (Fin d → ℂ) → ℂ) (hf : AnalyticOnNhd ℂ f U)
    (l : List (Fin d)) (n : Fin d → ℕ) :
    AnalyticOnNhd ℂ (l.foldr (fun j g => Nat.iterate (dir (Pi.single j 1)) (n j) g) f) U := by
  induction l with
  | nil => exact hf
  | cons j l ih => exact dir_analytic U _ ih (Pi.single j 1) (n j)

private theorem fold_tail (d : ℕ) (U : Set (Fin (d + 1) → ℂ)) (hU : IsOpen U)
    (f : (Fin (d + 1) → ℂ) → ℂ) (hf : AnalyticOnNhd ℂ f U)
    (t : ℂ) (l : List (Fin d)) (n : Fin (d + 1) → ℕ)
    (y : Fin d → ℂ) (hy : Fin.cons t y ∈ U) :
    (l.foldr (fun j g => Nat.iterate (dir (Pi.single j 1)) (n j.succ) g)
      (fun y => f (Fin.cons t y))) y =
    (l.foldr (fun j g => Nat.iterate (dir (Pi.single j.succ 1)) (n j.succ) g) f)
      (Fin.cons t y) := by
  let A : (Fin d → ℂ) → (Fin (d + 1) → ℂ) := fun y => Fin.cons t y
  let L : (Fin d → ℂ) →L[ℂ] (Fin (d + 1) → ℂ) :=
    (0 : (Fin d → ℂ) →L[ℂ] ℂ).finCons (ContinuousLinearMap.id ℂ (Fin d → ℂ))
  have hA (y : Fin d → ℂ) : HasFDerivAt A L y :=
    (hasFDerivAt_const t y).finCons (hasFDerivAt_id y)
  have hL (j : Fin d) : L (Pi.single j 1) = Pi.single j.succ 1 := by
    ext i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp [L, Pi.single_apply]
  induction l generalizing y with
  | nil => rfl
  | cons j l ih =>
      let H := l.foldr (fun j g => Nat.iterate (dir (Pi.single j.succ 1)) (n j.succ) g) f
      have hH : AnalyticOnNhd ℂ H U := by
        simpa only [List.foldr_map] using fold_analytic (d + 1) U f hf (l.map Fin.succ) n
      have hlocal : l.foldr (fun j g => Nat.iterate (dir (Pi.single j 1)) (n j.succ) g)
          (fun y => f (Fin.cons t y)) =ᶠ[𝓝 y] H ∘ A := by
        filter_upwards [(hA y).continuousAt.preimage_mem_nhds (hU.mem_nhds hy)] with z hz
        exact ih z hz
      calc
        _ = Nat.iterate (dir (Pi.single j 1)) (n j.succ) (H ∘ A) y :=
          (dir_iterate_congr _ _ _ _ y hlocal).eq_of_nhds
        _ = Nat.iterate (dir (Pi.single j.succ 1)) (n j.succ) H (A y) := by
          simpa only [hL] using dir_iterate_comp U hU H hH A L hA (Pi.single j 1) (n j.succ) y hy

private theorem axis_iterate_deriv (d : ℕ) (U : Set (Fin (d + 1) → ℂ)) (hU : IsOpen U)
    (f : (Fin (d + 1) → ℂ) → ℂ) (hf : AnalyticOnNhd ℂ f U)
    (y : Fin d → ℂ) (m : ℕ) (t : ℂ) (ht : Fin.cons t y ∈ U) :
    (Nat.iterate (dir (Pi.single 0 1)) m f) (Fin.cons t y) =
      iteratedDeriv m (fun w => f (Fin.cons w y)) t := by
  let A : ℂ → (Fin (d + 1) → ℂ) := fun w => Fin.cons w y
  let L : ℂ →L[ℂ] (Fin (d + 1) → ℂ) :=
    (ContinuousLinearMap.id ℂ ℂ).finCons (0 : ℂ →L[ℂ] (Fin d → ℂ))
  have hA (t : ℂ) : HasFDerivAt A L t :=
    (hasFDerivAt_id t).finCons (hasFDerivAt_const y t)
  have hL : L 1 = Pi.single 0 1 := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [L]
  have heq := dir_iterate_comp U hU f hf A L hA 1 m t ht
  have hd : dir (1 : ℂ) = deriv := by funext h; rfl
  rw [hd] at heq
  simpa only [A, hL, iteratedDeriv_eq_iterate, Function.comp_def] using heq.symm

private theorem torus_coefficient_formula (d : ℕ) (U : Set (Fin d → ℂ)) (hU : IsOpen U)
    (f : (Fin d → ℂ) → ℂ) (hf : AnalyticOnNhd ℂ f U)
    (r : Fin d → ℝ) (hr : ∀ j, 0 < r j)
    (hpolydisk : ∀ z : Fin d → ℂ, (∀ j, ‖z j‖ ≤ r j) → z ∈ U)
    (n : Fin d → ℕ) :
    torusIntegral (fun z => f z * ∏ j, (z j) ^ (-((n j : ℤ) + 1))) 0 r =
      (2 * Real.pi * Complex.I) ^ d * branchCoefficient d f n := by
  induction d with
  | zero => simp [branchCoefficient]
  | succ d ih =>
      let H : (Fin (d + 1) → ℂ) → ℂ := (List.finRange d).foldr
        (fun j g => Nat.iterate (dir (Pi.single j.succ 1)) (n j.succ) g) f
      let b : ℂ := ∏ j : Fin d, (Nat.factorial (n j.succ) : ℂ)
      have hH : AnalyticOnNhd ℂ H U := by
        simpa only [List.foldr_map] using
          fold_analytic (d + 1) U f hf ((List.finRange d).map Fin.succ) n
      have hcoeff : branchCoefficient (d + 1) f n =
          Nat.iterate (dir (Pi.single 0 1)) (n 0) H 0 / ((Nat.factorial (n 0) : ℂ) * b) := by
        simp only [branchCoefficient, List.finRange_succ, List.foldr_cons,
          List.foldr_map, Fin.prod_univ_succ, H, b]
        rfl
      have hmem (t : ℂ) (ht : ‖t‖ ≤ r 0) : Fin.cons t (0 : Fin d → ℂ) ∈ U := by
        apply hpolydisk
        intro i
        refine Fin.cases ht (fun j => ?_) i
        simpa using (hr j.succ).le
      have hU0 : (0 : Fin (d + 1) → ℂ) ∈ U :=
        hpolydisk _ (fun j => by simpa using (hr j).le)
      have hconszero : Fin.cons (0 : ℂ) (0 : Fin d → ℂ) = (0 : Fin (d + 1) → ℂ) := by
        ext i
        exact Fin.cases rfl (fun _ => rfl) i
      have hcurve (t : ℂ) : AnalyticAt ℂ
          (fun w : ℂ => (Fin.cons w (0 : Fin d → ℂ) : Fin (d + 1) → ℂ)) t := by
        apply analyticAt_pi_iff.mpr
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.cons_zero]
          convert (analyticAt_id : AnalyticAt ℂ id t) using 1
          rfl
        · simpa only [Fin.cons_succ, Pi.zero_apply] using
            (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) t)
      have hdiff : DifferentiableOn ℂ (fun t => H (Fin.cons t (0 : Fin d → ℂ)))
          (Metric.closedBall 0 (r 0)) := by
        intro t ht
        exact (AnalyticAt.comp (g := H)
          (f := fun w : ℂ => (Fin.cons w (0 : Fin d → ℂ) : Fin (d + 1) → ℂ))
          (hH _ (hmem t (by simpa [Metric.mem_closedBall, dist_zero_right] using ht)))
          (hcurve t)).differentiableWithinAt
      have hcauchy : (∮ t in C((0 : ℂ), r 0), H (Fin.cons t (0 : Fin d → ℂ)) *
          t ^ (-((n 0 : ℤ) + 1))) =
          (2 * Real.pi * Complex.I / (Nat.factorial (n 0) : ℂ)) *
            Nat.iterate (dir (Pi.single 0 1)) (n 0) H 0 := by
        have hc := hdiff.circleIntegral_one_div_sub_center_pow_smul (hr 0) (n 0)
        have ha := axis_iterate_deriv d U hU H hH 0 (n 0) 0 (by simpa only [hconszero] using hU0)
        simpa only [sub_zero, one_div, smul_eq_mul, ← zpow_natCast, ← zpow_neg,
          Nat.cast_add, Nat.cast_one, mul_comm, ← ha, hconszero] using hc
      have hinner (t : ℂ) (ht : t ∈ Metric.sphere 0 (r 0)) :
          torusIntegral (fun y : Fin d → ℂ =>
            f (Fin.cons t y) * ∏ j, ((Fin.cons t y : Fin (d + 1) → ℂ) j) ^
              (-((n j : ℤ) + 1))) 0 (r ∘ Fin.succ) =
          ((2 * Real.pi * Complex.I) ^ d * b⁻¹) *
            (H (Fin.cons t (0 : Fin d → ℂ)) * t ^ (-((n 0 : ℤ) + 1))) := by
        have htnorm : ‖t‖ = r 0 := by simpa [Metric.mem_sphere, dist_zero_right] using ht
        let Ut : Set (Fin d → ℂ) := (fun y => Fin.cons t y) ⁻¹' U
        have hAt : Continuous (fun y : Fin d → ℂ => (Fin.cons t y : Fin (d + 1) → ℂ)) := by fun_prop
        have hUt : IsOpen Ut := hU.preimage hAt
        have hft : AnalyticOnNhd ℂ (fun y : Fin d → ℂ => f (Fin.cons t y)) Ut := by
          intro y hy
          apply (hf _ hy).comp
          apply analyticAt_pi_iff.mpr
          intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa only [Fin.cons_zero] using
              (analyticAt_const : AnalyticAt ℂ (fun _ : Fin d → ℂ => t) y)
          · simp only [Fin.cons_succ]
            convert (ContinuousLinearMap.proj j : (Fin d → ℂ) →L[ℂ] ℂ).analyticAt y using 1
            rfl
        have hpt : ∀ y : Fin d → ℂ, (∀ j, ‖y j‖ ≤ (r ∘ Fin.succ) j) → y ∈ Ut := by
          intro y hy
          apply hpolydisk
          intro i
          exact Fin.cases htnorm.le (fun j => hy j) i
        have hit := ih Ut hUt (fun y => f (Fin.cons t y)) hft
          (r ∘ Fin.succ) (fun j => hr j.succ) hpt (n ∘ Fin.succ)
        simp only [Function.comp_apply] at hit
        have hct : branchCoefficient d (fun y => f (Fin.cons t y)) (n ∘ Fin.succ) =
            H (Fin.cons t (0 : Fin d → ℂ)) / b := by
          exact congrArg (fun a : ℂ => a / b)
            (fold_tail d U hU f hf t (List.finRange d) n 0 (hmem t htnorm.le))
        calc
          _ = t ^ (-((n 0 : ℤ) + 1)) * torusIntegral (fun y : Fin d → ℂ =>
              f (Fin.cons t y) * ∏ j, (y j) ^ (-((n j.succ : ℤ) + 1))) 0 (r ∘ Fin.succ) := by
            rw [← torusIntegral_const_mul]
            congr 1
            ext y
            simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
            ac_rfl
          _ = t ^ (-((n 0 : ℤ) + 1)) * ((2 * Real.pi * Complex.I) ^ d *
              (H (Fin.cons t (0 : Fin d → ℂ)) / b)) := by rw [hit, hct]
          _ = _ := by simp only [div_eq_mul_inv]; ac_rfl
      rw [torusIntegral_succ (branch_torus_integrable (d + 1) U f hf r hr hpolydisk n)]
      have hcenter : (0 : Fin (d + 1) → ℂ) ∘ Fin.succ = (0 : Fin d → ℂ) := rfl
      simp only [Pi.zero_apply, hcenter]
      rw [circleIntegral.integral_congr (hr 0).le (fun t ht => hinner t ht)]
      rw [circleIntegral.integral_const_mul, hcauchy, hcoeff]
      simp only [pow_succ, div_eq_mul_inv, mul_inv_rev]
      ac_rfl

/-- **Coefficient integrals on a local algebraic branch.** Let
$P \in \mathbb{C}[z_0,\ldots,z_{d-1},y]$, with $d \ge 1$, and let $c$ be a simple root of
$P(0,y)$. There are open neighbourhoods $V$ of $(0,c)$ and $U$ of $0$ such that projection
from $V \cap \{P=0\}$ onto $U$ is a homeomorphism with analytic inverse
$z \mapsto (z,f(z))$, where $f(0)=c$. Thus the projection is biholomorphic in these graph
coordinates. The variable `none` represents $y$ and `some j` represents $z_j$.

For every positive radius vector $r$ whose closed polydisk is contained in $U$ and every
multi-index $n \in \mathbb{N}^d$, the lifted torus $C$ is parametrized by
$\theta \mapsto (z(\theta),f(z(\theta)))$, where $z_j(\theta)=r_j e^{i\theta_j}$,
$0 \le \theta_j \le 2\pi$, in increasing coordinate order. Its orientation is transported
by projection. The pulled-back integrand is integrable, and
$[z^n]f=(2\pi i)^{-d}\int_C y\prod_j z_j^{-n_j-1}\,dz_0\wedge\cdots\wedge dz_{d-1}$.
Here `branchCoefficient` is the mixed complex partial derivative at $0$ divided by
$\prod_j n_j!$, with coordinate $d-1$ differentiated first and coordinate $0$ last;
`torusIntegral` expresses the lifted integral by projection and already includes all
the oriented $dz_j$ factors.

Source: Robin Pemantle, Mark C. Wilson and Stephen Melczer,
*Analytic Combinatorics in Several Variables*, expanded second edition,
Cambridge University Press, 2024, §13.5, printed p. 448, simple-root projection and
the passage from (13.2) to (13.3).
[Author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf).
The prerequisites are the implicit function theorem, through `ContDiffAt.implicitFunction`,
`ContDiffAt.implicitFunction_apply_self`, `ContDiffAt.eventually_apply_eq_iff_implicitFunction`
and `ContDiffAt.contDiffAt_implicitFunction`, and the one-variable Cauchy integral formula for
derivatives, `DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul`. -/
public theorem coefficient_integrals_on_local_algebraic_branch
    (d : ℕ) (hd : 1 ≤ d) (P : MvPolynomial (Option (Fin d)) ℂ) (c : ℂ)
    (hroot : MvPolynomial.eval (fun i => i.elim c (0 : Fin d → ℂ)) P = 0)
    (hsimple : MvPolynomial.eval (fun i => i.elim c (0 : Fin d → ℂ))
      (MvPolynomial.pderiv none P) ≠ 0) :
    ∃ (U : Set (Fin d → ℂ)) (V : Set ((Fin d → ℂ) × ℂ))
      (f : (Fin d → ℂ) → ℂ),
      IsOpen U ∧ (0 : Fin d → ℂ) ∈ U ∧
      IsOpen V ∧ ((0 : Fin d → ℂ), c) ∈ V ∧
      AnalyticOnNhd ℂ f U ∧ f 0 = c ∧
      ∃ e : ↥(V ∩ branchHypersurface d P) ≃ₜ ↥U,
        (∀ p, (e p : Fin d → ℂ) = (p : (Fin d → ℂ) × ℂ).1) ∧
        (∀ z, (e.symm z : (Fin d → ℂ) × ℂ) = ((z : Fin d → ℂ), f z)) ∧
        ∀ (r : Fin d → ℝ) (hr : ∀ j, 0 < r j)
          (hpolydisk : ∀ z : Fin d → ℂ, (∀ j, ‖z j‖ ≤ r j) → z ∈ U)
          (n : Fin d → ℕ),
          TorusIntegrable (fun z => f z * ∏ j, (z j) ^ (-((n j : ℤ) + 1))) 0 r ∧
          branchCoefficient d f n = ((2 * Real.pi * Complex.I) ^ d)⁻¹ *
            torusIntegral (fun z => f z * ∏ j, (z j) ^ (-((n j : ℤ) + 1))) 0 r
    := by
  cases d with
  | zero => simp at hd
  | succ d =>
      obtain ⟨U, V, f, hU, hU0, hV, hV0, hf, hf0, e, he, hei⟩ :=
        polynomial_local_branch (d + 1) P c hroot hsimple
      refine ⟨U, V, f, hU, hU0, hV, hV0, hf, hf0, e, he, hei, ?_⟩
      intro r hr hpolydisk n
      refine ⟨branch_torus_integrable (d + 1) U f hf r hr hpolydisk n, ?_⟩
      rw [torus_coefficient_formula (d + 1) U hU f hf r hr hpolydisk n]
      have hT : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      exact (inv_mul_cancel_left₀ (pow_ne_zero (d + 1) hT) _).symm

end MathlibExt.Combinatorics.CoefficientIntegralsWanted

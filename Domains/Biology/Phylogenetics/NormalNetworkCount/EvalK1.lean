/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.NormalNetworkCount.EvalBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The sum over placements for 1 reticulation

The acyclic placements of the 2 marks are listed explicitly (1 of them). Up to renaming
the marks, their blocks fall into 2 classes (a number of marks and a set of forbidden
pairs); the series of each class, and of every subset of its marks, is a rational function of the
binary-tree series `bb`, obtained from `egf_rec_list`. Summing the products over the placements
gives `sum_mul_sqrtSeries`.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulationNetworkCounts.Eval.K1

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts Eval PowerSeries

-- The binary-tree series in `K`.
private noncomputable abbrev bb : K := ι (markedTreeEGF (μ := NetMark 1) (fun _ _ => False) ∅)

private theorem hne : (2 : K) - bb ^ 2 ≠ 0 := two_sub_ne_zero (μ := NetMark 1) _

-- The sets of marks at the positions given by the bits of the index.
private abbrev s0 : Finset (NetMark 1) := ∅
private abbrev s1 : Finset (NetMark 1) := {.attach 0}
private abbrev s2 : Finset (NetMark 1) := {.green 0}
private abbrev s3 : Finset (NetMark 1) := {.attach 0, .green 0}

-- Class 0: 2 marks, forbidden pairs [(0, 1), (1, 0)] (by position).
private abbrev rel0 : List (NetMark 1 × NetMark 1) := [(.attach 0, .green 0),
  (.green 0, .attach 0)]

private theorem T0_0 : ι (markedTreeEGF (relOfList rel0) s0) = bb :=
  congrArg ι (markedTreeEGF_empty_congr _ _)

private theorem T0_1 : ι (markedTreeEGF (relOfList rel0) s1) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel0) s1 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s1) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_2 : ι (markedTreeEGF (relOfList rel0) s2) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel0) s2 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s2) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_3 : ι (markedTreeEGF (relOfList rel0) s3) =
    (8 * bb ^ 5) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel0) s3 (by decide)
    []
    (by decide) (by decide)
    [(s2, s1), (s1, s2)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_1, T0_2] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s3) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

-- Class 1: 0 marks, forbidden pairs [] (by position).
private abbrev rel1 : List (NetMark 1 × NetMark 1) := []

private theorem T1_0 : ι (markedTreeEGF (relOfList rel1) s0) = bb :=
  congrArg ι (markedTreeEGF_empty_congr _ _)

-- The acyclic placements: the block of the mark at each position.
private abbrev Dc0 : List (List (Option (Fin 1))) :=
  [[none, none]]

private abbrev Dl : List (List (Option (Fin 1))) :=
  Dc0

private theorem complete_aux : ∀ a0 a1 : Option (Fin 1),
    acyclicB (mkD [a0, a1]) = true → [a0, a1] ∈ Dl := by
  decide

private theorem hcomplete :
    ∀ D : NetMark 1 → Option (Fin 1), acyclicB D = true → D ∈ Dl.map mkD := by
  intro D hD
  have e : D = mkD [D (.attach 0), D (.green 0)] := by
    funext x
    cases x with
    | green i => fin_cases i; rfl
    | attach i => fin_cases i; rfl
  rw [e] at hD ⊢
  exact List.mem_map_of_mem (complete_aux _ _ hD)

private theorem hsound : ∀ v ∈ Dl, acyclicB (mkD (k := 1) v) = true := by decide +kernel

private theorem hnd : (Dl.map (mkD (k := 1))).Nodup := by
  have hv : ∀ v ∈ Dl, v = [mkD v (.attach 0), mkD v (.green 0)] := by
    decide +kernel
  refine List.Nodup.map_on (fun x hx y hy hxy => ?_) (by decide +kernel)
  rw [hv x hx, hv y hy, hxy]

private theorem blk0_n :
    markedTreeEGF (forbidden (mkD (k := 1) [none, none]))
      (placedIn (mkD [none, none]) (none)) =
      markedTreeEGF (relOfList rel0) s3 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk0_0 :
    markedTreeEGF (forbidden (mkD (k := 1) [none, none]))
      (placedIn (mkD [none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0] (by decide) _ _ (by decide) (by decide)

-- The series of class 0.
private noncomputable abbrev T0 : PowerSeries ℚ := markedTreeEGF (relOfList rel0) s3

-- The series of class 1.
private noncomputable abbrev T1 : PowerSeries ℚ := markedTreeEGF (relOfList rel1) s0

private theorem term0 :
    X ^ 1 * ∏ b : Option (Fin 1),
      markedTreeEGF (forbidden (mkD (k := 1) [none, none]))
        (placedIn (mkD [none, none]) b) =
      X ^ 1 * (T0 * T1) := by
  simp only [Fintype.prod_option, Fin.prod_univ_one]
  rw [blk0_n, blk0_0]

private theorem chunk0 :
    (Dc0.map fun v => X ^ 1 * ∏ b : Option (Fin 1),
      markedTreeEGF (forbidden (mkD (k := 1) v)) (placedIn (mkD v) b)).sum =
      X ^ 1 * (T0 * T1) := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [term0]
  ring

open Classical in
private theorem sum_eq :
    ∑ D ∈ Finset.univ.filter (fun D : NetMark 1 → Option (Fin 1) => BlockAcyclic D),
      X ^ 1 * ∏ b : Option (Fin 1), markedTreeEGF (forbidden D) (placedIn D b) =
      1 * X ^ 1 * (T0 * T1) := by
  rw [sum_filter_acyclic_eq _ Dl hcomplete hsound hnd]
  rw [chunk0]
  ring

open Classical in
-- The sum over the acyclic placements, multiplied by `√(1 - 2X²) ^ 3`.
theorem sum_mul_sqrtSeries :
    (∑ D ∈ Finset.univ.filter (fun D : NetMark 1 → Option (Fin 1) => BlockAcyclic D),
      PowerSeries.X ^ 1 * ∏ b : Option (Fin 1), markedTreeEGF (forbidden D) (placedIn D b)) *
        sqrtSeries ^ 3 =
      PowerSeries.C (2 : ℚ) *
        (X * ((2 - 3 * X ^ 2) - (2 - X ^ 2) * sqrtSeries)) := by
  rw [sum_eq, sqrtSeries_eq (μ := NetMark 1) (fun _ _ => False)]
  apply ι_injective
  simp only [map_mul, map_sub, map_pow, map_one, map_ofNat]
  unfold T0 T1
  rw [T0_3, T1_0]
  have hx := ι_X_mul (μ := NetMark 1) (fun _ _ => False)
  have h2 := hne
  have h3 : (2 : K) + bb ^ 2 ≠ 0 := two_add_ne_zero (μ := NetMark 1) _
  have hx' : ι PowerSeries.X = 2 * bb / (2 + bb ^ 2) := by rw [eq_div_iff h3]; exact hx
  rw [hx']
  field_simp
  ring

end Domains.Biology.Phylogenetics.FewReticulationNetworkCounts.Eval.K1

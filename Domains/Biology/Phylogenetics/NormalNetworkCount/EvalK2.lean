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
# The sum over placements for 2 reticulations

The acyclic placements of the 4 marks are listed explicitly (7 of them). Up to renaming
the marks, their blocks fall into 5 classes (a number of marks and a set of forbidden
pairs); the series of each class, and of every subset of its marks, is a rational function of the
binary-tree series `bb`, obtained from `egf_rec_list`. Summing the products over the placements
gives `sum_mul_sqrtSeries`.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulationNetworkCounts.Eval.K2

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts Eval PowerSeries

-- The binary-tree series in `K`.
private noncomputable abbrev bb : K := ι (markedTreeEGF (μ := NetMark 2) (fun _ _ => False) ∅)

private theorem hne : (2 : K) - bb ^ 2 ≠ 0 := two_sub_ne_zero (μ := NetMark 2) _

-- The sets of marks at the positions given by the bits of the index.
private abbrev s0 : Finset (NetMark 2) := ∅
private abbrev s1 : Finset (NetMark 2) := {.attach 0}
private abbrev s2 : Finset (NetMark 2) := {.green 0}
private abbrev s3 : Finset (NetMark 2) := {.attach 0, .green 0}
private abbrev s4 : Finset (NetMark 2) := {.attach 1}
private abbrev s5 : Finset (NetMark 2) := {.attach 0, .attach 1}
private abbrev s6 : Finset (NetMark 2) := {.green 0, .attach 1}
private abbrev s7 : Finset (NetMark 2) := {.attach 0, .green 0, .attach 1}
private abbrev s8 : Finset (NetMark 2) := {.green 1}
private abbrev s9 : Finset (NetMark 2) := {.attach 0, .green 1}
private abbrev s10 : Finset (NetMark 2) := {.green 0, .green 1}
private abbrev s11 : Finset (NetMark 2) := {.attach 0, .green 0, .green 1}
private abbrev s12 : Finset (NetMark 2) := {.attach 1, .green 1}
private abbrev s13 : Finset (NetMark 2) := {.attach 0, .attach 1, .green 1}
private abbrev s14 : Finset (NetMark 2) := {.green 0, .attach 1, .green 1}
private abbrev s15 : Finset (NetMark 2) := {.attach 0, .green 0, .attach 1, .green 1}

-- Class 0: 4 marks, forbidden pairs [(0, 1), (1, 0), (2, 3), (3, 2)] (by position).
private abbrev rel0 : List (NetMark 2 × NetMark 2) := [(.attach 0, .green 0),
  (.green 0, .attach 0), (.attach 1, .green 1), (.green 1, .attach 1)]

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

private theorem T0_4 : ι (markedTreeEGF (relOfList rel0) s4) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel0) s4 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s4) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_5 : ι (markedTreeEGF (relOfList rel0) s5) =
    (16 * bb ^ 3) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel0) s5 (by decide)
    [s4, s1]
    (by decide) (by decide)
    [(s4, s1), (s1, s4)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_1, T0_4] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s5) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_6 : ι (markedTreeEGF (relOfList rel0) s6) =
    (16 * bb ^ 3) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel0) s6 (by decide)
    [s4, s2]
    (by decide) (by decide)
    [(s4, s2), (s2, s4)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_2, T0_4] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s6) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_7 : ι (markedTreeEGF (relOfList rel0) s7) =
    (160 * bb ^ 6 + 16 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel0) s7 (by decide)
    [s3]
    (by decide) (by decide)
    [(s6, s1), (s5, s2), (s4, s3), (s3, s4), (s2, s5), (s1, s6)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_1, T0_2, T0_3, T0_4, T0_5, T0_6] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s7) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_8 : ι (markedTreeEGF (relOfList rel0) s8) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel0) s8 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s8) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_9 : ι (markedTreeEGF (relOfList rel0) s9) =
    (16 * bb ^ 3) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel0) s9 (by decide)
    [s8, s1]
    (by decide) (by decide)
    [(s8, s1), (s1, s8)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_1, T0_8] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s9) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_10 : ι (markedTreeEGF (relOfList rel0) s10) =
    (16 * bb ^ 3) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel0) s10 (by decide)
    [s8, s2]
    (by decide) (by decide)
    [(s8, s2), (s2, s8)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_2, T0_8] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s10) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_11 : ι (markedTreeEGF (relOfList rel0) s11) =
    (160 * bb ^ 6 + 16 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel0) s11 (by decide)
    [s3]
    (by decide) (by decide)
    [(s10, s1), (s9, s2), (s8, s3), (s3, s8), (s2, s9), (s1, s10)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_1, T0_2, T0_3, T0_8, T0_9, T0_10] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s11) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_12 : ι (markedTreeEGF (relOfList rel0) s12) =
    (8 * bb ^ 5) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel0) s12 (by decide)
    []
    (by decide) (by decide)
    [(s8, s4), (s4, s8)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_4, T0_8] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s12) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_13 : ι (markedTreeEGF (relOfList rel0) s13) =
    (160 * bb ^ 6 + 16 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel0) s13 (by decide)
    [s12]
    (by decide) (by decide)
    [(s12, s1), (s9, s4), (s8, s5), (s5, s8), (s4, s9), (s1, s12)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_1, T0_4, T0_5, T0_8, T0_9, T0_12] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s13) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_14 : ι (markedTreeEGF (relOfList rel0) s14) =
    (160 * bb ^ 6 + 16 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel0) s14 (by decide)
    [s12]
    (by decide) (by decide)
    [(s12, s2), (s10, s4), (s8, s6), (s6, s8), (s4, s10), (s2, s12)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_2, T0_4, T0_6, T0_8, T0_10, T0_12] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s14) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_15 : ι (markedTreeEGF (relOfList rel0) s15) =
    (1024 * bb ^ 7 + 2560 * bb ^ 9 + 384 * bb ^ 11) / (2 - bb ^ 2) ^ 7 := by
  have h := egf_rec_list (relOfList rel0) s15 (by decide)
    []
    (by decide) (by decide)
    [(s14, s1), (s13, s2), (s12, s3), (s11, s4), (s10, s5), (s9, s6), (s8, s7), (s7, s8),
      (s6, s9), (s5, s10), (s4, s11), (s3, s12), (s2, s13), (s1, s14)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_1, T0_2, T0_3, T0_4, T0_5, T0_6, T0_7, T0_8, T0_9, T0_10, T0_11, T0_12, T0_13,
    T0_14] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s15) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

-- Class 1: 0 marks, forbidden pairs [] (by position).
private abbrev rel1 : List (NetMark 2 × NetMark 2) := []

private theorem T1_0 : ι (markedTreeEGF (relOfList rel1) s0) = bb :=
  congrArg ι (markedTreeEGF_empty_congr _ _)

-- Class 2: 3 marks, forbidden pairs [(0, 1), (0, 2), (1, 2), (2, 1)] (by position).
private abbrev rel2 : List (NetMark 2 × NetMark 2) := [(.attach 0, .green 0),
  (.attach 0, .attach 1), (.green 0, .attach 1), (.attach 1, .green 0)]

private theorem T2_0 : ι (markedTreeEGF (relOfList rel2) s0) = bb :=
  congrArg ι (markedTreeEGF_empty_congr _ _)

private theorem T2_1 : ι (markedTreeEGF (relOfList rel2) s1) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel2) s1 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T2_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel2) s1) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T2_2 : ι (markedTreeEGF (relOfList rel2) s2) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel2) s2 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T2_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel2) s2) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T2_3 : ι (markedTreeEGF (relOfList rel2) s3) =
    (8 * bb ^ 3 + 4 * bb ^ 5) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel2) s3 (by decide)
    [s1]
    (by decide) (by decide)
    [(s2, s1), (s1, s2)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T2_0, T2_1, T2_2] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel2) s3) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T2_4 : ι (markedTreeEGF (relOfList rel2) s4) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel2) s4 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T2_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel2) s4) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T2_5 : ι (markedTreeEGF (relOfList rel2) s5) =
    (8 * bb ^ 3 + 4 * bb ^ 5) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel2) s5 (by decide)
    [s1]
    (by decide) (by decide)
    [(s4, s1), (s1, s4)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T2_0, T2_1, T2_4] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel2) s5) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T2_6 : ι (markedTreeEGF (relOfList rel2) s6) =
    (8 * bb ^ 5) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel2) s6 (by decide)
    []
    (by decide) (by decide)
    [(s4, s2), (s2, s4)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T2_0, T2_2, T2_4] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel2) s6) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T2_7 : ι (markedTreeEGF (relOfList rel2) s7) =
    (64 * bb ^ 6 + 64 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel2) s7 (by decide)
    []
    (by decide) (by decide)
    [(s6, s1), (s5, s2), (s4, s3), (s3, s4), (s2, s5), (s1, s6)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T2_0, T2_1, T2_2, T2_3, T2_4, T2_5, T2_6] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel2) s7) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

-- Class 3: 1 marks, forbidden pairs [] (by position).
private abbrev rel3 : List (NetMark 2 × NetMark 2) := []

private theorem T3_0 : ι (markedTreeEGF (relOfList rel3) s0) = bb :=
  congrArg ι (markedTreeEGF_empty_congr _ _)

private theorem T3_1 : ι (markedTreeEGF (relOfList rel3) s1) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel3) s1 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T3_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel3) s1) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

-- Class 4: 2 marks, forbidden pairs [(0, 1), (1, 0)] (by position).
private abbrev rel4 : List (NetMark 2 × NetMark 2) := [(.attach 0, .green 0),
  (.green 0, .attach 0)]

private theorem T4_0 : ι (markedTreeEGF (relOfList rel4) s0) = bb :=
  congrArg ι (markedTreeEGF_empty_congr _ _)

private theorem T4_1 : ι (markedTreeEGF (relOfList rel4) s1) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel4) s1 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T4_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel4) s1) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T4_2 : ι (markedTreeEGF (relOfList rel4) s2) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel4) s2 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T4_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel4) s2) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T4_3 : ι (markedTreeEGF (relOfList rel4) s3) =
    (8 * bb ^ 5) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel4) s3 (by decide)
    []
    (by decide) (by decide)
    [(s2, s1), (s1, s2)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T4_0, T4_1, T4_2] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel4) s3) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

-- The acyclic placements: the block of the mark at each position.
private abbrev Dc0 : List (List (Option (Fin 2))) :=
  [[none, none, none, none], [none, none, none, some 0], [none, none, some 0, none],
   [none, none, some 0, some 0], [none, some 1, none, none], [some 1, none, none, none],
   [some 1, some 1, none, none]]

private abbrev Dl : List (List (Option (Fin 2))) :=
  Dc0

private theorem complete_aux : ∀ a0 a1 a2 a3 : Option (Fin 2),
    acyclicB (mkD [a0, a1, a2, a3]) = true → [a0, a1, a2, a3] ∈ Dl := by
  decide

private theorem hcomplete :
    ∀ D : NetMark 2 → Option (Fin 2), acyclicB D = true → D ∈ Dl.map mkD := by
  intro D hD
  have e : D = mkD [D (.attach 0), D (.green 0), D (.attach 1), D (.green 1)] := by
    funext x
    cases x with
    | green i => fin_cases i <;> rfl
    | attach i => fin_cases i <;> rfl
  rw [e] at hD ⊢
  exact List.mem_map_of_mem (complete_aux _ _ _ _ hD)

private theorem hsound : ∀ v ∈ Dl, acyclicB (mkD (k := 2) v) = true := by decide +kernel

private theorem hnd : (Dl.map (mkD (k := 2))).Nodup := by
  have hv : ∀ v ∈ Dl, v = [mkD v (.attach 0), mkD v (.green 0), mkD v (.attach 1),
      mkD v (.green 1)] := by
    decide +kernel
  refine List.Nodup.map_on (fun x hx y hy hxy => ?_) (by decide +kernel)
  rw [hv x hx, hv y hy, hxy]

private theorem blk0_n :
    markedTreeEGF (forbidden (mkD (k := 2) [none, none, none, none]))
      (placedIn (mkD [none, none, none, none]) (none)) =
      markedTreeEGF (relOfList rel0) s15 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk0_0 :
    markedTreeEGF (forbidden (mkD (k := 2) [none, none, none, none]))
      (placedIn (mkD [none, none, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk0_1 :
    markedTreeEGF (forbidden (mkD (k := 2) [none, none, none, none]))
      (placedIn (mkD [none, none, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk1_n :
    markedTreeEGF (forbidden (mkD (k := 2) [none, none, none, some 0]))
      (placedIn (mkD [none, none, none, some 0]) (none)) =
      markedTreeEGF (relOfList rel2) s7 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk1_0 :
    markedTreeEGF (forbidden (mkD (k := 2) [none, none, none, some 0]))
      (placedIn (mkD [none, none, none, some 0]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk1_1 :
    markedTreeEGF (forbidden (mkD (k := 2) [none, none, none, some 0]))
      (placedIn (mkD [none, none, none, some 0]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk2_n :
    markedTreeEGF (forbidden (mkD (k := 2) [none, none, some 0, none]))
      (placedIn (mkD [none, none, some 0, none]) (none)) =
      markedTreeEGF (relOfList rel2) s7 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk2_0 :
    markedTreeEGF (forbidden (mkD (k := 2) [none, none, some 0, none]))
      (placedIn (mkD [none, none, some 0, none]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk2_1 :
    markedTreeEGF (forbidden (mkD (k := 2) [none, none, some 0, none]))
      (placedIn (mkD [none, none, some 0, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk3_n :
    markedTreeEGF (forbidden (mkD (k := 2) [none, none, some 0, some 0]))
      (placedIn (mkD [none, none, some 0, some 0]) (none)) =
      markedTreeEGF (relOfList rel4) s3 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk3_0 :
    markedTreeEGF (forbidden (mkD (k := 2) [none, none, some 0, some 0]))
      (placedIn (mkD [none, none, some 0, some 0]) (some 0)) =
      markedTreeEGF (relOfList rel4) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 0,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk3_1 :
    markedTreeEGF (forbidden (mkD (k := 2) [none, none, some 0, some 0]))
      (placedIn (mkD [none, none, some 0, some 0]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk4_n :
    markedTreeEGF (forbidden (mkD (k := 2) [none, some 1, none, none]))
      (placedIn (mkD [none, some 1, none, none]) (none)) =
      markedTreeEGF (relOfList rel2) s7 :=
  egf_forbidden_perm _ _ [.attach 0, .green 1, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk4_0 :
    markedTreeEGF (forbidden (mkD (k := 2) [none, some 1, none, none]))
      (placedIn (mkD [none, some 1, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk4_1 :
    markedTreeEGF (forbidden (mkD (k := 2) [none, some 1, none, none]))
      (placedIn (mkD [none, some 1, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 0, .attach 1,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk5_n :
    markedTreeEGF (forbidden (mkD (k := 2) [some 1, none, none, none]))
      (placedIn (mkD [some 1, none, none, none]) (none)) =
      markedTreeEGF (relOfList rel2) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 0, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk5_0 :
    markedTreeEGF (forbidden (mkD (k := 2) [some 1, none, none, none]))
      (placedIn (mkD [some 1, none, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk5_1 :
    markedTreeEGF (forbidden (mkD (k := 2) [some 1, none, none, none]))
      (placedIn (mkD [some 1, none, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk6_n :
    markedTreeEGF (forbidden (mkD (k := 2) [some 1, some 1, none, none]))
      (placedIn (mkD [some 1, some 1, none, none]) (none)) =
      markedTreeEGF (relOfList rel4) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 0,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk6_0 :
    markedTreeEGF (forbidden (mkD (k := 2) [some 1, some 1, none, none]))
      (placedIn (mkD [some 1, some 1, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk6_1 :
    markedTreeEGF (forbidden (mkD (k := 2) [some 1, some 1, none, none]))
      (placedIn (mkD [some 1, some 1, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel4) s3 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1,
    .green 1] (by decide) _ _ (by decide) (by decide)

-- The series of class 0.
private noncomputable abbrev T0 : PowerSeries ℚ := markedTreeEGF (relOfList rel0) s15

-- The series of class 1.
private noncomputable abbrev T1 : PowerSeries ℚ := markedTreeEGF (relOfList rel1) s0

-- The series of class 2.
private noncomputable abbrev T2 : PowerSeries ℚ := markedTreeEGF (relOfList rel2) s7

-- The series of class 3.
private noncomputable abbrev T3 : PowerSeries ℚ := markedTreeEGF (relOfList rel3) s1

-- The series of class 4.
private noncomputable abbrev T4 : PowerSeries ℚ := markedTreeEGF (relOfList rel4) s3

private theorem term0 :
    X ^ 2 * ∏ b : Option (Fin 2),
      markedTreeEGF (forbidden (mkD (k := 2) [none, none, none, none]))
        (placedIn (mkD [none, none, none, none]) b) =
      X ^ 2 * (T0 * (T1 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_two]
  rw [blk0_n, blk0_0, blk0_1]

private theorem term1 :
    X ^ 2 * ∏ b : Option (Fin 2),
      markedTreeEGF (forbidden (mkD (k := 2) [none, none, none, some 0]))
        (placedIn (mkD [none, none, none, some 0]) b) =
      X ^ 2 * (T2 * (T3 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_two]
  rw [blk1_n, blk1_0, blk1_1]

private theorem term2 :
    X ^ 2 * ∏ b : Option (Fin 2),
      markedTreeEGF (forbidden (mkD (k := 2) [none, none, some 0, none]))
        (placedIn (mkD [none, none, some 0, none]) b) =
      X ^ 2 * (T2 * (T3 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_two]
  rw [blk2_n, blk2_0, blk2_1]

private theorem term3 :
    X ^ 2 * ∏ b : Option (Fin 2),
      markedTreeEGF (forbidden (mkD (k := 2) [none, none, some 0, some 0]))
        (placedIn (mkD [none, none, some 0, some 0]) b) =
      X ^ 2 * (T4 * (T4 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_two]
  rw [blk3_n, blk3_0, blk3_1]

private theorem term4 :
    X ^ 2 * ∏ b : Option (Fin 2),
      markedTreeEGF (forbidden (mkD (k := 2) [none, some 1, none, none]))
        (placedIn (mkD [none, some 1, none, none]) b) =
      X ^ 2 * (T2 * (T1 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_two]
  rw [blk4_n, blk4_0, blk4_1]

private theorem term5 :
    X ^ 2 * ∏ b : Option (Fin 2),
      markedTreeEGF (forbidden (mkD (k := 2) [some 1, none, none, none]))
        (placedIn (mkD [some 1, none, none, none]) b) =
      X ^ 2 * (T2 * (T1 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_two]
  rw [blk5_n, blk5_0, blk5_1]

private theorem term6 :
    X ^ 2 * ∏ b : Option (Fin 2),
      markedTreeEGF (forbidden (mkD (k := 2) [some 1, some 1, none, none]))
        (placedIn (mkD [some 1, some 1, none, none]) b) =
      X ^ 2 * (T4 * (T1 * T4)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_two]
  rw [blk6_n, blk6_0, blk6_1]

private theorem chunk0 :
    (Dc0.map fun v => X ^ 2 * ∏ b : Option (Fin 2),
      markedTreeEGF (forbidden (mkD (k := 2) v)) (placedIn (mkD v) b)).sum =
      X ^ 2 * (T0 * (T1 * T1)) + X ^ 2 * (T2 * (T3 * T1)) + X ^ 2 * (T2 * (T3 * T1)) +
        X ^ 2 * (T4 * (T4 * T1)) + X ^ 2 * (T2 * (T1 * T3)) + X ^ 2 * (T2 * (T1 * T3)) +
        X ^ 2 * (T4 * (T1 * T4)) := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [term0, term1, term2, term3, term4, term5, term6]
  ring

open Classical in
private theorem sum_eq :
    ∑ D ∈ Finset.univ.filter (fun D : NetMark 2 → Option (Fin 2) => BlockAcyclic D),
      X ^ 2 * ∏ b : Option (Fin 2), markedTreeEGF (forbidden D) (placedIn D b) =
      1 * X ^ 2 * (T0 * (T1 * T1)) + 2 * X ^ 2 * (T2 * (T3 * T1)) +
        1 * X ^ 2 * (T4 * (T4 * T1)) + 2 * X ^ 2 * (T2 * (T1 * T3)) +
        1 * X ^ 2 * (T4 * (T1 * T4)) := by
  rw [sum_filter_acyclic_eq _ Dl hcomplete hsound hnd]
  rw [chunk0]
  ring

open Classical in
-- The sum over the acyclic placements, multiplied by `√(1 - 2X²) ^ 7`.
theorem sum_mul_sqrtSeries :
    (∑ D ∈ Finset.univ.filter (fun D : NetMark 2 → Option (Fin 2) => BlockAcyclic D),
      PowerSeries.X ^ 2 * ∏ b : Option (Fin 2), markedTreeEGF (forbidden D) (placedIn D b)) *
        sqrtSeries ^ 7 =
      PowerSeries.C (8 : ℚ) *
        (X * ((11 * (X ^ 2) ^ 4 - 66 * (X ^ 2) ^ 3 +
              50 * (X ^ 2) ^ 2 - 8 * X ^ 2) -
            (-28 * (X ^ 2) ^ 3 + 42 * (X ^ 2) ^ 2 - 8 * X ^ 2) *
              sqrtSeries)) := by
  rw [sum_eq, sqrtSeries_eq (μ := NetMark 2) (fun _ _ => False)]
  apply ι_injective
  simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, map_neg]
  unfold T0 T1 T2 T3 T4
  rw [T0_15, T1_0, T2_7, T3_1, T4_3]
  have hx := ι_X_mul (μ := NetMark 2) (fun _ _ => False)
  have h2 := hne
  have h3 : (2 : K) + bb ^ 2 ≠ 0 := two_add_ne_zero (μ := NetMark 2) _
  have hx' : ι PowerSeries.X = 2 * bb / (2 + bb ^ 2) := by rw [eq_div_iff h3]; exact hx
  rw [hx']
  field_simp
  ring

end Domains.Biology.Phylogenetics.FewReticulationNetworkCounts.Eval.K2

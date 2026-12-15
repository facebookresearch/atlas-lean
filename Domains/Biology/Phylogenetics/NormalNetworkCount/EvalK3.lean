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
# The sum over placements for 3 reticulations

The acyclic placements of the 6 marks are listed explicitly (142 of them). Up to renaming
the marks, their blocks fall into 12 classes (a number of marks and a set of forbidden
pairs); the series of each class, and of every subset of its marks, is a rational function of the
binary-tree series `bb`, obtained from `egf_rec_list`. Summing the products over the placements
gives `sum_mul_sqrtSeries`.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulationNetworkCounts.Eval.K3

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts Eval PowerSeries

-- The binary-tree series in `K`.
private noncomputable abbrev bb : K := ι (markedTreeEGF (μ := NetMark 3) (fun _ _ => False) ∅)

private theorem hne : (2 : K) - bb ^ 2 ≠ 0 := two_sub_ne_zero (μ := NetMark 3) _

-- The sets of marks at the positions given by the bits of the index.
private abbrev s0 : Finset (NetMark 3) := ∅
private abbrev s1 : Finset (NetMark 3) := {.attach 0}
private abbrev s2 : Finset (NetMark 3) := {.green 0}
private abbrev s3 : Finset (NetMark 3) := {.attach 0, .green 0}
private abbrev s4 : Finset (NetMark 3) := {.attach 1}
private abbrev s5 : Finset (NetMark 3) := {.attach 0, .attach 1}
private abbrev s6 : Finset (NetMark 3) := {.green 0, .attach 1}
private abbrev s7 : Finset (NetMark 3) := {.attach 0, .green 0, .attach 1}
private abbrev s8 : Finset (NetMark 3) := {.green 1}
private abbrev s9 : Finset (NetMark 3) := {.attach 0, .green 1}
private abbrev s10 : Finset (NetMark 3) := {.green 0, .green 1}
private abbrev s11 : Finset (NetMark 3) := {.attach 0, .green 0, .green 1}
private abbrev s12 : Finset (NetMark 3) := {.attach 1, .green 1}
private abbrev s13 : Finset (NetMark 3) := {.attach 0, .attach 1, .green 1}
private abbrev s14 : Finset (NetMark 3) := {.green 0, .attach 1, .green 1}
private abbrev s15 : Finset (NetMark 3) := {.attach 0, .green 0, .attach 1, .green 1}
private abbrev s16 : Finset (NetMark 3) := {.attach 2}
private abbrev s17 : Finset (NetMark 3) := {.attach 0, .attach 2}
private abbrev s18 : Finset (NetMark 3) := {.green 0, .attach 2}
private abbrev s19 : Finset (NetMark 3) := {.attach 0, .green 0, .attach 2}
private abbrev s20 : Finset (NetMark 3) := {.attach 1, .attach 2}
private abbrev s21 : Finset (NetMark 3) := {.attach 0, .attach 1, .attach 2}
private abbrev s22 : Finset (NetMark 3) := {.green 0, .attach 1, .attach 2}
private abbrev s23 : Finset (NetMark 3) := {.attach 0, .green 0, .attach 1, .attach 2}
private abbrev s24 : Finset (NetMark 3) := {.green 1, .attach 2}
private abbrev s25 : Finset (NetMark 3) := {.attach 0, .green 1, .attach 2}
private abbrev s26 : Finset (NetMark 3) := {.green 0, .green 1, .attach 2}
private abbrev s27 : Finset (NetMark 3) := {.attach 0, .green 0, .green 1, .attach 2}
private abbrev s28 : Finset (NetMark 3) := {.attach 1, .green 1, .attach 2}
private abbrev s29 : Finset (NetMark 3) := {.attach 0, .attach 1, .green 1, .attach 2}
private abbrev s30 : Finset (NetMark 3) := {.green 0, .attach 1, .green 1, .attach 2}
private abbrev s31 : Finset (NetMark 3) := {.attach 0, .green 0, .attach 1, .green 1, .attach 2}
private abbrev s32 : Finset (NetMark 3) := {.green 2}
private abbrev s33 : Finset (NetMark 3) := {.attach 0, .green 2}
private abbrev s34 : Finset (NetMark 3) := {.green 0, .green 2}
private abbrev s35 : Finset (NetMark 3) := {.attach 0, .green 0, .green 2}
private abbrev s36 : Finset (NetMark 3) := {.attach 1, .green 2}
private abbrev s37 : Finset (NetMark 3) := {.attach 0, .attach 1, .green 2}
private abbrev s38 : Finset (NetMark 3) := {.green 0, .attach 1, .green 2}
private abbrev s39 : Finset (NetMark 3) := {.attach 0, .green 0, .attach 1, .green 2}
private abbrev s40 : Finset (NetMark 3) := {.green 1, .green 2}
private abbrev s41 : Finset (NetMark 3) := {.attach 0, .green 1, .green 2}
private abbrev s42 : Finset (NetMark 3) := {.green 0, .green 1, .green 2}
private abbrev s43 : Finset (NetMark 3) := {.attach 0, .green 0, .green 1, .green 2}
private abbrev s44 : Finset (NetMark 3) := {.attach 1, .green 1, .green 2}
private abbrev s45 : Finset (NetMark 3) := {.attach 0, .attach 1, .green 1, .green 2}
private abbrev s46 : Finset (NetMark 3) := {.green 0, .attach 1, .green 1, .green 2}
private abbrev s47 : Finset (NetMark 3) := {.attach 0, .green 0, .attach 1, .green 1, .green 2}
private abbrev s48 : Finset (NetMark 3) := {.attach 2, .green 2}
private abbrev s49 : Finset (NetMark 3) := {.attach 0, .attach 2, .green 2}
private abbrev s50 : Finset (NetMark 3) := {.green 0, .attach 2, .green 2}
private abbrev s51 : Finset (NetMark 3) := {.attach 0, .green 0, .attach 2, .green 2}
private abbrev s52 : Finset (NetMark 3) := {.attach 1, .attach 2, .green 2}
private abbrev s53 : Finset (NetMark 3) := {.attach 0, .attach 1, .attach 2, .green 2}
private abbrev s54 : Finset (NetMark 3) := {.green 0, .attach 1, .attach 2, .green 2}
private abbrev s55 : Finset (NetMark 3) := {.attach 0, .green 0, .attach 1, .attach 2, .green 2}
private abbrev s56 : Finset (NetMark 3) := {.green 1, .attach 2, .green 2}
private abbrev s57 : Finset (NetMark 3) := {.attach 0, .green 1, .attach 2, .green 2}
private abbrev s58 : Finset (NetMark 3) := {.green 0, .green 1, .attach 2, .green 2}
private abbrev s59 : Finset (NetMark 3) := {.attach 0, .green 0, .green 1, .attach 2, .green 2}
private abbrev s60 : Finset (NetMark 3) := {.attach 1, .green 1, .attach 2, .green 2}
private abbrev s61 : Finset (NetMark 3) := {.attach 0, .attach 1, .green 1, .attach 2, .green 2}
private abbrev s62 : Finset (NetMark 3) := {.green 0, .attach 1, .green 1, .attach 2, .green 2}
private abbrev s63 : Finset (NetMark 3) := {.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2}

-- Class 0: 6 marks, forbidden pairs [(0, 1), (1, 0), (2, 3), (3, 2), (4, 5), (5, 4)] (by position).
private abbrev rel0 : List (NetMark 3 × NetMark 3) := [(.attach 0, .green 0),
  (.green 0, .attach 0), (.attach 1, .green 1), (.green 1, .attach 1), (.attach 2, .green 2),
  (.green 2, .attach 2)]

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

private theorem T0_16 : ι (markedTreeEGF (relOfList rel0) s16) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel0) s16 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s16) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_17 : ι (markedTreeEGF (relOfList rel0) s17) =
    (16 * bb ^ 3) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel0) s17 (by decide)
    [s16, s1]
    (by decide) (by decide)
    [(s16, s1), (s1, s16)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_1, T0_16] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s17) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_18 : ι (markedTreeEGF (relOfList rel0) s18) =
    (16 * bb ^ 3) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel0) s18 (by decide)
    [s16, s2]
    (by decide) (by decide)
    [(s16, s2), (s2, s16)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_2, T0_16] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s18) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_19 : ι (markedTreeEGF (relOfList rel0) s19) =
    (160 * bb ^ 6 + 16 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel0) s19 (by decide)
    [s3]
    (by decide) (by decide)
    [(s18, s1), (s17, s2), (s16, s3), (s3, s16), (s2, s17), (s1, s18)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_1, T0_2, T0_3, T0_16, T0_17, T0_18] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s19) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_20 : ι (markedTreeEGF (relOfList rel0) s20) =
    (16 * bb ^ 3) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel0) s20 (by decide)
    [s16, s4]
    (by decide) (by decide)
    [(s16, s4), (s4, s16)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_4, T0_16] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s20) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_21 : ι (markedTreeEGF (relOfList rel0) s21) =
    (192 * bb ^ 4 + 96 * bb ^ 6) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel0) s21 (by decide)
    [s20, s17, s5]
    (by decide) (by decide)
    [(s20, s1), (s17, s4), (s16, s5), (s5, s16), (s4, s17), (s1, s20)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_1, T0_4, T0_5, T0_16, T0_17, T0_20] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s21) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_22 : ι (markedTreeEGF (relOfList rel0) s22) =
    (192 * bb ^ 4 + 96 * bb ^ 6) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel0) s22 (by decide)
    [s20, s18, s6]
    (by decide) (by decide)
    [(s20, s2), (s18, s4), (s16, s6), (s6, s16), (s4, s18), (s2, s20)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_2, T0_4, T0_6, T0_16, T0_18, T0_20] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s22) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_23 : ι (markedTreeEGF (relOfList rel0) s23) =
    (3840 * bb ^ 7 + 1792 * bb ^ 9 + 64 * bb ^ 11) / (2 - bb ^ 2) ^ 7 := by
  have h := egf_rec_list (relOfList rel0) s23 (by decide)
    [s19, s7]
    (by decide) (by decide)
    [(s22, s1), (s21, s2), (s20, s3), (s19, s4), (s18, s5), (s17, s6), (s16, s7), (s7, s16),
      (s6, s17), (s5, s18), (s4, s19), (s3, s20), (s2, s21), (s1, s22)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_1, T0_2, T0_3, T0_4, T0_5, T0_6, T0_7, T0_16, T0_17, T0_18, T0_19, T0_20, T0_21,
    T0_22] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s23) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_24 : ι (markedTreeEGF (relOfList rel0) s24) =
    (16 * bb ^ 3) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel0) s24 (by decide)
    [s16, s8]
    (by decide) (by decide)
    [(s16, s8), (s8, s16)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_8, T0_16] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s24) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_25 : ι (markedTreeEGF (relOfList rel0) s25) =
    (192 * bb ^ 4 + 96 * bb ^ 6) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel0) s25 (by decide)
    [s24, s17, s9]
    (by decide) (by decide)
    [(s24, s1), (s17, s8), (s16, s9), (s9, s16), (s8, s17), (s1, s24)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_1, T0_8, T0_9, T0_16, T0_17, T0_24] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s25) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_26 : ι (markedTreeEGF (relOfList rel0) s26) =
    (192 * bb ^ 4 + 96 * bb ^ 6) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel0) s26 (by decide)
    [s24, s18, s10]
    (by decide) (by decide)
    [(s24, s2), (s18, s8), (s16, s10), (s10, s16), (s8, s18), (s2, s24)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_2, T0_8, T0_10, T0_16, T0_18, T0_24] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s26) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_27 : ι (markedTreeEGF (relOfList rel0) s27) =
    (3840 * bb ^ 7 + 1792 * bb ^ 9 + 64 * bb ^ 11) / (2 - bb ^ 2) ^ 7 := by
  have h := egf_rec_list (relOfList rel0) s27 (by decide)
    [s19, s11]
    (by decide) (by decide)
    [(s26, s1), (s25, s2), (s24, s3), (s19, s8), (s18, s9), (s17, s10), (s16, s11), (s11, s16),
      (s10, s17), (s9, s18), (s8, s19), (s3, s24), (s2, s25), (s1, s26)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_1, T0_2, T0_3, T0_8, T0_9, T0_10, T0_11, T0_16, T0_17, T0_18, T0_19, T0_24,
    T0_25, T0_26] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s27) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_28 : ι (markedTreeEGF (relOfList rel0) s28) =
    (160 * bb ^ 6 + 16 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel0) s28 (by decide)
    [s12]
    (by decide) (by decide)
    [(s24, s4), (s20, s8), (s16, s12), (s12, s16), (s8, s20), (s4, s24)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_4, T0_8, T0_12, T0_16, T0_20, T0_24] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s28) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_29 : ι (markedTreeEGF (relOfList rel0) s29) =
    (3840 * bb ^ 7 + 1792 * bb ^ 9 + 64 * bb ^ 11) / (2 - bb ^ 2) ^ 7 := by
  have h := egf_rec_list (relOfList rel0) s29 (by decide)
    [s28, s13]
    (by decide) (by decide)
    [(s28, s1), (s25, s4), (s24, s5), (s21, s8), (s20, s9), (s17, s12), (s16, s13), (s13, s16),
      (s12, s17), (s9, s20), (s8, s21), (s5, s24), (s4, s25), (s1, s28)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_1, T0_4, T0_5, T0_8, T0_9, T0_12, T0_13, T0_16, T0_17, T0_20, T0_21, T0_24,
    T0_25, T0_28] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s29) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_30 : ι (markedTreeEGF (relOfList rel0) s30) =
    (3840 * bb ^ 7 + 1792 * bb ^ 9 + 64 * bb ^ 11) / (2 - bb ^ 2) ^ 7 := by
  have h := egf_rec_list (relOfList rel0) s30 (by decide)
    [s28, s14]
    (by decide) (by decide)
    [(s28, s2), (s26, s4), (s24, s6), (s22, s8), (s20, s10), (s18, s12), (s16, s14), (s14, s16),
      (s12, s18), (s10, s20), (s8, s22), (s6, s24), (s4, s26), (s2, s28)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_2, T0_4, T0_6, T0_8, T0_10, T0_12, T0_14, T0_16, T0_18, T0_20, T0_22, T0_24,
    T0_26, T0_28] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s30) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_31 : ι (markedTreeEGF (relOfList rel0) s31) =
    (28672 * bb ^ 8 + 106496 * bb ^ 10 + 42496 * bb ^ 12
      + 2304 * bb ^ 14) / (2 - bb ^ 2) ^ 9 := by
  have h := egf_rec_list (relOfList rel0) s31 (by decide)
    [s15]
    (by decide) (by decide)
    ([(s30, s1), (s29, s2), (s28, s3), (s27, s4), (s26, s5), (s25, s6), (s24, s7), (s23, s8),
        (s22, s9), (s21, s10), (s20, s11), (s19, s12), (s18, s13), (s17, s14), (s16, s15),
        (s15, s16)]
      ++ [(s14, s17), (s13, s18), (s12, s19), (s11, s20), (s10, s21), (s9, s22), (s8, s23),
        (s7, s24), (s6, s25), (s5, s26), (s4, s27), (s3, s28), (s2, s29), (s1, s30)])
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at h
  rw [T0_0, T0_1, T0_2, T0_3, T0_4, T0_5, T0_6, T0_7, T0_8, T0_9, T0_10, T0_11, T0_12, T0_13,
    T0_14, T0_15, T0_16, T0_17, T0_18, T0_19, T0_20, T0_21, T0_22, T0_23, T0_24, T0_25, T0_26,
    T0_27, T0_28, T0_29, T0_30] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s31) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_32 : ι (markedTreeEGF (relOfList rel0) s32) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel0) s32 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s32) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_33 : ι (markedTreeEGF (relOfList rel0) s33) =
    (16 * bb ^ 3) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel0) s33 (by decide)
    [s32, s1]
    (by decide) (by decide)
    [(s32, s1), (s1, s32)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_1, T0_32] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s33) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_34 : ι (markedTreeEGF (relOfList rel0) s34) =
    (16 * bb ^ 3) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel0) s34 (by decide)
    [s32, s2]
    (by decide) (by decide)
    [(s32, s2), (s2, s32)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_2, T0_32] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s34) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_35 : ι (markedTreeEGF (relOfList rel0) s35) =
    (160 * bb ^ 6 + 16 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel0) s35 (by decide)
    [s3]
    (by decide) (by decide)
    [(s34, s1), (s33, s2), (s32, s3), (s3, s32), (s2, s33), (s1, s34)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_1, T0_2, T0_3, T0_32, T0_33, T0_34] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s35) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_36 : ι (markedTreeEGF (relOfList rel0) s36) =
    (16 * bb ^ 3) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel0) s36 (by decide)
    [s32, s4]
    (by decide) (by decide)
    [(s32, s4), (s4, s32)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_4, T0_32] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s36) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_37 : ι (markedTreeEGF (relOfList rel0) s37) =
    (192 * bb ^ 4 + 96 * bb ^ 6) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel0) s37 (by decide)
    [s36, s33, s5]
    (by decide) (by decide)
    [(s36, s1), (s33, s4), (s32, s5), (s5, s32), (s4, s33), (s1, s36)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_1, T0_4, T0_5, T0_32, T0_33, T0_36] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s37) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_38 : ι (markedTreeEGF (relOfList rel0) s38) =
    (192 * bb ^ 4 + 96 * bb ^ 6) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel0) s38 (by decide)
    [s36, s34, s6]
    (by decide) (by decide)
    [(s36, s2), (s34, s4), (s32, s6), (s6, s32), (s4, s34), (s2, s36)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_2, T0_4, T0_6, T0_32, T0_34, T0_36] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s38) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_39 : ι (markedTreeEGF (relOfList rel0) s39) =
    (3840 * bb ^ 7 + 1792 * bb ^ 9 + 64 * bb ^ 11) / (2 - bb ^ 2) ^ 7 := by
  have h := egf_rec_list (relOfList rel0) s39 (by decide)
    [s35, s7]
    (by decide) (by decide)
    [(s38, s1), (s37, s2), (s36, s3), (s35, s4), (s34, s5), (s33, s6), (s32, s7), (s7, s32),
      (s6, s33), (s5, s34), (s4, s35), (s3, s36), (s2, s37), (s1, s38)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_1, T0_2, T0_3, T0_4, T0_5, T0_6, T0_7, T0_32, T0_33, T0_34, T0_35, T0_36, T0_37,
    T0_38] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s39) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_40 : ι (markedTreeEGF (relOfList rel0) s40) =
    (16 * bb ^ 3) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel0) s40 (by decide)
    [s32, s8]
    (by decide) (by decide)
    [(s32, s8), (s8, s32)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_8, T0_32] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s40) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_41 : ι (markedTreeEGF (relOfList rel0) s41) =
    (192 * bb ^ 4 + 96 * bb ^ 6) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel0) s41 (by decide)
    [s40, s33, s9]
    (by decide) (by decide)
    [(s40, s1), (s33, s8), (s32, s9), (s9, s32), (s8, s33), (s1, s40)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_1, T0_8, T0_9, T0_32, T0_33, T0_40] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s41) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_42 : ι (markedTreeEGF (relOfList rel0) s42) =
    (192 * bb ^ 4 + 96 * bb ^ 6) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel0) s42 (by decide)
    [s40, s34, s10]
    (by decide) (by decide)
    [(s40, s2), (s34, s8), (s32, s10), (s10, s32), (s8, s34), (s2, s40)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_2, T0_8, T0_10, T0_32, T0_34, T0_40] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s42) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_43 : ι (markedTreeEGF (relOfList rel0) s43) =
    (3840 * bb ^ 7 + 1792 * bb ^ 9 + 64 * bb ^ 11) / (2 - bb ^ 2) ^ 7 := by
  have h := egf_rec_list (relOfList rel0) s43 (by decide)
    [s35, s11]
    (by decide) (by decide)
    [(s42, s1), (s41, s2), (s40, s3), (s35, s8), (s34, s9), (s33, s10), (s32, s11), (s11, s32),
      (s10, s33), (s9, s34), (s8, s35), (s3, s40), (s2, s41), (s1, s42)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_1, T0_2, T0_3, T0_8, T0_9, T0_10, T0_11, T0_32, T0_33, T0_34, T0_35, T0_40,
    T0_41, T0_42] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s43) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_44 : ι (markedTreeEGF (relOfList rel0) s44) =
    (160 * bb ^ 6 + 16 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel0) s44 (by decide)
    [s12]
    (by decide) (by decide)
    [(s40, s4), (s36, s8), (s32, s12), (s12, s32), (s8, s36), (s4, s40)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_4, T0_8, T0_12, T0_32, T0_36, T0_40] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s44) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_45 : ι (markedTreeEGF (relOfList rel0) s45) =
    (3840 * bb ^ 7 + 1792 * bb ^ 9 + 64 * bb ^ 11) / (2 - bb ^ 2) ^ 7 := by
  have h := egf_rec_list (relOfList rel0) s45 (by decide)
    [s44, s13]
    (by decide) (by decide)
    [(s44, s1), (s41, s4), (s40, s5), (s37, s8), (s36, s9), (s33, s12), (s32, s13), (s13, s32),
      (s12, s33), (s9, s36), (s8, s37), (s5, s40), (s4, s41), (s1, s44)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_1, T0_4, T0_5, T0_8, T0_9, T0_12, T0_13, T0_32, T0_33, T0_36, T0_37, T0_40,
    T0_41, T0_44] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s45) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_46 : ι (markedTreeEGF (relOfList rel0) s46) =
    (3840 * bb ^ 7 + 1792 * bb ^ 9 + 64 * bb ^ 11) / (2 - bb ^ 2) ^ 7 := by
  have h := egf_rec_list (relOfList rel0) s46 (by decide)
    [s44, s14]
    (by decide) (by decide)
    [(s44, s2), (s42, s4), (s40, s6), (s38, s8), (s36, s10), (s34, s12), (s32, s14), (s14, s32),
      (s12, s34), (s10, s36), (s8, s38), (s6, s40), (s4, s42), (s2, s44)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_2, T0_4, T0_6, T0_8, T0_10, T0_12, T0_14, T0_32, T0_34, T0_36, T0_38, T0_40,
    T0_42, T0_44] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s46) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_47 : ι (markedTreeEGF (relOfList rel0) s47) =
    (28672 * bb ^ 8 + 106496 * bb ^ 10 + 42496 * bb ^ 12
      + 2304 * bb ^ 14) / (2 - bb ^ 2) ^ 9 := by
  have h := egf_rec_list (relOfList rel0) s47 (by decide)
    [s15]
    (by decide) (by decide)
    ([(s46, s1), (s45, s2), (s44, s3), (s43, s4), (s42, s5), (s41, s6), (s40, s7), (s39, s8),
        (s38, s9), (s37, s10), (s36, s11), (s35, s12), (s34, s13), (s33, s14), (s32, s15),
        (s15, s32)]
      ++ [(s14, s33), (s13, s34), (s12, s35), (s11, s36), (s10, s37), (s9, s38), (s8, s39),
        (s7, s40), (s6, s41), (s5, s42), (s4, s43), (s3, s44), (s2, s45), (s1, s46)])
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at h
  rw [T0_0, T0_1, T0_2, T0_3, T0_4, T0_5, T0_6, T0_7, T0_8, T0_9, T0_10, T0_11, T0_12, T0_13,
    T0_14, T0_15, T0_32, T0_33, T0_34, T0_35, T0_36, T0_37, T0_38, T0_39, T0_40, T0_41, T0_42,
    T0_43, T0_44, T0_45, T0_46] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s47) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_48 : ι (markedTreeEGF (relOfList rel0) s48) =
    (8 * bb ^ 5) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel0) s48 (by decide)
    []
    (by decide) (by decide)
    [(s32, s16), (s16, s32)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_16, T0_32] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s48) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_49 : ι (markedTreeEGF (relOfList rel0) s49) =
    (160 * bb ^ 6 + 16 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel0) s49 (by decide)
    [s48]
    (by decide) (by decide)
    [(s48, s1), (s33, s16), (s32, s17), (s17, s32), (s16, s33), (s1, s48)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_1, T0_16, T0_17, T0_32, T0_33, T0_48] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s49) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_50 : ι (markedTreeEGF (relOfList rel0) s50) =
    (160 * bb ^ 6 + 16 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel0) s50 (by decide)
    [s48]
    (by decide) (by decide)
    [(s48, s2), (s34, s16), (s32, s18), (s18, s32), (s16, s34), (s2, s48)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_2, T0_16, T0_18, T0_32, T0_34, T0_48] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s50) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_51 : ι (markedTreeEGF (relOfList rel0) s51) =
    (1024 * bb ^ 7 + 2560 * bb ^ 9 + 384 * bb ^ 11) / (2 - bb ^ 2) ^ 7 := by
  have h := egf_rec_list (relOfList rel0) s51 (by decide)
    []
    (by decide) (by decide)
    [(s50, s1), (s49, s2), (s48, s3), (s35, s16), (s34, s17), (s33, s18), (s32, s19),
      (s19, s32), (s18, s33), (s17, s34), (s16, s35), (s3, s48), (s2, s49), (s1, s50)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_1, T0_2, T0_3, T0_16, T0_17, T0_18, T0_19, T0_32, T0_33, T0_34, T0_35, T0_48,
    T0_49, T0_50] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s51) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_52 : ι (markedTreeEGF (relOfList rel0) s52) =
    (160 * bb ^ 6 + 16 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel0) s52 (by decide)
    [s48]
    (by decide) (by decide)
    [(s48, s4), (s36, s16), (s32, s20), (s20, s32), (s16, s36), (s4, s48)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_4, T0_16, T0_20, T0_32, T0_36, T0_48] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s52) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_53 : ι (markedTreeEGF (relOfList rel0) s53) =
    (3840 * bb ^ 7 + 1792 * bb ^ 9 + 64 * bb ^ 11) / (2 - bb ^ 2) ^ 7 := by
  have h := egf_rec_list (relOfList rel0) s53 (by decide)
    [s52, s49]
    (by decide) (by decide)
    [(s52, s1), (s49, s4), (s48, s5), (s37, s16), (s36, s17), (s33, s20), (s32, s21),
      (s21, s32), (s20, s33), (s17, s36), (s16, s37), (s5, s48), (s4, s49), (s1, s52)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_1, T0_4, T0_5, T0_16, T0_17, T0_20, T0_21, T0_32, T0_33, T0_36, T0_37, T0_48,
    T0_49, T0_52] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s53) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_54 : ι (markedTreeEGF (relOfList rel0) s54) =
    (3840 * bb ^ 7 + 1792 * bb ^ 9 + 64 * bb ^ 11) / (2 - bb ^ 2) ^ 7 := by
  have h := egf_rec_list (relOfList rel0) s54 (by decide)
    [s52, s50]
    (by decide) (by decide)
    [(s52, s2), (s50, s4), (s48, s6), (s38, s16), (s36, s18), (s34, s20), (s32, s22),
      (s22, s32), (s20, s34), (s18, s36), (s16, s38), (s6, s48), (s4, s50), (s2, s52)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_2, T0_4, T0_6, T0_16, T0_18, T0_20, T0_22, T0_32, T0_34, T0_36, T0_38, T0_48,
    T0_50, T0_52] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s54) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_55 : ι (markedTreeEGF (relOfList rel0) s55) =
    (28672 * bb ^ 8 + 106496 * bb ^ 10 + 42496 * bb ^ 12
      + 2304 * bb ^ 14) / (2 - bb ^ 2) ^ 9 := by
  have h := egf_rec_list (relOfList rel0) s55 (by decide)
    [s51]
    (by decide) (by decide)
    ([(s54, s1), (s53, s2), (s52, s3), (s51, s4), (s50, s5), (s49, s6), (s48, s7), (s39, s16),
        (s38, s17), (s37, s18), (s36, s19), (s35, s20), (s34, s21), (s33, s22), (s32, s23),
        (s23, s32)]
      ++ [(s22, s33), (s21, s34), (s20, s35), (s19, s36), (s18, s37), (s17, s38), (s16, s39),
        (s7, s48), (s6, s49), (s5, s50), (s4, s51), (s3, s52), (s2, s53), (s1, s54)])
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at h
  rw [T0_0, T0_1, T0_2, T0_3, T0_4, T0_5, T0_6, T0_7, T0_16, T0_17, T0_18, T0_19, T0_20, T0_21,
    T0_22, T0_23, T0_32, T0_33, T0_34, T0_35, T0_36, T0_37, T0_38, T0_39, T0_48, T0_49, T0_50,
    T0_51, T0_52, T0_53, T0_54] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s55) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_56 : ι (markedTreeEGF (relOfList rel0) s56) =
    (160 * bb ^ 6 + 16 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel0) s56 (by decide)
    [s48]
    (by decide) (by decide)
    [(s48, s8), (s40, s16), (s32, s24), (s24, s32), (s16, s40), (s8, s48)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_8, T0_16, T0_24, T0_32, T0_40, T0_48] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s56) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_57 : ι (markedTreeEGF (relOfList rel0) s57) =
    (3840 * bb ^ 7 + 1792 * bb ^ 9 + 64 * bb ^ 11) / (2 - bb ^ 2) ^ 7 := by
  have h := egf_rec_list (relOfList rel0) s57 (by decide)
    [s56, s49]
    (by decide) (by decide)
    [(s56, s1), (s49, s8), (s48, s9), (s41, s16), (s40, s17), (s33, s24), (s32, s25),
      (s25, s32), (s24, s33), (s17, s40), (s16, s41), (s9, s48), (s8, s49), (s1, s56)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_1, T0_8, T0_9, T0_16, T0_17, T0_24, T0_25, T0_32, T0_33, T0_40, T0_41, T0_48,
    T0_49, T0_56] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s57) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_58 : ι (markedTreeEGF (relOfList rel0) s58) =
    (3840 * bb ^ 7 + 1792 * bb ^ 9 + 64 * bb ^ 11) / (2 - bb ^ 2) ^ 7 := by
  have h := egf_rec_list (relOfList rel0) s58 (by decide)
    [s56, s50]
    (by decide) (by decide)
    [(s56, s2), (s50, s8), (s48, s10), (s42, s16), (s40, s18), (s34, s24), (s32, s26),
      (s26, s32), (s24, s34), (s18, s40), (s16, s42), (s10, s48), (s8, s50), (s2, s56)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_2, T0_8, T0_10, T0_16, T0_18, T0_24, T0_26, T0_32, T0_34, T0_40, T0_42, T0_48,
    T0_50, T0_56] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s58) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_59 : ι (markedTreeEGF (relOfList rel0) s59) =
    (28672 * bb ^ 8 + 106496 * bb ^ 10 + 42496 * bb ^ 12
      + 2304 * bb ^ 14) / (2 - bb ^ 2) ^ 9 := by
  have h := egf_rec_list (relOfList rel0) s59 (by decide)
    [s51]
    (by decide) (by decide)
    ([(s58, s1), (s57, s2), (s56, s3), (s51, s8), (s50, s9), (s49, s10), (s48, s11), (s43, s16),
        (s42, s17), (s41, s18), (s40, s19), (s35, s24), (s34, s25), (s33, s26), (s32, s27),
        (s27, s32)]
      ++ [(s26, s33), (s25, s34), (s24, s35), (s19, s40), (s18, s41), (s17, s42), (s16, s43),
        (s11, s48), (s10, s49), (s9, s50), (s8, s51), (s3, s56), (s2, s57), (s1, s58)])
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at h
  rw [T0_0, T0_1, T0_2, T0_3, T0_8, T0_9, T0_10, T0_11, T0_16, T0_17, T0_18, T0_19, T0_24,
    T0_25, T0_26, T0_27, T0_32, T0_33, T0_34, T0_35, T0_40, T0_41, T0_42, T0_43, T0_48, T0_49,
    T0_50, T0_51, T0_56, T0_57, T0_58] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s59) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_60 : ι (markedTreeEGF (relOfList rel0) s60) =
    (1024 * bb ^ 7 + 2560 * bb ^ 9 + 384 * bb ^ 11) / (2 - bb ^ 2) ^ 7 := by
  have h := egf_rec_list (relOfList rel0) s60 (by decide)
    []
    (by decide) (by decide)
    [(s56, s4), (s52, s8), (s48, s12), (s44, s16), (s40, s20), (s36, s24), (s32, s28),
      (s28, s32), (s24, s36), (s20, s40), (s16, s44), (s12, s48), (s8, s52), (s4, s56)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T0_0, T0_4, T0_8, T0_12, T0_16, T0_20, T0_24, T0_28, T0_32, T0_36, T0_40, T0_44, T0_48,
    T0_52, T0_56] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s60) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_61 : ι (markedTreeEGF (relOfList rel0) s61) =
    (28672 * bb ^ 8 + 106496 * bb ^ 10 + 42496 * bb ^ 12
      + 2304 * bb ^ 14) / (2 - bb ^ 2) ^ 9 := by
  have h := egf_rec_list (relOfList rel0) s61 (by decide)
    [s60]
    (by decide) (by decide)
    ([(s60, s1), (s57, s4), (s56, s5), (s53, s8), (s52, s9), (s49, s12), (s48, s13), (s45, s16),
        (s44, s17), (s41, s20), (s40, s21), (s37, s24), (s36, s25), (s33, s28), (s32, s29),
        (s29, s32)]
      ++ [(s28, s33), (s25, s36), (s24, s37), (s21, s40), (s20, s41), (s17, s44), (s16, s45),
        (s13, s48), (s12, s49), (s9, s52), (s8, s53), (s5, s56), (s4, s57), (s1, s60)])
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at h
  rw [T0_0, T0_1, T0_4, T0_5, T0_8, T0_9, T0_12, T0_13, T0_16, T0_17, T0_20, T0_21, T0_24,
    T0_25, T0_28, T0_29, T0_32, T0_33, T0_36, T0_37, T0_40, T0_41, T0_44, T0_45, T0_48, T0_49,
    T0_52, T0_53, T0_56, T0_57, T0_60] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s61) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_62 : ι (markedTreeEGF (relOfList rel0) s62) =
    (28672 * bb ^ 8 + 106496 * bb ^ 10 + 42496 * bb ^ 12
      + 2304 * bb ^ 14) / (2 - bb ^ 2) ^ 9 := by
  have h := egf_rec_list (relOfList rel0) s62 (by decide)
    [s60]
    (by decide) (by decide)
    ([(s60, s2), (s58, s4), (s56, s6), (s54, s8), (s52, s10), (s50, s12), (s48, s14),
        (s46, s16), (s44, s18), (s42, s20), (s40, s22), (s38, s24), (s36, s26), (s34, s28),
        (s32, s30), (s30, s32)]
      ++ [(s28, s34), (s26, s36), (s24, s38), (s22, s40), (s20, s42), (s18, s44), (s16, s46),
        (s14, s48), (s12, s50), (s10, s52), (s8, s54), (s6, s56), (s4, s58), (s2, s60)])
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at h
  rw [T0_0, T0_2, T0_4, T0_6, T0_8, T0_10, T0_12, T0_14, T0_16, T0_18, T0_20, T0_22, T0_24,
    T0_26, T0_28, T0_30, T0_32, T0_34, T0_36, T0_38, T0_40, T0_42, T0_44, T0_46, T0_48, T0_50,
    T0_52, T0_54, T0_56, T0_58, T0_60] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s62) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T0_63 : ι (markedTreeEGF (relOfList rel0) s63) =
    (294912 * bb ^ 9 + 2457600 * bb ^ 11 + 3674112 * bb ^ 13 + 1228800 * bb ^ 15
      + 76800 * bb ^ 17) / (2 - bb ^ 2) ^ 11 := by
  have h := egf_rec_list (relOfList rel0) s63 (by decide)
    []
    (by decide) (by decide)
    ([(s62, s1), (s61, s2), (s60, s3), (s59, s4), (s58, s5), (s57, s6), (s56, s7), (s55, s8),
        (s54, s9), (s53, s10), (s52, s11), (s51, s12), (s50, s13), (s49, s14), (s48, s15),
        (s47, s16)]
      ++ [(s46, s17), (s45, s18), (s44, s19), (s43, s20), (s42, s21), (s41, s22), (s40, s23),
        (s39, s24), (s38, s25), (s37, s26), (s36, s27), (s35, s28), (s34, s29), (s33, s30),
        (s32, s31), (s31, s32)]
      ++ [(s30, s33), (s29, s34), (s28, s35), (s27, s36), (s26, s37), (s25, s38), (s24, s39),
        (s23, s40), (s22, s41), (s21, s42), (s20, s43), (s19, s44), (s18, s45), (s17, s46),
        (s16, s47), (s15, s48)]
      ++ [(s14, s49), (s13, s50), (s12, s51), (s11, s52), (s10, s53), (s9, s54), (s8, s55),
        (s7, s56), (s6, s57), (s5, s58), (s4, s59), (s3, s60), (s2, s61), (s1, s62)])
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at h
  rw [T0_0, T0_1, T0_2, T0_3, T0_4, T0_5, T0_6, T0_7, T0_8, T0_9, T0_10, T0_11, T0_12, T0_13,
    T0_14, T0_15, T0_16, T0_17, T0_18, T0_19, T0_20, T0_21, T0_22, T0_23, T0_24, T0_25, T0_26,
    T0_27, T0_28, T0_29, T0_30, T0_31, T0_32, T0_33, T0_34, T0_35, T0_36, T0_37, T0_38, T0_39,
    T0_40, T0_41, T0_42, T0_43, T0_44, T0_45, T0_46, T0_47, T0_48, T0_49, T0_50, T0_51, T0_52,
    T0_53, T0_54, T0_55, T0_56, T0_57, T0_58, T0_59, T0_60, T0_61, T0_62] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel0) s63) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

-- Class 1: 0 marks, forbidden pairs [] (by position).
private abbrev rel1 : List (NetMark 3 × NetMark 3) := []

private theorem T1_0 : ι (markedTreeEGF (relOfList rel1) s0) = bb :=
  congrArg ι (markedTreeEGF_empty_congr _ _)

-- Class 2: 5 marks, forbidden pairs [(0, 1), (0, 2), (1, 2), (2, 1), (3, 4), (4, 3)] (by position).
private abbrev rel2 : List (NetMark 3 × NetMark 3) := [(.attach 0, .green 0),
  (.attach 0, .attach 1), (.green 0, .attach 1), (.attach 1, .green 0), (.green 1, .attach 2),
  (.attach 2, .green 1)]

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

private theorem T2_8 : ι (markedTreeEGF (relOfList rel2) s8) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel2) s8 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T2_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel2) s8) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T2_9 : ι (markedTreeEGF (relOfList rel2) s9) =
    (16 * bb ^ 3) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel2) s9 (by decide)
    [s8, s1]
    (by decide) (by decide)
    [(s8, s1), (s1, s8)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T2_0, T2_1, T2_8] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel2) s9) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T2_10 : ι (markedTreeEGF (relOfList rel2) s10) =
    (16 * bb ^ 3) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel2) s10 (by decide)
    [s8, s2]
    (by decide) (by decide)
    [(s8, s2), (s2, s8)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T2_0, T2_2, T2_8] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel2) s10) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T2_11 : ι (markedTreeEGF (relOfList rel2) s11) =
    (96 * bb ^ 4 + 128 * bb ^ 6 + 8 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel2) s11 (by decide)
    [s9, s3]
    (by decide) (by decide)
    [(s10, s1), (s9, s2), (s8, s3), (s3, s8), (s2, s9), (s1, s10)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T2_0, T2_1, T2_2, T2_3, T2_8, T2_9, T2_10] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel2) s11) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T2_12 : ι (markedTreeEGF (relOfList rel2) s12) =
    (16 * bb ^ 3) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel2) s12 (by decide)
    [s8, s4]
    (by decide) (by decide)
    [(s8, s4), (s4, s8)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T2_0, T2_4, T2_8] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel2) s12) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T2_13 : ι (markedTreeEGF (relOfList rel2) s13) =
    (96 * bb ^ 4 + 128 * bb ^ 6 + 8 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel2) s13 (by decide)
    [s9, s5]
    (by decide) (by decide)
    [(s12, s1), (s9, s4), (s8, s5), (s5, s8), (s4, s9), (s1, s12)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T2_0, T2_1, T2_4, T2_5, T2_8, T2_9, T2_12] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel2) s13) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T2_14 : ι (markedTreeEGF (relOfList rel2) s14) =
    (160 * bb ^ 6 + 16 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel2) s14 (by decide)
    [s6]
    (by decide) (by decide)
    [(s12, s2), (s10, s4), (s8, s6), (s6, s8), (s4, s10), (s2, s12)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T2_0, T2_2, T2_4, T2_6, T2_8, T2_10, T2_12] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel2) s14) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T2_15 : ι (markedTreeEGF (relOfList rel2) s15) =
    (1536 * bb ^ 7 + 2560 * bb ^ 9 + 256 * bb ^ 11) / (2 - bb ^ 2) ^ 7 := by
  have h := egf_rec_list (relOfList rel2) s15 (by decide)
    [s7]
    (by decide) (by decide)
    [(s14, s1), (s13, s2), (s12, s3), (s11, s4), (s10, s5), (s9, s6), (s8, s7), (s7, s8),
      (s6, s9), (s5, s10), (s4, s11), (s3, s12), (s2, s13), (s1, s14)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T2_0, T2_1, T2_2, T2_3, T2_4, T2_5, T2_6, T2_7, T2_8, T2_9, T2_10, T2_11, T2_12, T2_13,
    T2_14] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel2) s15) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T2_16 : ι (markedTreeEGF (relOfList rel2) s16) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel2) s16 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T2_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel2) s16) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T2_17 : ι (markedTreeEGF (relOfList rel2) s17) =
    (16 * bb ^ 3) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel2) s17 (by decide)
    [s16, s1]
    (by decide) (by decide)
    [(s16, s1), (s1, s16)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T2_0, T2_1, T2_16] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel2) s17) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T2_18 : ι (markedTreeEGF (relOfList rel2) s18) =
    (16 * bb ^ 3) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel2) s18 (by decide)
    [s16, s2]
    (by decide) (by decide)
    [(s16, s2), (s2, s16)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T2_0, T2_2, T2_16] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel2) s18) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T2_19 : ι (markedTreeEGF (relOfList rel2) s19) =
    (96 * bb ^ 4 + 128 * bb ^ 6 + 8 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel2) s19 (by decide)
    [s17, s3]
    (by decide) (by decide)
    [(s18, s1), (s17, s2), (s16, s3), (s3, s16), (s2, s17), (s1, s18)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T2_0, T2_1, T2_2, T2_3, T2_16, T2_17, T2_18] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel2) s19) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T2_20 : ι (markedTreeEGF (relOfList rel2) s20) =
    (16 * bb ^ 3) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel2) s20 (by decide)
    [s16, s4]
    (by decide) (by decide)
    [(s16, s4), (s4, s16)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T2_0, T2_4, T2_16] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel2) s20) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T2_21 : ι (markedTreeEGF (relOfList rel2) s21) =
    (96 * bb ^ 4 + 128 * bb ^ 6 + 8 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel2) s21 (by decide)
    [s17, s5]
    (by decide) (by decide)
    [(s20, s1), (s17, s4), (s16, s5), (s5, s16), (s4, s17), (s1, s20)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T2_0, T2_1, T2_4, T2_5, T2_16, T2_17, T2_20] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel2) s21) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T2_22 : ι (markedTreeEGF (relOfList rel2) s22) =
    (160 * bb ^ 6 + 16 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel2) s22 (by decide)
    [s6]
    (by decide) (by decide)
    [(s20, s2), (s18, s4), (s16, s6), (s6, s16), (s4, s18), (s2, s20)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T2_0, T2_2, T2_4, T2_6, T2_16, T2_18, T2_20] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel2) s22) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T2_23 : ι (markedTreeEGF (relOfList rel2) s23) =
    (1536 * bb ^ 7 + 2560 * bb ^ 9 + 256 * bb ^ 11) / (2 - bb ^ 2) ^ 7 := by
  have h := egf_rec_list (relOfList rel2) s23 (by decide)
    [s7]
    (by decide) (by decide)
    [(s22, s1), (s21, s2), (s20, s3), (s19, s4), (s18, s5), (s17, s6), (s16, s7), (s7, s16),
      (s6, s17), (s5, s18), (s4, s19), (s3, s20), (s2, s21), (s1, s22)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T2_0, T2_1, T2_2, T2_3, T2_4, T2_5, T2_6, T2_7, T2_16, T2_17, T2_18, T2_19, T2_20, T2_21,
    T2_22] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel2) s23) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T2_24 : ι (markedTreeEGF (relOfList rel2) s24) =
    (8 * bb ^ 5) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel2) s24 (by decide)
    []
    (by decide) (by decide)
    [(s16, s8), (s8, s16)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T2_0, T2_8, T2_16] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel2) s24) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T2_25 : ι (markedTreeEGF (relOfList rel2) s25) =
    (160 * bb ^ 6 + 16 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel2) s25 (by decide)
    [s24]
    (by decide) (by decide)
    [(s24, s1), (s17, s8), (s16, s9), (s9, s16), (s8, s17), (s1, s24)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T2_0, T2_1, T2_8, T2_9, T2_16, T2_17, T2_24] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel2) s25) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T2_26 : ι (markedTreeEGF (relOfList rel2) s26) =
    (160 * bb ^ 6 + 16 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel2) s26 (by decide)
    [s24]
    (by decide) (by decide)
    [(s24, s2), (s18, s8), (s16, s10), (s10, s16), (s8, s18), (s2, s24)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T2_0, T2_2, T2_8, T2_10, T2_16, T2_18, T2_24] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel2) s26) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T2_27 : ι (markedTreeEGF (relOfList rel2) s27) =
    (2432 * bb ^ 7 + 2176 * bb ^ 9 + 224 * bb ^ 11) / (2 - bb ^ 2) ^ 7 := by
  have h := egf_rec_list (relOfList rel2) s27 (by decide)
    [s25]
    (by decide) (by decide)
    [(s26, s1), (s25, s2), (s24, s3), (s19, s8), (s18, s9), (s17, s10), (s16, s11), (s11, s16),
      (s10, s17), (s9, s18), (s8, s19), (s3, s24), (s2, s25), (s1, s26)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T2_0, T2_1, T2_2, T2_3, T2_8, T2_9, T2_10, T2_11, T2_16, T2_17, T2_18, T2_19, T2_24,
    T2_25, T2_26] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel2) s27) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T2_28 : ι (markedTreeEGF (relOfList rel2) s28) =
    (160 * bb ^ 6 + 16 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel2) s28 (by decide)
    [s24]
    (by decide) (by decide)
    [(s24, s4), (s20, s8), (s16, s12), (s12, s16), (s8, s20), (s4, s24)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T2_0, T2_4, T2_8, T2_12, T2_16, T2_20, T2_24] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel2) s28) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T2_29 : ι (markedTreeEGF (relOfList rel2) s29) =
    (2432 * bb ^ 7 + 2176 * bb ^ 9 + 224 * bb ^ 11) / (2 - bb ^ 2) ^ 7 := by
  have h := egf_rec_list (relOfList rel2) s29 (by decide)
    [s25]
    (by decide) (by decide)
    [(s28, s1), (s25, s4), (s24, s5), (s21, s8), (s20, s9), (s17, s12), (s16, s13), (s13, s16),
      (s12, s17), (s9, s20), (s8, s21), (s5, s24), (s4, s25), (s1, s28)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T2_0, T2_1, T2_4, T2_5, T2_8, T2_9, T2_12, T2_13, T2_16, T2_17, T2_20, T2_21, T2_24,
    T2_25, T2_28] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel2) s29) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T2_30 : ι (markedTreeEGF (relOfList rel2) s30) =
    (1024 * bb ^ 7 + 2560 * bb ^ 9 + 384 * bb ^ 11) / (2 - bb ^ 2) ^ 7 := by
  have h := egf_rec_list (relOfList rel2) s30 (by decide)
    []
    (by decide) (by decide)
    [(s28, s2), (s26, s4), (s24, s6), (s22, s8), (s20, s10), (s18, s12), (s16, s14), (s14, s16),
      (s12, s18), (s10, s20), (s8, s22), (s6, s24), (s4, s26), (s2, s28)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T2_0, T2_2, T2_4, T2_6, T2_8, T2_10, T2_12, T2_14, T2_16, T2_18, T2_20, T2_22, T2_24,
    T2_26, T2_28] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel2) s30) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T2_31 : ι (markedTreeEGF (relOfList rel2) s31) =
    (12288 * bb ^ 8 + 67584 * bb ^ 10 + 56832 * bb ^ 12
      + 6912 * bb ^ 14) / (2 - bb ^ 2) ^ 9 := by
  have h := egf_rec_list (relOfList rel2) s31 (by decide)
    []
    (by decide) (by decide)
    ([(s30, s1), (s29, s2), (s28, s3), (s27, s4), (s26, s5), (s25, s6), (s24, s7), (s23, s8),
        (s22, s9), (s21, s10), (s20, s11), (s19, s12), (s18, s13), (s17, s14), (s16, s15),
        (s15, s16)]
      ++ [(s14, s17), (s13, s18), (s12, s19), (s11, s20), (s10, s21), (s9, s22), (s8, s23),
        (s7, s24), (s6, s25), (s5, s26), (s4, s27), (s3, s28), (s2, s29), (s1, s30)])
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at h
  rw [T2_0, T2_1, T2_2, T2_3, T2_4, T2_5, T2_6, T2_7, T2_8, T2_9, T2_10, T2_11, T2_12, T2_13,
    T2_14, T2_15, T2_16, T2_17, T2_18, T2_19, T2_20, T2_21, T2_22, T2_23, T2_24, T2_25, T2_26,
    T2_27, T2_28, T2_29, T2_30] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel2) s31) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

-- Class 3: 1 marks, forbidden pairs [] (by position).
private abbrev rel3 : List (NetMark 3 × NetMark 3) := []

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

-- Class 4: 4 marks, forbidden pairs [(0, 1), (1, 0), (2, 3), (3, 2)] (by position).
private abbrev rel4 : List (NetMark 3 × NetMark 3) := [(.attach 0, .green 0),
  (.green 0, .attach 0), (.attach 1, .green 1), (.green 1, .attach 1)]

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

private theorem T4_4 : ι (markedTreeEGF (relOfList rel4) s4) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel4) s4 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T4_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel4) s4) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T4_5 : ι (markedTreeEGF (relOfList rel4) s5) =
    (16 * bb ^ 3) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel4) s5 (by decide)
    [s4, s1]
    (by decide) (by decide)
    [(s4, s1), (s1, s4)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T4_0, T4_1, T4_4] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel4) s5) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T4_6 : ι (markedTreeEGF (relOfList rel4) s6) =
    (16 * bb ^ 3) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel4) s6 (by decide)
    [s4, s2]
    (by decide) (by decide)
    [(s4, s2), (s2, s4)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T4_0, T4_2, T4_4] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel4) s6) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T4_7 : ι (markedTreeEGF (relOfList rel4) s7) =
    (160 * bb ^ 6 + 16 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel4) s7 (by decide)
    [s3]
    (by decide) (by decide)
    [(s6, s1), (s5, s2), (s4, s3), (s3, s4), (s2, s5), (s1, s6)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T4_0, T4_1, T4_2, T4_3, T4_4, T4_5, T4_6] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel4) s7) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T4_8 : ι (markedTreeEGF (relOfList rel4) s8) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel4) s8 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T4_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel4) s8) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T4_9 : ι (markedTreeEGF (relOfList rel4) s9) =
    (16 * bb ^ 3) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel4) s9 (by decide)
    [s8, s1]
    (by decide) (by decide)
    [(s8, s1), (s1, s8)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T4_0, T4_1, T4_8] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel4) s9) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T4_10 : ι (markedTreeEGF (relOfList rel4) s10) =
    (16 * bb ^ 3) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel4) s10 (by decide)
    [s8, s2]
    (by decide) (by decide)
    [(s8, s2), (s2, s8)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T4_0, T4_2, T4_8] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel4) s10) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T4_11 : ι (markedTreeEGF (relOfList rel4) s11) =
    (160 * bb ^ 6 + 16 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel4) s11 (by decide)
    [s3]
    (by decide) (by decide)
    [(s10, s1), (s9, s2), (s8, s3), (s3, s8), (s2, s9), (s1, s10)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T4_0, T4_1, T4_2, T4_3, T4_8, T4_9, T4_10] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel4) s11) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T4_12 : ι (markedTreeEGF (relOfList rel4) s12) =
    (8 * bb ^ 5) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel4) s12 (by decide)
    []
    (by decide) (by decide)
    [(s8, s4), (s4, s8)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T4_0, T4_4, T4_8] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel4) s12) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T4_13 : ι (markedTreeEGF (relOfList rel4) s13) =
    (160 * bb ^ 6 + 16 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel4) s13 (by decide)
    [s12]
    (by decide) (by decide)
    [(s12, s1), (s9, s4), (s8, s5), (s5, s8), (s4, s9), (s1, s12)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T4_0, T4_1, T4_4, T4_5, T4_8, T4_9, T4_12] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel4) s13) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T4_14 : ι (markedTreeEGF (relOfList rel4) s14) =
    (160 * bb ^ 6 + 16 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel4) s14 (by decide)
    [s12]
    (by decide) (by decide)
    [(s12, s2), (s10, s4), (s8, s6), (s6, s8), (s4, s10), (s2, s12)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T4_0, T4_2, T4_4, T4_6, T4_8, T4_10, T4_12] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel4) s14) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T4_15 : ι (markedTreeEGF (relOfList rel4) s15) =
    (1024 * bb ^ 7 + 2560 * bb ^ 9 + 384 * bb ^ 11) / (2 - bb ^ 2) ^ 7 := by
  have h := egf_rec_list (relOfList rel4) s15 (by decide)
    []
    (by decide) (by decide)
    [(s14, s1), (s13, s2), (s12, s3), (s11, s4), (s10, s5), (s9, s6), (s8, s7), (s7, s8),
      (s6, s9), (s5, s10), (s4, s11), (s3, s12), (s2, s13), (s1, s14)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T4_0, T4_1, T4_2, T4_3, T4_4, T4_5, T4_6, T4_7, T4_8, T4_9, T4_10, T4_11, T4_12, T4_13,
    T4_14] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel4) s15) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

-- Class 5: 2 marks, forbidden pairs [(0, 1), (1, 0)] (by position).
private abbrev rel5 : List (NetMark 3 × NetMark 3) := [(.attach 0, .green 0),
  (.green 0, .attach 0)]

private theorem T5_0 : ι (markedTreeEGF (relOfList rel5) s0) = bb :=
  congrArg ι (markedTreeEGF_empty_congr _ _)

private theorem T5_1 : ι (markedTreeEGF (relOfList rel5) s1) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel5) s1 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T5_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel5) s1) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T5_2 : ι (markedTreeEGF (relOfList rel5) s2) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel5) s2 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T5_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel5) s2) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T5_3 : ι (markedTreeEGF (relOfList rel5) s3) =
    (8 * bb ^ 5) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel5) s3 (by decide)
    []
    (by decide) (by decide)
    [(s2, s1), (s1, s2)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T5_0, T5_1, T5_2] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel5) s3) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

-- Class 6: 4 marks, forbidden pairs [(0, 1), (0, 2), (1, 2), (2, 1), (3, 1), (3, 2)] (by position).
private abbrev rel6 : List (NetMark 3 × NetMark 3) := [(.attach 0, .green 0),
  (.attach 0, .attach 1), (.green 0, .attach 1), (.attach 1, .green 0), (.green 1, .green 0),
  (.green 1, .attach 1)]

private theorem T6_0 : ι (markedTreeEGF (relOfList rel6) s0) = bb :=
  congrArg ι (markedTreeEGF_empty_congr _ _)

private theorem T6_1 : ι (markedTreeEGF (relOfList rel6) s1) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel6) s1 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T6_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel6) s1) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T6_2 : ι (markedTreeEGF (relOfList rel6) s2) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel6) s2 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T6_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel6) s2) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T6_3 : ι (markedTreeEGF (relOfList rel6) s3) =
    (8 * bb ^ 3 + 4 * bb ^ 5) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel6) s3 (by decide)
    [s1]
    (by decide) (by decide)
    [(s2, s1), (s1, s2)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T6_0, T6_1, T6_2] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel6) s3) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T6_4 : ι (markedTreeEGF (relOfList rel6) s4) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel6) s4 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T6_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel6) s4) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T6_5 : ι (markedTreeEGF (relOfList rel6) s5) =
    (8 * bb ^ 3 + 4 * bb ^ 5) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel6) s5 (by decide)
    [s1]
    (by decide) (by decide)
    [(s4, s1), (s1, s4)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T6_0, T6_1, T6_4] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel6) s5) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T6_6 : ι (markedTreeEGF (relOfList rel6) s6) =
    (8 * bb ^ 5) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel6) s6 (by decide)
    []
    (by decide) (by decide)
    [(s4, s2), (s2, s4)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T6_0, T6_2, T6_4] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel6) s6) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T6_7 : ι (markedTreeEGF (relOfList rel6) s7) =
    (64 * bb ^ 6 + 64 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel6) s7 (by decide)
    []
    (by decide) (by decide)
    [(s6, s1), (s5, s2), (s4, s3), (s3, s4), (s2, s5), (s1, s6)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T6_0, T6_1, T6_2, T6_3, T6_4, T6_5, T6_6] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel6) s7) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T6_8 : ι (markedTreeEGF (relOfList rel6) s8) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel6) s8 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T6_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel6) s8) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T6_9 : ι (markedTreeEGF (relOfList rel6) s9) =
    (16 * bb ^ 3) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel6) s9 (by decide)
    [s8, s1]
    (by decide) (by decide)
    [(s8, s1), (s1, s8)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T6_0, T6_1, T6_8] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel6) s9) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T6_10 : ι (markedTreeEGF (relOfList rel6) s10) =
    (8 * bb ^ 3 + 4 * bb ^ 5) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel6) s10 (by decide)
    [s8]
    (by decide) (by decide)
    [(s8, s2), (s2, s8)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T6_0, T6_2, T6_8] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel6) s10) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T6_11 : ι (markedTreeEGF (relOfList rel6) s11) =
    (64 * bb ^ 4 + 96 * bb ^ 6 + 32 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel6) s11 (by decide)
    [s9]
    (by decide) (by decide)
    [(s10, s1), (s9, s2), (s8, s3), (s3, s8), (s2, s9), (s1, s10)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T6_0, T6_1, T6_2, T6_3, T6_8, T6_9, T6_10] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel6) s11) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T6_12 : ι (markedTreeEGF (relOfList rel6) s12) =
    (8 * bb ^ 3 + 4 * bb ^ 5) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel6) s12 (by decide)
    [s8]
    (by decide) (by decide)
    [(s8, s4), (s4, s8)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T6_0, T6_4, T6_8] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel6) s12) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T6_13 : ι (markedTreeEGF (relOfList rel6) s13) =
    (64 * bb ^ 4 + 96 * bb ^ 6 + 32 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel6) s13 (by decide)
    [s9]
    (by decide) (by decide)
    [(s12, s1), (s9, s4), (s8, s5), (s5, s8), (s4, s9), (s1, s12)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T6_0, T6_1, T6_4, T6_5, T6_8, T6_9, T6_12] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel6) s13) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T6_14 : ι (markedTreeEGF (relOfList rel6) s14) =
    (64 * bb ^ 6 + 64 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel6) s14 (by decide)
    []
    (by decide) (by decide)
    [(s12, s2), (s10, s4), (s8, s6), (s6, s8), (s4, s10), (s2, s12)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T6_0, T6_2, T6_4, T6_6, T6_8, T6_10, T6_12] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel6) s14) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T6_15 : ι (markedTreeEGF (relOfList rel6) s15) =
    (768 * bb ^ 7 + 1792 * bb ^ 9 + 832 * bb ^ 11) / (2 - bb ^ 2) ^ 7 := by
  have h := egf_rec_list (relOfList rel6) s15 (by decide)
    []
    (by decide) (by decide)
    [(s14, s1), (s13, s2), (s12, s3), (s11, s4), (s10, s5), (s9, s6), (s8, s7), (s7, s8),
      (s6, s9), (s5, s10), (s4, s11), (s3, s12), (s2, s13), (s1, s14)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T6_0, T6_1, T6_2, T6_3, T6_4, T6_5, T6_6, T6_7, T6_8, T6_9, T6_10, T6_11, T6_12, T6_13,
    T6_14] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel6) s15) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

-- Class 7: 2 marks, forbidden pairs [] (by position).
private abbrev rel7 : List (NetMark 3 × NetMark 3) := []

private theorem T7_0 : ι (markedTreeEGF (relOfList rel7) s0) = bb :=
  congrArg ι (markedTreeEGF_empty_congr _ _)

private theorem T7_1 : ι (markedTreeEGF (relOfList rel7) s1) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel7) s1 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T7_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel7) s1) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T7_2 : ι (markedTreeEGF (relOfList rel7) s2) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel7) s2 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T7_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel7) s2) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T7_3 : ι (markedTreeEGF (relOfList rel7) s3) =
    (16 * bb ^ 3) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel7) s3 (by decide)
    [s2, s1]
    (by decide) (by decide)
    [(s2, s1), (s1, s2)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T7_0, T7_1, T7_2] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel7) s3) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

-- Class 8: 4 marks, forbidden pairs [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3,
-- 2)] (by position).
private abbrev rel8 : List (NetMark 3 × NetMark 3) := [(.attach 0, .green 0),
  (.attach 0, .attach 1), (.attach 0, .green 1), (.green 0, .attach 1), (.green 0, .green 1),
  (.attach 1, .green 1), (.green 1, .attach 1)]

private theorem T8_0 : ι (markedTreeEGF (relOfList rel8) s0) = bb :=
  congrArg ι (markedTreeEGF_empty_congr _ _)

private theorem T8_1 : ι (markedTreeEGF (relOfList rel8) s1) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel8) s1 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T8_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel8) s1) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T8_2 : ι (markedTreeEGF (relOfList rel8) s2) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel8) s2 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T8_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel8) s2) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T8_3 : ι (markedTreeEGF (relOfList rel8) s3) =
    (8 * bb ^ 3 + 4 * bb ^ 5) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel8) s3 (by decide)
    [s1]
    (by decide) (by decide)
    [(s2, s1), (s1, s2)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T8_0, T8_1, T8_2] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel8) s3) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T8_4 : ι (markedTreeEGF (relOfList rel8) s4) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel8) s4 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T8_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel8) s4) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T8_5 : ι (markedTreeEGF (relOfList rel8) s5) =
    (8 * bb ^ 3 + 4 * bb ^ 5) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel8) s5 (by decide)
    [s1]
    (by decide) (by decide)
    [(s4, s1), (s1, s4)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T8_0, T8_1, T8_4] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel8) s5) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T8_6 : ι (markedTreeEGF (relOfList rel8) s6) =
    (8 * bb ^ 3 + 4 * bb ^ 5) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel8) s6 (by decide)
    [s2]
    (by decide) (by decide)
    [(s4, s2), (s2, s4)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T8_0, T8_2, T8_4] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel8) s6) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T8_7 : ι (markedTreeEGF (relOfList rel8) s7) =
    (32 * bb ^ 4 + 96 * bb ^ 6 + 40 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel8) s7 (by decide)
    [s3]
    (by decide) (by decide)
    [(s6, s1), (s5, s2), (s4, s3), (s3, s4), (s2, s5), (s1, s6)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T8_0, T8_1, T8_2, T8_3, T8_4, T8_5, T8_6] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel8) s7) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T8_8 : ι (markedTreeEGF (relOfList rel8) s8) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel8) s8 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T8_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel8) s8) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T8_9 : ι (markedTreeEGF (relOfList rel8) s9) =
    (8 * bb ^ 3 + 4 * bb ^ 5) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel8) s9 (by decide)
    [s1]
    (by decide) (by decide)
    [(s8, s1), (s1, s8)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T8_0, T8_1, T8_8] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel8) s9) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T8_10 : ι (markedTreeEGF (relOfList rel8) s10) =
    (8 * bb ^ 3 + 4 * bb ^ 5) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel8) s10 (by decide)
    [s2]
    (by decide) (by decide)
    [(s8, s2), (s2, s8)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T8_0, T8_2, T8_8] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel8) s10) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T8_11 : ι (markedTreeEGF (relOfList rel8) s11) =
    (32 * bb ^ 4 + 96 * bb ^ 6 + 40 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel8) s11 (by decide)
    [s3]
    (by decide) (by decide)
    [(s10, s1), (s9, s2), (s8, s3), (s3, s8), (s2, s9), (s1, s10)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T8_0, T8_1, T8_2, T8_3, T8_8, T8_9, T8_10] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel8) s11) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T8_12 : ι (markedTreeEGF (relOfList rel8) s12) =
    (8 * bb ^ 5) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel8) s12 (by decide)
    []
    (by decide) (by decide)
    [(s8, s4), (s4, s8)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T8_0, T8_4, T8_8] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel8) s12) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T8_13 : ι (markedTreeEGF (relOfList rel8) s13) =
    (64 * bb ^ 6 + 64 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel8) s13 (by decide)
    []
    (by decide) (by decide)
    [(s12, s1), (s9, s4), (s8, s5), (s5, s8), (s4, s9), (s1, s12)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T8_0, T8_1, T8_4, T8_5, T8_8, T8_9, T8_12] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel8) s13) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T8_14 : ι (markedTreeEGF (relOfList rel8) s14) =
    (64 * bb ^ 6 + 64 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel8) s14 (by decide)
    []
    (by decide) (by decide)
    [(s12, s2), (s10, s4), (s8, s6), (s6, s8), (s4, s10), (s2, s12)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T8_0, T8_2, T8_4, T8_6, T8_8, T8_10, T8_12] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel8) s14) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T8_15 : ι (markedTreeEGF (relOfList rel8) s15) =
    (512 * bb ^ 7 + 1664 * bb ^ 9 + 960 * bb ^ 11) / (2 - bb ^ 2) ^ 7 := by
  have h := egf_rec_list (relOfList rel8) s15 (by decide)
    []
    (by decide) (by decide)
    [(s14, s1), (s13, s2), (s12, s3), (s11, s4), (s10, s5), (s9, s6), (s8, s7), (s7, s8),
      (s6, s9), (s5, s10), (s4, s11), (s3, s12), (s2, s13), (s1, s14)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T8_0, T8_1, T8_2, T8_3, T8_4, T8_5, T8_6, T8_7, T8_8, T8_9, T8_10, T8_11, T8_12, T8_13,
    T8_14] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel8) s15) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

-- Class 9: 3 marks, forbidden pairs [(0, 1), (0, 2), (1, 2), (2, 1)] (by position).
private abbrev rel9 : List (NetMark 3 × NetMark 3) := [(.attach 0, .green 0),
  (.attach 0, .attach 1), (.green 0, .attach 1), (.attach 1, .green 0)]

private theorem T9_0 : ι (markedTreeEGF (relOfList rel9) s0) = bb :=
  congrArg ι (markedTreeEGF_empty_congr _ _)

private theorem T9_1 : ι (markedTreeEGF (relOfList rel9) s1) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel9) s1 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T9_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel9) s1) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T9_2 : ι (markedTreeEGF (relOfList rel9) s2) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel9) s2 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T9_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel9) s2) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T9_3 : ι (markedTreeEGF (relOfList rel9) s3) =
    (8 * bb ^ 3 + 4 * bb ^ 5) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel9) s3 (by decide)
    [s1]
    (by decide) (by decide)
    [(s2, s1), (s1, s2)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T9_0, T9_1, T9_2] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel9) s3) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T9_4 : ι (markedTreeEGF (relOfList rel9) s4) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel9) s4 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T9_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel9) s4) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T9_5 : ι (markedTreeEGF (relOfList rel9) s5) =
    (8 * bb ^ 3 + 4 * bb ^ 5) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel9) s5 (by decide)
    [s1]
    (by decide) (by decide)
    [(s4, s1), (s1, s4)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T9_0, T9_1, T9_4] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel9) s5) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T9_6 : ι (markedTreeEGF (relOfList rel9) s6) =
    (8 * bb ^ 5) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel9) s6 (by decide)
    []
    (by decide) (by decide)
    [(s4, s2), (s2, s4)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T9_0, T9_2, T9_4] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel9) s6) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T9_7 : ι (markedTreeEGF (relOfList rel9) s7) =
    (64 * bb ^ 6 + 64 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel9) s7 (by decide)
    []
    (by decide) (by decide)
    [(s6, s1), (s5, s2), (s4, s3), (s3, s4), (s2, s5), (s1, s6)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T9_0, T9_1, T9_2, T9_3, T9_4, T9_5, T9_6] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel9) s7) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

-- Class 10: 3 marks, forbidden pairs [(0, 1), (1, 0)] (by position).
private abbrev rel10 : List (NetMark 3 × NetMark 3) := [(.attach 0, .green 0),
  (.green 0, .attach 0)]

private theorem T10_0 : ι (markedTreeEGF (relOfList rel10) s0) = bb :=
  congrArg ι (markedTreeEGF_empty_congr _ _)

private theorem T10_1 : ι (markedTreeEGF (relOfList rel10) s1) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel10) s1 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T10_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel10) s1) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T10_2 : ι (markedTreeEGF (relOfList rel10) s2) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel10) s2 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T10_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel10) s2) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T10_3 : ι (markedTreeEGF (relOfList rel10) s3) =
    (8 * bb ^ 5) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel10) s3 (by decide)
    []
    (by decide) (by decide)
    [(s2, s1), (s1, s2)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T10_0, T10_1, T10_2] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel10) s3) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T10_4 : ι (markedTreeEGF (relOfList rel10) s4) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel10) s4 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T10_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel10) s4) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T10_5 : ι (markedTreeEGF (relOfList rel10) s5) =
    (16 * bb ^ 3) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel10) s5 (by decide)
    [s4, s1]
    (by decide) (by decide)
    [(s4, s1), (s1, s4)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T10_0, T10_1, T10_4] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel10) s5) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T10_6 : ι (markedTreeEGF (relOfList rel10) s6) =
    (16 * bb ^ 3) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel10) s6 (by decide)
    [s4, s2]
    (by decide) (by decide)
    [(s4, s2), (s2, s4)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T10_0, T10_2, T10_4] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel10) s6) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T10_7 : ι (markedTreeEGF (relOfList rel10) s7) =
    (160 * bb ^ 6 + 16 * bb ^ 8) / (2 - bb ^ 2) ^ 5 := by
  have h := egf_rec_list (relOfList rel10) s7 (by decide)
    [s3]
    (by decide) (by decide)
    [(s6, s1), (s5, s2), (s4, s3), (s3, s4), (s2, s5), (s1, s6)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T10_0, T10_1, T10_2, T10_3, T10_4, T10_5, T10_6] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel10) s7) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

-- Class 11: 2 marks, forbidden pairs [(0, 1)] (by position).
private abbrev rel11 : List (NetMark 3 × NetMark 3) := [(.attach 0, .green 0)]

private theorem T11_0 : ι (markedTreeEGF (relOfList rel11) s0) = bb :=
  congrArg ι (markedTreeEGF_empty_congr _ _)

private theorem T11_1 : ι (markedTreeEGF (relOfList rel11) s1) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel11) s1 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T11_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel11) s1) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T11_2 : ι (markedTreeEGF (relOfList rel11) s2) =
    (2 * bb ^ 2) / (2 - bb ^ 2) ^ 1 := by
  have h := egf_rec_list (relOfList rel11) s2 (by decide)
    [s0]
    (by decide) (by decide)
    []
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T11_0] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel11) s2) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

private theorem T11_3 : ι (markedTreeEGF (relOfList rel11) s3) =
    (8 * bb ^ 3 + 4 * bb ^ 5) / (2 - bb ^ 2) ^ 3 := by
  have h := egf_rec_list (relOfList rel11) s3 (by decide)
    [s1]
    (by decide) (by decide)
    [(s2, s1), (s1, s2)]
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [T11_0, T11_1, T11_2] at h
  rw [eq_div_iff (pow_ne_zero _ hne)]
  have key : ι (markedTreeEGF (relOfList rel11) s3) = _ / (2 - bb ^ 2) := (eq_div_iff hne).mpr h
  rw [key]
  have h2 := hne
  field_simp
  ring

-- The acyclic placements: the block of the mark at each position.
private abbrev Dc0 : List (List (Option (Fin 3))) :=
  [[none, none, none, none, none, none], [none, none, none, none, none, some 0],
   [none, none, none, none, none, some 1], [none, none, none, none, some 0, none],
   [none, none, none, none, some 0, some 0], [none, none, none, none, some 0, some 1],
   [none, none, none, none, some 1, none], [none, none, none, none, some 1, some 0],
   [none, none, none, none, some 1, some 1], [none, none, none, some 0, none, none],
   [none, none, none, some 0, none, some 0], [none, none, none, some 0, none, some 1],
   [none, none, none, some 0, some 0, none], [none, none, none, some 0, some 0, some 0],
   [none, none, none, some 0, some 0, some 1], [none, none, none, some 0, some 1, none]]

private abbrev Dc1 : List (List (Option (Fin 3))) :=
  [[none, none, none, some 0, some 1, some 0], [none, none, none, some 0, some 1, some 1],
   [none, none, none, some 2, none, none], [none, none, none, some 2, none, some 0],
   [none, none, none, some 2, some 0, none], [none, none, none, some 2, some 0, some 0],
   [none, none, some 0, none, none, none], [none, none, some 0, none, none, some 0],
   [none, none, some 0, none, none, some 1], [none, none, some 0, none, some 0, none],
   [none, none, some 0, none, some 0, some 0], [none, none, some 0, none, some 0, some 1],
   [none, none, some 0, none, some 1, none], [none, none, some 0, none, some 1, some 0],
   [none, none, some 0, none, some 1, some 1], [none, none, some 0, some 0, none, none]]

private abbrev Dc2 : List (List (Option (Fin 3))) :=
  [[none, none, some 0, some 0, none, some 0], [none, none, some 0, some 0, none, some 1],
   [none, none, some 0, some 0, some 0, none], [none, none, some 0, some 0, some 0, some 0],
   [none, none, some 0, some 0, some 0, some 1], [none, none, some 0, some 0, some 1, none],
   [none, none, some 0, some 0, some 1, some 0], [none, none, some 0, some 0, some 1, some 1],
   [none, none, some 0, some 2, none, none], [none, none, some 0, some 2, none, some 0],
   [none, none, some 0, some 2, some 0, none], [none, none, some 0, some 2, some 0, some 0],
   [none, none, some 2, none, none, none], [none, none, some 2, none, none, some 0],
   [none, none, some 2, none, some 0, none], [none, none, some 2, none, some 0, some 0]]

private abbrev Dc3 : List (List (Option (Fin 3))) :=
  [[none, none, some 2, some 0, none, none], [none, none, some 2, some 0, none, some 0],
   [none, none, some 2, some 0, some 0, none], [none, none, some 2, some 0, some 0, some 0],
   [none, none, some 2, some 2, none, none], [none, none, some 2, some 2, none, some 0],
   [none, none, some 2, some 2, some 0, none], [none, none, some 2, some 2, some 0, some 0],
   [none, some 1, none, none, none, none], [none, some 1, none, none, none, some 0],
   [none, some 1, none, none, none, some 1], [none, some 1, none, none, some 0, none],
   [none, some 1, none, none, some 0, some 0], [none, some 1, none, none, some 0, some 1],
   [none, some 1, none, none, some 1, none], [none, some 1, none, none, some 1, some 0]]

private abbrev Dc4 : List (List (Option (Fin 3))) :=
  [[none, some 1, none, none, some 1, some 1], [none, some 1, none, some 2, none, none],
   [none, some 1, some 2, none, none, none], [none, some 1, some 2, some 2, none, none],
   [none, some 2, none, none, none, none], [none, some 2, none, none, none, some 1],
   [none, some 2, none, none, some 1, none], [none, some 2, none, none, some 1, some 1],
   [none, some 2, none, some 0, none, none], [none, some 2, none, some 2, none, none],
   [none, some 2, some 0, none, none, none], [none, some 2, some 0, some 0, none, none],
   [none, some 2, some 0, some 2, none, none], [none, some 2, some 2, none, none, none],
   [none, some 2, some 2, some 0, none, none], [none, some 2, some 2, some 2, none, none]]

private abbrev Dc5 : List (List (Option (Fin 3))) :=
  [[some 1, none, none, none, none, none], [some 1, none, none, none, none, some 0],
   [some 1, none, none, none, none, some 1], [some 1, none, none, none, some 0, none],
   [some 1, none, none, none, some 0, some 0], [some 1, none, none, none, some 0, some 1],
   [some 1, none, none, none, some 1, none], [some 1, none, none, none, some 1, some 0],
   [some 1, none, none, none, some 1, some 1], [some 1, none, none, some 2, none, none],
   [some 1, none, some 2, none, none, none], [some 1, none, some 2, some 2, none, none],
   [some 1, some 1, none, none, none, none], [some 1, some 1, none, none, none, some 0],
   [some 1, some 1, none, none, none, some 1], [some 1, some 1, none, none, some 0, none]]

private abbrev Dc6 : List (List (Option (Fin 3))) :=
  [[some 1, some 1, none, none, some 0, some 0], [some 1, some 1, none, none, some 0, some 1],
   [some 1, some 1, none, none, some 1, none], [some 1, some 1, none, none, some 1, some 0],
   [some 1, some 1, none, none, some 1, some 1], [some 1, some 1, none, some 2, none, none],
   [some 1, some 1, some 2, none, none, none], [some 1, some 1, some 2, some 2, none, none],
   [some 1, some 2, none, none, none, none], [some 1, some 2, none, none, none, some 1],
   [some 1, some 2, none, none, some 1, none], [some 1, some 2, none, none, some 1, some 1],
   [some 1, some 2, none, some 2, none, none], [some 1, some 2, some 2, none, none, none],
   [some 1, some 2, some 2, some 2, none, none], [some 2, none, none, none, none, none]]

private abbrev Dc7 : List (List (Option (Fin 3))) :=
  [[some 2, none, none, none, none, some 1], [some 2, none, none, none, some 1, none],
   [some 2, none, none, none, some 1, some 1], [some 2, none, none, some 0, none, none],
   [some 2, none, none, some 2, none, none], [some 2, none, some 0, none, none, none],
   [some 2, none, some 0, some 0, none, none], [some 2, none, some 0, some 2, none, none],
   [some 2, none, some 2, none, none, none], [some 2, none, some 2, some 0, none, none],
   [some 2, none, some 2, some 2, none, none], [some 2, some 1, none, none, none, none],
   [some 2, some 1, none, none, none, some 1], [some 2, some 1, none, none, some 1, none],
   [some 2, some 1, none, none, some 1, some 1], [some 2, some 1, none, some 2, none, none]]

private abbrev Dc8 : List (List (Option (Fin 3))) :=
  [[some 2, some 1, some 2, none, none, none], [some 2, some 1, some 2, some 2, none, none],
   [some 2, some 2, none, none, none, none], [some 2, some 2, none, none, none, some 1],
   [some 2, some 2, none, none, some 1, none], [some 2, some 2, none, none, some 1, some 1],
   [some 2, some 2, none, some 0, none, none], [some 2, some 2, none, some 2, none, none],
   [some 2, some 2, some 0, none, none, none], [some 2, some 2, some 0, some 0, none, none],
   [some 2, some 2, some 0, some 2, none, none], [some 2, some 2, some 2, none, none, none],
   [some 2, some 2, some 2, some 0, none, none], [some 2, some 2, some 2, some 2, none, none]]

private abbrev Dl : List (List (Option (Fin 3))) :=
  Dc0 ++ Dc1 ++ Dc2 ++ Dc3 ++ Dc4 ++ Dc5 ++ Dc6 ++ Dc7 ++ Dc8

private theorem complete_aux : ∀ a0 a1 a2 a3 a4 a5 : Option (Fin 3),
    acyclicB (mkD [a0, a1, a2, a3, a4, a5]) = true → [a0, a1, a2, a3, a4, a5] ∈ Dl := by
  decide

private theorem hcomplete :
    ∀ D : NetMark 3 → Option (Fin 3), acyclicB D = true → D ∈ Dl.map mkD := by
  intro D hD
  have e : D = mkD [D (.attach 0), D (.green 0), D (.attach 1), D (.green 1), D (.attach 2),
      D (.green 2)] := by
    funext x
    cases x with
    | green i => fin_cases i <;> rfl
    | attach i => fin_cases i <;> rfl
  rw [e] at hD ⊢
  exact List.mem_map_of_mem (complete_aux _ _ _ _ _ _ hD)

private theorem hsound : ∀ v ∈ Dl, acyclicB (mkD (k := 3) v) = true := by decide +kernel

private theorem hnd : (Dl.map (mkD (k := 3))).Nodup := by
  have hv : ∀ v ∈ Dl, v = [mkD v (.attach 0), mkD v (.green 0), mkD v (.attach 1),
      mkD v (.green 1), mkD v (.attach 2), mkD v (.green 2)] := by
    decide +kernel
  refine List.Nodup.map_on (fun x hx y hy hxy => ?_) (by decide +kernel)
  rw [hv x hx, hv y hy, hxy]

private theorem blk0_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, none, none]))
      (placedIn (mkD [none, none, none, none, none, none]) (none)) =
      markedTreeEGF (relOfList rel0) s63 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk0_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, none, none]))
      (placedIn (mkD [none, none, none, none, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk0_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, none, none]))
      (placedIn (mkD [none, none, none, none, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk0_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, none, none]))
      (placedIn (mkD [none, none, none, none, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk1_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, none, some 0]))
      (placedIn (mkD [none, none, none, none, none, some 0]) (none)) =
      markedTreeEGF (relOfList rel2) s31 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk1_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, none, some 0]))
      (placedIn (mkD [none, none, none, none, none, some 0]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk1_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, none, some 0]))
      (placedIn (mkD [none, none, none, none, none, some 0]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk1_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, none, some 0]))
      (placedIn (mkD [none, none, none, none, none, some 0]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk2_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, none, some 1]))
      (placedIn (mkD [none, none, none, none, none, some 1]) (none)) =
      markedTreeEGF (relOfList rel2) s31 :=
  egf_forbidden_perm _ _ [.green 1, .attach 2, .green 0, .attach 1, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk2_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, none, some 1]))
      (placedIn (mkD [none, none, none, none, none, some 1]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk2_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, none, some 1]))
      (placedIn (mkD [none, none, none, none, none, some 1]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk2_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, none, some 1]))
      (placedIn (mkD [none, none, none, none, none, some 1]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk3_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, some 0, none]))
      (placedIn (mkD [none, none, none, none, some 0, none]) (none)) =
      markedTreeEGF (relOfList rel2) s31 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk3_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, some 0, none]))
      (placedIn (mkD [none, none, none, none, some 0, none]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk3_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, some 0, none]))
      (placedIn (mkD [none, none, none, none, some 0, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk3_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, some 0, none]))
      (placedIn (mkD [none, none, none, none, some 0, none]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk4_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, some 0, some 0]))
      (placedIn (mkD [none, none, none, none, some 0, some 0]) (none)) =
      markedTreeEGF (relOfList rel4) s15 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk4_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, some 0, some 0]))
      (placedIn (mkD [none, none, none, none, some 0, some 0]) (some 0)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 2, .green 2, .attach 0,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk4_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, some 0, some 0]))
      (placedIn (mkD [none, none, none, none, some 0, some 0]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk4_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, some 0, some 0]))
      (placedIn (mkD [none, none, none, none, some 0, some 0]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk5_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, some 0, some 1]))
      (placedIn (mkD [none, none, none, none, some 0, some 1]) (none)) =
      markedTreeEGF (relOfList rel4) s15 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk5_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, some 0, some 1]))
      (placedIn (mkD [none, none, none, none, some 0, some 1]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk5_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, some 0, some 1]))
      (placedIn (mkD [none, none, none, none, some 0, some 1]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk5_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, some 0, some 1]))
      (placedIn (mkD [none, none, none, none, some 0, some 1]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk6_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, some 1, none]))
      (placedIn (mkD [none, none, none, none, some 1, none]) (none)) =
      markedTreeEGF (relOfList rel2) s31 :=
  egf_forbidden_perm _ _ [.green 1, .attach 2, .green 0, .attach 1, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk6_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, some 1, none]))
      (placedIn (mkD [none, none, none, none, some 1, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk6_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, some 1, none]))
      (placedIn (mkD [none, none, none, none, some 1, none]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk6_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, some 1, none]))
      (placedIn (mkD [none, none, none, none, some 1, none]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk7_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, some 1, some 0]))
      (placedIn (mkD [none, none, none, none, some 1, some 0]) (none)) =
      markedTreeEGF (relOfList rel4) s15 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk7_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, some 1, some 0]))
      (placedIn (mkD [none, none, none, none, some 1, some 0]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk7_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, some 1, some 0]))
      (placedIn (mkD [none, none, none, none, some 1, some 0]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk7_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, some 1, some 0]))
      (placedIn (mkD [none, none, none, none, some 1, some 0]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk8_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, some 1, some 1]))
      (placedIn (mkD [none, none, none, none, some 1, some 1]) (none)) =
      markedTreeEGF (relOfList rel4) s15 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk8_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, some 1, some 1]))
      (placedIn (mkD [none, none, none, none, some 1, some 1]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk8_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, some 1, some 1]))
      (placedIn (mkD [none, none, none, none, some 1, some 1]) (some 1)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 2, .green 2, .attach 0,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk8_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, some 1, some 1]))
      (placedIn (mkD [none, none, none, none, some 1, some 1]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk9_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, none, none]))
      (placedIn (mkD [none, none, none, some 0, none, none]) (none)) =
      markedTreeEGF (relOfList rel2) s31 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0, .green 2, .green 1,
    .attach 2] (by decide) _ _ (by decide) (by decide)

private theorem blk9_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, none, none]))
      (placedIn (mkD [none, none, none, some 0, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk9_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, none, none]))
      (placedIn (mkD [none, none, none, some 0, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk9_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, none, none]))
      (placedIn (mkD [none, none, none, some 0, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk10_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, none, some 0]))
      (placedIn (mkD [none, none, none, some 0, none, some 0]) (none)) =
      markedTreeEGF (relOfList rel6) s15 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0, .attach 2, .green 1,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk10_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, none, some 0]))
      (placedIn (mkD [none, none, none, some 0, none, some 0]) (some 0)) =
      markedTreeEGF (relOfList rel7) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 2, .attach 0, .green 2,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk10_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, none, some 0]))
      (placedIn (mkD [none, none, none, some 0, none, some 0]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk10_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, none, some 0]))
      (placedIn (mkD [none, none, none, some 0, none, some 0]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk11_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, none, some 1]))
      (placedIn (mkD [none, none, none, some 0, none, some 1]) (none)) =
      markedTreeEGF (relOfList rel8) s15 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .green 0, .attach 2, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk11_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, none, some 1]))
      (placedIn (mkD [none, none, none, some 0, none, some 1]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk11_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, none, some 1]))
      (placedIn (mkD [none, none, none, some 0, none, some 1]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk11_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, none, some 1]))
      (placedIn (mkD [none, none, none, some 0, none, some 1]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk12_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, some 0, none]))
      (placedIn (mkD [none, none, none, some 0, some 0, none]) (none)) =
      markedTreeEGF (relOfList rel6) s15 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0, .attach 2, .green 2,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk12_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, some 0, none]))
      (placedIn (mkD [none, none, none, some 0, some 0, none]) (some 0)) =
      markedTreeEGF (relOfList rel7) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 2, .attach 0, .green 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk12_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, some 0, none]))
      (placedIn (mkD [none, none, none, some 0, some 0, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk12_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, some 0, none]))
      (placedIn (mkD [none, none, none, some 0, some 0, none]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk13_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, some 0, some 0]))
      (placedIn (mkD [none, none, none, some 0, some 0, some 0]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk13_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, some 0, some 0]))
      (placedIn (mkD [none, none, none, some 0, some 0, some 0]) (some 0)) =
      markedTreeEGF (relOfList rel10) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 2, .green 2, .attach 1, .attach 0,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk13_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, some 0, some 0]))
      (placedIn (mkD [none, none, none, some 0, some 0, some 0]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk13_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, some 0, some 0]))
      (placedIn (mkD [none, none, none, some 0, some 0, some 0]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk14_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, some 0, some 1]))
      (placedIn (mkD [none, none, none, some 0, some 0, some 1]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk14_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, some 0, some 1]))
      (placedIn (mkD [none, none, none, some 0, some 0, some 1]) (some 0)) =
      markedTreeEGF (relOfList rel11) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 2, .green 0, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk14_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, some 0, some 1]))
      (placedIn (mkD [none, none, none, some 0, some 0, some 1]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk14_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, some 0, some 1]))
      (placedIn (mkD [none, none, none, some 0, some 0, some 1]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk15_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, some 1, none]))
      (placedIn (mkD [none, none, none, some 0, some 1, none]) (none)) =
      markedTreeEGF (relOfList rel8) s15 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .green 0, .attach 2, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk15_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, some 1, none]))
      (placedIn (mkD [none, none, none, some 0, some 1, none]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk15_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, some 1, none]))
      (placedIn (mkD [none, none, none, some 0, some 1, none]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk15_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, some 1, none]))
      (placedIn (mkD [none, none, none, some 0, some 1, none]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk16_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, some 1, some 0]))
      (placedIn (mkD [none, none, none, some 0, some 1, some 0]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk16_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, some 1, some 0]))
      (placedIn (mkD [none, none, none, some 0, some 1, some 0]) (some 0)) =
      markedTreeEGF (relOfList rel11) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 2, .green 0, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk16_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, some 1, some 0]))
      (placedIn (mkD [none, none, none, some 0, some 1, some 0]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk16_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, some 1, some 0]))
      (placedIn (mkD [none, none, none, some 0, some 1, some 0]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk17_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, some 1, some 1]))
      (placedIn (mkD [none, none, none, some 0, some 1, some 1]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk17_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, some 1, some 1]))
      (placedIn (mkD [none, none, none, some 0, some 1, some 1]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk17_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, some 1, some 1]))
      (placedIn (mkD [none, none, none, some 0, some 1, some 1]) (some 1)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 2, .green 2, .attach 0,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk17_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, some 1, some 1]))
      (placedIn (mkD [none, none, none, some 0, some 1, some 1]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk18_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 2, none, none]))
      (placedIn (mkD [none, none, none, some 2, none, none]) (none)) =
      markedTreeEGF (relOfList rel2) s31 :=
  egf_forbidden_perm _ _ [.green 1, .attach 2, .attach 0, .green 2, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk18_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 2, none, none]))
      (placedIn (mkD [none, none, none, some 2, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk18_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 2, none, none]))
      (placedIn (mkD [none, none, none, some 2, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk18_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 2, none, none]))
      (placedIn (mkD [none, none, none, some 2, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk19_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 2, none, some 0]))
      (placedIn (mkD [none, none, none, some 2, none, some 0]) (none)) =
      markedTreeEGF (relOfList rel8) s15 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 0, .attach 2, .green 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk19_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 2, none, some 0]))
      (placedIn (mkD [none, none, none, some 2, none, some 0]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk19_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 2, none, some 0]))
      (placedIn (mkD [none, none, none, some 2, none, some 0]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk19_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 2, none, some 0]))
      (placedIn (mkD [none, none, none, some 2, none, some 0]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk20_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 2, some 0, none]))
      (placedIn (mkD [none, none, none, some 2, some 0, none]) (none)) =
      markedTreeEGF (relOfList rel8) s15 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 0, .attach 2, .green 2,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk20_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 2, some 0, none]))
      (placedIn (mkD [none, none, none, some 2, some 0, none]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk20_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 2, some 0, none]))
      (placedIn (mkD [none, none, none, some 2, some 0, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk20_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 2, some 0, none]))
      (placedIn (mkD [none, none, none, some 2, some 0, none]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk21_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 2, some 0, some 0]))
      (placedIn (mkD [none, none, none, some 2, some 0, some 0]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk21_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 2, some 0, some 0]))
      (placedIn (mkD [none, none, none, some 2, some 0, some 0]) (some 0)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 2, .green 2, .attach 0,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk21_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 2, some 0, some 0]))
      (placedIn (mkD [none, none, none, some 2, some 0, some 0]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk21_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 2, some 0, some 0]))
      (placedIn (mkD [none, none, none, some 2, some 0, some 0]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk22_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, none, none]))
      (placedIn (mkD [none, none, some 0, none, none, none]) (none)) =
      markedTreeEGF (relOfList rel2) s31 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 2, .attach 0, .green 1,
    .attach 2] (by decide) _ _ (by decide) (by decide)

private theorem blk22_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, none, none]))
      (placedIn (mkD [none, none, some 0, none, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk22_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, none, none]))
      (placedIn (mkD [none, none, some 0, none, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk22_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, none, none]))
      (placedIn (mkD [none, none, some 0, none, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk23_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, none, some 0]))
      (placedIn (mkD [none, none, some 0, none, none, some 0]) (none)) =
      markedTreeEGF (relOfList rel6) s15 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 2, .attach 0, .green 1,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk23_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, none, some 0]))
      (placedIn (mkD [none, none, some 0, none, none, some 0]) (some 0)) =
      markedTreeEGF (relOfList rel7) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 0, .attach 2, .green 2,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk23_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, none, some 0]))
      (placedIn (mkD [none, none, some 0, none, none, some 0]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk23_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, none, some 0]))
      (placedIn (mkD [none, none, some 0, none, none, some 0]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk24_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, none, some 1]))
      (placedIn (mkD [none, none, some 0, none, none, some 1]) (none)) =
      markedTreeEGF (relOfList rel8) s15 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 2, .green 0, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk24_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, none, some 1]))
      (placedIn (mkD [none, none, some 0, none, none, some 1]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk24_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, none, some 1]))
      (placedIn (mkD [none, none, some 0, none, none, some 1]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk24_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, none, some 1]))
      (placedIn (mkD [none, none, some 0, none, none, some 1]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk25_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, some 0, none]))
      (placedIn (mkD [none, none, some 0, none, some 0, none]) (none)) =
      markedTreeEGF (relOfList rel6) s15 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 2, .attach 0, .green 2,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk25_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, some 0, none]))
      (placedIn (mkD [none, none, some 0, none, some 0, none]) (some 0)) =
      markedTreeEGF (relOfList rel7) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 0, .attach 2, .green 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk25_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, some 0, none]))
      (placedIn (mkD [none, none, some 0, none, some 0, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk25_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, some 0, none]))
      (placedIn (mkD [none, none, some 0, none, some 0, none]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk26_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, some 0, some 0]))
      (placedIn (mkD [none, none, some 0, none, some 0, some 0]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk26_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, some 0, some 0]))
      (placedIn (mkD [none, none, some 0, none, some 0, some 0]) (some 0)) =
      markedTreeEGF (relOfList rel10) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 2, .attach 1, .green 2, .attach 0,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk26_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, some 0, some 0]))
      (placedIn (mkD [none, none, some 0, none, some 0, some 0]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk26_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, some 0, some 0]))
      (placedIn (mkD [none, none, some 0, none, some 0, some 0]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk27_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, some 0, some 1]))
      (placedIn (mkD [none, none, some 0, none, some 0, some 1]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk27_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, some 0, some 1]))
      (placedIn (mkD [none, none, some 0, none, some 0, some 1]) (some 0)) =
      markedTreeEGF (relOfList rel11) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .green 0, .attach 2, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk27_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, some 0, some 1]))
      (placedIn (mkD [none, none, some 0, none, some 0, some 1]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk27_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, some 0, some 1]))
      (placedIn (mkD [none, none, some 0, none, some 0, some 1]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk28_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, some 1, none]))
      (placedIn (mkD [none, none, some 0, none, some 1, none]) (none)) =
      markedTreeEGF (relOfList rel8) s15 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 2, .green 0, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk28_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, some 1, none]))
      (placedIn (mkD [none, none, some 0, none, some 1, none]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk28_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, some 1, none]))
      (placedIn (mkD [none, none, some 0, none, some 1, none]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk28_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, some 1, none]))
      (placedIn (mkD [none, none, some 0, none, some 1, none]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk29_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, some 1, some 0]))
      (placedIn (mkD [none, none, some 0, none, some 1, some 0]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk29_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, some 1, some 0]))
      (placedIn (mkD [none, none, some 0, none, some 1, some 0]) (some 0)) =
      markedTreeEGF (relOfList rel11) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .green 0, .attach 2, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk29_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, some 1, some 0]))
      (placedIn (mkD [none, none, some 0, none, some 1, some 0]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk29_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, some 1, some 0]))
      (placedIn (mkD [none, none, some 0, none, some 1, some 0]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk30_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, some 1, some 1]))
      (placedIn (mkD [none, none, some 0, none, some 1, some 1]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk30_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, some 1, some 1]))
      (placedIn (mkD [none, none, some 0, none, some 1, some 1]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk30_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, some 1, some 1]))
      (placedIn (mkD [none, none, some 0, none, some 1, some 1]) (some 1)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 2, .green 2, .attach 0,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk30_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, some 1, some 1]))
      (placedIn (mkD [none, none, some 0, none, some 1, some 1]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk31_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, none, none]))
      (placedIn (mkD [none, none, some 0, some 0, none, none]) (none)) =
      markedTreeEGF (relOfList rel4) s15 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 2, .green 2, .attach 1,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk31_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, none, none]))
      (placedIn (mkD [none, none, some 0, some 0, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 0, .green 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk31_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, none, none]))
      (placedIn (mkD [none, none, some 0, some 0, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk31_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, none, none]))
      (placedIn (mkD [none, none, some 0, some 0, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk32_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, none, some 0]))
      (placedIn (mkD [none, none, some 0, some 0, none, some 0]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk32_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, none, some 0]))
      (placedIn (mkD [none, none, some 0, some 0, none, some 0]) (some 0)) =
      markedTreeEGF (relOfList rel10) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 2, .attach 0, .green 0, .green 2,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk32_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, none, some 0]))
      (placedIn (mkD [none, none, some 0, some 0, none, some 0]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk32_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, none, some 0]))
      (placedIn (mkD [none, none, some 0, some 0, none, some 0]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk33_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, none, some 1]))
      (placedIn (mkD [none, none, some 0, some 0, none, some 1]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk33_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, none, some 1]))
      (placedIn (mkD [none, none, some 0, some 0, none, some 1]) (some 0)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 0, .green 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk33_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, none, some 1]))
      (placedIn (mkD [none, none, some 0, some 0, none, some 1]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk33_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, none, some 1]))
      (placedIn (mkD [none, none, some 0, some 0, none, some 1]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk34_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, some 0, none]))
      (placedIn (mkD [none, none, some 0, some 0, some 0, none]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk34_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, some 0, none]))
      (placedIn (mkD [none, none, some 0, some 0, some 0, none]) (some 0)) =
      markedTreeEGF (relOfList rel10) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 2, .attach 0, .green 0, .attach 1,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk34_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, some 0, none]))
      (placedIn (mkD [none, none, some 0, some 0, some 0, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk34_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, some 0, none]))
      (placedIn (mkD [none, none, some 0, some 0, some 0, none]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk35_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, some 0, some 0]))
      (placedIn (mkD [none, none, some 0, some 0, some 0, some 0]) (none)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk35_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, some 0, some 0]))
      (placedIn (mkD [none, none, some 0, some 0, some 0, some 0]) (some 0)) =
      markedTreeEGF (relOfList rel4) s15 :=
  egf_forbidden_perm _ _ [.attach 2, .green 2, .attach 0, .green 0, .attach 1,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk35_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, some 0, some 0]))
      (placedIn (mkD [none, none, some 0, some 0, some 0, some 0]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk35_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, some 0, some 0]))
      (placedIn (mkD [none, none, some 0, some 0, some 0, some 0]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk36_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, some 0, some 1]))
      (placedIn (mkD [none, none, some 0, some 0, some 0, some 1]) (none)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk36_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, some 0, some 1]))
      (placedIn (mkD [none, none, some 0, some 0, some 0, some 1]) (some 0)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 2, .green 0, .attach 1, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk36_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, some 0, some 1]))
      (placedIn (mkD [none, none, some 0, some 0, some 0, some 1]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk36_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, some 0, some 1]))
      (placedIn (mkD [none, none, some 0, some 0, some 0, some 1]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk37_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, some 1, none]))
      (placedIn (mkD [none, none, some 0, some 0, some 1, none]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk37_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, some 1, none]))
      (placedIn (mkD [none, none, some 0, some 0, some 1, none]) (some 0)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 0, .green 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk37_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, some 1, none]))
      (placedIn (mkD [none, none, some 0, some 0, some 1, none]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk37_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, some 1, none]))
      (placedIn (mkD [none, none, some 0, some 0, some 1, none]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk38_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, some 1, some 0]))
      (placedIn (mkD [none, none, some 0, some 0, some 1, some 0]) (none)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk38_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, some 1, some 0]))
      (placedIn (mkD [none, none, some 0, some 0, some 1, some 0]) (some 0)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 2, .green 0, .attach 1, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk38_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, some 1, some 0]))
      (placedIn (mkD [none, none, some 0, some 0, some 1, some 0]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk38_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, some 1, some 0]))
      (placedIn (mkD [none, none, some 0, some 0, some 1, some 0]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk39_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, some 1, some 1]))
      (placedIn (mkD [none, none, some 0, some 0, some 1, some 1]) (none)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk39_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, some 1, some 1]))
      (placedIn (mkD [none, none, some 0, some 0, some 1, some 1]) (some 0)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 0, .green 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk39_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, some 1, some 1]))
      (placedIn (mkD [none, none, some 0, some 0, some 1, some 1]) (some 1)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 2, .green 2, .attach 0,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk39_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, some 1, some 1]))
      (placedIn (mkD [none, none, some 0, some 0, some 1, some 1]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk40_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 2, none, none]))
      (placedIn (mkD [none, none, some 0, some 2, none, none]) (none)) =
      markedTreeEGF (relOfList rel4) s15 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 2, .green 2, .attach 1,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk40_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 2, none, none]))
      (placedIn (mkD [none, none, some 0, some 2, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk40_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 2, none, none]))
      (placedIn (mkD [none, none, some 0, some 2, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk40_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 2, none, none]))
      (placedIn (mkD [none, none, some 0, some 2, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk41_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 2, none, some 0]))
      (placedIn (mkD [none, none, some 0, some 2, none, some 0]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk41_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 2, none, some 0]))
      (placedIn (mkD [none, none, some 0, some 2, none, some 0]) (some 0)) =
      markedTreeEGF (relOfList rel11) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 0, .attach 2, .green 2,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk41_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 2, none, some 0]))
      (placedIn (mkD [none, none, some 0, some 2, none, some 0]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk41_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 2, none, some 0]))
      (placedIn (mkD [none, none, some 0, some 2, none, some 0]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk42_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 2, some 0, none]))
      (placedIn (mkD [none, none, some 0, some 2, some 0, none]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk42_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 2, some 0, none]))
      (placedIn (mkD [none, none, some 0, some 2, some 0, none]) (some 0)) =
      markedTreeEGF (relOfList rel11) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 0, .attach 2, .green 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk42_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 2, some 0, none]))
      (placedIn (mkD [none, none, some 0, some 2, some 0, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk42_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 2, some 0, none]))
      (placedIn (mkD [none, none, some 0, some 2, some 0, none]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk43_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 2, some 0, some 0]))
      (placedIn (mkD [none, none, some 0, some 2, some 0, some 0]) (none)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk43_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 2, some 0, some 0]))
      (placedIn (mkD [none, none, some 0, some 2, some 0, some 0]) (some 0)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 2, .attach 0, .green 2, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk43_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 2, some 0, some 0]))
      (placedIn (mkD [none, none, some 0, some 2, some 0, some 0]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk43_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 2, some 0, some 0]))
      (placedIn (mkD [none, none, some 0, some 2, some 0, some 0]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk44_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, none, none, none]))
      (placedIn (mkD [none, none, some 2, none, none, none]) (none)) =
      markedTreeEGF (relOfList rel2) s31 :=
  egf_forbidden_perm _ _ [.green 1, .attach 2, .green 2, .attach 0, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk44_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, none, none, none]))
      (placedIn (mkD [none, none, some 2, none, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk44_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, none, none, none]))
      (placedIn (mkD [none, none, some 2, none, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk44_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, none, none, none]))
      (placedIn (mkD [none, none, some 2, none, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk45_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, none, none, some 0]))
      (placedIn (mkD [none, none, some 2, none, none, some 0]) (none)) =
      markedTreeEGF (relOfList rel8) s15 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 2, .attach 0, .green 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk45_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, none, none, some 0]))
      (placedIn (mkD [none, none, some 2, none, none, some 0]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk45_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, none, none, some 0]))
      (placedIn (mkD [none, none, some 2, none, none, some 0]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk45_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, none, none, some 0]))
      (placedIn (mkD [none, none, some 2, none, none, some 0]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk46_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, none, some 0, none]))
      (placedIn (mkD [none, none, some 2, none, some 0, none]) (none)) =
      markedTreeEGF (relOfList rel8) s15 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 2, .attach 0, .green 2,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk46_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, none, some 0, none]))
      (placedIn (mkD [none, none, some 2, none, some 0, none]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk46_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, none, some 0, none]))
      (placedIn (mkD [none, none, some 2, none, some 0, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk46_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, none, some 0, none]))
      (placedIn (mkD [none, none, some 2, none, some 0, none]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk47_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, none, some 0, some 0]))
      (placedIn (mkD [none, none, some 2, none, some 0, some 0]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk47_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, none, some 0, some 0]))
      (placedIn (mkD [none, none, some 2, none, some 0, some 0]) (some 0)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 2, .green 2, .attach 0,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk47_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, none, some 0, some 0]))
      (placedIn (mkD [none, none, some 2, none, some 0, some 0]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk47_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, none, some 0, some 0]))
      (placedIn (mkD [none, none, some 2, none, some 0, some 0]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk48_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 0, none, none]))
      (placedIn (mkD [none, none, some 2, some 0, none, none]) (none)) =
      markedTreeEGF (relOfList rel4) s15 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 2, .green 2, .attach 1,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk48_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 0, none, none]))
      (placedIn (mkD [none, none, some 2, some 0, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk48_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 0, none, none]))
      (placedIn (mkD [none, none, some 2, some 0, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk48_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 0, none, none]))
      (placedIn (mkD [none, none, some 2, some 0, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk49_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 0, none, some 0]))
      (placedIn (mkD [none, none, some 2, some 0, none, some 0]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk49_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 0, none, some 0]))
      (placedIn (mkD [none, none, some 2, some 0, none, some 0]) (some 0)) =
      markedTreeEGF (relOfList rel11) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 2, .attach 0, .green 2,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk49_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 0, none, some 0]))
      (placedIn (mkD [none, none, some 2, some 0, none, some 0]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk49_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 0, none, some 0]))
      (placedIn (mkD [none, none, some 2, some 0, none, some 0]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk50_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 0, some 0, none]))
      (placedIn (mkD [none, none, some 2, some 0, some 0, none]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk50_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 0, some 0, none]))
      (placedIn (mkD [none, none, some 2, some 0, some 0, none]) (some 0)) =
      markedTreeEGF (relOfList rel11) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 2, .attach 0, .green 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk50_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 0, some 0, none]))
      (placedIn (mkD [none, none, some 2, some 0, some 0, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk50_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 0, some 0, none]))
      (placedIn (mkD [none, none, some 2, some 0, some 0, none]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk51_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 0, some 0, some 0]))
      (placedIn (mkD [none, none, some 2, some 0, some 0, some 0]) (none)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk51_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 0, some 0, some 0]))
      (placedIn (mkD [none, none, some 2, some 0, some 0, some 0]) (some 0)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 2, .green 2, .attach 0, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk51_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 0, some 0, some 0]))
      (placedIn (mkD [none, none, some 2, some 0, some 0, some 0]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk51_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 0, some 0, some 0]))
      (placedIn (mkD [none, none, some 2, some 0, some 0, some 0]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk52_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 2, none, none]))
      (placedIn (mkD [none, none, some 2, some 2, none, none]) (none)) =
      markedTreeEGF (relOfList rel4) s15 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 2, .green 2, .attach 1,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk52_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 2, none, none]))
      (placedIn (mkD [none, none, some 2, some 2, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk52_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 2, none, none]))
      (placedIn (mkD [none, none, some 2, some 2, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk52_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 2, none, none]))
      (placedIn (mkD [none, none, some 2, some 2, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 0, .green 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk53_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 2, none, some 0]))
      (placedIn (mkD [none, none, some 2, some 2, none, some 0]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk53_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 2, none, some 0]))
      (placedIn (mkD [none, none, some 2, some 2, none, some 0]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk53_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 2, none, some 0]))
      (placedIn (mkD [none, none, some 2, some 2, none, some 0]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk53_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 2, none, some 0]))
      (placedIn (mkD [none, none, some 2, some 2, none, some 0]) (some 2)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 0, .green 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk54_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 2, some 0, none]))
      (placedIn (mkD [none, none, some 2, some 2, some 0, none]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk54_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 2, some 0, none]))
      (placedIn (mkD [none, none, some 2, some 2, some 0, none]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk54_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 2, some 0, none]))
      (placedIn (mkD [none, none, some 2, some 2, some 0, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk54_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 2, some 0, none]))
      (placedIn (mkD [none, none, some 2, some 2, some 0, none]) (some 2)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 0, .green 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk55_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 2, some 0, some 0]))
      (placedIn (mkD [none, none, some 2, some 2, some 0, some 0]) (none)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk55_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 2, some 0, some 0]))
      (placedIn (mkD [none, none, some 2, some 2, some 0, some 0]) (some 0)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 2, .green 2, .attach 0,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk55_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 2, some 0, some 0]))
      (placedIn (mkD [none, none, some 2, some 2, some 0, some 0]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk55_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 2, some 0, some 0]))
      (placedIn (mkD [none, none, some 2, some 2, some 0, some 0]) (some 2)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 0, .green 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk56_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, none, none]))
      (placedIn (mkD [none, some 1, none, none, none, none]) (none)) =
      markedTreeEGF (relOfList rel2) s31 :=
  egf_forbidden_perm _ _ [.attach 0, .green 2, .green 0, .attach 1, .green 1,
    .attach 2] (by decide) _ _ (by decide) (by decide)

private theorem blk56_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, none, none]))
      (placedIn (mkD [none, some 1, none, none, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk56_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, none, none]))
      (placedIn (mkD [none, some 1, none, none, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk56_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, none, none]))
      (placedIn (mkD [none, some 1, none, none, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk57_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, none, some 0]))
      (placedIn (mkD [none, some 1, none, none, none, some 0]) (none)) =
      markedTreeEGF (relOfList rel8) s15 :=
  egf_forbidden_perm _ _ [.green 0, .attach 2, .attach 1, .green 1, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk57_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, none, some 0]))
      (placedIn (mkD [none, some 1, none, none, none, some 0]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk57_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, none, some 0]))
      (placedIn (mkD [none, some 1, none, none, none, some 0]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk57_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, none, some 0]))
      (placedIn (mkD [none, some 1, none, none, none, some 0]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk58_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, none, some 1]))
      (placedIn (mkD [none, some 1, none, none, none, some 1]) (none)) =
      markedTreeEGF (relOfList rel6) s15 :=
  egf_forbidden_perm _ _ [.attach 0, .attach 2, .green 0, .attach 1, .green 1,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk58_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, none, some 1]))
      (placedIn (mkD [none, some 1, none, none, none, some 1]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk58_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, none, some 1]))
      (placedIn (mkD [none, some 1, none, none, none, some 1]) (some 1)) =
      markedTreeEGF (relOfList rel7) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .attach 0, .green 1, .attach 2, .green 2,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk58_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, none, some 1]))
      (placedIn (mkD [none, some 1, none, none, none, some 1]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk59_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, some 0, none]))
      (placedIn (mkD [none, some 1, none, none, some 0, none]) (none)) =
      markedTreeEGF (relOfList rel8) s15 :=
  egf_forbidden_perm _ _ [.green 0, .attach 2, .attach 1, .green 1, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk59_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, some 0, none]))
      (placedIn (mkD [none, some 1, none, none, some 0, none]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk59_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, some 0, none]))
      (placedIn (mkD [none, some 1, none, none, some 0, none]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk59_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, some 0, none]))
      (placedIn (mkD [none, some 1, none, none, some 0, none]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk60_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, some 0, some 0]))
      (placedIn (mkD [none, some 1, none, none, some 0, some 0]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.attach 0, .green 1, .green 0, .attach 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk60_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, some 0, some 0]))
      (placedIn (mkD [none, some 1, none, none, some 0, some 0]) (some 0)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 2, .green 2, .attach 0,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk60_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, some 0, some 0]))
      (placedIn (mkD [none, some 1, none, none, some 0, some 0]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk60_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, some 0, some 0]))
      (placedIn (mkD [none, some 1, none, none, some 0, some 0]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk61_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, some 0, some 1]))
      (placedIn (mkD [none, some 1, none, none, some 0, some 1]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.attach 0, .green 1, .green 0, .attach 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk61_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, some 0, some 1]))
      (placedIn (mkD [none, some 1, none, none, some 0, some 1]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk61_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, some 0, some 1]))
      (placedIn (mkD [none, some 1, none, none, some 0, some 1]) (some 1)) =
      markedTreeEGF (relOfList rel11) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 0, .green 1, .attach 2, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk61_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, some 0, some 1]))
      (placedIn (mkD [none, some 1, none, none, some 0, some 1]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk62_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, some 1, none]))
      (placedIn (mkD [none, some 1, none, none, some 1, none]) (none)) =
      markedTreeEGF (relOfList rel6) s15 :=
  egf_forbidden_perm _ _ [.attach 0, .attach 2, .green 0, .attach 1, .green 2,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk62_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, some 1, none]))
      (placedIn (mkD [none, some 1, none, none, some 1, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk62_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, some 1, none]))
      (placedIn (mkD [none, some 1, none, none, some 1, none]) (some 1)) =
      markedTreeEGF (relOfList rel7) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .attach 0, .green 1, .attach 2, .green 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk62_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, some 1, none]))
      (placedIn (mkD [none, some 1, none, none, some 1, none]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk63_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, some 1, some 0]))
      (placedIn (mkD [none, some 1, none, none, some 1, some 0]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.attach 0, .green 1, .green 0, .attach 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk63_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, some 1, some 0]))
      (placedIn (mkD [none, some 1, none, none, some 1, some 0]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk63_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, some 1, some 0]))
      (placedIn (mkD [none, some 1, none, none, some 1, some 0]) (some 1)) =
      markedTreeEGF (relOfList rel11) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 0, .green 1, .attach 2, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk63_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, some 1, some 0]))
      (placedIn (mkD [none, some 1, none, none, some 1, some 0]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk64_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, some 1, some 1]))
      (placedIn (mkD [none, some 1, none, none, some 1, some 1]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.attach 0, .green 1, .green 0, .attach 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk64_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, some 1, some 1]))
      (placedIn (mkD [none, some 1, none, none, some 1, some 1]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk64_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, some 1, some 1]))
      (placedIn (mkD [none, some 1, none, none, some 1, some 1]) (some 1)) =
      markedTreeEGF (relOfList rel10) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 1, .attach 2, .green 2, .attach 0,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk64_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, some 1, some 1]))
      (placedIn (mkD [none, some 1, none, none, some 1, some 1]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk65_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, some 2, none, none]))
      (placedIn (mkD [none, some 1, none, some 2, none, none]) (none)) =
      markedTreeEGF (relOfList rel8) s15 :=
  egf_forbidden_perm _ _ [.attach 0, .attach 2, .green 0, .green 2, .attach 1,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk65_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, some 2, none, none]))
      (placedIn (mkD [none, some 1, none, some 2, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk65_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, some 2, none, none]))
      (placedIn (mkD [none, some 1, none, some 2, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk65_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, some 2, none, none]))
      (placedIn (mkD [none, some 1, none, some 2, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk66_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, some 2, none, none, none]))
      (placedIn (mkD [none, some 1, some 2, none, none, none]) (none)) =
      markedTreeEGF (relOfList rel8) s15 :=
  egf_forbidden_perm _ _ [.attach 0, .attach 2, .green 2, .green 0, .attach 1,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk66_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, some 2, none, none, none]))
      (placedIn (mkD [none, some 1, some 2, none, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk66_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, some 2, none, none, none]))
      (placedIn (mkD [none, some 1, some 2, none, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk66_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, some 2, none, none, none]))
      (placedIn (mkD [none, some 1, some 2, none, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk67_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, some 2, some 2, none, none]))
      (placedIn (mkD [none, some 1, some 2, some 2, none, none]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.attach 0, .green 1, .attach 2, .green 2, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk67_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, some 2, some 2, none, none]))
      (placedIn (mkD [none, some 1, some 2, some 2, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk67_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, some 2, some 2, none, none]))
      (placedIn (mkD [none, some 1, some 2, some 2, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk67_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, some 2, some 2, none, none]))
      (placedIn (mkD [none, some 1, some 2, some 2, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 0, .green 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk68_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, none, none, none, none]))
      (placedIn (mkD [none, some 2, none, none, none, none]) (none)) =
      markedTreeEGF (relOfList rel2) s31 :=
  egf_forbidden_perm _ _ [.attach 0, .green 2, .green 1, .attach 2, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk68_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, none, none, none, none]))
      (placedIn (mkD [none, some 2, none, none, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk68_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, none, none, none, none]))
      (placedIn (mkD [none, some 2, none, none, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk68_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, none, none, none, none]))
      (placedIn (mkD [none, some 2, none, none, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk69_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, none, none, none, some 1]))
      (placedIn (mkD [none, some 2, none, none, none, some 1]) (none)) =
      markedTreeEGF (relOfList rel8) s15 :=
  egf_forbidden_perm _ _ [.attach 0, .attach 2, .attach 1, .green 1, .green 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk69_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, none, none, none, some 1]))
      (placedIn (mkD [none, some 2, none, none, none, some 1]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk69_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, none, none, none, some 1]))
      (placedIn (mkD [none, some 2, none, none, none, some 1]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk69_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, none, none, none, some 1]))
      (placedIn (mkD [none, some 2, none, none, none, some 1]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk70_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, none, none, some 1, none]))
      (placedIn (mkD [none, some 2, none, none, some 1, none]) (none)) =
      markedTreeEGF (relOfList rel8) s15 :=
  egf_forbidden_perm _ _ [.attach 0, .attach 2, .attach 1, .green 1, .green 2,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk70_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, none, none, some 1, none]))
      (placedIn (mkD [none, some 2, none, none, some 1, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk70_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, none, none, some 1, none]))
      (placedIn (mkD [none, some 2, none, none, some 1, none]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk70_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, none, none, some 1, none]))
      (placedIn (mkD [none, some 2, none, none, some 1, none]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk71_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, none, none, some 1, some 1]))
      (placedIn (mkD [none, some 2, none, none, some 1, some 1]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.attach 0, .green 1, .green 0, .attach 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk71_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, none, none, some 1, some 1]))
      (placedIn (mkD [none, some 2, none, none, some 1, some 1]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk71_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, none, none, some 1, some 1]))
      (placedIn (mkD [none, some 2, none, none, some 1, some 1]) (some 1)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 2, .green 2, .attach 0,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk71_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, none, none, some 1, some 1]))
      (placedIn (mkD [none, some 2, none, none, some 1, some 1]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk72_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, none, some 0, none, none]))
      (placedIn (mkD [none, some 2, none, some 0, none, none]) (none)) =
      markedTreeEGF (relOfList rel8) s15 :=
  egf_forbidden_perm _ _ [.green 0, .attach 2, .attach 0, .green 2, .attach 1,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk72_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, none, some 0, none, none]))
      (placedIn (mkD [none, some 2, none, some 0, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk72_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, none, some 0, none, none]))
      (placedIn (mkD [none, some 2, none, some 0, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk72_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, none, some 0, none, none]))
      (placedIn (mkD [none, some 2, none, some 0, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk73_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, none, some 2, none, none]))
      (placedIn (mkD [none, some 2, none, some 2, none, none]) (none)) =
      markedTreeEGF (relOfList rel6) s15 :=
  egf_forbidden_perm _ _ [.attach 0, .attach 2, .green 1, .green 2, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk73_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, none, some 2, none, none]))
      (placedIn (mkD [none, some 2, none, some 2, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk73_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, none, some 2, none, none]))
      (placedIn (mkD [none, some 2, none, some 2, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk73_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, none, some 2, none, none]))
      (placedIn (mkD [none, some 2, none, some 2, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel7) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .attach 0, .green 1, .green 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk74_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, some 0, none, none, none]))
      (placedIn (mkD [none, some 2, some 0, none, none, none]) (none)) =
      markedTreeEGF (relOfList rel8) s15 :=
  egf_forbidden_perm _ _ [.green 0, .attach 2, .green 2, .attach 0, .attach 1,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk74_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, some 0, none, none, none]))
      (placedIn (mkD [none, some 2, some 0, none, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk74_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, some 0, none, none, none]))
      (placedIn (mkD [none, some 2, some 0, none, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk74_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, some 0, none, none, none]))
      (placedIn (mkD [none, some 2, some 0, none, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk75_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, some 0, some 0, none, none]))
      (placedIn (mkD [none, some 2, some 0, some 0, none, none]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.attach 0, .green 1, .attach 2, .green 2, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk75_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, some 0, some 0, none, none]))
      (placedIn (mkD [none, some 2, some 0, some 0, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 0, .green 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk75_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, some 0, some 0, none, none]))
      (placedIn (mkD [none, some 2, some 0, some 0, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk75_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, some 0, some 0, none, none]))
      (placedIn (mkD [none, some 2, some 0, some 0, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk76_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, some 0, some 2, none, none]))
      (placedIn (mkD [none, some 2, some 0, some 2, none, none]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.attach 0, .green 1, .attach 2, .green 2, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk76_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, some 0, some 2, none, none]))
      (placedIn (mkD [none, some 2, some 0, some 2, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk76_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, some 0, some 2, none, none]))
      (placedIn (mkD [none, some 2, some 0, some 2, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk76_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, some 0, some 2, none, none]))
      (placedIn (mkD [none, some 2, some 0, some 2, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel11) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 0, .green 1, .attach 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk77_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, some 2, none, none, none]))
      (placedIn (mkD [none, some 2, some 2, none, none, none]) (none)) =
      markedTreeEGF (relOfList rel6) s15 :=
  egf_forbidden_perm _ _ [.attach 0, .attach 2, .green 2, .green 1, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk77_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, some 2, none, none, none]))
      (placedIn (mkD [none, some 2, some 2, none, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk77_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, some 2, none, none, none]))
      (placedIn (mkD [none, some 2, some 2, none, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk77_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, some 2, none, none, none]))
      (placedIn (mkD [none, some 2, some 2, none, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel7) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .attach 0, .green 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk78_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, some 2, some 0, none, none]))
      (placedIn (mkD [none, some 2, some 2, some 0, none, none]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.attach 0, .green 1, .attach 2, .green 2, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk78_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, some 2, some 0, none, none]))
      (placedIn (mkD [none, some 2, some 2, some 0, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk78_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, some 2, some 0, none, none]))
      (placedIn (mkD [none, some 2, some 2, some 0, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk78_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, some 2, some 0, none, none]))
      (placedIn (mkD [none, some 2, some 2, some 0, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel11) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 0, .attach 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk79_n :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, some 2, some 2, none, none]))
      (placedIn (mkD [none, some 2, some 2, some 2, none, none]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.attach 0, .green 1, .attach 2, .green 2, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk79_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, some 2, some 2, none, none]))
      (placedIn (mkD [none, some 2, some 2, some 2, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk79_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, some 2, some 2, none, none]))
      (placedIn (mkD [none, some 2, some 2, some 2, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk79_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, some 2, some 2, none, none]))
      (placedIn (mkD [none, some 2, some 2, some 2, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel10) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 1, .attach 0, .green 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk80_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, none, none]))
      (placedIn (mkD [some 1, none, none, none, none, none]) (none)) =
      markedTreeEGF (relOfList rel2) s31 :=
  egf_forbidden_perm _ _ [.green 2, .attach 0, .green 0, .attach 1, .green 1,
    .attach 2] (by decide) _ _ (by decide) (by decide)

private theorem blk80_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, none, none]))
      (placedIn (mkD [some 1, none, none, none, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk80_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, none, none]))
      (placedIn (mkD [some 1, none, none, none, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk80_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, none, none]))
      (placedIn (mkD [some 1, none, none, none, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk81_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, none, some 0]))
      (placedIn (mkD [some 1, none, none, none, none, some 0]) (none)) =
      markedTreeEGF (relOfList rel8) s15 :=
  egf_forbidden_perm _ _ [.attach 2, .green 0, .attach 1, .green 1, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk81_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, none, some 0]))
      (placedIn (mkD [some 1, none, none, none, none, some 0]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk81_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, none, some 0]))
      (placedIn (mkD [some 1, none, none, none, none, some 0]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk81_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, none, some 0]))
      (placedIn (mkD [some 1, none, none, none, none, some 0]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk82_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, none, some 1]))
      (placedIn (mkD [some 1, none, none, none, none, some 1]) (none)) =
      markedTreeEGF (relOfList rel6) s15 :=
  egf_forbidden_perm _ _ [.attach 2, .attach 0, .green 0, .attach 1, .green 1,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk82_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, none, some 1]))
      (placedIn (mkD [some 1, none, none, none, none, some 1]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk82_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, none, some 1]))
      (placedIn (mkD [some 1, none, none, none, none, some 1]) (some 1)) =
      markedTreeEGF (relOfList rel7) s3 :=
  egf_forbidden_perm _ _ [.attach 0, .attach 1, .green 1, .attach 2, .green 2,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk82_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, none, some 1]))
      (placedIn (mkD [some 1, none, none, none, none, some 1]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk83_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, some 0, none]))
      (placedIn (mkD [some 1, none, none, none, some 0, none]) (none)) =
      markedTreeEGF (relOfList rel8) s15 :=
  egf_forbidden_perm _ _ [.attach 2, .green 0, .attach 1, .green 1, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk83_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, some 0, none]))
      (placedIn (mkD [some 1, none, none, none, some 0, none]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk83_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, some 0, none]))
      (placedIn (mkD [some 1, none, none, none, some 0, none]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk83_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, some 0, none]))
      (placedIn (mkD [some 1, none, none, none, some 0, none]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk84_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, some 0, some 0]))
      (placedIn (mkD [some 1, none, none, none, some 0, some 0]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 0, .green 0, .attach 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk84_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, some 0, some 0]))
      (placedIn (mkD [some 1, none, none, none, some 0, some 0]) (some 0)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 2, .green 2, .attach 0,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk84_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, some 0, some 0]))
      (placedIn (mkD [some 1, none, none, none, some 0, some 0]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk84_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, some 0, some 0]))
      (placedIn (mkD [some 1, none, none, none, some 0, some 0]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk85_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, some 0, some 1]))
      (placedIn (mkD [some 1, none, none, none, some 0, some 1]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 0, .green 0, .attach 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk85_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, some 0, some 1]))
      (placedIn (mkD [some 1, none, none, none, some 0, some 1]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk85_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, some 0, some 1]))
      (placedIn (mkD [some 1, none, none, none, some 0, some 1]) (some 1)) =
      markedTreeEGF (relOfList rel11) s3 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk85_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, some 0, some 1]))
      (placedIn (mkD [some 1, none, none, none, some 0, some 1]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk86_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, some 1, none]))
      (placedIn (mkD [some 1, none, none, none, some 1, none]) (none)) =
      markedTreeEGF (relOfList rel6) s15 :=
  egf_forbidden_perm _ _ [.attach 2, .attach 0, .green 0, .attach 1, .green 2,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk86_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, some 1, none]))
      (placedIn (mkD [some 1, none, none, none, some 1, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk86_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, some 1, none]))
      (placedIn (mkD [some 1, none, none, none, some 1, none]) (some 1)) =
      markedTreeEGF (relOfList rel7) s3 :=
  egf_forbidden_perm _ _ [.attach 0, .attach 1, .green 1, .attach 2, .green 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk86_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, some 1, none]))
      (placedIn (mkD [some 1, none, none, none, some 1, none]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk87_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, some 1, some 0]))
      (placedIn (mkD [some 1, none, none, none, some 1, some 0]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 0, .green 0, .attach 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk87_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, some 1, some 0]))
      (placedIn (mkD [some 1, none, none, none, some 1, some 0]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk87_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, some 1, some 0]))
      (placedIn (mkD [some 1, none, none, none, some 1, some 0]) (some 1)) =
      markedTreeEGF (relOfList rel11) s3 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk87_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, some 1, some 0]))
      (placedIn (mkD [some 1, none, none, none, some 1, some 0]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk88_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, some 1, some 1]))
      (placedIn (mkD [some 1, none, none, none, some 1, some 1]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 0, .green 0, .attach 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk88_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, some 1, some 1]))
      (placedIn (mkD [some 1, none, none, none, some 1, some 1]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk88_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, some 1, some 1]))
      (placedIn (mkD [some 1, none, none, none, some 1, some 1]) (some 1)) =
      markedTreeEGF (relOfList rel10) s7 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 2, .green 2, .attach 0,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk88_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, some 1, some 1]))
      (placedIn (mkD [some 1, none, none, none, some 1, some 1]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk89_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, some 2, none, none]))
      (placedIn (mkD [some 1, none, none, some 2, none, none]) (none)) =
      markedTreeEGF (relOfList rel8) s15 :=
  egf_forbidden_perm _ _ [.attach 2, .attach 0, .green 0, .green 2, .attach 1,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk89_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, some 2, none, none]))
      (placedIn (mkD [some 1, none, none, some 2, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk89_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, some 2, none, none]))
      (placedIn (mkD [some 1, none, none, some 2, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk89_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, some 2, none, none]))
      (placedIn (mkD [some 1, none, none, some 2, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk90_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, some 2, none, none, none]))
      (placedIn (mkD [some 1, none, some 2, none, none, none]) (none)) =
      markedTreeEGF (relOfList rel8) s15 :=
  egf_forbidden_perm _ _ [.attach 2, .attach 0, .green 2, .green 0, .attach 1,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk90_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, some 2, none, none, none]))
      (placedIn (mkD [some 1, none, some 2, none, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk90_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, some 2, none, none, none]))
      (placedIn (mkD [some 1, none, some 2, none, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk90_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, some 2, none, none, none]))
      (placedIn (mkD [some 1, none, some 2, none, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk91_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, some 2, some 2, none, none]))
      (placedIn (mkD [some 1, none, some 2, some 2, none, none]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 0, .attach 2, .green 2, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk91_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, some 2, some 2, none, none]))
      (placedIn (mkD [some 1, none, some 2, some 2, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk91_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, some 2, some 2, none, none]))
      (placedIn (mkD [some 1, none, some 2, some 2, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk91_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, some 2, some 2, none, none]))
      (placedIn (mkD [some 1, none, some 2, some 2, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 0, .green 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk92_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, none, none]))
      (placedIn (mkD [some 1, some 1, none, none, none, none]) (none)) =
      markedTreeEGF (relOfList rel4) s15 :=
  egf_forbidden_perm _ _ [.attach 2, .green 2, .attach 0, .green 0, .attach 1,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk92_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, none, none]))
      (placedIn (mkD [some 1, some 1, none, none, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk92_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, none, none]))
      (placedIn (mkD [some 1, some 1, none, none, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk92_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, none, none]))
      (placedIn (mkD [some 1, some 1, none, none, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk93_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, none, some 0]))
      (placedIn (mkD [some 1, some 1, none, none, none, some 0]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 2, .green 0, .attach 1, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk93_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, none, some 0]))
      (placedIn (mkD [some 1, some 1, none, none, none, some 0]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk93_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, none, some 0]))
      (placedIn (mkD [some 1, some 1, none, none, none, some 0]) (some 1)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk93_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, none, some 0]))
      (placedIn (mkD [some 1, some 1, none, none, none, some 0]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk94_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, none, some 1]))
      (placedIn (mkD [some 1, some 1, none, none, none, some 1]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 2, .green 0, .attach 1, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk94_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, none, some 1]))
      (placedIn (mkD [some 1, some 1, none, none, none, some 1]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk94_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, none, some 1]))
      (placedIn (mkD [some 1, some 1, none, none, none, some 1]) (some 1)) =
      markedTreeEGF (relOfList rel10) s7 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .green 1, .attach 2, .green 2,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk94_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, none, some 1]))
      (placedIn (mkD [some 1, some 1, none, none, none, some 1]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk95_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, some 0, none]))
      (placedIn (mkD [some 1, some 1, none, none, some 0, none]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 2, .green 0, .attach 1, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk95_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, some 0, none]))
      (placedIn (mkD [some 1, some 1, none, none, some 0, none]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk95_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, some 0, none]))
      (placedIn (mkD [some 1, some 1, none, none, some 0, none]) (some 1)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk95_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, some 0, none]))
      (placedIn (mkD [some 1, some 1, none, none, some 0, none]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk96_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, some 0, some 0]))
      (placedIn (mkD [some 1, some 1, none, none, some 0, some 0]) (none)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 0, .green 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk96_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, some 0, some 0]))
      (placedIn (mkD [some 1, some 1, none, none, some 0, some 0]) (some 0)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 2, .green 2, .attach 0,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk96_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, some 0, some 0]))
      (placedIn (mkD [some 1, some 1, none, none, some 0, some 0]) (some 1)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk96_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, some 0, some 0]))
      (placedIn (mkD [some 1, some 1, none, none, some 0, some 0]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk97_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, some 0, some 1]))
      (placedIn (mkD [some 1, some 1, none, none, some 0, some 1]) (none)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 0, .green 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk97_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, some 0, some 1]))
      (placedIn (mkD [some 1, some 1, none, none, some 0, some 1]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk97_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, some 0, some 1]))
      (placedIn (mkD [some 1, some 1, none, none, some 0, some 1]) (some 1)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk97_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, some 0, some 1]))
      (placedIn (mkD [some 1, some 1, none, none, some 0, some 1]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk98_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, some 1, none]))
      (placedIn (mkD [some 1, some 1, none, none, some 1, none]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 2, .green 0, .attach 1, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk98_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, some 1, none]))
      (placedIn (mkD [some 1, some 1, none, none, some 1, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk98_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, some 1, none]))
      (placedIn (mkD [some 1, some 1, none, none, some 1, none]) (some 1)) =
      markedTreeEGF (relOfList rel10) s7 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .green 1, .attach 2, .attach 1,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk98_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, some 1, none]))
      (placedIn (mkD [some 1, some 1, none, none, some 1, none]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk99_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, some 1, some 0]))
      (placedIn (mkD [some 1, some 1, none, none, some 1, some 0]) (none)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 0, .green 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk99_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, some 1, some 0]))
      (placedIn (mkD [some 1, some 1, none, none, some 1, some 0]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk99_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, some 1, some 0]))
      (placedIn (mkD [some 1, some 1, none, none, some 1, some 0]) (some 1)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk99_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, some 1, some 0]))
      (placedIn (mkD [some 1, some 1, none, none, some 1, some 0]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk100_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, some 1, some 1]))
      (placedIn (mkD [some 1, some 1, none, none, some 1, some 1]) (none)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 0, .green 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk100_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, some 1, some 1]))
      (placedIn (mkD [some 1, some 1, none, none, some 1, some 1]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk100_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, some 1, some 1]))
      (placedIn (mkD [some 1, some 1, none, none, some 1, some 1]) (some 1)) =
      markedTreeEGF (relOfList rel4) s15 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 2, .green 2, .attach 1,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk100_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, some 1, some 1]))
      (placedIn (mkD [some 1, some 1, none, none, some 1, some 1]) (some 2)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk101_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, some 2, none, none]))
      (placedIn (mkD [some 1, some 1, none, some 2, none, none]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 2, .attach 0, .green 2, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk101_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, some 2, none, none]))
      (placedIn (mkD [some 1, some 1, none, some 2, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk101_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, some 2, none, none]))
      (placedIn (mkD [some 1, some 1, none, some 2, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk101_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, some 2, none, none]))
      (placedIn (mkD [some 1, some 1, none, some 2, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk102_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, some 2, none, none, none]))
      (placedIn (mkD [some 1, some 1, some 2, none, none, none]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 2, .green 2, .attach 0, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk102_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, some 2, none, none, none]))
      (placedIn (mkD [some 1, some 1, some 2, none, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk102_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, some 2, none, none, none]))
      (placedIn (mkD [some 1, some 1, some 2, none, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk102_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, some 2, none, none, none]))
      (placedIn (mkD [some 1, some 1, some 2, none, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk103_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, some 2, some 2, none, none]))
      (placedIn (mkD [some 1, some 1, some 2, some 2, none, none]) (none)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 2, .green 2, .attach 0,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk103_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, some 2, some 2, none, none]))
      (placedIn (mkD [some 1, some 1, some 2, some 2, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk103_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, some 2, some 2, none, none]))
      (placedIn (mkD [some 1, some 1, some 2, some 2, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk103_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, some 2, some 2, none, none]))
      (placedIn (mkD [some 1, some 1, some 2, some 2, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 0, .green 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk104_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, none, none, none, none]))
      (placedIn (mkD [some 1, some 2, none, none, none, none]) (none)) =
      markedTreeEGF (relOfList rel4) s15 :=
  egf_forbidden_perm _ _ [.attach 2, .green 2, .attach 0, .green 0, .attach 1,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk104_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, none, none, none, none]))
      (placedIn (mkD [some 1, some 2, none, none, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk104_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, none, none, none, none]))
      (placedIn (mkD [some 1, some 2, none, none, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk104_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, none, none, none, none]))
      (placedIn (mkD [some 1, some 2, none, none, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk105_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, none, none, none, some 1]))
      (placedIn (mkD [some 1, some 2, none, none, none, some 1]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 2, .green 0, .attach 1, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk105_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, none, none, none, some 1]))
      (placedIn (mkD [some 1, some 2, none, none, none, some 1]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk105_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, none, none, none, some 1]))
      (placedIn (mkD [some 1, some 2, none, none, none, some 1]) (some 1)) =
      markedTreeEGF (relOfList rel11) s3 :=
  egf_forbidden_perm _ _ [.attach 0, .attach 1, .green 1, .attach 2, .green 2,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk105_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, none, none, none, some 1]))
      (placedIn (mkD [some 1, some 2, none, none, none, some 1]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk106_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, none, none, some 1, none]))
      (placedIn (mkD [some 1, some 2, none, none, some 1, none]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 2, .green 0, .attach 1, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk106_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, none, none, some 1, none]))
      (placedIn (mkD [some 1, some 2, none, none, some 1, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk106_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, none, none, some 1, none]))
      (placedIn (mkD [some 1, some 2, none, none, some 1, none]) (some 1)) =
      markedTreeEGF (relOfList rel11) s3 :=
  egf_forbidden_perm _ _ [.attach 0, .attach 1, .green 1, .attach 2, .green 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk106_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, none, none, some 1, none]))
      (placedIn (mkD [some 1, some 2, none, none, some 1, none]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk107_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, none, none, some 1, some 1]))
      (placedIn (mkD [some 1, some 2, none, none, some 1, some 1]) (none)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 0, .green 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk107_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, none, none, some 1, some 1]))
      (placedIn (mkD [some 1, some 2, none, none, some 1, some 1]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk107_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, none, none, some 1, some 1]))
      (placedIn (mkD [some 1, some 2, none, none, some 1, some 1]) (some 1)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.attach 0, .green 1, .attach 2, .green 2, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk107_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, none, none, some 1, some 1]))
      (placedIn (mkD [some 1, some 2, none, none, some 1, some 1]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk108_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, none, some 2, none, none]))
      (placedIn (mkD [some 1, some 2, none, some 2, none, none]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 2, .attach 0, .green 2, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk108_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, none, some 2, none, none]))
      (placedIn (mkD [some 1, some 2, none, some 2, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk108_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, none, some 2, none, none]))
      (placedIn (mkD [some 1, some 2, none, some 2, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk108_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, none, some 2, none, none]))
      (placedIn (mkD [some 1, some 2, none, some 2, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel11) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .attach 0, .green 1, .green 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk109_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, some 2, none, none, none]))
      (placedIn (mkD [some 1, some 2, some 2, none, none, none]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 2, .green 2, .attach 0, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk109_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, some 2, none, none, none]))
      (placedIn (mkD [some 1, some 2, some 2, none, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk109_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, some 2, none, none, none]))
      (placedIn (mkD [some 1, some 2, some 2, none, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk109_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, some 2, none, none, none]))
      (placedIn (mkD [some 1, some 2, some 2, none, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel11) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .attach 0, .green 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk110_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, some 2, some 2, none, none]))
      (placedIn (mkD [some 1, some 2, some 2, some 2, none, none]) (none)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 2, .green 2, .attach 0,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk110_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, some 2, some 2, none, none]))
      (placedIn (mkD [some 1, some 2, some 2, some 2, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk110_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, some 2, some 2, none, none]))
      (placedIn (mkD [some 1, some 2, some 2, some 2, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk110_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, some 2, some 2, none, none]))
      (placedIn (mkD [some 1, some 2, some 2, some 2, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 0, .green 0, .attach 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk111_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, none, none, none, none]))
      (placedIn (mkD [some 2, none, none, none, none, none]) (none)) =
      markedTreeEGF (relOfList rel2) s31 :=
  egf_forbidden_perm _ _ [.green 2, .attach 0, .green 1, .attach 2, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk111_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, none, none, none, none]))
      (placedIn (mkD [some 2, none, none, none, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk111_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, none, none, none, none]))
      (placedIn (mkD [some 2, none, none, none, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk111_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, none, none, none, none]))
      (placedIn (mkD [some 2, none, none, none, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk112_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, none, none, none, some 1]))
      (placedIn (mkD [some 2, none, none, none, none, some 1]) (none)) =
      markedTreeEGF (relOfList rel8) s15 :=
  egf_forbidden_perm _ _ [.attach 2, .attach 0, .attach 1, .green 1, .green 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk112_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, none, none, none, some 1]))
      (placedIn (mkD [some 2, none, none, none, none, some 1]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk112_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, none, none, none, some 1]))
      (placedIn (mkD [some 2, none, none, none, none, some 1]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk112_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, none, none, none, some 1]))
      (placedIn (mkD [some 2, none, none, none, none, some 1]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk113_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, none, none, some 1, none]))
      (placedIn (mkD [some 2, none, none, none, some 1, none]) (none)) =
      markedTreeEGF (relOfList rel8) s15 :=
  egf_forbidden_perm _ _ [.attach 2, .attach 0, .attach 1, .green 1, .green 2,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk113_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, none, none, some 1, none]))
      (placedIn (mkD [some 2, none, none, none, some 1, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk113_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, none, none, some 1, none]))
      (placedIn (mkD [some 2, none, none, none, some 1, none]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk113_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, none, none, some 1, none]))
      (placedIn (mkD [some 2, none, none, none, some 1, none]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk114_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, none, none, some 1, some 1]))
      (placedIn (mkD [some 2, none, none, none, some 1, some 1]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 0, .green 0, .attach 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk114_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, none, none, some 1, some 1]))
      (placedIn (mkD [some 2, none, none, none, some 1, some 1]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk114_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, none, none, some 1, some 1]))
      (placedIn (mkD [some 2, none, none, none, some 1, some 1]) (some 1)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 2, .green 2, .attach 0,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk114_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, none, none, some 1, some 1]))
      (placedIn (mkD [some 2, none, none, none, some 1, some 1]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk115_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, none, some 0, none, none]))
      (placedIn (mkD [some 2, none, none, some 0, none, none]) (none)) =
      markedTreeEGF (relOfList rel8) s15 :=
  egf_forbidden_perm _ _ [.attach 2, .green 0, .attach 0, .green 2, .attach 1,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk115_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, none, some 0, none, none]))
      (placedIn (mkD [some 2, none, none, some 0, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk115_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, none, some 0, none, none]))
      (placedIn (mkD [some 2, none, none, some 0, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk115_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, none, some 0, none, none]))
      (placedIn (mkD [some 2, none, none, some 0, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk116_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, none, some 2, none, none]))
      (placedIn (mkD [some 2, none, none, some 2, none, none]) (none)) =
      markedTreeEGF (relOfList rel6) s15 :=
  egf_forbidden_perm _ _ [.attach 2, .attach 0, .green 1, .green 2, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk116_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, none, some 2, none, none]))
      (placedIn (mkD [some 2, none, none, some 2, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk116_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, none, some 2, none, none]))
      (placedIn (mkD [some 2, none, none, some 2, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk116_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, none, some 2, none, none]))
      (placedIn (mkD [some 2, none, none, some 2, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel7) s3 :=
  egf_forbidden_perm _ _ [.attach 0, .attach 1, .green 1, .green 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk117_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, some 0, none, none, none]))
      (placedIn (mkD [some 2, none, some 0, none, none, none]) (none)) =
      markedTreeEGF (relOfList rel8) s15 :=
  egf_forbidden_perm _ _ [.attach 2, .green 0, .green 2, .attach 0, .attach 1,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk117_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, some 0, none, none, none]))
      (placedIn (mkD [some 2, none, some 0, none, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk117_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, some 0, none, none, none]))
      (placedIn (mkD [some 2, none, some 0, none, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk117_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, some 0, none, none, none]))
      (placedIn (mkD [some 2, none, some 0, none, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk118_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, some 0, some 0, none, none]))
      (placedIn (mkD [some 2, none, some 0, some 0, none, none]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 0, .attach 2, .green 2, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk118_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, some 0, some 0, none, none]))
      (placedIn (mkD [some 2, none, some 0, some 0, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 0, .green 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk118_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, some 0, some 0, none, none]))
      (placedIn (mkD [some 2, none, some 0, some 0, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk118_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, some 0, some 0, none, none]))
      (placedIn (mkD [some 2, none, some 0, some 0, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk119_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, some 0, some 2, none, none]))
      (placedIn (mkD [some 2, none, some 0, some 2, none, none]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 0, .attach 2, .green 2, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk119_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, some 0, some 2, none, none]))
      (placedIn (mkD [some 2, none, some 0, some 2, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk119_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, some 0, some 2, none, none]))
      (placedIn (mkD [some 2, none, some 0, some 2, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk119_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, some 0, some 2, none, none]))
      (placedIn (mkD [some 2, none, some 0, some 2, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel11) s3 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk120_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, some 2, none, none, none]))
      (placedIn (mkD [some 2, none, some 2, none, none, none]) (none)) =
      markedTreeEGF (relOfList rel6) s15 :=
  egf_forbidden_perm _ _ [.attach 2, .attach 0, .green 2, .green 1, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk120_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, some 2, none, none, none]))
      (placedIn (mkD [some 2, none, some 2, none, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk120_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, some 2, none, none, none]))
      (placedIn (mkD [some 2, none, some 2, none, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk120_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, some 2, none, none, none]))
      (placedIn (mkD [some 2, none, some 2, none, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel7) s3 :=
  egf_forbidden_perm _ _ [.attach 0, .attach 1, .green 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk121_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, some 2, some 0, none, none]))
      (placedIn (mkD [some 2, none, some 2, some 0, none, none]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 0, .attach 2, .green 2, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk121_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, some 2, some 0, none, none]))
      (placedIn (mkD [some 2, none, some 2, some 0, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk121_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, some 2, some 0, none, none]))
      (placedIn (mkD [some 2, none, some 2, some 0, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk121_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, some 2, some 0, none, none]))
      (placedIn (mkD [some 2, none, some 2, some 0, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel11) s3 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk122_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, some 2, some 2, none, none]))
      (placedIn (mkD [some 2, none, some 2, some 2, none, none]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 0, .attach 2, .green 2, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk122_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, some 2, some 2, none, none]))
      (placedIn (mkD [some 2, none, some 2, some 2, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk122_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, some 2, some 2, none, none]))
      (placedIn (mkD [some 2, none, some 2, some 2, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk122_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, some 2, some 2, none, none]))
      (placedIn (mkD [some 2, none, some 2, some 2, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel10) s7 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 0, .green 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk123_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, none, none, none, none]))
      (placedIn (mkD [some 2, some 1, none, none, none, none]) (none)) =
      markedTreeEGF (relOfList rel4) s15 :=
  egf_forbidden_perm _ _ [.attach 2, .green 2, .attach 0, .green 0, .attach 1,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk123_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, none, none, none, none]))
      (placedIn (mkD [some 2, some 1, none, none, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk123_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, none, none, none, none]))
      (placedIn (mkD [some 2, some 1, none, none, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk123_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, none, none, none, none]))
      (placedIn (mkD [some 2, some 1, none, none, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk124_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, none, none, none, some 1]))
      (placedIn (mkD [some 2, some 1, none, none, none, some 1]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 2, .green 0, .attach 1, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk124_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, none, none, none, some 1]))
      (placedIn (mkD [some 2, some 1, none, none, none, some 1]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk124_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, none, none, none, some 1]))
      (placedIn (mkD [some 2, some 1, none, none, none, some 1]) (some 1)) =
      markedTreeEGF (relOfList rel11) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .attach 0, .green 1, .attach 2, .green 2,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk124_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, none, none, none, some 1]))
      (placedIn (mkD [some 2, some 1, none, none, none, some 1]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk125_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, none, none, some 1, none]))
      (placedIn (mkD [some 2, some 1, none, none, some 1, none]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 2, .green 0, .attach 1, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk125_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, none, none, some 1, none]))
      (placedIn (mkD [some 2, some 1, none, none, some 1, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk125_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, none, none, some 1, none]))
      (placedIn (mkD [some 2, some 1, none, none, some 1, none]) (some 1)) =
      markedTreeEGF (relOfList rel11) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .attach 0, .green 1, .attach 2, .green 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk125_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, none, none, some 1, none]))
      (placedIn (mkD [some 2, some 1, none, none, some 1, none]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk126_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, none, none, some 1, some 1]))
      (placedIn (mkD [some 2, some 1, none, none, some 1, some 1]) (none)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 0, .green 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk126_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, none, none, some 1, some 1]))
      (placedIn (mkD [some 2, some 1, none, none, some 1, some 1]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk126_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, none, none, some 1, some 1]))
      (placedIn (mkD [some 2, some 1, none, none, some 1, some 1]) (some 1)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 0, .attach 2, .green 2, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk126_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, none, none, some 1, some 1]))
      (placedIn (mkD [some 2, some 1, none, none, some 1, some 1]) (some 2)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk127_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, none, some 2, none, none]))
      (placedIn (mkD [some 2, some 1, none, some 2, none, none]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 2, .attach 0, .green 2, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk127_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, none, some 2, none, none]))
      (placedIn (mkD [some 2, some 1, none, some 2, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk127_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, none, some 2, none, none]))
      (placedIn (mkD [some 2, some 1, none, some 2, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk127_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, none, some 2, none, none]))
      (placedIn (mkD [some 2, some 1, none, some 2, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel11) s3 :=
  egf_forbidden_perm _ _ [.attach 0, .attach 1, .green 1, .green 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk128_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, some 2, none, none, none]))
      (placedIn (mkD [some 2, some 1, some 2, none, none, none]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 2, .green 2, .attach 0, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk128_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, some 2, none, none, none]))
      (placedIn (mkD [some 2, some 1, some 2, none, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk128_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, some 2, none, none, none]))
      (placedIn (mkD [some 2, some 1, some 2, none, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk128_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, some 2, none, none, none]))
      (placedIn (mkD [some 2, some 1, some 2, none, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel11) s3 :=
  egf_forbidden_perm _ _ [.attach 0, .attach 1, .green 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk129_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, some 2, some 2, none, none]))
      (placedIn (mkD [some 2, some 1, some 2, some 2, none, none]) (none)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 2, .green 2, .attach 0,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk129_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, some 2, some 2, none, none]))
      (placedIn (mkD [some 2, some 1, some 2, some 2, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk129_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, some 2, some 2, none, none]))
      (placedIn (mkD [some 2, some 1, some 2, some 2, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk129_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, some 2, some 2, none, none]))
      (placedIn (mkD [some 2, some 1, some 2, some 2, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.attach 0, .green 1, .green 0, .attach 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk130_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, none, none, none, none]))
      (placedIn (mkD [some 2, some 2, none, none, none, none]) (none)) =
      markedTreeEGF (relOfList rel4) s15 :=
  egf_forbidden_perm _ _ [.attach 2, .green 2, .attach 0, .green 0, .attach 1,
    .green 1] (by decide) _ _ (by decide) (by decide)

private theorem blk130_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, none, none, none, none]))
      (placedIn (mkD [some 2, some 2, none, none, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk130_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, none, none, none, none]))
      (placedIn (mkD [some 2, some 2, none, none, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk130_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, none, none, none, none]))
      (placedIn (mkD [some 2, some 2, none, none, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk131_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, none, none, none, some 1]))
      (placedIn (mkD [some 2, some 2, none, none, none, some 1]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 2, .green 0, .attach 1, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk131_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, none, none, none, some 1]))
      (placedIn (mkD [some 2, some 2, none, none, none, some 1]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk131_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, none, none, none, some 1]))
      (placedIn (mkD [some 2, some 2, none, none, none, some 1]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk131_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, none, none, none, some 1]))
      (placedIn (mkD [some 2, some 2, none, none, none, some 1]) (some 2)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk132_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, none, none, some 1, none]))
      (placedIn (mkD [some 2, some 2, none, none, some 1, none]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 2, .green 0, .attach 1, .green 2,
    .attach 0] (by decide) _ _ (by decide) (by decide)

private theorem blk132_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, none, none, some 1, none]))
      (placedIn (mkD [some 2, some 2, none, none, some 1, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk132_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, none, none, some 1, none]))
      (placedIn (mkD [some 2, some 2, none, none, some 1, none]) (some 1)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 2, .attach 0,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk132_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, none, none, some 1, none]))
      (placedIn (mkD [some 2, some 2, none, none, some 1, none]) (some 2)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk133_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, none, none, some 1, some 1]))
      (placedIn (mkD [some 2, some 2, none, none, some 1, some 1]) (none)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 0, .green 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk133_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, none, none, some 1, some 1]))
      (placedIn (mkD [some 2, some 2, none, none, some 1, some 1]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk133_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, none, none, some 1, some 1]))
      (placedIn (mkD [some 2, some 2, none, none, some 1, some 1]) (some 1)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 2, .green 2, .attach 0,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk133_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, none, none, some 1, some 1]))
      (placedIn (mkD [some 2, some 2, none, none, some 1, some 1]) (some 2)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk134_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, none, some 0, none, none]))
      (placedIn (mkD [some 2, some 2, none, some 0, none, none]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 2, .attach 0, .green 2, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk134_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, none, some 0, none, none]))
      (placedIn (mkD [some 2, some 2, none, some 0, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk134_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, none, some 0, none, none]))
      (placedIn (mkD [some 2, some 2, none, some 0, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk134_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, none, some 0, none, none]))
      (placedIn (mkD [some 2, some 2, none, some 0, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk135_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, none, some 2, none, none]))
      (placedIn (mkD [some 2, some 2, none, some 2, none, none]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 2, .attach 0, .green 2, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk135_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, none, some 2, none, none]))
      (placedIn (mkD [some 2, some 2, none, some 2, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk135_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, none, some 2, none, none]))
      (placedIn (mkD [some 2, some 2, none, some 2, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk135_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, none, some 2, none, none]))
      (placedIn (mkD [some 2, some 2, none, some 2, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel10) s7 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .green 1, .attach 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk136_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, some 0, none, none, none]))
      (placedIn (mkD [some 2, some 2, some 0, none, none, none]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 2, .green 2, .attach 0, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk136_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, some 0, none, none, none]))
      (placedIn (mkD [some 2, some 2, some 0, none, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk136_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, some 0, none, none, none]))
      (placedIn (mkD [some 2, some 2, some 0, none, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk136_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, some 0, none, none, none]))
      (placedIn (mkD [some 2, some 2, some 0, none, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk137_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, some 0, some 0, none, none]))
      (placedIn (mkD [some 2, some 2, some 0, some 0, none, none]) (none)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 2, .green 2, .attach 0,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk137_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, some 0, some 0, none, none]))
      (placedIn (mkD [some 2, some 2, some 0, some 0, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 0, .green 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk137_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, some 0, some 0, none, none]))
      (placedIn (mkD [some 2, some 2, some 0, some 0, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk137_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, some 0, some 0, none, none]))
      (placedIn (mkD [some 2, some 2, some 0, some 0, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk138_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, some 0, some 2, none, none]))
      (placedIn (mkD [some 2, some 2, some 0, some 2, none, none]) (none)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 2, .green 2, .attach 0,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk138_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, some 0, some 2, none, none]))
      (placedIn (mkD [some 2, some 2, some 0, some 2, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk138_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, some 0, some 2, none, none]))
      (placedIn (mkD [some 2, some 2, some 0, some 2, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk138_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, some 0, some 2, none, none]))
      (placedIn (mkD [some 2, some 2, some 0, some 2, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk139_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, some 2, none, none, none]))
      (placedIn (mkD [some 2, some 2, some 2, none, none, none]) (none)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 1, .attach 2, .green 2, .attach 0, .green 0,
    .attach 1] (by decide) _ _ (by decide) (by decide)

private theorem blk139_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, some 2, none, none, none]))
      (placedIn (mkD [some 2, some 2, some 2, none, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk139_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, some 2, none, none, none]))
      (placedIn (mkD [some 2, some 2, some 2, none, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk139_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, some 2, none, none, none]))
      (placedIn (mkD [some 2, some 2, some 2, none, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel10) s7 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk140_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, some 2, some 0, none, none]))
      (placedIn (mkD [some 2, some 2, some 2, some 0, none, none]) (none)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 2, .green 2, .attach 0,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk140_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, some 2, some 0, none, none]))
      (placedIn (mkD [some 2, some 2, some 2, some 0, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel3) s1 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .green 1, .attach 0, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk140_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, some 2, some 0, none, none]))
      (placedIn (mkD [some 2, some 2, some 2, some 0, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk140_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, some 2, some 0, none, none]))
      (placedIn (mkD [some 2, some 2, some 2, some 0, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel9) s7 :=
  egf_forbidden_perm _ _ [.green 0, .attach 1, .attach 0, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk141_n :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, some 2, some 2, none, none]))
      (placedIn (mkD [some 2, some 2, some 2, some 2, none, none]) (none)) =
      markedTreeEGF (relOfList rel5) s3 :=
  egf_forbidden_perm _ _ [.attach 1, .green 1, .attach 2, .green 2, .attach 0,
    .green 0] (by decide) _ _ (by decide) (by decide)

private theorem blk141_0 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, some 2, some 2, none, none]))
      (placedIn (mkD [some 2, some 2, some 2, some 2, none, none]) (some 0)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk141_1 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, some 2, some 2, none, none]))
      (placedIn (mkD [some 2, some 2, some 2, some 2, none, none]) (some 1)) =
      markedTreeEGF (relOfList rel1) s0 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

private theorem blk141_2 :
    markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, some 2, some 2, none, none]))
      (placedIn (mkD [some 2, some 2, some 2, some 2, none, none]) (some 2)) =
      markedTreeEGF (relOfList rel4) s15 :=
  egf_forbidden_perm _ _ [.attach 0, .green 0, .attach 1, .green 1, .attach 2,
    .green 2] (by decide) _ _ (by decide) (by decide)

-- The series of class 0.
private noncomputable abbrev T0 : PowerSeries ℚ := markedTreeEGF (relOfList rel0) s63

-- The series of class 1.
private noncomputable abbrev T1 : PowerSeries ℚ := markedTreeEGF (relOfList rel1) s0

-- The series of class 2.
private noncomputable abbrev T2 : PowerSeries ℚ := markedTreeEGF (relOfList rel2) s31

-- The series of class 3.
private noncomputable abbrev T3 : PowerSeries ℚ := markedTreeEGF (relOfList rel3) s1

-- The series of class 4.
private noncomputable abbrev T4 : PowerSeries ℚ := markedTreeEGF (relOfList rel4) s15

-- The series of class 5.
private noncomputable abbrev T5 : PowerSeries ℚ := markedTreeEGF (relOfList rel5) s3

-- The series of class 6.
private noncomputable abbrev T6 : PowerSeries ℚ := markedTreeEGF (relOfList rel6) s15

-- The series of class 7.
private noncomputable abbrev T7 : PowerSeries ℚ := markedTreeEGF (relOfList rel7) s3

-- The series of class 8.
private noncomputable abbrev T8 : PowerSeries ℚ := markedTreeEGF (relOfList rel8) s15

-- The series of class 9.
private noncomputable abbrev T9 : PowerSeries ℚ := markedTreeEGF (relOfList rel9) s7

-- The series of class 10.
private noncomputable abbrev T10 : PowerSeries ℚ := markedTreeEGF (relOfList rel10) s7

-- The series of class 11.
private noncomputable abbrev T11 : PowerSeries ℚ := markedTreeEGF (relOfList rel11) s3

private theorem term0 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, none, none]))
        (placedIn (mkD [none, none, none, none, none, none]) b) =
      X ^ 3 * (T0 * (T1 * T1 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk0_n, blk0_0, blk0_1, blk0_2]

private theorem term1 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, none, some 0]))
        (placedIn (mkD [none, none, none, none, none, some 0]) b) =
      X ^ 3 * (T2 * (T3 * T1 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk1_n, blk1_0, blk1_1, blk1_2]

private theorem term2 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, none, some 1]))
        (placedIn (mkD [none, none, none, none, none, some 1]) b) =
      X ^ 3 * (T2 * (T1 * T3 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk2_n, blk2_0, blk2_1, blk2_2]

private theorem term3 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, some 0, none]))
        (placedIn (mkD [none, none, none, none, some 0, none]) b) =
      X ^ 3 * (T2 * (T3 * T1 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk3_n, blk3_0, blk3_1, blk3_2]

private theorem term4 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, some 0, some 0]))
        (placedIn (mkD [none, none, none, none, some 0, some 0]) b) =
      X ^ 3 * (T4 * (T5 * T1 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk4_n, blk4_0, blk4_1, blk4_2]

private theorem term5 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, some 0, some 1]))
        (placedIn (mkD [none, none, none, none, some 0, some 1]) b) =
      X ^ 3 * (T4 * (T3 * T3 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk5_n, blk5_0, blk5_1, blk5_2]

private theorem term6 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, some 1, none]))
        (placedIn (mkD [none, none, none, none, some 1, none]) b) =
      X ^ 3 * (T2 * (T1 * T3 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk6_n, blk6_0, blk6_1, blk6_2]

private theorem term7 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, some 1, some 0]))
        (placedIn (mkD [none, none, none, none, some 1, some 0]) b) =
      X ^ 3 * (T4 * (T3 * T3 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk7_n, blk7_0, blk7_1, blk7_2]

private theorem term8 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, none, some 1, some 1]))
        (placedIn (mkD [none, none, none, none, some 1, some 1]) b) =
      X ^ 3 * (T4 * (T1 * T5 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk8_n, blk8_0, blk8_1, blk8_2]

private theorem term9 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, none, none]))
        (placedIn (mkD [none, none, none, some 0, none, none]) b) =
      X ^ 3 * (T2 * (T3 * T1 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk9_n, blk9_0, blk9_1, blk9_2]

private theorem term10 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, none, some 0]))
        (placedIn (mkD [none, none, none, some 0, none, some 0]) b) =
      X ^ 3 * (T6 * (T7 * T1 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk10_n, blk10_0, blk10_1, blk10_2]

private theorem term11 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, none, some 1]))
        (placedIn (mkD [none, none, none, some 0, none, some 1]) b) =
      X ^ 3 * (T8 * (T3 * T3 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk11_n, blk11_0, blk11_1, blk11_2]

private theorem term12 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, some 0, none]))
        (placedIn (mkD [none, none, none, some 0, some 0, none]) b) =
      X ^ 3 * (T6 * (T7 * T1 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk12_n, blk12_0, blk12_1, blk12_2]

private theorem term13 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, some 0, some 0]))
        (placedIn (mkD [none, none, none, some 0, some 0, some 0]) b) =
      X ^ 3 * (T9 * (T10 * T1 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk13_n, blk13_0, blk13_1, blk13_2]

private theorem term14 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, some 0, some 1]))
        (placedIn (mkD [none, none, none, some 0, some 0, some 1]) b) =
      X ^ 3 * (T9 * (T11 * T3 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk14_n, blk14_0, blk14_1, blk14_2]

private theorem term15 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, some 1, none]))
        (placedIn (mkD [none, none, none, some 0, some 1, none]) b) =
      X ^ 3 * (T8 * (T3 * T3 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk15_n, blk15_0, blk15_1, blk15_2]

private theorem term16 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, some 1, some 0]))
        (placedIn (mkD [none, none, none, some 0, some 1, some 0]) b) =
      X ^ 3 * (T9 * (T11 * T3 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk16_n, blk16_0, blk16_1, blk16_2]

private theorem term17 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 0, some 1, some 1]))
        (placedIn (mkD [none, none, none, some 0, some 1, some 1]) b) =
      X ^ 3 * (T9 * (T3 * T5 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk17_n, blk17_0, blk17_1, blk17_2]

private theorem term18 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 2, none, none]))
        (placedIn (mkD [none, none, none, some 2, none, none]) b) =
      X ^ 3 * (T2 * (T1 * T1 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk18_n, blk18_0, blk18_1, blk18_2]

private theorem term19 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 2, none, some 0]))
        (placedIn (mkD [none, none, none, some 2, none, some 0]) b) =
      X ^ 3 * (T8 * (T3 * T1 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk19_n, blk19_0, blk19_1, blk19_2]

private theorem term20 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 2, some 0, none]))
        (placedIn (mkD [none, none, none, some 2, some 0, none]) b) =
      X ^ 3 * (T8 * (T3 * T1 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk20_n, blk20_0, blk20_1, blk20_2]

private theorem term21 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, none, some 2, some 0, some 0]))
        (placedIn (mkD [none, none, none, some 2, some 0, some 0]) b) =
      X ^ 3 * (T9 * (T5 * T1 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk21_n, blk21_0, blk21_1, blk21_2]

private theorem term22 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, none, none]))
        (placedIn (mkD [none, none, some 0, none, none, none]) b) =
      X ^ 3 * (T2 * (T3 * T1 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk22_n, blk22_0, blk22_1, blk22_2]

private theorem term23 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, none, some 0]))
        (placedIn (mkD [none, none, some 0, none, none, some 0]) b) =
      X ^ 3 * (T6 * (T7 * T1 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk23_n, blk23_0, blk23_1, blk23_2]

private theorem term24 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, none, some 1]))
        (placedIn (mkD [none, none, some 0, none, none, some 1]) b) =
      X ^ 3 * (T8 * (T3 * T3 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk24_n, blk24_0, blk24_1, blk24_2]

private theorem term25 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, some 0, none]))
        (placedIn (mkD [none, none, some 0, none, some 0, none]) b) =
      X ^ 3 * (T6 * (T7 * T1 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk25_n, blk25_0, blk25_1, blk25_2]

private theorem term26 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, some 0, some 0]))
        (placedIn (mkD [none, none, some 0, none, some 0, some 0]) b) =
      X ^ 3 * (T9 * (T10 * T1 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk26_n, blk26_0, blk26_1, blk26_2]

private theorem term27 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, some 0, some 1]))
        (placedIn (mkD [none, none, some 0, none, some 0, some 1]) b) =
      X ^ 3 * (T9 * (T11 * T3 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk27_n, blk27_0, blk27_1, blk27_2]

private theorem term28 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, some 1, none]))
        (placedIn (mkD [none, none, some 0, none, some 1, none]) b) =
      X ^ 3 * (T8 * (T3 * T3 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk28_n, blk28_0, blk28_1, blk28_2]

private theorem term29 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, some 1, some 0]))
        (placedIn (mkD [none, none, some 0, none, some 1, some 0]) b) =
      X ^ 3 * (T9 * (T11 * T3 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk29_n, blk29_0, blk29_1, blk29_2]

private theorem term30 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, none, some 1, some 1]))
        (placedIn (mkD [none, none, some 0, none, some 1, some 1]) b) =
      X ^ 3 * (T9 * (T3 * T5 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk30_n, blk30_0, blk30_1, blk30_2]

private theorem term31 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, none, none]))
        (placedIn (mkD [none, none, some 0, some 0, none, none]) b) =
      X ^ 3 * (T4 * (T5 * T1 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk31_n, blk31_0, blk31_1, blk31_2]

private theorem term32 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, none, some 0]))
        (placedIn (mkD [none, none, some 0, some 0, none, some 0]) b) =
      X ^ 3 * (T9 * (T10 * T1 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk32_n, blk32_0, blk32_1, blk32_2]

private theorem term33 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, none, some 1]))
        (placedIn (mkD [none, none, some 0, some 0, none, some 1]) b) =
      X ^ 3 * (T9 * (T5 * T3 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk33_n, blk33_0, blk33_1, blk33_2]

private theorem term34 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, some 0, none]))
        (placedIn (mkD [none, none, some 0, some 0, some 0, none]) b) =
      X ^ 3 * (T9 * (T10 * T1 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk34_n, blk34_0, blk34_1, blk34_2]

private theorem term35 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, some 0, some 0]))
        (placedIn (mkD [none, none, some 0, some 0, some 0, some 0]) b) =
      X ^ 3 * (T5 * (T4 * T1 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk35_n, blk35_0, blk35_1, blk35_2]

private theorem term36 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, some 0, some 1]))
        (placedIn (mkD [none, none, some 0, some 0, some 0, some 1]) b) =
      X ^ 3 * (T5 * (T9 * T3 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk36_n, blk36_0, blk36_1, blk36_2]

private theorem term37 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, some 1, none]))
        (placedIn (mkD [none, none, some 0, some 0, some 1, none]) b) =
      X ^ 3 * (T9 * (T5 * T3 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk37_n, blk37_0, blk37_1, blk37_2]

private theorem term38 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, some 1, some 0]))
        (placedIn (mkD [none, none, some 0, some 0, some 1, some 0]) b) =
      X ^ 3 * (T5 * (T9 * T3 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk38_n, blk38_0, blk38_1, blk38_2]

private theorem term39 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 0, some 1, some 1]))
        (placedIn (mkD [none, none, some 0, some 0, some 1, some 1]) b) =
      X ^ 3 * (T5 * (T5 * T5 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk39_n, blk39_0, blk39_1, blk39_2]

private theorem term40 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 2, none, none]))
        (placedIn (mkD [none, none, some 0, some 2, none, none]) b) =
      X ^ 3 * (T4 * (T3 * T1 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk40_n, blk40_0, blk40_1, blk40_2]

private theorem term41 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 2, none, some 0]))
        (placedIn (mkD [none, none, some 0, some 2, none, some 0]) b) =
      X ^ 3 * (T9 * (T11 * T1 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk41_n, blk41_0, blk41_1, blk41_2]

private theorem term42 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 2, some 0, none]))
        (placedIn (mkD [none, none, some 0, some 2, some 0, none]) b) =
      X ^ 3 * (T9 * (T11 * T1 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk42_n, blk42_0, blk42_1, blk42_2]

private theorem term43 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 0, some 2, some 0, some 0]))
        (placedIn (mkD [none, none, some 0, some 2, some 0, some 0]) b) =
      X ^ 3 * (T5 * (T9 * T1 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk43_n, blk43_0, blk43_1, blk43_2]

private theorem term44 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, none, none, none]))
        (placedIn (mkD [none, none, some 2, none, none, none]) b) =
      X ^ 3 * (T2 * (T1 * T1 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk44_n, blk44_0, blk44_1, blk44_2]

private theorem term45 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, none, none, some 0]))
        (placedIn (mkD [none, none, some 2, none, none, some 0]) b) =
      X ^ 3 * (T8 * (T3 * T1 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk45_n, blk45_0, blk45_1, blk45_2]

private theorem term46 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, none, some 0, none]))
        (placedIn (mkD [none, none, some 2, none, some 0, none]) b) =
      X ^ 3 * (T8 * (T3 * T1 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk46_n, blk46_0, blk46_1, blk46_2]

private theorem term47 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, none, some 0, some 0]))
        (placedIn (mkD [none, none, some 2, none, some 0, some 0]) b) =
      X ^ 3 * (T9 * (T5 * T1 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk47_n, blk47_0, blk47_1, blk47_2]

private theorem term48 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 0, none, none]))
        (placedIn (mkD [none, none, some 2, some 0, none, none]) b) =
      X ^ 3 * (T4 * (T3 * T1 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk48_n, blk48_0, blk48_1, blk48_2]

private theorem term49 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 0, none, some 0]))
        (placedIn (mkD [none, none, some 2, some 0, none, some 0]) b) =
      X ^ 3 * (T9 * (T11 * T1 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk49_n, blk49_0, blk49_1, blk49_2]

private theorem term50 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 0, some 0, none]))
        (placedIn (mkD [none, none, some 2, some 0, some 0, none]) b) =
      X ^ 3 * (T9 * (T11 * T1 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk50_n, blk50_0, blk50_1, blk50_2]

private theorem term51 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 0, some 0, some 0]))
        (placedIn (mkD [none, none, some 2, some 0, some 0, some 0]) b) =
      X ^ 3 * (T5 * (T9 * T1 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk51_n, blk51_0, blk51_1, blk51_2]

private theorem term52 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 2, none, none]))
        (placedIn (mkD [none, none, some 2, some 2, none, none]) b) =
      X ^ 3 * (T4 * (T1 * T1 * T5)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk52_n, blk52_0, blk52_1, blk52_2]

private theorem term53 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 2, none, some 0]))
        (placedIn (mkD [none, none, some 2, some 2, none, some 0]) b) =
      X ^ 3 * (T9 * (T3 * T1 * T5)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk53_n, blk53_0, blk53_1, blk53_2]

private theorem term54 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 2, some 0, none]))
        (placedIn (mkD [none, none, some 2, some 2, some 0, none]) b) =
      X ^ 3 * (T9 * (T3 * T1 * T5)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk54_n, blk54_0, blk54_1, blk54_2]

private theorem term55 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, none, some 2, some 2, some 0, some 0]))
        (placedIn (mkD [none, none, some 2, some 2, some 0, some 0]) b) =
      X ^ 3 * (T5 * (T5 * T1 * T5)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk55_n, blk55_0, blk55_1, blk55_2]

private theorem term56 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, none, none]))
        (placedIn (mkD [none, some 1, none, none, none, none]) b) =
      X ^ 3 * (T2 * (T1 * T3 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk56_n, blk56_0, blk56_1, blk56_2]

private theorem term57 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, none, some 0]))
        (placedIn (mkD [none, some 1, none, none, none, some 0]) b) =
      X ^ 3 * (T8 * (T3 * T3 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk57_n, blk57_0, blk57_1, blk57_2]

private theorem term58 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, none, some 1]))
        (placedIn (mkD [none, some 1, none, none, none, some 1]) b) =
      X ^ 3 * (T6 * (T1 * T7 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk58_n, blk58_0, blk58_1, blk58_2]

private theorem term59 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, some 0, none]))
        (placedIn (mkD [none, some 1, none, none, some 0, none]) b) =
      X ^ 3 * (T8 * (T3 * T3 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk59_n, blk59_0, blk59_1, blk59_2]

private theorem term60 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, some 0, some 0]))
        (placedIn (mkD [none, some 1, none, none, some 0, some 0]) b) =
      X ^ 3 * (T9 * (T5 * T3 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk60_n, blk60_0, blk60_1, blk60_2]

private theorem term61 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, some 0, some 1]))
        (placedIn (mkD [none, some 1, none, none, some 0, some 1]) b) =
      X ^ 3 * (T9 * (T3 * T11 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk61_n, blk61_0, blk61_1, blk61_2]

private theorem term62 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, some 1, none]))
        (placedIn (mkD [none, some 1, none, none, some 1, none]) b) =
      X ^ 3 * (T6 * (T1 * T7 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk62_n, blk62_0, blk62_1, blk62_2]

private theorem term63 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, some 1, some 0]))
        (placedIn (mkD [none, some 1, none, none, some 1, some 0]) b) =
      X ^ 3 * (T9 * (T3 * T11 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk63_n, blk63_0, blk63_1, blk63_2]

private theorem term64 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, none, some 1, some 1]))
        (placedIn (mkD [none, some 1, none, none, some 1, some 1]) b) =
      X ^ 3 * (T9 * (T1 * T10 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk64_n, blk64_0, blk64_1, blk64_2]

private theorem term65 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, none, some 2, none, none]))
        (placedIn (mkD [none, some 1, none, some 2, none, none]) b) =
      X ^ 3 * (T8 * (T1 * T3 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk65_n, blk65_0, blk65_1, blk65_2]

private theorem term66 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, some 2, none, none, none]))
        (placedIn (mkD [none, some 1, some 2, none, none, none]) b) =
      X ^ 3 * (T8 * (T1 * T3 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk66_n, blk66_0, blk66_1, blk66_2]

private theorem term67 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, some 1, some 2, some 2, none, none]))
        (placedIn (mkD [none, some 1, some 2, some 2, none, none]) b) =
      X ^ 3 * (T9 * (T1 * T3 * T5)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk67_n, blk67_0, blk67_1, blk67_2]

private theorem term68 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, none, none, none, none]))
        (placedIn (mkD [none, some 2, none, none, none, none]) b) =
      X ^ 3 * (T2 * (T1 * T1 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk68_n, blk68_0, blk68_1, blk68_2]

private theorem term69 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, none, none, none, some 1]))
        (placedIn (mkD [none, some 2, none, none, none, some 1]) b) =
      X ^ 3 * (T8 * (T1 * T3 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk69_n, blk69_0, blk69_1, blk69_2]

private theorem term70 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, none, none, some 1, none]))
        (placedIn (mkD [none, some 2, none, none, some 1, none]) b) =
      X ^ 3 * (T8 * (T1 * T3 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk70_n, blk70_0, blk70_1, blk70_2]

private theorem term71 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, none, none, some 1, some 1]))
        (placedIn (mkD [none, some 2, none, none, some 1, some 1]) b) =
      X ^ 3 * (T9 * (T1 * T5 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk71_n, blk71_0, blk71_1, blk71_2]

private theorem term72 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, none, some 0, none, none]))
        (placedIn (mkD [none, some 2, none, some 0, none, none]) b) =
      X ^ 3 * (T8 * (T3 * T1 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk72_n, blk72_0, blk72_1, blk72_2]

private theorem term73 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, none, some 2, none, none]))
        (placedIn (mkD [none, some 2, none, some 2, none, none]) b) =
      X ^ 3 * (T6 * (T1 * T1 * T7)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk73_n, blk73_0, blk73_1, blk73_2]

private theorem term74 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, some 0, none, none, none]))
        (placedIn (mkD [none, some 2, some 0, none, none, none]) b) =
      X ^ 3 * (T8 * (T3 * T1 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk74_n, blk74_0, blk74_1, blk74_2]

private theorem term75 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, some 0, some 0, none, none]))
        (placedIn (mkD [none, some 2, some 0, some 0, none, none]) b) =
      X ^ 3 * (T9 * (T5 * T1 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk75_n, blk75_0, blk75_1, blk75_2]

private theorem term76 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, some 0, some 2, none, none]))
        (placedIn (mkD [none, some 2, some 0, some 2, none, none]) b) =
      X ^ 3 * (T9 * (T3 * T1 * T11)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk76_n, blk76_0, blk76_1, blk76_2]

private theorem term77 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, some 2, none, none, none]))
        (placedIn (mkD [none, some 2, some 2, none, none, none]) b) =
      X ^ 3 * (T6 * (T1 * T1 * T7)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk77_n, blk77_0, blk77_1, blk77_2]

private theorem term78 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, some 2, some 0, none, none]))
        (placedIn (mkD [none, some 2, some 2, some 0, none, none]) b) =
      X ^ 3 * (T9 * (T3 * T1 * T11)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk78_n, blk78_0, blk78_1, blk78_2]

private theorem term79 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [none, some 2, some 2, some 2, none, none]))
        (placedIn (mkD [none, some 2, some 2, some 2, none, none]) b) =
      X ^ 3 * (T9 * (T1 * T1 * T10)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk79_n, blk79_0, blk79_1, blk79_2]

private theorem term80 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, none, none]))
        (placedIn (mkD [some 1, none, none, none, none, none]) b) =
      X ^ 3 * (T2 * (T1 * T3 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk80_n, blk80_0, blk80_1, blk80_2]

private theorem term81 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, none, some 0]))
        (placedIn (mkD [some 1, none, none, none, none, some 0]) b) =
      X ^ 3 * (T8 * (T3 * T3 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk81_n, blk81_0, blk81_1, blk81_2]

private theorem term82 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, none, some 1]))
        (placedIn (mkD [some 1, none, none, none, none, some 1]) b) =
      X ^ 3 * (T6 * (T1 * T7 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk82_n, blk82_0, blk82_1, blk82_2]

private theorem term83 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, some 0, none]))
        (placedIn (mkD [some 1, none, none, none, some 0, none]) b) =
      X ^ 3 * (T8 * (T3 * T3 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk83_n, blk83_0, blk83_1, blk83_2]

private theorem term84 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, some 0, some 0]))
        (placedIn (mkD [some 1, none, none, none, some 0, some 0]) b) =
      X ^ 3 * (T9 * (T5 * T3 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk84_n, blk84_0, blk84_1, blk84_2]

private theorem term85 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, some 0, some 1]))
        (placedIn (mkD [some 1, none, none, none, some 0, some 1]) b) =
      X ^ 3 * (T9 * (T3 * T11 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk85_n, blk85_0, blk85_1, blk85_2]

private theorem term86 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, some 1, none]))
        (placedIn (mkD [some 1, none, none, none, some 1, none]) b) =
      X ^ 3 * (T6 * (T1 * T7 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk86_n, blk86_0, blk86_1, blk86_2]

private theorem term87 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, some 1, some 0]))
        (placedIn (mkD [some 1, none, none, none, some 1, some 0]) b) =
      X ^ 3 * (T9 * (T3 * T11 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk87_n, blk87_0, blk87_1, blk87_2]

private theorem term88 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, none, some 1, some 1]))
        (placedIn (mkD [some 1, none, none, none, some 1, some 1]) b) =
      X ^ 3 * (T9 * (T1 * T10 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk88_n, blk88_0, blk88_1, blk88_2]

private theorem term89 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, none, some 2, none, none]))
        (placedIn (mkD [some 1, none, none, some 2, none, none]) b) =
      X ^ 3 * (T8 * (T1 * T3 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk89_n, blk89_0, blk89_1, blk89_2]

private theorem term90 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, some 2, none, none, none]))
        (placedIn (mkD [some 1, none, some 2, none, none, none]) b) =
      X ^ 3 * (T8 * (T1 * T3 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk90_n, blk90_0, blk90_1, blk90_2]

private theorem term91 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 1, none, some 2, some 2, none, none]))
        (placedIn (mkD [some 1, none, some 2, some 2, none, none]) b) =
      X ^ 3 * (T9 * (T1 * T3 * T5)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk91_n, blk91_0, blk91_1, blk91_2]

private theorem term92 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, none, none]))
        (placedIn (mkD [some 1, some 1, none, none, none, none]) b) =
      X ^ 3 * (T4 * (T1 * T5 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk92_n, blk92_0, blk92_1, blk92_2]

private theorem term93 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, none, some 0]))
        (placedIn (mkD [some 1, some 1, none, none, none, some 0]) b) =
      X ^ 3 * (T9 * (T3 * T5 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk93_n, blk93_0, blk93_1, blk93_2]

private theorem term94 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, none, some 1]))
        (placedIn (mkD [some 1, some 1, none, none, none, some 1]) b) =
      X ^ 3 * (T9 * (T1 * T10 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk94_n, blk94_0, blk94_1, blk94_2]

private theorem term95 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, some 0, none]))
        (placedIn (mkD [some 1, some 1, none, none, some 0, none]) b) =
      X ^ 3 * (T9 * (T3 * T5 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk95_n, blk95_0, blk95_1, blk95_2]

private theorem term96 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, some 0, some 0]))
        (placedIn (mkD [some 1, some 1, none, none, some 0, some 0]) b) =
      X ^ 3 * (T5 * (T5 * T5 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk96_n, blk96_0, blk96_1, blk96_2]

private theorem term97 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, some 0, some 1]))
        (placedIn (mkD [some 1, some 1, none, none, some 0, some 1]) b) =
      X ^ 3 * (T5 * (T3 * T9 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk97_n, blk97_0, blk97_1, blk97_2]

private theorem term98 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, some 1, none]))
        (placedIn (mkD [some 1, some 1, none, none, some 1, none]) b) =
      X ^ 3 * (T9 * (T1 * T10 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk98_n, blk98_0, blk98_1, blk98_2]

private theorem term99 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, some 1, some 0]))
        (placedIn (mkD [some 1, some 1, none, none, some 1, some 0]) b) =
      X ^ 3 * (T5 * (T3 * T9 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk99_n, blk99_0, blk99_1, blk99_2]

private theorem term100 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, none, some 1, some 1]))
        (placedIn (mkD [some 1, some 1, none, none, some 1, some 1]) b) =
      X ^ 3 * (T5 * (T1 * T4 * T1)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk100_n, blk100_0, blk100_1, blk100_2]

private theorem term101 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, none, some 2, none, none]))
        (placedIn (mkD [some 1, some 1, none, some 2, none, none]) b) =
      X ^ 3 * (T9 * (T1 * T5 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk101_n, blk101_0, blk101_1, blk101_2]

private theorem term102 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, some 2, none, none, none]))
        (placedIn (mkD [some 1, some 1, some 2, none, none, none]) b) =
      X ^ 3 * (T9 * (T1 * T5 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk102_n, blk102_0, blk102_1, blk102_2]

private theorem term103 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 1, some 2, some 2, none, none]))
        (placedIn (mkD [some 1, some 1, some 2, some 2, none, none]) b) =
      X ^ 3 * (T5 * (T1 * T5 * T5)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk103_n, blk103_0, blk103_1, blk103_2]

private theorem term104 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, none, none, none, none]))
        (placedIn (mkD [some 1, some 2, none, none, none, none]) b) =
      X ^ 3 * (T4 * (T1 * T3 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk104_n, blk104_0, blk104_1, blk104_2]

private theorem term105 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, none, none, none, some 1]))
        (placedIn (mkD [some 1, some 2, none, none, none, some 1]) b) =
      X ^ 3 * (T9 * (T1 * T11 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk105_n, blk105_0, blk105_1, blk105_2]

private theorem term106 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, none, none, some 1, none]))
        (placedIn (mkD [some 1, some 2, none, none, some 1, none]) b) =
      X ^ 3 * (T9 * (T1 * T11 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk106_n, blk106_0, blk106_1, blk106_2]

private theorem term107 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, none, none, some 1, some 1]))
        (placedIn (mkD [some 1, some 2, none, none, some 1, some 1]) b) =
      X ^ 3 * (T5 * (T1 * T9 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk107_n, blk107_0, blk107_1, blk107_2]

private theorem term108 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, none, some 2, none, none]))
        (placedIn (mkD [some 1, some 2, none, some 2, none, none]) b) =
      X ^ 3 * (T9 * (T1 * T3 * T11)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk108_n, blk108_0, blk108_1, blk108_2]

private theorem term109 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, some 2, none, none, none]))
        (placedIn (mkD [some 1, some 2, some 2, none, none, none]) b) =
      X ^ 3 * (T9 * (T1 * T3 * T11)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk109_n, blk109_0, blk109_1, blk109_2]

private theorem term110 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 1, some 2, some 2, some 2, none, none]))
        (placedIn (mkD [some 1, some 2, some 2, some 2, none, none]) b) =
      X ^ 3 * (T5 * (T1 * T3 * T9)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk110_n, blk110_0, blk110_1, blk110_2]

private theorem term111 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, none, none, none, none]))
        (placedIn (mkD [some 2, none, none, none, none, none]) b) =
      X ^ 3 * (T2 * (T1 * T1 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk111_n, blk111_0, blk111_1, blk111_2]

private theorem term112 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, none, none, none, some 1]))
        (placedIn (mkD [some 2, none, none, none, none, some 1]) b) =
      X ^ 3 * (T8 * (T1 * T3 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk112_n, blk112_0, blk112_1, blk112_2]

private theorem term113 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, none, none, some 1, none]))
        (placedIn (mkD [some 2, none, none, none, some 1, none]) b) =
      X ^ 3 * (T8 * (T1 * T3 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk113_n, blk113_0, blk113_1, blk113_2]

private theorem term114 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, none, none, some 1, some 1]))
        (placedIn (mkD [some 2, none, none, none, some 1, some 1]) b) =
      X ^ 3 * (T9 * (T1 * T5 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk114_n, blk114_0, blk114_1, blk114_2]

private theorem term115 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, none, some 0, none, none]))
        (placedIn (mkD [some 2, none, none, some 0, none, none]) b) =
      X ^ 3 * (T8 * (T3 * T1 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk115_n, blk115_0, blk115_1, blk115_2]

private theorem term116 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, none, some 2, none, none]))
        (placedIn (mkD [some 2, none, none, some 2, none, none]) b) =
      X ^ 3 * (T6 * (T1 * T1 * T7)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk116_n, blk116_0, blk116_1, blk116_2]

private theorem term117 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, some 0, none, none, none]))
        (placedIn (mkD [some 2, none, some 0, none, none, none]) b) =
      X ^ 3 * (T8 * (T3 * T1 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk117_n, blk117_0, blk117_1, blk117_2]

private theorem term118 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, some 0, some 0, none, none]))
        (placedIn (mkD [some 2, none, some 0, some 0, none, none]) b) =
      X ^ 3 * (T9 * (T5 * T1 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk118_n, blk118_0, blk118_1, blk118_2]

private theorem term119 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, some 0, some 2, none, none]))
        (placedIn (mkD [some 2, none, some 0, some 2, none, none]) b) =
      X ^ 3 * (T9 * (T3 * T1 * T11)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk119_n, blk119_0, blk119_1, blk119_2]

private theorem term120 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, some 2, none, none, none]))
        (placedIn (mkD [some 2, none, some 2, none, none, none]) b) =
      X ^ 3 * (T6 * (T1 * T1 * T7)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk120_n, blk120_0, blk120_1, blk120_2]

private theorem term121 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, some 2, some 0, none, none]))
        (placedIn (mkD [some 2, none, some 2, some 0, none, none]) b) =
      X ^ 3 * (T9 * (T3 * T1 * T11)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk121_n, blk121_0, blk121_1, blk121_2]

private theorem term122 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 2, none, some 2, some 2, none, none]))
        (placedIn (mkD [some 2, none, some 2, some 2, none, none]) b) =
      X ^ 3 * (T9 * (T1 * T1 * T10)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk122_n, blk122_0, blk122_1, blk122_2]

private theorem term123 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, none, none, none, none]))
        (placedIn (mkD [some 2, some 1, none, none, none, none]) b) =
      X ^ 3 * (T4 * (T1 * T3 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk123_n, blk123_0, blk123_1, blk123_2]

private theorem term124 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, none, none, none, some 1]))
        (placedIn (mkD [some 2, some 1, none, none, none, some 1]) b) =
      X ^ 3 * (T9 * (T1 * T11 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk124_n, blk124_0, blk124_1, blk124_2]

private theorem term125 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, none, none, some 1, none]))
        (placedIn (mkD [some 2, some 1, none, none, some 1, none]) b) =
      X ^ 3 * (T9 * (T1 * T11 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk125_n, blk125_0, blk125_1, blk125_2]

private theorem term126 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, none, none, some 1, some 1]))
        (placedIn (mkD [some 2, some 1, none, none, some 1, some 1]) b) =
      X ^ 3 * (T5 * (T1 * T9 * T3)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk126_n, blk126_0, blk126_1, blk126_2]

private theorem term127 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, none, some 2, none, none]))
        (placedIn (mkD [some 2, some 1, none, some 2, none, none]) b) =
      X ^ 3 * (T9 * (T1 * T3 * T11)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk127_n, blk127_0, blk127_1, blk127_2]

private theorem term128 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, some 2, none, none, none]))
        (placedIn (mkD [some 2, some 1, some 2, none, none, none]) b) =
      X ^ 3 * (T9 * (T1 * T3 * T11)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk128_n, blk128_0, blk128_1, blk128_2]

private theorem term129 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 1, some 2, some 2, none, none]))
        (placedIn (mkD [some 2, some 1, some 2, some 2, none, none]) b) =
      X ^ 3 * (T5 * (T1 * T3 * T9)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk129_n, blk129_0, blk129_1, blk129_2]

private theorem term130 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, none, none, none, none]))
        (placedIn (mkD [some 2, some 2, none, none, none, none]) b) =
      X ^ 3 * (T4 * (T1 * T1 * T5)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk130_n, blk130_0, blk130_1, blk130_2]

private theorem term131 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, none, none, none, some 1]))
        (placedIn (mkD [some 2, some 2, none, none, none, some 1]) b) =
      X ^ 3 * (T9 * (T1 * T3 * T5)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk131_n, blk131_0, blk131_1, blk131_2]

private theorem term132 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, none, none, some 1, none]))
        (placedIn (mkD [some 2, some 2, none, none, some 1, none]) b) =
      X ^ 3 * (T9 * (T1 * T3 * T5)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk132_n, blk132_0, blk132_1, blk132_2]

private theorem term133 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, none, none, some 1, some 1]))
        (placedIn (mkD [some 2, some 2, none, none, some 1, some 1]) b) =
      X ^ 3 * (T5 * (T1 * T5 * T5)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk133_n, blk133_0, blk133_1, blk133_2]

private theorem term134 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, none, some 0, none, none]))
        (placedIn (mkD [some 2, some 2, none, some 0, none, none]) b) =
      X ^ 3 * (T9 * (T3 * T1 * T5)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk134_n, blk134_0, blk134_1, blk134_2]

private theorem term135 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, none, some 2, none, none]))
        (placedIn (mkD [some 2, some 2, none, some 2, none, none]) b) =
      X ^ 3 * (T9 * (T1 * T1 * T10)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk135_n, blk135_0, blk135_1, blk135_2]

private theorem term136 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, some 0, none, none, none]))
        (placedIn (mkD [some 2, some 2, some 0, none, none, none]) b) =
      X ^ 3 * (T9 * (T3 * T1 * T5)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk136_n, blk136_0, blk136_1, blk136_2]

private theorem term137 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, some 0, some 0, none, none]))
        (placedIn (mkD [some 2, some 2, some 0, some 0, none, none]) b) =
      X ^ 3 * (T5 * (T5 * T1 * T5)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk137_n, blk137_0, blk137_1, blk137_2]

private theorem term138 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, some 0, some 2, none, none]))
        (placedIn (mkD [some 2, some 2, some 0, some 2, none, none]) b) =
      X ^ 3 * (T5 * (T3 * T1 * T9)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk138_n, blk138_0, blk138_1, blk138_2]

private theorem term139 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, some 2, none, none, none]))
        (placedIn (mkD [some 2, some 2, some 2, none, none, none]) b) =
      X ^ 3 * (T9 * (T1 * T1 * T10)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk139_n, blk139_0, blk139_1, blk139_2]

private theorem term140 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, some 2, some 0, none, none]))
        (placedIn (mkD [some 2, some 2, some 2, some 0, none, none]) b) =
      X ^ 3 * (T5 * (T3 * T1 * T9)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk140_n, blk140_0, blk140_1, blk140_2]

private theorem term141 :
    X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) [some 2, some 2, some 2, some 2, none, none]))
        (placedIn (mkD [some 2, some 2, some 2, some 2, none, none]) b) =
      X ^ 3 * (T5 * (T1 * T1 * T4)) := by
  simp only [Fintype.prod_option, Fin.prod_univ_three]
  rw [blk141_n, blk141_0, blk141_1, blk141_2]

private theorem chunk0 :
    (Dc0.map fun v => X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) v)) (placedIn (mkD v) b)).sum =
      X ^ 3 * (T0 * (T1 * T1 * T1)) + X ^ 3 * (T2 * (T3 * T1 * T1)) +
        X ^ 3 * (T2 * (T1 * T3 * T1)) + X ^ 3 * (T2 * (T3 * T1 * T1)) +
        X ^ 3 * (T4 * (T5 * T1 * T1)) + X ^ 3 * (T4 * (T3 * T3 * T1)) +
        X ^ 3 * (T2 * (T1 * T3 * T1)) + X ^ 3 * (T4 * (T3 * T3 * T1)) +
        X ^ 3 * (T4 * (T1 * T5 * T1)) + X ^ 3 * (T2 * (T3 * T1 * T1)) +
        X ^ 3 * (T6 * (T7 * T1 * T1)) + X ^ 3 * (T8 * (T3 * T3 * T1)) +
        X ^ 3 * (T6 * (T7 * T1 * T1)) + X ^ 3 * (T9 * (T10 * T1 * T1)) +
        X ^ 3 * (T9 * (T11 * T3 * T1)) + X ^ 3 * (T8 * (T3 * T3 * T1)) := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [term0, term1, term2, term3, term4, term5, term6, term7, term8, term9, term10, term11,
    term12, term13, term14, term15]
  ring

private theorem chunk1 :
    (Dc1.map fun v => X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) v)) (placedIn (mkD v) b)).sum =
      X ^ 3 * (T9 * (T11 * T3 * T1)) + X ^ 3 * (T9 * (T3 * T5 * T1)) +
        X ^ 3 * (T2 * (T1 * T1 * T3)) + X ^ 3 * (T8 * (T3 * T1 * T3)) +
        X ^ 3 * (T8 * (T3 * T1 * T3)) + X ^ 3 * (T9 * (T5 * T1 * T3)) +
        X ^ 3 * (T2 * (T3 * T1 * T1)) + X ^ 3 * (T6 * (T7 * T1 * T1)) +
        X ^ 3 * (T8 * (T3 * T3 * T1)) + X ^ 3 * (T6 * (T7 * T1 * T1)) +
        X ^ 3 * (T9 * (T10 * T1 * T1)) + X ^ 3 * (T9 * (T11 * T3 * T1)) +
        X ^ 3 * (T8 * (T3 * T3 * T1)) + X ^ 3 * (T9 * (T11 * T3 * T1)) +
        X ^ 3 * (T9 * (T3 * T5 * T1)) + X ^ 3 * (T4 * (T5 * T1 * T1)) := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [term16, term17, term18, term19, term20, term21, term22, term23, term24, term25, term26,
    term27, term28, term29, term30, term31]
  ring

private theorem chunk2 :
    (Dc2.map fun v => X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) v)) (placedIn (mkD v) b)).sum =
      X ^ 3 * (T9 * (T10 * T1 * T1)) + X ^ 3 * (T9 * (T5 * T3 * T1)) +
        X ^ 3 * (T9 * (T10 * T1 * T1)) + X ^ 3 * (T5 * (T4 * T1 * T1)) +
        X ^ 3 * (T5 * (T9 * T3 * T1)) + X ^ 3 * (T9 * (T5 * T3 * T1)) +
        X ^ 3 * (T5 * (T9 * T3 * T1)) + X ^ 3 * (T5 * (T5 * T5 * T1)) +
        X ^ 3 * (T4 * (T3 * T1 * T3)) + X ^ 3 * (T9 * (T11 * T1 * T3)) +
        X ^ 3 * (T9 * (T11 * T1 * T3)) + X ^ 3 * (T5 * (T9 * T1 * T3)) +
        X ^ 3 * (T2 * (T1 * T1 * T3)) + X ^ 3 * (T8 * (T3 * T1 * T3)) +
        X ^ 3 * (T8 * (T3 * T1 * T3)) + X ^ 3 * (T9 * (T5 * T1 * T3)) := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [term32, term33, term34, term35, term36, term37, term38, term39, term40, term41, term42,
    term43, term44, term45, term46, term47]
  ring

private theorem chunk3 :
    (Dc3.map fun v => X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) v)) (placedIn (mkD v) b)).sum =
      X ^ 3 * (T4 * (T3 * T1 * T3)) + X ^ 3 * (T9 * (T11 * T1 * T3)) +
        X ^ 3 * (T9 * (T11 * T1 * T3)) + X ^ 3 * (T5 * (T9 * T1 * T3)) +
        X ^ 3 * (T4 * (T1 * T1 * T5)) + X ^ 3 * (T9 * (T3 * T1 * T5)) +
        X ^ 3 * (T9 * (T3 * T1 * T5)) + X ^ 3 * (T5 * (T5 * T1 * T5)) +
        X ^ 3 * (T2 * (T1 * T3 * T1)) + X ^ 3 * (T8 * (T3 * T3 * T1)) +
        X ^ 3 * (T6 * (T1 * T7 * T1)) + X ^ 3 * (T8 * (T3 * T3 * T1)) +
        X ^ 3 * (T9 * (T5 * T3 * T1)) + X ^ 3 * (T9 * (T3 * T11 * T1)) +
        X ^ 3 * (T6 * (T1 * T7 * T1)) + X ^ 3 * (T9 * (T3 * T11 * T1)) := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [term48, term49, term50, term51, term52, term53, term54, term55, term56, term57, term58,
    term59, term60, term61, term62, term63]
  ring

private theorem chunk4 :
    (Dc4.map fun v => X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) v)) (placedIn (mkD v) b)).sum =
      X ^ 3 * (T9 * (T1 * T10 * T1)) + X ^ 3 * (T8 * (T1 * T3 * T3)) +
        X ^ 3 * (T8 * (T1 * T3 * T3)) + X ^ 3 * (T9 * (T1 * T3 * T5)) +
        X ^ 3 * (T2 * (T1 * T1 * T3)) + X ^ 3 * (T8 * (T1 * T3 * T3)) +
        X ^ 3 * (T8 * (T1 * T3 * T3)) + X ^ 3 * (T9 * (T1 * T5 * T3)) +
        X ^ 3 * (T8 * (T3 * T1 * T3)) + X ^ 3 * (T6 * (T1 * T1 * T7)) +
        X ^ 3 * (T8 * (T3 * T1 * T3)) + X ^ 3 * (T9 * (T5 * T1 * T3)) +
        X ^ 3 * (T9 * (T3 * T1 * T11)) + X ^ 3 * (T6 * (T1 * T1 * T7)) +
        X ^ 3 * (T9 * (T3 * T1 * T11)) + X ^ 3 * (T9 * (T1 * T1 * T10)) := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [term64, term65, term66, term67, term68, term69, term70, term71, term72, term73, term74,
    term75, term76, term77, term78, term79]
  ring

private theorem chunk5 :
    (Dc5.map fun v => X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) v)) (placedIn (mkD v) b)).sum =
      X ^ 3 * (T2 * (T1 * T3 * T1)) + X ^ 3 * (T8 * (T3 * T3 * T1)) +
        X ^ 3 * (T6 * (T1 * T7 * T1)) + X ^ 3 * (T8 * (T3 * T3 * T1)) +
        X ^ 3 * (T9 * (T5 * T3 * T1)) + X ^ 3 * (T9 * (T3 * T11 * T1)) +
        X ^ 3 * (T6 * (T1 * T7 * T1)) + X ^ 3 * (T9 * (T3 * T11 * T1)) +
        X ^ 3 * (T9 * (T1 * T10 * T1)) + X ^ 3 * (T8 * (T1 * T3 * T3)) +
        X ^ 3 * (T8 * (T1 * T3 * T3)) + X ^ 3 * (T9 * (T1 * T3 * T5)) +
        X ^ 3 * (T4 * (T1 * T5 * T1)) + X ^ 3 * (T9 * (T3 * T5 * T1)) +
        X ^ 3 * (T9 * (T1 * T10 * T1)) + X ^ 3 * (T9 * (T3 * T5 * T1)) := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [term80, term81, term82, term83, term84, term85, term86, term87, term88, term89, term90,
    term91, term92, term93, term94, term95]
  ring

private theorem chunk6 :
    (Dc6.map fun v => X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) v)) (placedIn (mkD v) b)).sum =
      X ^ 3 * (T5 * (T5 * T5 * T1)) + X ^ 3 * (T5 * (T3 * T9 * T1)) +
        X ^ 3 * (T9 * (T1 * T10 * T1)) + X ^ 3 * (T5 * (T3 * T9 * T1)) +
        X ^ 3 * (T5 * (T1 * T4 * T1)) + X ^ 3 * (T9 * (T1 * T5 * T3)) +
        X ^ 3 * (T9 * (T1 * T5 * T3)) + X ^ 3 * (T5 * (T1 * T5 * T5)) +
        X ^ 3 * (T4 * (T1 * T3 * T3)) + X ^ 3 * (T9 * (T1 * T11 * T3)) +
        X ^ 3 * (T9 * (T1 * T11 * T3)) + X ^ 3 * (T5 * (T1 * T9 * T3)) +
        X ^ 3 * (T9 * (T1 * T3 * T11)) + X ^ 3 * (T9 * (T1 * T3 * T11)) +
        X ^ 3 * (T5 * (T1 * T3 * T9)) + X ^ 3 * (T2 * (T1 * T1 * T3)) := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [term96, term97, term98, term99, term100, term101, term102, term103, term104, term105,
    term106, term107, term108, term109, term110, term111]
  ring

private theorem chunk7 :
    (Dc7.map fun v => X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) v)) (placedIn (mkD v) b)).sum =
      X ^ 3 * (T8 * (T1 * T3 * T3)) + X ^ 3 * (T8 * (T1 * T3 * T3)) +
        X ^ 3 * (T9 * (T1 * T5 * T3)) + X ^ 3 * (T8 * (T3 * T1 * T3)) +
        X ^ 3 * (T6 * (T1 * T1 * T7)) + X ^ 3 * (T8 * (T3 * T1 * T3)) +
        X ^ 3 * (T9 * (T5 * T1 * T3)) + X ^ 3 * (T9 * (T3 * T1 * T11)) +
        X ^ 3 * (T6 * (T1 * T1 * T7)) + X ^ 3 * (T9 * (T3 * T1 * T11)) +
        X ^ 3 * (T9 * (T1 * T1 * T10)) + X ^ 3 * (T4 * (T1 * T3 * T3)) +
        X ^ 3 * (T9 * (T1 * T11 * T3)) + X ^ 3 * (T9 * (T1 * T11 * T3)) +
        X ^ 3 * (T5 * (T1 * T9 * T3)) + X ^ 3 * (T9 * (T1 * T3 * T11)) := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [term112, term113, term114, term115, term116, term117, term118, term119, term120, term121,
    term122, term123, term124, term125, term126, term127]
  ring

private theorem chunk8 :
    (Dc8.map fun v => X ^ 3 * ∏ b : Option (Fin 3),
      markedTreeEGF (forbidden (mkD (k := 3) v)) (placedIn (mkD v) b)).sum =
      X ^ 3 * (T9 * (T1 * T3 * T11)) + X ^ 3 * (T5 * (T1 * T3 * T9)) +
        X ^ 3 * (T4 * (T1 * T1 * T5)) + X ^ 3 * (T9 * (T1 * T3 * T5)) +
        X ^ 3 * (T9 * (T1 * T3 * T5)) + X ^ 3 * (T5 * (T1 * T5 * T5)) +
        X ^ 3 * (T9 * (T3 * T1 * T5)) + X ^ 3 * (T9 * (T1 * T1 * T10)) +
        X ^ 3 * (T9 * (T3 * T1 * T5)) + X ^ 3 * (T5 * (T5 * T1 * T5)) +
        X ^ 3 * (T5 * (T3 * T1 * T9)) + X ^ 3 * (T9 * (T1 * T1 * T10)) +
        X ^ 3 * (T5 * (T3 * T1 * T9)) + X ^ 3 * (T5 * (T1 * T1 * T4)) := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [term128, term129, term130, term131, term132, term133, term134, term135, term136, term137,
    term138, term139, term140, term141]
  ring

open Classical in
private theorem sum_eq :
    ∑ D ∈ Finset.univ.filter (fun D : NetMark 3 → Option (Fin 3) => BlockAcyclic D),
      X ^ 3 * ∏ b : Option (Fin 3), markedTreeEGF (forbidden D) (placedIn D b) =
      1 * X ^ 3 * (T0 * (T1 * T1 * T1)) + 4 * X ^ 3 * (T2 * (T3 * T1 * T1)) +
        4 * X ^ 3 * (T2 * (T1 * T3 * T1)) + 2 * X ^ 3 * (T4 * (T5 * T1 * T1)) +
        2 * X ^ 3 * (T4 * (T3 * T3 * T1)) + 2 * X ^ 3 * (T4 * (T1 * T5 * T1)) +
        4 * X ^ 3 * (T6 * (T7 * T1 * T1)) + 8 * X ^ 3 * (T8 * (T3 * T3 * T1)) +
        4 * X ^ 3 * (T9 * (T10 * T1 * T1)) + 4 * X ^ 3 * (T9 * (T11 * T3 * T1)) +
        4 * X ^ 3 * (T9 * (T3 * T5 * T1)) + 4 * X ^ 3 * (T2 * (T1 * T1 * T3)) +
        8 * X ^ 3 * (T8 * (T3 * T1 * T3)) + 4 * X ^ 3 * (T9 * (T5 * T1 * T3)) +
        4 * X ^ 3 * (T9 * (T5 * T3 * T1)) + 1 * X ^ 3 * (T5 * (T4 * T1 * T1)) +
        2 * X ^ 3 * (T5 * (T9 * T3 * T1)) + 2 * X ^ 3 * (T5 * (T5 * T5 * T1)) +
        2 * X ^ 3 * (T4 * (T3 * T1 * T3)) + 4 * X ^ 3 * (T9 * (T11 * T1 * T3)) +
        2 * X ^ 3 * (T5 * (T9 * T1 * T3)) + 2 * X ^ 3 * (T4 * (T1 * T1 * T5)) +
        4 * X ^ 3 * (T9 * (T3 * T1 * T5)) + 2 * X ^ 3 * (T5 * (T5 * T1 * T5)) +
        4 * X ^ 3 * (T6 * (T1 * T7 * T1)) + 4 * X ^ 3 * (T9 * (T3 * T11 * T1)) +
        4 * X ^ 3 * (T9 * (T1 * T10 * T1)) + 8 * X ^ 3 * (T8 * (T1 * T3 * T3)) +
        4 * X ^ 3 * (T9 * (T1 * T3 * T5)) + 4 * X ^ 3 * (T9 * (T1 * T5 * T3)) +
        4 * X ^ 3 * (T6 * (T1 * T1 * T7)) + 4 * X ^ 3 * (T9 * (T3 * T1 * T11)) +
        4 * X ^ 3 * (T9 * (T1 * T1 * T10)) + 2 * X ^ 3 * (T5 * (T3 * T9 * T1)) +
        1 * X ^ 3 * (T5 * (T1 * T4 * T1)) + 2 * X ^ 3 * (T5 * (T1 * T5 * T5)) +
        2 * X ^ 3 * (T4 * (T1 * T3 * T3)) + 4 * X ^ 3 * (T9 * (T1 * T11 * T3)) +
        2 * X ^ 3 * (T5 * (T1 * T9 * T3)) + 4 * X ^ 3 * (T9 * (T1 * T3 * T11)) +
        2 * X ^ 3 * (T5 * (T1 * T3 * T9)) + 2 * X ^ 3 * (T5 * (T3 * T1 * T9)) +
        1 * X ^ 3 * (T5 * (T1 * T1 * T4)) := by
  rw [sum_filter_acyclic_eq _ Dl hcomplete hsound hnd]
  simp only [List.map_append, List.sum_append]
  rw [chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8]
  ring

open Classical in
-- The sum over the acyclic placements, multiplied by `√(1 - 2X²) ^ 11`.
theorem sum_mul_sqrtSeries :
    (∑ D ∈ Finset.univ.filter (fun D : NetMark 3 → Option (Fin 3) => BlockAcyclic D),
      PowerSeries.X ^ 3 * ∏ b : Option (Fin 3), markedTreeEGF (forbidden D) (placedIn D b)) *
        sqrtSeries ^ 11 =
      PowerSeries.C (48 : ℚ) *
        (X * ((877 * (X ^ 2) ^ 6 - 3065 * (X ^ 2) ^ 5 +
              2392 * (X ^ 2) ^ 4 - 628 * (X ^ 2) ^ 3 +
              64 * (X ^ 2) ^ 2) -
            (110 * (X ^ 2) ^ 6 - 1455 * (X ^ 2) ^ 5 +
              1860 * (X ^ 2) ^ 4 - 564 * (X ^ 2) ^ 3 +
              64 * (X ^ 2) ^ 2) * sqrtSeries)) := by
  rw [sum_eq, sqrtSeries_eq (μ := NetMark 3) (fun _ _ => False)]
  apply ι_injective
  simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat]
  unfold T0 T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11
  rw [T0_63, T1_0, T2_31, T3_1, T4_15, T5_3, T6_15, T7_3, T8_15, T9_7, T10_7, T11_3]
  have hx := ι_X_mul (μ := NetMark 3) (fun _ _ => False)
  have h2 := hne
  have h3 : (2 : K) + bb ^ 2 ≠ 0 := two_add_ne_zero (μ := NetMark 3) _
  have hx' : ι PowerSeries.X = 2 * bb / (2 + bb ^ 2) := by rw [eq_div_iff h3]; exact hx
  rw [hx']
  field_simp
  ring

end Domains.Biology.Phylogenetics.FewReticulationNetworkCounts.Eval.K3

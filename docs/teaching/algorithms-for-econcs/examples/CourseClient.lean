/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExtTest.Algorithms.Lean.Approximation.AlgorithmsForEconCS.Course

/-!
# Algorithms for EconCS: client of the solutions over the existing libraries

Reading client for the course *Algorithms for EconCS*. The named solutions live in
`CSLibExtTest.Algorithms.Lean.Approximation.AlgorithmsForEconCS.Course`; this file imports that
module, uses several solutions by their public names, and prints the axioms of every one.
-/

set_option autoImplicit false

open AtlasTeaching.AlgorithmsForEconCS in
/-- A few solutions used from outside their module. -/
example : True := by
  have h1 := week1_description_vs_run true 5
  have h2 := week5_disjoint_edges 7
  have h3 := week2_mask_iff_exactSubsetSum [1, 2, 4] 5
  have h4 := p_eq_np_of_subsetSumDec_mem_p
  have h5 := week1_incompressible 3
  obtain ⟨f, hf0, -, -⟩ := week2_declared_zero
  have h6 : (f []).time = 0 := hf0 []
  trivial

#print axioms AtlasTeaching.AlgorithmsForEconCS.week1_numeral_length
#print axioms AtlasTeaching.AlgorithmsForEconCS.week1_framed_length
#print axioms AtlasTeaching.AlgorithmsForEconCS.week1_description_vs_run
#print axioms AtlasTeaching.AlgorithmsForEconCS.week1_decode_eight
#print axioms AtlasTeaching.AlgorithmsForEconCS.week1_both_directions
#print axioms AtlasTeaching.AlgorithmsForEconCS.week1_empty_either_bit
#print axioms AtlasTeaching.AlgorithmsForEconCS.week1_shorter_words
#print axioms AtlasTeaching.AlgorithmsForEconCS.card_shortWord
#print axioms AtlasTeaching.AlgorithmsForEconCS.card_describable_le
#print axioms AtlasTeaching.AlgorithmsForEconCS.week1_incompressible
#print axioms AtlasTeaching.AlgorithmsForEconCS.week1_few_compress
#print axioms AtlasTeaching.AlgorithmsForEconCS.week2_encode
#print axioms AtlasTeaching.AlgorithmsForEconCS.week2_declared_zero
#print axioms AtlasTeaching.AlgorithmsForEconCS.week2_mask_11
#print axioms AtlasTeaching.AlgorithmsForEconCS.week2_mask_10
#print axioms AtlasTeaching.AlgorithmsForEconCS.week2_no_reuse
#print axioms AtlasTeaching.AlgorithmsForEconCS.week2_mask_iff_exactSubsetSum
#print axioms AtlasTeaching.AlgorithmsForEconCS.week2_subsetSumDec_iff
#print axioms AtlasTeaching.AlgorithmsForEconCS.week2_accept_implies_yes
#print axioms AtlasTeaching.AlgorithmsForEconCS.week3_reject_of_decode_none
#print axioms AtlasTeaching.AlgorithmsForEconCS.week3_classify
#print axioms AtlasTeaching.AlgorithmsForEconCS.week3_reduction
#print axioms AtlasTeaching.AlgorithmsForEconCS.week3_mask_fits
#print axioms AtlasTeaching.AlgorithmsForEconCS.week4_unit_pow
#print axioms AtlasTeaching.AlgorithmsForEconCS.week4_zero_capacity
#print axioms AtlasTeaching.AlgorithmsForEconCS.week4_capacity_eight
#print axioms AtlasTeaching.AlgorithmsForEconCS.week4_solve_correct_caseA
#print axioms AtlasTeaching.AlgorithmsForEconCS.week4_sparse_upper
#print axioms AtlasTeaching.AlgorithmsForEconCS.week4_sparse_lower
#print axioms AtlasTeaching.AlgorithmsForEconCS.week4_powers_word_length
#print axioms AtlasTeaching.AlgorithmsForEconCS.week5_scans
#print axioms AtlasTeaching.AlgorithmsForEconCS.week5_path_guarantee
#print axioms AtlasTeaching.AlgorithmsForEconCS.scan_disjointPairs
#print axioms AtlasTeaching.AlgorithmsForEconCS.week5_disjoint_edges
#print axioms AtlasTeaching.AlgorithmsForEconCS.week5_opt_zero
#print axioms AtlasTeaching.AlgorithmsForEconCS.week10_additive_instance
#print axioms AtlasTeaching.AlgorithmsForEconCS.week11_triangle_sum
#print axioms AtlasTeaching.AlgorithmsForEconCS.week12_hoeffding_two
#print axioms AtlasTeaching.AlgorithmsForEconCS.week12_bound_below_one
#print axioms AtlasTeaching.AlgorithmsForEconCS.week12_rare_atom
#print axioms AtlasTeaching.AlgorithmsForEconCS.week13_triangle
#print axioms AtlasTeaching.AlgorithmsForEconCS.week14_two_literals
#print axioms AtlasTeaching.AlgorithmsForEconCS.week14_beta
#print axioms AtlasTeaching.AlgorithmsForEconCS.week14_sum_one_two
#print axioms AtlasTeaching.AlgorithmsForEconCS.week14Y_mem
#print axioms AtlasTeaching.AlgorithmsForEconCS.week14_lp_only_below
#print axioms AtlasTeaching.AlgorithmsForEconCS.week14_feasible
#print axioms AtlasTeaching.AlgorithmsForEconCS.week14_nodup
#print axioms AtlasTeaching.AlgorithmsForEconCS.week14_optimal
#print axioms AtlasTeaching.AlgorithmsForEconCS.week14_single_sample
#print axioms AtlasTeaching.AlgorithmsForEconCS.week14_optimal_rounding
#print axioms AtlasTeaching.AlgorithmsForEconCS.week15_caseA_table
#print axioms AtlasTeaching.AlgorithmsForEconCS.week15_p_subset_np
#print axioms AtlasTeaching.AlgorithmsForEconCS.np_subset_p_of_subsetSumDec_mem_p
#print axioms AtlasTeaching.AlgorithmsForEconCS.p_eq_np_of_subsetSumDec_mem_p
#print axioms AtlasTeaching.AlgorithmsForEconCS.week11_average
#print axioms AtlasTeaching.AlgorithmsForEconCS.week15_caseB_word
#print axioms AtlasTeaching.AlgorithmsForEconCS.week12_exists_pos_mean_le
#print axioms AtlasTeaching.AlgorithmsForEconCS.week12_rare_atom_law

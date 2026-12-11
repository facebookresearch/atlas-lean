/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/reducibility.v` and `theories/proof/task*.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Licensed under the CeCILL-B license (https://cecill.info/licences/Licence_CeCILL-B_V1-en.html).
Authors: Georges Gonthier
-/
module

public import MathlibExt.Combinatorics.FourColor.Jobs.Job001to124
public import MathlibExt.Combinatorics.FourColor.Jobs.Job125to191
public import MathlibExt.Combinatorics.FourColor.Jobs.Job192to215
public import MathlibExt.Combinatorics.FourColor.Jobs.Job216to224
public import MathlibExt.Combinatorics.FourColor.Jobs.Job225to232
public import MathlibExt.Combinatorics.FourColor.Jobs.Job233to263
public import MathlibExt.Combinatorics.FourColor.Jobs.Job264to280
public import MathlibExt.Combinatorics.FourColor.Jobs.Job281to287
public import MathlibExt.Combinatorics.FourColor.Jobs.Job288to295
public import MathlibExt.Combinatorics.FourColor.Jobs.Job296to302
public import MathlibExt.Combinatorics.FourColor.Jobs.Job303to317
public import MathlibExt.Combinatorics.FourColor.Jobs.Job318to372
public import MathlibExt.Combinatorics.FourColor.Jobs.Job373to417
public import MathlibExt.Combinatorics.FourColor.Jobs.Job418to471
public import MathlibExt.Combinatorics.FourColor.Jobs.Job472to493
public import MathlibExt.Combinatorics.FourColor.Jobs.Job494to501
public import MathlibExt.Combinatorics.FourColor.Jobs.Job502to510
public import MathlibExt.Combinatorics.FourColor.Jobs.Job511to531
public import MathlibExt.Combinatorics.FourColor.Jobs.Job532to542
public import MathlibExt.Combinatorics.FourColor.Jobs.Job543to561
public import MathlibExt.Combinatorics.FourColor.Jobs.Job562to575
public import MathlibExt.Combinatorics.FourColor.Jobs.Job576to612
public import MathlibExt.Combinatorics.FourColor.Jobs.Job613to613
public import MathlibExt.Combinatorics.FourColor.Jobs.Job614to629
public import MathlibExt.Combinatorics.FourColor.Jobs.Job630to633
public import MathlibExt.Combinatorics.FourColor.Reducibility.Api
public import MathlibExt.Combinatorics.FourColor.ReducibilityDef

/-!
# Reducibility of the 633 configurations

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor,
files `reducibility.v` and `task*.v`): the kernel-checked runs of the reducibility
check in the job modules, together with the soundness of the check, show that every
configuration of `theConfigs` is reducible.

## Main results

* `reducible_jobConfigs001to124` and its siblings: every configuration of one job
  module is reducible.
* `theReducibility`: `reducibility`, i.e. `reducibleInRange 0 theConfigs.length theConfigs`.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- Adding a reducible configuration to a list of reducible configurations. -/
theorem reducible_cons {cf : Config} {l : List Config} (h : cfreducible cf)
    (hl : ∀ c ∈ l, cfreducible c) : ∀ c ∈ cf :: l, cfreducible c :=
  List.forall_mem_cons.2 ⟨h, hl⟩

/-- Concatenating two lists of reducible configurations. -/
theorem reducible_append {l₁ l₂ : List Config} (h₁ : ∀ c ∈ l₁, cfreducible c)
    (h₂ : ∀ c ∈ l₂, cfreducible c) : ∀ c ∈ l₁ ++ l₂, cfreducible c :=
  List.forall_mem_append.2 ⟨h₁, h₂⟩

/-- The empty list. -/
theorem reducible_nil : ∀ c ∈ ([] : List Config), cfreducible c :=
  List.forall_mem_nil _

/-- The configurations checked in `Jobs.Job001to124`: `[cf001, …, cf124]`. -/
def jobConfigs001to124 : List Config := [cf001, cf002, cf003, cf004, cf005, cf006, cf007, cf008,
  cf009, cf010, cf011, cf012, cf013, cf014, cf015, cf016, cf017, cf018, cf019, cf020, cf021, cf022,
  cf023, cf024, cf025, cf026, cf027, cf028, cf029, cf030, cf031, cf032, cf033, cf034, cf035, cf036,
  cf037, cf038, cf039, cf040, cf041, cf042, cf043, cf044, cf045, cf046, cf047, cf048, cf049, cf050,
  cf051, cf052, cf053, cf054, cf055, cf056, cf057, cf058, cf059, cf060, cf061, cf062, cf063, cf064,
  cf065, cf066, cf067, cf068, cf069, cf070, cf071, cf072, cf073, cf074, cf075, cf076, cf077, cf078,
  cf079, cf080, cf081, cf082, cf083, cf084, cf085, cf086, cf087, cf088, cf089, cf090, cf091, cf092,
  cf093, cf094, cf095, cf096, cf097, cf098, cf099, cf100, cf101, cf102, cf103, cf104, cf105, cf106,
  cf107, cf108, cf109, cf110, cf111, cf112, cf113, cf114, cf115, cf116, cf117, cf118, cf119, cf120,
  cf121, cf122, cf123, cf124]

/-- Every configuration of `jobConfigs001to124` is reducible. -/
theorem reducible_jobConfigs001to124 : ∀ c ∈ jobConfigs001to124, cfreducible c := by
  unfold jobConfigs001to124
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf001
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf002
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf003
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf004
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf005
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf006
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf007
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf008
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf009
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf010
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf011
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf012
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf013
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf014
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf015
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf016
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf017
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf018
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf019
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf020
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf021
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf022
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf023
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf024
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf025
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf026
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf027
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf028
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf029
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf030
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf031
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf032
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf033
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf034
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf035
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf036
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf037
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf038
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf039
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf040
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf041
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf042
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf043
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf044
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf045
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf046
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf047
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf048
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf049
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf050
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf051
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf052
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf053
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf054
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf055
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf056
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf057
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf058
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf059
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf060
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf061
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf062
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf063
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf064
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf065
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf066
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf067
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf068
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf069
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf070
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf071
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf072
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf073
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf074
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf075
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf076
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf077
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf078
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf079
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf080
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf081
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf082
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf083
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf084
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf085
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf086
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf087
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf088
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf089
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf090
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf091
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf092
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf093
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf094
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf095
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf096
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf097
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf098
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf099
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf100
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf101
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf102
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf103
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf104
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf105
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf106
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf107
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf108
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf109
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf110.prog := by decide
    have hhi : cprsize cf110.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf110_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf110
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf111
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf112
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf113
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf114
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf115
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf116
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf117
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf118
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf119
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf120
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf121
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf122
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf123
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf124
  exact reducible_nil

/-- The configurations checked in `Jobs.Job125to191`: `[cf125, …, cf191]`. -/
def jobConfigs125to191 : List Config := [cf125, cf126, cf127, cf128, cf129, cf130, cf131, cf132,
  cf133, cf134, cf135, cf136, cf137, cf138, cf139, cf140, cf141, cf142, cf143, cf144, cf145, cf146,
  cf147, cf148, cf149, cf150, cf151, cf152, cf153, cf154, cf155, cf156, cf157, cf158, cf159, cf160,
  cf161, cf162, cf163, cf164, cf165, cf166, cf167, cf168, cf169, cf170, cf171, cf172, cf173, cf174,
  cf175, cf176, cf177, cf178, cf179, cf180, cf181, cf182, cf183, cf184, cf185, cf186, cf187, cf188,
  cf189, cf190, cf191]

/-- Every configuration of `jobConfigs125to191` is reducible. -/
theorem reducible_jobConfigs125to191 : ∀ c ∈ jobConfigs125to191, cfreducible c := by
  unfold jobConfigs125to191
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf125
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf126
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf127
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf128
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf129
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf130
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf131
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf132
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf133
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf134
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf135
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf136
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf137
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf138
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf139
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf140
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf141
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf142
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf143
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf144
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf145
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf146
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf147
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf148
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf149
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf150
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf151
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf152
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf153
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf154
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf155
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf156
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf157
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf158
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf159
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf160
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf161
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf162
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf163
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf164
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf165
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf166
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf167
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf168
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf169
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf170
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf171
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf172
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf173
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf174
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf175
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf176
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf177
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf178
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf179
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf180
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf181
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf182
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf183
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf184
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf185
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf186
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf187
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf188
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf189
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf190
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf191
  exact reducible_nil

/-- The configurations checked in `Jobs.Job192to215`: `[cf192, …, cf215]`. -/
def jobConfigs192to215 : List Config := [cf192, cf193, cf194, cf195, cf196, cf197, cf198, cf199,
  cf200, cf201, cf202, cf203, cf204, cf205, cf206, cf207, cf208, cf209, cf210, cf211, cf212, cf213,
  cf214, cf215]

/-- Every configuration of `jobConfigs192to215` is reducible. -/
theorem reducible_jobConfigs192to215 : ∀ c ∈ jobConfigs192to215, cfreducible c := by
  unfold jobConfigs192to215
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf192
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf193
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf194
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf195
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf196
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf197
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf198
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf199
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf200
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf201
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf202
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf203.prog := by decide
    have hhi : cprsize cf203.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf203_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf203
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf204
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf205
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf206
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf207.prog := by decide
    have hhi : cprsize cf207.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf207_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf207
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf208
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf209
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf210
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf211
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf212
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf213.prog := by decide
    have hhi : cprsize cf213.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf213_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf213
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf214
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf215.prog := by decide
    have hhi : cprsize cf215.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf215_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf215
  exact reducible_nil

/-- The configurations checked in `Jobs.Job216to224`: `[cf216, …, cf224]`. -/
def jobConfigs216to224 : List Config := [cf216, cf217, cf218, cf219, cf220, cf221, cf222, cf223,
  cf224]

/-- Every configuration of `jobConfigs216to224` is reducible. -/
theorem reducible_jobConfigs216to224 : ∀ c ∈ jobConfigs216to224, cfreducible c := by
  unfold jobConfigs216to224
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf216.prog := by decide
    have hhi : cprsize cf216.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf216_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf216
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf217.prog := by decide
    have hhi : cprsize cf217.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf217_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf217
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf218
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf219.prog := by decide
    have hhi : cprsize cf219.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf219_1
    have c2 := checkInv_step hlo hhi c1 seg_cf219_2
    exact cfreducible_of_fin hlo hhi c2 fin_cf219
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf220
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf221.prog := by decide
    have hhi : cprsize cf221.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf221_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf221
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf222.prog := by decide
    have hhi : cprsize cf222.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf222_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf222
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf223.prog := by decide
    have hhi : cprsize cf223.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf223_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf223
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf224.prog := by decide
    have hhi : cprsize cf224.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf224_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf224
  exact reducible_nil

/-- The configurations checked in `Jobs.Job225to232`: `[cf225, …, cf232]`. -/
def jobConfigs225to232 : List Config := [cf225, cf226, cf227, cf228, cf229, cf230, cf231, cf232]

/-- Every configuration of `jobConfigs225to232` is reducible. -/
theorem reducible_jobConfigs225to232 : ∀ c ∈ jobConfigs225to232, cfreducible c := by
  unfold jobConfigs225to232
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf225.prog := by decide
    have hhi : cprsize cf225.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf225_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf225
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf226.prog := by decide
    have hhi : cprsize cf226.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf226_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf226
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf227.prog := by decide
    have hhi : cprsize cf227.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf227_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf227
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf228.prog := by decide
    have hhi : cprsize cf228.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf228_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf228
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf229.prog := by decide
    have hhi : cprsize cf229.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf229_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf229
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf230.prog := by decide
    have hhi : cprsize cf230.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf230_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf230
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf231.prog := by decide
    have hhi : cprsize cf231.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf231_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf231
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf232.prog := by decide
    have hhi : cprsize cf232.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf232_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf232
  exact reducible_nil

/-- The configurations checked in `Jobs.Job233to263`: `[cf233, …, cf263]`. -/
def jobConfigs233to263 : List Config := [cf233, cf234, cf235, cf236, cf237, cf238, cf239, cf240,
  cf241, cf242, cf243, cf244, cf245, cf246, cf247, cf248, cf249, cf250, cf251, cf252, cf253, cf254,
  cf255, cf256, cf257, cf258, cf259, cf260, cf261, cf262, cf263]

/-- Every configuration of `jobConfigs233to263` is reducible. -/
theorem reducible_jobConfigs233to263 : ∀ c ∈ jobConfigs233to263, cfreducible c := by
  unfold jobConfigs233to263
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf233.prog := by decide
    have hhi : cprsize cf233.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf233_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf233
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf234.prog := by decide
    have hhi : cprsize cf234.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf234_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf234
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf235.prog := by decide
    have hhi : cprsize cf235.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf235_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf235
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf236
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf237
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf238
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf239
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf240
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf241
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf242
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf243
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf244
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf245
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf246
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf247
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf248
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf249
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf250
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf251
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf252
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf253
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf254
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf255
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf256
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf257
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf258
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf259
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf260
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf261
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf262
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf263
  exact reducible_nil

/-- The configurations checked in `Jobs.Job264to280`: `[cf264, …, cf280]`. -/
def jobConfigs264to280 : List Config := [cf264, cf265, cf266, cf267, cf268, cf269, cf270, cf271,
  cf272, cf273, cf274, cf275, cf276, cf277, cf278, cf279, cf280]

/-- Every configuration of `jobConfigs264to280` is reducible. -/
theorem reducible_jobConfigs264to280 : ∀ c ∈ jobConfigs264to280, cfreducible c := by
  unfold jobConfigs264to280
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf264
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf265
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf266
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf267
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf268
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf269
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf270.prog := by decide
    have hhi : cprsize cf270.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf270_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf270
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf271
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf272
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf273
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf274
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf275
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf276
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf277
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf278.prog := by decide
    have hhi : cprsize cf278.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf278_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf278
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf279.prog := by decide
    have hhi : cprsize cf279.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf279_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf279
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf280
  exact reducible_nil

/-- The configurations checked in `Jobs.Job281to287`: `[cf281, …, cf287]`. -/
def jobConfigs281to287 : List Config := [cf281, cf282, cf283, cf284, cf285, cf286, cf287]

/-- Every configuration of `jobConfigs281to287` is reducible. -/
theorem reducible_jobConfigs281to287 : ∀ c ∈ jobConfigs281to287, cfreducible c := by
  unfold jobConfigs281to287
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf281.prog := by decide
    have hhi : cprsize cf281.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf281_1
    have c2 := checkInv_step hlo hhi c1 seg_cf281_2
    have c3 := checkInv_step hlo hhi c2 seg_cf281_3
    exact cfreducible_of_fin hlo hhi c3 fin_cf281
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf282.prog := by decide
    have hhi : cprsize cf282.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf282_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf282
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf283.prog := by decide
    have hhi : cprsize cf283.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf283_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf283
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf284.prog := by decide
    have hhi : cprsize cf284.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf284_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf284
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf285
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf286.prog := by decide
    have hhi : cprsize cf286.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf286_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf286
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf287.prog := by decide
    have hhi : cprsize cf287.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf287_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf287
  exact reducible_nil

/-- The configurations checked in `Jobs.Job288to295`: `[cf288, …, cf295]`. -/
def jobConfigs288to295 : List Config := [cf288, cf289, cf290, cf291, cf292, cf293, cf294, cf295]

/-- Every configuration of `jobConfigs288to295` is reducible. -/
theorem reducible_jobConfigs288to295 : ∀ c ∈ jobConfigs288to295, cfreducible c := by
  unfold jobConfigs288to295
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf288.prog := by decide
    have hhi : cprsize cf288.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf288_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf288
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf289.prog := by decide
    have hhi : cprsize cf289.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf289_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf289
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf290.prog := by decide
    have hhi : cprsize cf290.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf290_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf290
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf291.prog := by decide
    have hhi : cprsize cf291.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf291_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf291
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf292.prog := by decide
    have hhi : cprsize cf292.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf292_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf292
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf293.prog := by decide
    have hhi : cprsize cf293.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf293_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf293
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf294.prog := by decide
    have hhi : cprsize cf294.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf294_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf294
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf295.prog := by decide
    have hhi : cprsize cf295.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf295_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf295
  exact reducible_nil

/-- The configurations checked in `Jobs.Job296to302`: `[cf296, …, cf302]`. -/
def jobConfigs296to302 : List Config := [cf296, cf297, cf298, cf299, cf300, cf301, cf302]

/-- Every configuration of `jobConfigs296to302` is reducible. -/
theorem reducible_jobConfigs296to302 : ∀ c ∈ jobConfigs296to302, cfreducible c := by
  unfold jobConfigs296to302
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf296.prog := by decide
    have hhi : cprsize cf296.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf296_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf296
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf297.prog := by decide
    have hhi : cprsize cf297.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf297_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf297
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf298.prog := by decide
    have hhi : cprsize cf298.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf298_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf298
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf299.prog := by decide
    have hhi : cprsize cf299.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf299_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf299
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf300.prog := by decide
    have hhi : cprsize cf300.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf300_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf300
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf301.prog := by decide
    have hhi : cprsize cf301.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf301_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf301
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf302.prog := by decide
    have hhi : cprsize cf302.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf302_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf302
  exact reducible_nil

/-- The configurations checked in `Jobs.Job303to317`: `[cf303, …, cf317]`. -/
def jobConfigs303to317 : List Config := [cf303, cf304, cf305, cf306, cf307, cf308, cf309, cf310,
  cf311, cf312, cf313, cf314, cf315, cf316, cf317]

/-- Every configuration of `jobConfigs303to317` is reducible. -/
theorem reducible_jobConfigs303to317 : ∀ c ∈ jobConfigs303to317, cfreducible c := by
  unfold jobConfigs303to317
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf303.prog := by decide
    have hhi : cprsize cf303.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf303_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf303
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf304.prog := by decide
    have hhi : cprsize cf304.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf304_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf304
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf305
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf306
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf307
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf308.prog := by decide
    have hhi : cprsize cf308.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf308_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf308
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf309.prog := by decide
    have hhi : cprsize cf309.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf309_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf309
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf310.prog := by decide
    have hhi : cprsize cf310.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf310_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf310
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf311
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf312
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf313
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf314
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf315
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf316
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf317
  exact reducible_nil

/-- The configurations checked in `Jobs.Job318to372`: `[cf318, …, cf372]`. -/
def jobConfigs318to372 : List Config := [cf318, cf319, cf320, cf321, cf322, cf323, cf324, cf325,
  cf326, cf327, cf328, cf329, cf330, cf331, cf332, cf333, cf334, cf335, cf336, cf337, cf338, cf339,
  cf340, cf341, cf342, cf343, cf344, cf345, cf346, cf347, cf348, cf349, cf350, cf351, cf352, cf353,
  cf354, cf355, cf356, cf357, cf358, cf359, cf360, cf361, cf362, cf363, cf364, cf365, cf366, cf367,
  cf368, cf369, cf370, cf371, cf372]

/-- Every configuration of `jobConfigs318to372` is reducible. -/
theorem reducible_jobConfigs318to372 : ∀ c ∈ jobConfigs318to372, cfreducible c := by
  unfold jobConfigs318to372
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf318.prog := by decide
    have hhi : cprsize cf318.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf318_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf318
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf319.prog := by decide
    have hhi : cprsize cf319.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf319_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf319
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf320.prog := by decide
    have hhi : cprsize cf320.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf320_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf320
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf321.prog := by decide
    have hhi : cprsize cf321.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf321_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf321
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf322.prog := by decide
    have hhi : cprsize cf322.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf322_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf322
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf323
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf324
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf325
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf326
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf327
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf328
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf329
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf330
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf331
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf332
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf333
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf334
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf335
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf336
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf337
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf338
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf339
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf340
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf341
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf342
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf343
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf344
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf345
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf346
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf347
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf348
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf349
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf350
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf351
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf352
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf353
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf354
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf355
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf356
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf357
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf358
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf359
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf360
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf361
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf362
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf363
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf364
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf365
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf366
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf367
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf368
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf369
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf370
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf371
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf372
  exact reducible_nil

/-- The configurations checked in `Jobs.Job373to417`: `[cf373, …, cf417]`. -/
def jobConfigs373to417 : List Config := [cf373, cf374, cf375, cf376, cf377, cf378, cf379, cf380,
  cf381, cf382, cf383, cf384, cf385, cf386, cf387, cf388, cf389, cf390, cf391, cf392, cf393, cf394,
  cf395, cf396, cf397, cf398, cf399, cf400, cf401, cf402, cf403, cf404, cf405, cf406, cf407, cf408,
  cf409, cf410, cf411, cf412, cf413, cf414, cf415, cf416, cf417]

/-- Every configuration of `jobConfigs373to417` is reducible. -/
theorem reducible_jobConfigs373to417 : ∀ c ∈ jobConfigs373to417, cfreducible c := by
  unfold jobConfigs373to417
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf373
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf374
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf375
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf376
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf377
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf378
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf379
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf380
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf381
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf382
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf383
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf384
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf385
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf386
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf387
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf388
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf389
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf390
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf391
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf392
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf393
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf394.prog := by decide
    have hhi : cprsize cf394.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf394_1
    have c2 := checkInv_step hlo hhi c1 seg_cf394_2
    exact cfreducible_of_fin hlo hhi c2 fin_cf394
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf395
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf396
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf397
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf398.prog := by decide
    have hhi : cprsize cf398.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf398_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf398
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf399.prog := by decide
    have hhi : cprsize cf399.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf399_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf399
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf400
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf401
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf402
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf403
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf404
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf405
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf406
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf407
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf408
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf409
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf410
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf411
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf412
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf413
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf414
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf415
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf416
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf417
  exact reducible_nil

/-- The configurations checked in `Jobs.Job418to471`: `[cf418, …, cf471]`. -/
def jobConfigs418to471 : List Config := [cf418, cf419, cf420, cf421, cf422, cf423, cf424, cf425,
  cf426, cf427, cf428, cf429, cf430, cf431, cf432, cf433, cf434, cf435, cf436, cf437, cf438, cf439,
  cf440, cf441, cf442, cf443, cf444, cf445, cf446, cf447, cf448, cf449, cf450, cf451, cf452, cf453,
  cf454, cf455, cf456, cf457, cf458, cf459, cf460, cf461, cf462, cf463, cf464, cf465, cf466, cf467,
  cf468, cf469, cf470, cf471]

/-- Every configuration of `jobConfigs418to471` is reducible. -/
theorem reducible_jobConfigs418to471 : ∀ c ∈ jobConfigs418to471, cfreducible c := by
  unfold jobConfigs418to471
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf418
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf419
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf420
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf421
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf422
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf423
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf424
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf425
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf426
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf427
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf428
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf429
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf430
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf431
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf432
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf433
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf434
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf435
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf436
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf437
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf438
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf439
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf440
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf441
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf442
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf443
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf444
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf445
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf446
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf447
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf448
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf449
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf450
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf451
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf452
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf453
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf454
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf455
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf456
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf457
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf458
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf459
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf460
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf461
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf462
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf463
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf464
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf465
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf466
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf467
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf468
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf469
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf470
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf471
  exact reducible_nil

/-- The configurations checked in `Jobs.Job472to493`: `[cf472, …, cf493]`. -/
def jobConfigs472to493 : List Config := [cf472, cf473, cf474, cf475, cf476, cf477, cf478, cf479,
  cf480, cf481, cf482, cf483, cf484, cf485, cf486, cf487, cf488, cf489, cf490, cf491, cf492, cf493]

/-- Every configuration of `jobConfigs472to493` is reducible. -/
theorem reducible_jobConfigs472to493 : ∀ c ∈ jobConfigs472to493, cfreducible c := by
  unfold jobConfigs472to493
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf472
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf473
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf474
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf475
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf476
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf477
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf478
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf479
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf480
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf481
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf482
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf483
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf484
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf485
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf486
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf487.prog := by decide
    have hhi : cprsize cf487.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf487_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf487
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf488.prog := by decide
    have hhi : cprsize cf488.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf488_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf488
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf489.prog := by decide
    have hhi : cprsize cf489.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf489_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf489
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf490.prog := by decide
    have hhi : cprsize cf490.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf490_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf490
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf491
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf492
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf493.prog := by decide
    have hhi : cprsize cf493.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf493_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf493
  exact reducible_nil

/-- The configurations checked in `Jobs.Job494to501`: `[cf494, …, cf501]`. -/
def jobConfigs494to501 : List Config := [cf494, cf495, cf496, cf497, cf498, cf499, cf500, cf501]

/-- Every configuration of `jobConfigs494to501` is reducible. -/
theorem reducible_jobConfigs494to501 : ∀ c ∈ jobConfigs494to501, cfreducible c := by
  unfold jobConfigs494to501
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf494.prog := by decide
    have hhi : cprsize cf494.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf494_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf494
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf495.prog := by decide
    have hhi : cprsize cf495.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf495_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf495
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf496.prog := by decide
    have hhi : cprsize cf496.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf496_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf496
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf497.prog := by decide
    have hhi : cprsize cf497.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf497_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf497
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf498.prog := by decide
    have hhi : cprsize cf498.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf498_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf498
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf499.prog := by decide
    have hhi : cprsize cf499.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf499_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf499
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf500.prog := by decide
    have hhi : cprsize cf500.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf500_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf500
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf501.prog := by decide
    have hhi : cprsize cf501.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf501_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf501
  exact reducible_nil

/-- The configurations checked in `Jobs.Job502to510`: `[cf502, …, cf510]`. -/
def jobConfigs502to510 : List Config := [cf502, cf503, cf504, cf505, cf506, cf507, cf508, cf509,
  cf510]

/-- Every configuration of `jobConfigs502to510` is reducible. -/
theorem reducible_jobConfigs502to510 : ∀ c ∈ jobConfigs502to510, cfreducible c := by
  unfold jobConfigs502to510
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf502.prog := by decide
    have hhi : cprsize cf502.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf502_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf502
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf503.prog := by decide
    have hhi : cprsize cf503.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf503_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf503
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf504.prog := by decide
    have hhi : cprsize cf504.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf504_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf504
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf505.prog := by decide
    have hhi : cprsize cf505.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf505_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf505
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf506.prog := by decide
    have hhi : cprsize cf506.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf506_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf506
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf507.prog := by decide
    have hhi : cprsize cf507.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf507_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf507
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf508
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf509.prog := by decide
    have hhi : cprsize cf509.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf509_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf509
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf510.prog := by decide
    have hhi : cprsize cf510.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf510_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf510
  exact reducible_nil

/-- The configurations checked in `Jobs.Job511to531`: `[cf511, …, cf531]`. -/
def jobConfigs511to531 : List Config := [cf511, cf512, cf513, cf514, cf515, cf516, cf517, cf518,
  cf519, cf520, cf521, cf522, cf523, cf524, cf525, cf526, cf527, cf528, cf529, cf530, cf531]

/-- Every configuration of `jobConfigs511to531` is reducible. -/
theorem reducible_jobConfigs511to531 : ∀ c ∈ jobConfigs511to531, cfreducible c := by
  unfold jobConfigs511to531
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf511.prog := by decide
    have hhi : cprsize cf511.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf511_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf511
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf512
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf513.prog := by decide
    have hhi : cprsize cf513.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf513_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf513
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf514
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf515
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf516
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf517
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf518
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf519.prog := by decide
    have hhi : cprsize cf519.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf519_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf519
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf520
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf521
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf522
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf523
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf524
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf525
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf526
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf527
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf528
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf529
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf530
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf531.prog := by decide
    have hhi : cprsize cf531.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf531_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf531
  exact reducible_nil

/-- The configurations checked in `Jobs.Job532to542`: `[cf532, …, cf542]`. -/
def jobConfigs532to542 : List Config := [cf532, cf533, cf534, cf535, cf536, cf537, cf538, cf539,
  cf540, cf541, cf542]

/-- Every configuration of `jobConfigs532to542` is reducible. -/
theorem reducible_jobConfigs532to542 : ∀ c ∈ jobConfigs532to542, cfreducible c := by
  unfold jobConfigs532to542
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf532.prog := by decide
    have hhi : cprsize cf532.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf532_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf532
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf533.prog := by decide
    have hhi : cprsize cf533.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf533_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf533
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf534.prog := by decide
    have hhi : cprsize cf534.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf534_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf534
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf535.prog := by decide
    have hhi : cprsize cf535.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf535_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf535
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf536.prog := by decide
    have hhi : cprsize cf536.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf536_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf536
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf537
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf538
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf539
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf540
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf541.prog := by decide
    have hhi : cprsize cf541.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf541_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf541
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf542.prog := by decide
    have hhi : cprsize cf542.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf542_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf542
  exact reducible_nil

/-- The configurations checked in `Jobs.Job543to561`: `[cf543, …, cf561]`. -/
def jobConfigs543to561 : List Config := [cf543, cf544, cf545, cf546, cf547, cf548, cf549, cf550,
  cf551, cf552, cf553, cf554, cf555, cf556, cf557, cf558, cf559, cf560, cf561]

/-- Every configuration of `jobConfigs543to561` is reducible. -/
theorem reducible_jobConfigs543to561 : ∀ c ∈ jobConfigs543to561, cfreducible c := by
  unfold jobConfigs543to561
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf543.prog := by decide
    have hhi : cprsize cf543.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf543_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf543
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf544.prog := by decide
    have hhi : cprsize cf544.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf544_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf544
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf545
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf546
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf547
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf548
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf549
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf550
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf551
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf552.prog := by decide
    have hhi : cprsize cf552.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf552_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf552
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf553
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf554
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf555.prog := by decide
    have hhi : cprsize cf555.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf555_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf555
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf556
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf557
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf558
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf559
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf560
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf561
  exact reducible_nil

/-- The configurations checked in `Jobs.Job562to575`: `[cf562, …, cf575]`. -/
def jobConfigs562to575 : List Config := [cf562, cf563, cf564, cf565, cf566, cf567, cf568, cf569,
  cf570, cf571, cf572, cf573, cf574, cf575]

/-- Every configuration of `jobConfigs562to575` is reducible. -/
theorem reducible_jobConfigs562to575 : ∀ c ∈ jobConfigs562to575, cfreducible c := by
  unfold jobConfigs562to575
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf562.prog := by decide
    have hhi : cprsize cf562.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf562_1
    have c2 := checkInv_step hlo hhi c1 seg_cf562_2
    have c3 := checkInv_step hlo hhi c2 seg_cf562_3
    have c4 := checkInv_step hlo hhi c3 seg_cf562_4
    have c5 := checkInv_step hlo hhi c4 seg_cf562_5
    have c6 := checkInv_step hlo hhi c5 seg_cf562_6
    exact cfreducible_of_fin hlo hhi c6 fin_cf562
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf563.prog := by decide
    have hhi : cprsize cf563.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf563_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf563
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf564.prog := by decide
    have hhi : cprsize cf564.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf564_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf564
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf565
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf566
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf567
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf568
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf569
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf570
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf571
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf572
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf573
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf574
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf575
  exact reducible_nil

/-- The configurations checked in `Jobs.Job576to612`: `[cf576, …, cf612]`. -/
def jobConfigs576to612 : List Config := [cf576, cf577, cf578, cf579, cf580, cf581, cf582, cf583,
  cf584, cf585, cf586, cf587, cf588, cf589, cf590, cf591, cf592, cf593, cf594, cf595, cf596, cf597,
  cf598, cf599, cf600, cf601, cf602, cf603, cf604, cf605, cf606, cf607, cf608, cf609, cf610, cf611,
  cf612]

/-- Every configuration of `jobConfigs576to612` is reducible. -/
theorem reducible_jobConfigs576to612 : ∀ c ∈ jobConfigs576to612, cfreducible c := by
  unfold jobConfigs576to612
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf576
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf577
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf578
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf579
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf580
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf581
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf582
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf583
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf584
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf585
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf586
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf587
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf588
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf589
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf590
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf591
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf592
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf593
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf594
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf595
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf596
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf597.prog := by decide
    have hhi : cprsize cf597.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf597_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf597
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf598
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf599
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf600
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf601
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf602
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf603
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf604
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf605
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf606
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf607
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf608
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf609
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf610
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf611
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf612
  exact reducible_nil

/-- The configurations checked in `Jobs.Job613to613`: `[cf613, …, cf613]`. -/
def jobConfigs613to613 : List Config := [cf613]

/-- Every configuration of `jobConfigs613to613` is reducible. -/
theorem reducible_jobConfigs613to613 : ∀ c ∈ jobConfigs613to613, cfreducible c := by
  unfold jobConfigs613to613
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf613.prog := by decide
    have hhi : cprsize cf613.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf613_1
    have c2 := checkInv_step hlo hhi c1 seg_cf613_2
    have c3 := checkInv_step hlo hhi c2 seg_cf613_3
    have c4 := checkInv_step hlo hhi c3 seg_cf613_4
    have c5 := checkInv_step hlo hhi c4 seg_cf613_5
    have c6 := checkInv_step hlo hhi c5 seg_cf613_6
    have c7 := checkInv_step hlo hhi c6 seg_cf613_7
    have c8 := checkInv_step hlo hhi c7 seg_cf613_8
    have c9 := checkInv_step hlo hhi c8 seg_cf613_9
    exact cfreducible_of_fin hlo hhi c9 fin_cf613
  exact reducible_nil

/-- The configurations checked in `Jobs.Job614to629`: `[cf614, …, cf629]`. -/
def jobConfigs614to629 : List Config := [cf614, cf615, cf616, cf617, cf618, cf619, cf620, cf621,
  cf622, cf623, cf624, cf625, cf626, cf627, cf628, cf629]

/-- Every configuration of `jobConfigs614to629` is reducible. -/
theorem reducible_jobConfigs614to629 : ∀ c ∈ jobConfigs614to629, cfreducible c := by
  unfold jobConfigs614to629
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf614.prog := by decide
    have hhi : cprsize cf614.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf614_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf614
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf615.prog := by decide
    have hhi : cprsize cf615.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf615_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf615
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf616
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf617
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf618.prog := by decide
    have hhi : cprsize cf618.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf618_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf618
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf619.prog := by decide
    have hhi : cprsize cf619.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf619_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf619
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf620.prog := by decide
    have hhi : cprsize cf620.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf620_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf620
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf621.prog := by decide
    have hhi : cprsize cf621.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf621_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf621
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf622
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf623
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf624
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf625
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf626
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf627
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf628
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf629
  exact reducible_nil

/-- The configurations checked in `Jobs.Job630to633`: `[cf630, …, cf633]`. -/
def jobConfigs630to633 : List Config := [cf630, cf631, cf632, cf633]

/-- Every configuration of `jobConfigs630to633` is reducible. -/
theorem reducible_jobConfigs630to633 : ∀ c ∈ jobConfigs630to633, cfreducible c := by
  unfold jobConfigs630to633
  refine reducible_cons ?_ ?_
  · have hlo : 6 ≤ cprsize cf630.prog := by decide
    have hhi : cprsize cf630.prog ≤ 14 := by decide
    have c0 := checkInv_start hlo hhi
    have c1 := checkInv_step hlo hhi c0 seg_cf630_1
    exact cfreducible_of_fin hlo hhi c1 fin_cf630
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf631
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf632
  refine reducible_cons ?_ ?_
  · exact cfreducible_of_check (by decide) (by decide) chk_cf633
  exact reducible_nil

/-- `theConfigs` is the concatenation of the job lists. -/
theorem theConfigs_eq_jobs :
    theConfigs = jobConfigs001to124 ++ jobConfigs125to191 ++ jobConfigs192to215 ++
      jobConfigs216to224 ++ jobConfigs225to232 ++ jobConfigs233to263 ++ jobConfigs264to280 ++
      jobConfigs281to287 ++ jobConfigs288to295 ++ jobConfigs296to302 ++ jobConfigs303to317 ++
      jobConfigs318to372 ++ jobConfigs373to417 ++ jobConfigs418to471 ++ jobConfigs472to493 ++
      jobConfigs494to501 ++ jobConfigs502to510 ++ jobConfigs511to531 ++ jobConfigs532to542 ++
      jobConfigs543to561 ++ jobConfigs562to575 ++ jobConfigs576to612 ++ jobConfigs613to613 ++
      jobConfigs614to629 ++ jobConfigs630to633 := by
  decide +kernel

/-- Every configuration of the job lists is reducible. -/
theorem reducible_all_jobs :
    ∀ c ∈ jobConfigs001to124 ++ jobConfigs125to191 ++ jobConfigs192to215 ++ jobConfigs216to224 ++
        jobConfigs225to232 ++ jobConfigs233to263 ++ jobConfigs264to280 ++ jobConfigs281to287 ++
        jobConfigs288to295 ++ jobConfigs296to302 ++ jobConfigs303to317 ++ jobConfigs318to372 ++
        jobConfigs373to417 ++ jobConfigs418to471 ++ jobConfigs472to493 ++ jobConfigs494to501 ++
        jobConfigs502to510 ++ jobConfigs511to531 ++ jobConfigs532to542 ++ jobConfigs543to561 ++
        jobConfigs562to575 ++ jobConfigs576to612 ++ jobConfigs613to613 ++ jobConfigs614to629 ++
        jobConfigs630to633, cfreducible c := by
  refine reducible_append ?_ reducible_jobConfigs630to633
  refine reducible_append ?_ reducible_jobConfigs614to629
  refine reducible_append ?_ reducible_jobConfigs613to613
  refine reducible_append ?_ reducible_jobConfigs576to612
  refine reducible_append ?_ reducible_jobConfigs562to575
  refine reducible_append ?_ reducible_jobConfigs543to561
  refine reducible_append ?_ reducible_jobConfigs532to542
  refine reducible_append ?_ reducible_jobConfigs511to531
  refine reducible_append ?_ reducible_jobConfigs502to510
  refine reducible_append ?_ reducible_jobConfigs494to501
  refine reducible_append ?_ reducible_jobConfigs472to493
  refine reducible_append ?_ reducible_jobConfigs418to471
  refine reducible_append ?_ reducible_jobConfigs373to417
  refine reducible_append ?_ reducible_jobConfigs318to372
  refine reducible_append ?_ reducible_jobConfigs303to317
  refine reducible_append ?_ reducible_jobConfigs296to302
  refine reducible_append ?_ reducible_jobConfigs288to295
  refine reducible_append ?_ reducible_jobConfigs281to287
  refine reducible_append ?_ reducible_jobConfigs264to280
  refine reducible_append ?_ reducible_jobConfigs233to263
  refine reducible_append ?_ reducible_jobConfigs225to232
  refine reducible_append ?_ reducible_jobConfigs216to224
  refine reducible_append ?_ reducible_jobConfigs192to215
  refine reducible_append ?_ reducible_jobConfigs125to191
  exact reducible_jobConfigs001to124

/-- **The reducibility of the 633 configurations** (Gonthier's `the_reducibility`):
`reducibility`, that is `reducibleInRange 0 theConfigs.length theConfigs`; every
configuration of `theConfigs` is C-reducible. -/
theorem theReducibility : reducibility := by
  refine reducibility_iff.2 ?_
  rw [theConfigs_eq_jobs]
  exact reducible_all_jobs

end MetaMathlibExt.FourColor

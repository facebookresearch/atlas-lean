/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/job*.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Licensed under the CeCILL-B license (https://cecill.info/licences/Licence_CeCILL-B_V1-en.html).
Authors: Georges Gonthier
-/
module

public import MathlibExt.Combinatorics.FourColor.Configurations
public import MathlibExt.Combinatorics.FourColor.Reducibility.Check
meta import MathlibExt.Combinatorics.FourColor.Configurations
meta import MathlibExt.Combinatorics.FourColor.Reducibility.Check

/-!
# Reducibility checks for configurations 1 to 124

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor,
files `job*.v`): the bit-parallel reducibility check succeeds on configurations
1 to 124 of `theConfigs`, one kernel evaluation per declaration. A configuration
whose Kempe closure is long is checked in segments: `seg_cfNNN_i` proves each step
from one checkpoint to the next, and `fin_cfNNN` finishes from the last one.

## Main results

* `chk_cfNNN`: `checkConfig 300 cfNNN = true`, for the configurations checked at once.
* `seg_cfNNN_i`, `fin_cfNNN`: the segmented checks of the other configurations.
-/

set_option Elab.async false

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- The reducibility check succeeds on configuration 1. -/
theorem chk_cf001 : checkConfig 300 cf001 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 2. -/
theorem chk_cf002 : checkConfig 300 cf002 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 3. -/
theorem chk_cf003 : checkConfig 300 cf003 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 4. -/
theorem chk_cf004 : checkConfig 300 cf004 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 5. -/
theorem chk_cf005 : checkConfig 300 cf005 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 6. -/
theorem chk_cf006 : checkConfig 300 cf006 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 7. -/
theorem chk_cf007 : checkConfig 300 cf007 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 8. -/
theorem chk_cf008 : checkConfig 300 cf008 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 9. -/
theorem chk_cf009 : checkConfig 300 cf009 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 10. -/
theorem chk_cf010 : checkConfig 300 cf010 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 11. -/
theorem chk_cf011 : checkConfig 300 cf011 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 12. -/
theorem chk_cf012 : checkConfig 300 cf012 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 13. -/
theorem chk_cf013 : checkConfig 300 cf013 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 14. -/
theorem chk_cf014 : checkConfig 300 cf014 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 15. -/
theorem chk_cf015 : checkConfig 300 cf015 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 16. -/
theorem chk_cf016 : checkConfig 300 cf016 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 17. -/
theorem chk_cf017 : checkConfig 300 cf017 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 18. -/
theorem chk_cf018 : checkConfig 300 cf018 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 19. -/
theorem chk_cf019 : checkConfig 300 cf019 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 20. -/
theorem chk_cf020 : checkConfig 300 cf020 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 21. -/
theorem chk_cf021 : checkConfig 300 cf021 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 22. -/
theorem chk_cf022 : checkConfig 300 cf022 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 23. -/
theorem chk_cf023 : checkConfig 300 cf023 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 24. -/
theorem chk_cf024 : checkConfig 300 cf024 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 25. -/
theorem chk_cf025 : checkConfig 300 cf025 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 26. -/
theorem chk_cf026 : checkConfig 300 cf026 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 27. -/
theorem chk_cf027 : checkConfig 300 cf027 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 28. -/
theorem chk_cf028 : checkConfig 300 cf028 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 29. -/
theorem chk_cf029 : checkConfig 300 cf029 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 30. -/
theorem chk_cf030 : checkConfig 300 cf030 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 31. -/
theorem chk_cf031 : checkConfig 300 cf031 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 32. -/
theorem chk_cf032 : checkConfig 300 cf032 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 33. -/
theorem chk_cf033 : checkConfig 300 cf033 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 34. -/
theorem chk_cf034 : checkConfig 300 cf034 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 35. -/
theorem chk_cf035 : checkConfig 300 cf035 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 36. -/
theorem chk_cf036 : checkConfig 300 cf036 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 37. -/
theorem chk_cf037 : checkConfig 300 cf037 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 38. -/
theorem chk_cf038 : checkConfig 300 cf038 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 39. -/
theorem chk_cf039 : checkConfig 300 cf039 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 40. -/
theorem chk_cf040 : checkConfig 300 cf040 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 41. -/
theorem chk_cf041 : checkConfig 300 cf041 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 42. -/
theorem chk_cf042 : checkConfig 300 cf042 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 43. -/
theorem chk_cf043 : checkConfig 300 cf043 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 44. -/
theorem chk_cf044 : checkConfig 300 cf044 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 45. -/
theorem chk_cf045 : checkConfig 300 cf045 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 46. -/
theorem chk_cf046 : checkConfig 300 cf046 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 47. -/
theorem chk_cf047 : checkConfig 300 cf047 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 48. -/
theorem chk_cf048 : checkConfig 300 cf048 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 49. -/
theorem chk_cf049 : checkConfig 300 cf049 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 50. -/
theorem chk_cf050 : checkConfig 300 cf050 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 51. -/
theorem chk_cf051 : checkConfig 300 cf051 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 52. -/
theorem chk_cf052 : checkConfig 300 cf052 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 53. -/
theorem chk_cf053 : checkConfig 300 cf053 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 54. -/
theorem chk_cf054 : checkConfig 300 cf054 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 55. -/
theorem chk_cf055 : checkConfig 300 cf055 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 56. -/
theorem chk_cf056 : checkConfig 300 cf056 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 57. -/
theorem chk_cf057 : checkConfig 300 cf057 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 58. -/
theorem chk_cf058 : checkConfig 300 cf058 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 59. -/
theorem chk_cf059 : checkConfig 300 cf059 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 60. -/
theorem chk_cf060 : checkConfig 300 cf060 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 61. -/
theorem chk_cf061 : checkConfig 300 cf061 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 62. -/
theorem chk_cf062 : checkConfig 300 cf062 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 63. -/
theorem chk_cf063 : checkConfig 300 cf063 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 64. -/
theorem chk_cf064 : checkConfig 300 cf064 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 65. -/
theorem chk_cf065 : checkConfig 300 cf065 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 66. -/
theorem chk_cf066 : checkConfig 300 cf066 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 67. -/
theorem chk_cf067 : checkConfig 300 cf067 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 68. -/
theorem chk_cf068 : checkConfig 300 cf068 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 69. -/
theorem chk_cf069 : checkConfig 300 cf069 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 70. -/
theorem chk_cf070 : checkConfig 300 cf070 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 71. -/
theorem chk_cf071 : checkConfig 300 cf071 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 72. -/
theorem chk_cf072 : checkConfig 300 cf072 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 73. -/
theorem chk_cf073 : checkConfig 300 cf073 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 74. -/
theorem chk_cf074 : checkConfig 300 cf074 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 75. -/
theorem chk_cf075 : checkConfig 300 cf075 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 76. -/
theorem chk_cf076 : checkConfig 300 cf076 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 77. -/
theorem chk_cf077 : checkConfig 300 cf077 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 78. -/
theorem chk_cf078 : checkConfig 300 cf078 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 79. -/
theorem chk_cf079 : checkConfig 300 cf079 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 80. -/
theorem chk_cf080 : checkConfig 300 cf080 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 81. -/
theorem chk_cf081 : checkConfig 300 cf081 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 82. -/
theorem chk_cf082 : checkConfig 300 cf082 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 83. -/
theorem chk_cf083 : checkConfig 300 cf083 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 84. -/
theorem chk_cf084 : checkConfig 300 cf084 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 85. -/
theorem chk_cf085 : checkConfig 300 cf085 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 86. -/
theorem chk_cf086 : checkConfig 300 cf086 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 87. -/
theorem chk_cf087 : checkConfig 300 cf087 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 88. -/
theorem chk_cf088 : checkConfig 300 cf088 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 89. -/
theorem chk_cf089 : checkConfig 300 cf089 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 90. -/
theorem chk_cf090 : checkConfig 300 cf090 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 91. -/
theorem chk_cf091 : checkConfig 300 cf091 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 92. -/
theorem chk_cf092 : checkConfig 300 cf092 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 93. -/
theorem chk_cf093 : checkConfig 300 cf093 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 94. -/
theorem chk_cf094 : checkConfig 300 cf094 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 95. -/
theorem chk_cf095 : checkConfig 300 cf095 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 96. -/
theorem chk_cf096 : checkConfig 300 cf096 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 97. -/
theorem chk_cf097 : checkConfig 300 cf097 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 98. -/
theorem chk_cf098 : checkConfig 300 cf098 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 99. -/
theorem chk_cf099 : checkConfig 300 cf099 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 100. -/
theorem chk_cf100 : checkConfig 300 cf100 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 101. -/
theorem chk_cf101 : checkConfig 300 cf101 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 102. -/
theorem chk_cf102 : checkConfig 300 cf102 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 103. -/
theorem chk_cf103 : checkConfig 300 cf103 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 104. -/
theorem chk_cf104 : checkConfig 300 cf104 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 105. -/
theorem chk_cf105 : checkConfig 300 cf105 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 106. -/
theorem chk_cf106 : checkConfig 300 cf106 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 107. -/
theorem chk_cf107 : checkConfig 300 cf107 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 108. -/
theorem chk_cf108 : checkConfig 300 cf108 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 109. -/
theorem chk_cf109 : checkConfig 300 cf109 = true := by decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 110: the packed trace
set after 12 rounds from `checkStartSet cf110`. -/
def s_cf110_1 : ℕ := nat_eval% (checkRounds cf110 12 (checkStartSet cf110))

/-- Segment 1 of the reducibility check of configuration 110. -/
theorem seg_cf110_1 : checkRounds cf110 12 (checkStartSet cf110) = s_cf110_1 := by
  decide +kernel

/-- The reducibility check of configuration 110 succeeds from its last checkpoint. -/
theorem fin_cf110 : checkFrom 300 cf110 s_cf110_1 = true := by
  decide +kernel

/-- The reducibility check succeeds on configuration 111. -/
theorem chk_cf111 : checkConfig 300 cf111 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 112. -/
theorem chk_cf112 : checkConfig 300 cf112 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 113. -/
theorem chk_cf113 : checkConfig 300 cf113 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 114. -/
theorem chk_cf114 : checkConfig 300 cf114 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 115. -/
theorem chk_cf115 : checkConfig 300 cf115 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 116. -/
theorem chk_cf116 : checkConfig 300 cf116 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 117. -/
theorem chk_cf117 : checkConfig 300 cf117 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 118. -/
theorem chk_cf118 : checkConfig 300 cf118 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 119. -/
theorem chk_cf119 : checkConfig 300 cf119 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 120. -/
theorem chk_cf120 : checkConfig 300 cf120 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 121. -/
theorem chk_cf121 : checkConfig 300 cf121 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 122. -/
theorem chk_cf122 : checkConfig 300 cf122 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 123. -/
theorem chk_cf123 : checkConfig 300 cf123 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 124. -/
theorem chk_cf124 : checkConfig 300 cf124 = true := by decide +kernel

end MetaMathlibExt.FourColor

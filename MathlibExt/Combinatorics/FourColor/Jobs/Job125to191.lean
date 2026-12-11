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
# Reducibility checks for configurations 125 to 191

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor,
files `job*.v`): the bit-parallel reducibility check succeeds on configurations
125 to 191 of `theConfigs`, one kernel evaluation per declaration. A configuration
whose Kempe closure is long is checked in segments: `seg_cfNNN_i` proves each step
from one checkpoint to the next, and `fin_cfNNN` finishes from the last one.

## Main results

* `chk_cfNNN`: `checkConfig 300 cfNNN = true`, for the configurations checked at once.
* `seg_cfNNN_i`, `fin_cfNNN`: the segmented checks of the other configurations.
-/

set_option Elab.async false

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- The reducibility check succeeds on configuration 125. -/
theorem chk_cf125 : checkConfig 300 cf125 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 126. -/
theorem chk_cf126 : checkConfig 300 cf126 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 127. -/
theorem chk_cf127 : checkConfig 300 cf127 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 128. -/
theorem chk_cf128 : checkConfig 300 cf128 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 129. -/
theorem chk_cf129 : checkConfig 300 cf129 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 130. -/
theorem chk_cf130 : checkConfig 300 cf130 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 131. -/
theorem chk_cf131 : checkConfig 300 cf131 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 132. -/
theorem chk_cf132 : checkConfig 300 cf132 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 133. -/
theorem chk_cf133 : checkConfig 300 cf133 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 134. -/
theorem chk_cf134 : checkConfig 300 cf134 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 135. -/
theorem chk_cf135 : checkConfig 300 cf135 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 136. -/
theorem chk_cf136 : checkConfig 300 cf136 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 137. -/
theorem chk_cf137 : checkConfig 300 cf137 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 138. -/
theorem chk_cf138 : checkConfig 300 cf138 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 139. -/
theorem chk_cf139 : checkConfig 300 cf139 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 140. -/
theorem chk_cf140 : checkConfig 300 cf140 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 141. -/
theorem chk_cf141 : checkConfig 300 cf141 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 142. -/
theorem chk_cf142 : checkConfig 300 cf142 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 143. -/
theorem chk_cf143 : checkConfig 300 cf143 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 144. -/
theorem chk_cf144 : checkConfig 300 cf144 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 145. -/
theorem chk_cf145 : checkConfig 300 cf145 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 146. -/
theorem chk_cf146 : checkConfig 300 cf146 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 147. -/
theorem chk_cf147 : checkConfig 300 cf147 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 148. -/
theorem chk_cf148 : checkConfig 300 cf148 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 149. -/
theorem chk_cf149 : checkConfig 300 cf149 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 150. -/
theorem chk_cf150 : checkConfig 300 cf150 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 151. -/
theorem chk_cf151 : checkConfig 300 cf151 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 152. -/
theorem chk_cf152 : checkConfig 300 cf152 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 153. -/
theorem chk_cf153 : checkConfig 300 cf153 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 154. -/
theorem chk_cf154 : checkConfig 300 cf154 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 155. -/
theorem chk_cf155 : checkConfig 300 cf155 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 156. -/
theorem chk_cf156 : checkConfig 300 cf156 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 157. -/
theorem chk_cf157 : checkConfig 300 cf157 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 158. -/
theorem chk_cf158 : checkConfig 300 cf158 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 159. -/
theorem chk_cf159 : checkConfig 300 cf159 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 160. -/
theorem chk_cf160 : checkConfig 300 cf160 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 161. -/
theorem chk_cf161 : checkConfig 300 cf161 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 162. -/
theorem chk_cf162 : checkConfig 300 cf162 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 163. -/
theorem chk_cf163 : checkConfig 300 cf163 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 164. -/
theorem chk_cf164 : checkConfig 300 cf164 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 165. -/
theorem chk_cf165 : checkConfig 300 cf165 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 166. -/
theorem chk_cf166 : checkConfig 300 cf166 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 167. -/
theorem chk_cf167 : checkConfig 300 cf167 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 168. -/
theorem chk_cf168 : checkConfig 300 cf168 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 169. -/
theorem chk_cf169 : checkConfig 300 cf169 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 170. -/
theorem chk_cf170 : checkConfig 300 cf170 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 171. -/
theorem chk_cf171 : checkConfig 300 cf171 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 172. -/
theorem chk_cf172 : checkConfig 300 cf172 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 173. -/
theorem chk_cf173 : checkConfig 300 cf173 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 174. -/
theorem chk_cf174 : checkConfig 300 cf174 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 175. -/
theorem chk_cf175 : checkConfig 300 cf175 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 176. -/
theorem chk_cf176 : checkConfig 300 cf176 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 177. -/
theorem chk_cf177 : checkConfig 300 cf177 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 178. -/
theorem chk_cf178 : checkConfig 300 cf178 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 179. -/
theorem chk_cf179 : checkConfig 300 cf179 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 180. -/
theorem chk_cf180 : checkConfig 300 cf180 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 181. -/
theorem chk_cf181 : checkConfig 300 cf181 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 182. -/
theorem chk_cf182 : checkConfig 300 cf182 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 183. -/
theorem chk_cf183 : checkConfig 300 cf183 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 184. -/
theorem chk_cf184 : checkConfig 300 cf184 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 185. -/
theorem chk_cf185 : checkConfig 300 cf185 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 186. -/
theorem chk_cf186 : checkConfig 300 cf186 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 187. -/
theorem chk_cf187 : checkConfig 300 cf187 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 188. -/
theorem chk_cf188 : checkConfig 300 cf188 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 189. -/
theorem chk_cf189 : checkConfig 300 cf189 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 190. -/
theorem chk_cf190 : checkConfig 300 cf190 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 191. -/
theorem chk_cf191 : checkConfig 300 cf191 = true := by decide +kernel

end MetaMathlibExt.FourColor

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four-point contrasts with endpoint offsets

A signed contrast cancels four arbitrary endpoint offsets. Only the four entries
actually used by the contrast need error bounds; diagonal entries need not be distances.
-/

@[expose] public section

namespace TreeMetric

/-- For any real pair function `d`, its signed four-point contrast at `a,b,c,e` is
`(d(a,c) + d(b,e) − d(a,b) − d(c,e))/2`. Labels need not be distinct.

Sources: Mossel, Roch and Sly, *Robust estimation of latent tree graphical models*,
§2.2, four-point test (arXiv:1109.4668). -/
noncomputable def quartetContrast {X : Type*} (d : X → X → ℝ) (a b c e : X) : ℝ :=
  (d a c + d b e - d a b - d c e) / 2

/-- Adding `u(i) + u(j)` to each entry of a real pair function leaves the signed
four-point contrast unchanged for any four labels and any real endpoint offsets `u`.

Sources: Mossel, Roch and Sly, *Robust estimation of latent tree graphical models*,
§2.3, the cancellation preceding Proposition 4 (arXiv:1109.4668). -/
theorem quartetContrast_add_offsets {X : Type*} (d : X → X → ℝ) (u : X → ℝ) (a b c e : X) :
    quartetContrast (fun i j => d i j + u i + u j) a b c e = quartetContrast d a b c e := by
  unfold quartetContrast
  ring

/-- If each of the four entries `(a,c), (b,e), (a,b), (c,e)` is within `ε` (strictly)
of its true value plus the two real endpoint offsets, the signed four-point contrast is
within `2ε` (strictly) of its true value. No symmetry or independence is required.

Sources: Mossel, Roch and Sly, *Robust estimation of latent tree graphical models*,
Proposition 4 (arXiv:1109.4668); the arbitrary pair-function formulation is derived here. -/
theorem abs_quartetContrast_sub_lt {X : Type*} (d s : X → X → ℝ) (u : X → ℝ)
    (a b c e : X) {ε : ℝ}
    (hac : |s a c - (d a c + u a + u c)| < ε) (hbe : |s b e - (d b e + u b + u e)| < ε)
    (hab : |s a b - (d a b + u a + u b)| < ε) (hce : |s c e - (d c e + u c + u e)| < ε) :
    |quartetContrast s a b c e - quartetContrast d a b c e| < 2 * ε := by
  obtain ⟨_, _⟩ := abs_lt.mp hac
  obtain ⟨_, _⟩ := abs_lt.mp hbe
  obtain ⟨_, _⟩ := abs_lt.mp hab
  obtain ⟨_, _⟩ := abs_lt.mp hce
  unfold quartetContrast
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- On the additive split `ab|ce`, if the four entries are respectively the path sums
`A+t+C, B+t+E, A+B, C+E`, the signed contrast equals the internal length `t`.
The identity holds for arbitrary real limb and internal lengths.

Sources: Mossel, Roch and Sly, *Robust estimation of latent tree graphical models*,
§§2.2–2.3 (arXiv:1109.4668). -/
theorem quartetContrast_of_split {X : Type*} (d : X → X → ℝ) (a b c e : X) {A B C E t : ℝ}
    (hac : d a c = A + t + C) (hbe : d b e = B + t + E)
    (hab : d a b = A + B) (hce : d c e = C + E) : quartetContrast d a b c e = t := by
  rw [quartetContrast, hac, hbe, hab, hce]
  ring

end TreeMetric

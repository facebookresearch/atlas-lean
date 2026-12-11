/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProjectivePermutationFingerprints
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# Inversion and a forced fourth point

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.5.2, Proposition 3.24, p. 65, prescribes two affine values.
These projective examples check a genuine pole and failure to hit a different fourth target.
-/

open Matrix Equiv OnePoint Finset MathlibExt.Probability.ProjectivePermutationFingerprints
open scoped OnePoint

namespace MathlibExtTest.ProjectivePermutationFingerprints

open scoped Classical in
/-- **A pole, infinity and two fourth targets over five elements.**
Prescribe $(∞,0,1)↦(0,∞,1)$. The interpolating projectivity is inversion. Of 120
projectivities, one also sends $2$ to $3$, and none sends it to $4$, although both targets
are distinct from the first three. The two quadruple masses are $1/120$ and zero.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.5.5, Proposition 3.33, p. 72, is polynomial interpolation.
This small-field projective check computes the reciprocal matrix action at the pole and infinity. -/
public theorem five :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let K := ZMod 5
    let q := (⟨![((0 : K) : OnePoint K), ∞, ((1 : K) : OnePoint K)], fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> simp_all⟩ : Fin 3 ↪ OnePoint K)
    let c (v : K) := (univ.filter fun g : group K ↦ (∀ i, g.val (base K i) = q i) ∧
      g.val ((2 : K) : OnePoint K) = (v : OnePoint K)).card
    Fintype.card (group K) = 120 ∧ c 3 = 1 ∧ c 4 = 0 ∧
      (c 3 : ℚ) / Fintype.card (group K) = 1 / 120 := by
  classical
  intro _ K q c
  let m := GeneralLinearGroup.mkOfDetNeZero (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K)
    (by simp [det_fin_two])
  have hm (i) : m • q i = base K i := by
    fin_cases i
    · change m • ((0 : K) : OnePoint K) = ∞; rw [smul_some_eq_ite]
      change (if 1 * 0 + (0 : K) = 0 then ∞ else _) = _; simp
    · change m • (∞ : OnePoint K) = (0 : K); rw [smul_infty_eq_ite]
      change (if (1 : K) = 0 then ∞ else ((0 / 1 : K) : OnePoint K)) = _; simp
    · change m • ((1 : K) : OnePoint K) = (1 : K); rw [smul_some_eq_ite]
      change (if 1 * 1 + (0 : K) = 0 then ∞ else ((1 / 1 : K) : OnePoint K)) = _; simp
  have h0 : cross (base K) (↑(2 : K)) = ↑(2 : K) :=
    (normalized _ 1 (fun _ ↦ one_smul ..) _).trans (one_smul ..)
  have hx (v : K) (hv : v ≠ 0) : cross q ↑v = ↑(1 / v) := by
    rw [normalized q m hm, smul_some_eq_ite]
    change (if 1 * v + 0 = 0 then ∞ else (((0 * v + 1) / (1 * v + 0) : K) : OnePoint K)) = _
    simp [hv]
  have ht : Fintype.card (group K) = 120 := by simpa [K, ZMod.card] using (triple_law (base K) q).1
  have hc (v : K) (hv : v ≠ 0) : c v = if (2 : K) = 1 / v then 1 else 0 := by
    simpa only [h0, hx v hv, coe_eq_coe] using (quadruple_law (base K) q (↑(2 : K)) (↑v)).1
  have h3 : (2 : K) = 1 / 3 := (eq_div_iff (by decide)).mpr (by decide)
  have h4 : (2 : K) ≠ 1 / 4 := fun h ↦ (by decide : (2 : K) * 4 ≠ 1) ((eq_div_iff (by decide)).mp h)
  have c3 := (hc 3 (by decide)).trans (ite_eq_left h3)
  exact ⟨ht, c3, (hc 4 (by decide)).trans (ite_eq_right h4), by rw [ht, c3]; norm_num⟩

/-- **Every permutation of the four-point projective line over three elements is projective.**
There are 24 projective transformations and 24 permutations; inclusion is injective. In
this small field there is only one unused fourth target after a distinct triple is fixed.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.5.5, Definition 3.31, p. 72, concerns independent function values.
The coincidence with the full permutation group in this example is verified here. -/
public theorem three : Function.Bijective (fun g : group (ZMod 3) ↦ g.val) := by
  classical
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, ?_⟩
  have card := (triple_law (base (ZMod 3)) (base (ZMod 3))).1
  have h : Fintype.card (OnePoint (ZMod 3)) = 4 := by decide +kernel
  rw [card, Fintype.card_perm, h, ZMod.card]; decide

end MathlibExtTest.ProjectivePermutationFingerprints

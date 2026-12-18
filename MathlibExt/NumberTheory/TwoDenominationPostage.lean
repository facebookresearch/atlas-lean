/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The postage stamp problem for two denominations

With denominations $1$ and $r$, replacing $r$ ones by one larger stamp minimizes the number of
stamps. In the quotient-remainder decomposition the first unaffordable amount thus determines
the entire initial range. Its maximum over the second denomination is an integer quadratic maximum.

## References

* A. Tripathi, *The Postage Stamp Problem and Arithmetic in Base r*, author's proof copy,
  14 August 2008, Corollaries 1–2, p. 3. <https://web.iitd.ac.in/~atripath/publications/PSP_base_r.pdf>
-/

namespace MathlibExt.NumberTheory

/-- **Initial two-denomination range.** With $h$ stamps of values $1$ and $r$ available in total,
the initial range ends immediately before the first nonnegative integer not representable using
at most $h$ stamps. Repetitions of a denomination are allowed.

Source: A. Tripathi, *The Postage Stamp Problem and Arithmetic in Base r*, introduction, p. 1,
<https://web.iitd.ac.in/~atripath/publications/PSP_base_r.pdf>. -/
@[expose] public noncomputable def twoStampRange (h r : ℕ) : ℕ :=
  sInf {n : ℕ | ¬ ∃ x y : ℕ, x + y ≤ h ∧ x + r * y = n} - 1

private lemma stamps_iff (n h r : ℕ) (hr : 1 ≤ r) :
    (∃ x y : ℕ, x + y ≤ h ∧ x + r * y = n) ↔ n / r + n % r ≤ h := by
  constructor
  · rintro ⟨x, y, hxy, he⟩
    have hy : y ≤ n / r := (Nat.le_div_iff_mul_le hr).mpr (by nlinarith)
    obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hy
    have hh := Nat.div_add_mod n r
    rw [hz] at hh ⊢
    nlinarith [Nat.mul_le_mul_right z hr]
  · exact fun h ↦ ⟨n % r, n / r, by omega, by rw [add_comm, Nat.div_add_mod]⟩

private lemma range_of_first (h r f : ℕ) (hr : 1 ≤ r)
    (hbad : h < f / r + f % r) (hprev : ∀ n < f, n / r + n % r ≤ h) :
    twoStampRange h r = f - 1 := by
  unfold twoStampRange
  congr 1
  apply le_antisymm (Nat.sInf_le (show ¬ ∃ x y, x + y ≤ h ∧ x + r * y = f from
    fun he ↦ hbad.not_ge ((stamps_iff _ _ _ hr).mp he)))
  apply le_csInf ⟨f, fun he ↦ hbad.not_ge ((stamps_iff _ _ _ hr).mp he)⟩
  intro n hn
  by_contra! H
  exact hn ((stamps_iff _ _ _ hr).mpr (hprev n H))

/-- **Range for a fixed second denomination.** If $r\ge2$, the two-denomination
range equals $h$ for $h\le r-2$ and equals $r(h+3-r)-2$ otherwise.

Source: A. Tripathi, *The Postage Stamp Problem and Arithmetic in Base r*, Corollary 1, p. 3,
<https://web.iitd.ac.in/~atripath/publications/PSP_base_r.pdf>, which states this for $h\ge1$.
The case $h=0$ is derived here. -/
public theorem twoStampRange_eq (h r : ℕ) (hr : 2 ≤ r) :
    twoStampRange h r = if h ≤ r - 2 then h else r * (h + 3 - r) - 2 := by
  split_ifs with H
  · have hs := range_of_first h r (h + 1) (by omega) (by
      simp [Nat.div_eq_of_lt (by omega : h + 1 < r), Nat.mod_eq_of_lt (by omega : h + 1 < r)])
      (fun n hn ↦ by
        simp [Nat.div_eq_of_lt (by omega : n < r), Nat.mod_eq_of_lt (by omega : n < r)]
        omega)
    simpa using hs
  · let q := h + 2 - r
    have hqr : q + r = h + 2 := by dsimp [q]; omega
    let f := r * q + (r - 1)
    have hdiv : f / r = q := by
      dsimp [f]; rw [Nat.mul_add_div (by omega)]
      simp [Nat.div_eq_of_lt (by omega : r - 1 < r)]
    have hmod : f % r = r - 1 := by dsimp [f]; simp [Nat.mod_eq_of_lt (by omega : r - 1 < r)]
    have hfirst := range_of_first h r f (by omega) (by rw [hdiv, hmod]; omega) (by
      intro n hn
      have hz := Nat.div_add_mod n r
      have hl := Nat.mod_lt n (by omega : 0 < r)
      have hq : n / r ≤ q := by rw [← hdiv]; exact Nat.div_le_div_right hn.le
      by_cases e : n / r = q
      · rw [e] at hz ⊢; dsimp [f] at hn; omega
      · omega)
    rw [hfirst]; dsimp [f]; rw [show h + 3 - r = q + 1 by omega, Nat.mul_succ]; omega

private lemma balance (h : ℕ) (hh : 1 ≤ h) :
    let l := (h + 3) / 2
    let u := (h + 4) / 2
    l * u - 2 = (h ^ 2 + 6 * h + 1) / 4 ∧ h + 3 ≤ l * u := by
  dsimp only
  let k := h / 2
  have cases : h = 2 * k ∨ h = 2 * k + 1 := by dsimp [k]; omega
  rcases cases with e | e
  · have hl : (h + 3)/2 = k + 1 := by omega
    have hu : (h + 4)/2 = k + 2 := by omega
    rw [hl, hu]; have H : 1 ≤ k := by omega
    have eq : h ^ 2 + 6 * h + 1 = 4 * (k * k + 3 * k) + 1 := by rw [e]; ring
    rw [eq, show (k + 1) * (k + 2) = k * k + 3 * k + 2 by ring]; constructor <;> omega
  · have hl : (h + 3)/2 = k + 2 := by omega
    have hu : (h + 4)/2 = k + 2 := by omega
    rw [hl, hu]; have eq : h ^ 2 + 6 * h + 1 = 4 * (k * k + 4 * k + 2) := by rw [e]; ring
    rw [eq, show (k + 2) * (k + 2) = k * k + 4 * k + 4 by ring]; constructor <;> omega

private lemma product_bound (h r : ℕ) (hr : r ≤ h + 3) :
    r * (h + 3 - r) ≤ ((h + 3)/2) * ((h + 4)/2) ∧
      (r * (h + 3 - r) = ((h + 3)/2) * ((h + 4)/2) ↔ r = (h + 3)/2 ∨ r = (h + 4)/2) := by
  let l := (h + 3)/2; let u := (h + 4)/2
  change r * (h + 3 - r) ≤ l * u ∧ (r * (h + 3 - r) = l * u ↔ r = l ∨ r = u)
  have hs : l + u = h + 3 := by dsimp [l, u]; omega
  have hu : u ≤ l + 1 := by dsimp [l, u]; omega
  have hl : l ≤ u := by dsimp [l, u]; omega
  have he : h + 3 - r + r = l + u := by omega
  by_cases h₁ : r = l ∨ r = u
  · rcases h₁ with e | e
    · subst r; rw [show h + 3 - l = u by omega]; simp
    · subst r; rw [show h + 3 - u = l by omega, Nat.mul_comm u l]; simp
  · have hc : r < l ∨ u < r := by omega
    have lt : r * (h + 3 - r) < l * u := by
      zify [hr] at *
      rcases hc with H | H
      · nlinarith [mul_pos (show 0 < (l:ℤ) - r by omega) (show 0 < (u:ℤ) - r by omega)]
      · nlinarith [mul_pos (show 0 < (r:ℤ) - l by omega) (show 0 < (r:ℤ) - u by omega)]
    exact ⟨lt.le, iff_of_false lt.ne h₁⟩

/-- **Stöhr's two-denomination optimum.** For $h\ge1$ the largest initial range over second
denominations $r\ge2$ is $\lfloor(h^2+6h+1)/4\rfloor$. Precisely the choices
$r=\lfloor(h+3)/2\rfloor$ and $r=\lfloor(h+4)/2\rfloor$ attain it; these coincide for odd $h$.

Source: A. Tripathi, *The Postage Stamp Problem and Arithmetic in Base r*, Corollary 2 (Stöhr),
p. 3, <https://web.iitd.ac.in/~atripath/publications/PSP_base_r.pdf>. -/
public theorem twoStampRange_greatest (h : ℕ) (hh : 1 ≤ h) :
    IsGreatest {n | ∃ r : ℕ, 2 ≤ r ∧ n = twoStampRange h r} ((h ^ 2 + 6 * h + 1)/4) ∧
    ∀ r : ℕ, 2 ≤ r → (twoStampRange h r = (h ^ 2 + 6 * h + 1)/4 ↔
      r = (h + 3)/2 ∨ r = (h + 4)/2) := by
  obtain ⟨hb, hlarge⟩ := balance h hh
  let l := (h + 3)/2
  have aux (r : ℕ) (hr : 2 ≤ r) : twoStampRange h r ≤ (h ^ 2 + 6 * h + 1)/4 ∧
      (twoStampRange h r = (h ^ 2 + 6 * h + 1)/4 ↔ r = (h + 3)/2 ∨ r = (h + 4)/2) := by
    rw [twoStampRange_eq h r hr, ← hb]
    split_ifs with H
    · exact ⟨by omega, iff_of_false (by omega) (by omega)⟩
    · obtain ⟨hbound, heq⟩ := product_bound h r (by omega)
      exact ⟨by omega, (show _ - 2 = _ - 2 ↔ _ = _ by omega).trans heq⟩
  exact ⟨⟨⟨l, by dsimp [l]; omega, ((aux l (by dsimp [l]; omega)).2.mpr (Or.inl rfl)).symm⟩,
    by rintro _ ⟨r, hr, rfl⟩; exact (aux r hr).1⟩, fun r hr ↦ (aux r hr).2⟩

end MathlibExt.NumberTheory

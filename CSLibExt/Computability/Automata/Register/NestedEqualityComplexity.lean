/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.ElementaryBounds
public import CSLibExt.Computability.Automata.Register.NestedEqualityDeterminization

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed-form split recurrence and singly/doubly exponential bounds for nested equality atoms

Unrolling the split-support recurrence `splitSupportBound` yields an exact polynomial-degree sum in
`m` and `(s + 1) ^ s` rather than an exponential tower of growing height:
`splitSupportBound k m s = s * ∑ j ∈ range k, m ^ (j + 1) * ((s + 1) ^ s) ^ (j * (j + 1) / 2)`.

Combined with the nested-equality container bound `u(N) = N + N²`, this shows that over nested
equality atoms `(Atom₁ × Atom₂, =₁, =)`:
* the synthesized deterministic register count `nestedDetRegisterBound` is **singly exponential**
  (`≤ 2 ^ nestedRegExponent n`) in the combined input parameter `n = q₁ + r₁ + q₂ + r₂ + 1`;
* the per-word nonempty reachable configuration bound `nestedUniversalBoundNum` for universal
  unambiguous register automata is **singly exponential** (`≤ 2 ^ nestedWidthExponent n`);
* the synthesized deterministic control-state count `nestedDetStateBound` is **doubly exponential**
  (`≤ 2 ^ (2 ^ nestedStateExponent n)`).

## Main results

* `splitSupportBound_eq_sum`: exact closed-form summation formula for `splitSupportBound k m s`.
* `nestedDetRegisterBound_le_singlyExp`: singly exponential bound on `nestedDetRegisterBound`.
* `nestedUniversalBoundNum_le_singlyExp`: singly exponential bound on `nestedUniversalBoundNum`.
* `nestedDetStateBound_le_doublyExp`: doubly exponential bound on `nestedDetStateBound`.
* `exists_singlyExp_dra_nestedEq`: quantitative multi-register determinization over
  `(Atom₁ × Atom₂, =₁, =)` with explicit singly exponential register and doubly exponential state
  bounds.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Sections 6 and 9.
-/

@[expose] public section

namespace Cslib.Automata.Register

open Cslib.Nominal Cslib.Language

/-! ### Exact closed-form unrolling of `splitSupportBound` -/

private theorem tri_step (j : ℕ) : (j + 1) + j * (j + 1) / 2 = (j + 1) * (j + 2) / 2 := by
  have heven : 2 ∣ j * (j + 1) := by
    rcases Nat.even_or_odd j with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t * (2 * t + 1), by ring⟩
    · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
  obtain ⟨q, hq⟩ := heven
  have h2 : (j + 1) * (j + 2) = 2 * (j + 1 + q) := by linarith
  rw [hq, h2, Nat.mul_div_right _ (by decide : 0 < 2), Nat.mul_div_right _ (by decide : 0 < 2)]

/-- **Exact closed form of `splitSupportBound`.** For all $k, m, s \in \mathbb{N}$,
$\mathrm{splitSupportBound}(k, m, s) = s \sum_{j=0}^{k-1} m^{j+1} \big((s+1)^s\big)^{j(j+1)/2}$. -/
theorem splitSupportBound_eq_sum (k m s : ℕ) :
    splitSupportBound k m s =
      s * ∑ j ∈ Finset.range k, m ^ (j + 1) * ((s + 1) ^ s) ^ (j * (j + 1) / 2) := by
  induction k generalizing m with
  | zero => simp [splitSupportBound]
  | succ k ih =>
    let c := (s + 1) ^ s
    change m * (s + splitSupportBound k (m * c) s) =
      s * ∑ j ∈ Finset.range (k + 1), m ^ (j + 1) * c ^ (j * (j + 1) / 2)
    rw [ih (m * c), Finset.sum_range_succ']
    simp only [Nat.zero_add, pow_one, Nat.zero_div, pow_zero, mul_one]
    rw [Nat.mul_add, Nat.mul_comm m s, Nat.mul_left_comm m s _, Nat.mul_add s, Nat.add_comm (s * m)]
    congr 1
    rw [Finset.mul_sum]
    refine congrArg (s * ·) (Finset.sum_congr rfl fun j _ => ?_)
    rw [mul_pow, ← mul_assoc, ← mul_assoc, ← pow_succ', mul_assoc (m ^ (j + 2)), ← pow_add,
      tri_step j]

/-! ### Singly exponential register and width bounds, and doubly exponential state bound -/

/-- The polynomial
$\mathrm{nestedRegExponent}(n) = 4n\,\big(n + 2n^2 + 4n \cdot (n \cdot 2n) + n\big)$;
`nestedDetRegisterBound_le_singlyExp` shows that $2^{\mathrm{nestedRegExponent}(n)}$ bounds
`nestedDetRegisterBound` for $n = \mathrm{pairDimension}(q_1, r_1, q_2, r_2)$. -/
def nestedRegExponent (n : ℕ) : ℕ :=
  4 * n * (n + 2 * n * n + 4 * n * (n * (2 * n)) + n)

/-- The polynomial $\mathrm{nestedWidthExponent}(n) = 3 + n + 2n^2 + 2n(2R + 2) + 2R + n$, where
$R = \mathrm{nestedRegExponent}(n)$; `nestedUniversalBoundNum_le_singlyExp` shows that
$2^{\mathrm{nestedWidthExponent}(n_Q + r + 1)}$ bounds `nestedUniversalBoundNum` $n_Q\,r$. -/
def nestedWidthExponent (n : ℕ) : ℕ :=
  let regExp := nestedRegExponent n
  3 + n + 2 * n * n + 2 * n * (2 * regExp + 2) + 2 * regExp + n

/-- The polynomial $\mathrm{nestedStateExponent}(n) = n + 2n^2 + 2n(2R + 2) + 2R + 2(R + 2) + 4$,
where $R = \mathrm{nestedRegExponent}(n)$; `nestedDetStateBound_le_doublyExp` shows that
$2^{2^{\mathrm{nestedStateExponent}(n)}}$ bounds `nestedDetStateBound` for
$n = \mathrm{pairDimension}(q_1, r_1, q_2, r_2)$. -/
def nestedStateExponent (n : ℕ) : ℕ :=
  let regExp := nestedRegExponent n
  n + 2 * n * n + 2 * n * (2 * regExp + 2) + 2 * regExp + 2 * (regExp + 2) + 4

/-- For every $n \in \mathbb{N}$, $\mathrm{nestedRegExponent}(n) = 4n\,(2n + 2n^2 + 8n^3)$. -/
theorem nestedRegExponent_eq (n : ℕ) :
    nestedRegExponent n = 4 * n * (2 * n + 2 * n ^ 2 + 8 * n ^ 3) := by
  dsimp [nestedRegExponent]; ring

/-- For every $n \in \mathbb{N}$, with $R = \mathrm{nestedRegExponent}(n)$,
$\mathrm{nestedWidthExponent}(n) = 3 + 6n + 2n^2 + (4n + 2)R$. -/
theorem nestedWidthExponent_eq (n : ℕ) :
    let R := nestedRegExponent n
    nestedWidthExponent n = 3 + 6 * n + 2 * n ^ 2 + (4 * n + 2) * R := by
  dsimp [nestedWidthExponent]; ring

/-- For every $n \in \mathbb{N}$, with $R = \mathrm{nestedRegExponent}(n)$,
$\mathrm{nestedStateExponent}(n) = 8 + 5n + 2n^2 + (4n + 4)R$. -/
theorem nestedStateExponent_eq (n : ℕ) :
    let R := nestedRegExponent n
    nestedStateExponent n = 8 + 5 * n + 2 * n ^ 2 + (4 * n + 4) * R := by
  dsimp [nestedStateExponent]; ring

private theorem nestedPairOrbit_le (q₁ r₁ q₂ r₂ : ℕ) :
    let n := pairDimension q₁ r₁ q₂ r₂
    nestedPairOrbitBound q₁ r₁ q₂ r₂ + 1 ≤ 2 ^ (n + 2 * n * n) := by
  intro n
  have hq : q₁ + q₂ + 1 ≤ 2 ^ n :=
    (by dsimp [n, pairDimension]; omega : q₁ + q₂ + 1 ≤ n).trans Nat.lt_two_pow_self.le
  have hb : ∀ t, t + 1 ≤ n → (t * t + 1) ^ t ≤ 2 ^ (2 * n * n) := fun t ht => by
    have htt : t * t + 1 ≤ (t + 1) ^ 2 := by nlinarith
    have ht2 : t + 1 ≤ 2 ^ n := ht.trans Nat.lt_two_pow_self.le
    calc (t * t + 1) ^ t ≤ ((t + 1) ^ 2) ^ t := Nat.pow_le_pow_left htt t
      _ = (t + 1) ^ (2 * t) := (pow_mul _ 2 t).symm
      _ ≤ (2 ^ n) ^ (2 * n) := Nat.pow_le_pow_left ht2 (2 * t) |>.trans
          (Nat.pow_le_pow_right (Nat.two_pow_pos n) (by omega))
      _ = 2 ^ (2 * n * n) := by rw [← pow_mul]; ring_nf
  let v := 2 ^ (2 * n * n)
  have h1 := hb r₁ (by dsimp [n, pairDimension]; omega)
  have h2 := hb r₂ (by dsimp [n, pairDimension]; omega)
  change q₁ * (r₁ * r₁ + 1) ^ r₁ + q₂ * (r₂ * r₂ + 1) ^ r₂ + 1 ≤ 2 ^ (n + 2 * n * n)
  calc q₁ * (r₁ * r₁ + 1) ^ r₁ + q₂ * (r₂ * r₂ + 1) ^ r₂ + 1
      ≤ q₁ * v + q₂ * v + v := Nat.add_le_add
          (Nat.add_le_add (Nat.mul_le_mul_left q₁ h1) (Nat.mul_le_mul_left q₂ h2))
          (Nat.one_le_two_pow)
    _ = (q₁ + q₂ + 1) * v := by ring
    _ ≤ 2 ^ n * v := Nat.mul_le_mul_right v hq
    _ = 2 ^ (n + 2 * n * n) := (pow_add 2 n (2 * n * n)).symm

private theorem two_max_succ_le_pow (r₁ r₂ n : ℕ) (h1 : r₁ + 1 ≤ n) (h2 : r₂ + 1 ≤ n) :
    2 * max r₁ r₂ + 1 ≤ 2 ^ n := by
  have hlt : 2 * max r₁ r₂ + 1 ≤ 2 * n := by omega
  have h2n : 2 * n ≤ 2 ^ n := by
    rcases n with _ | _ | m'
    · omega
    · omega
    · calc 2 * (m' + 2) ≤ 2 * 2 ^ (m' + 1) := by
            refine Nat.mul_le_mul_left 2 ?_
            exact Nat.lt_two_pow_self
        _ = 2 ^ (m' + 2) := (pow_succ' 2 (m' + 1)).symm
  exact hlt.trans h2n

/-- **Singly exponential register bound for nested-equality determinization.** For all
$q_1, r_1, q_2, r_2 \in \mathbb{N}$, with $n = q_1 + r_1 + q_2 + r_2 + 1$ (`pairDimension`),
`nestedDetRegisterBound` $q_1\,r_1\,q_2\,r_2 \le 2^{\mathrm{nestedRegExponent}(n)}$. -/
theorem nestedDetRegisterBound_le_singlyExp (q₁ r₁ q₂ r₂ : ℕ) :
    nestedDetRegisterBound q₁ r₁ q₂ r₂ ≤ 2 ^ nestedRegExponent (pairDimension q₁ r₁ q₂ r₂) := by
  let n := pairDimension q₁ r₁ q₂ r₂
  let l := nestedPairOrbitBound q₁ r₁ q₂ r₂
  let d := 2 * max r₁ r₂
  have hn1 : 1 ≤ n := by dsimp [n, pairDimension]; omega
  have hl : l + 1 ≤ 2 ^ (n + 2 * n * n) := nestedPairOrbit_le q₁ r₁ q₂ r₂
  have hd_le : d ≤ 2 * n := by dsimp [d, n, pairDimension]; omega
  have hd : d + 1 ≤ 2 ^ n := two_max_succ_le_pow r₁ r₂ n
    (by dsimp [n, pairDimension]; omega) (by dsimp [n, pairDimension]; omega)
  have hsp := support_le_pow (2 * d) l d (n + 2 * n * n) n hl hd
  have hexp_le : (2 * d) * ((n + 2 * n * n) + (2 * d) * (n * d) + n) ≤ nestedRegExponent n := by
    have h2d : 2 * d ≤ 4 * n := by omega
    calc (2 * d) * ((n + 2 * n * n) + (2 * d) * (n * d) + n)
        ≤ (4 * n) * ((n + 2 * n * n) + (4 * n) * (n * (2 * n)) + n) := by
          gcongr
      _ = nestedRegExponent n := rfl
  have hbound : splitSupportBound (2 * d) l d ≤ 2 ^ nestedRegExponent n :=
    (Nat.le_succ _).trans (hsp.trans (Nat.pow_le_pow_right (by decide) hexp_le))
  exact max_le (Nat.one_le_two_pow) hbound

private theorem container_succ_le_pow {k E : ℕ} (hk : k ≤ 2 ^ E) :
    (k + k * k) + 1 ≤ 2 ^ (2 * E + 2) := by
  calc k + k * k + 1 ≤ 2 ^ E + 2 ^ E * 2 ^ E + 1 :=
        Nat.add_le_add_right (Nat.add_le_add hk (Nat.mul_le_mul hk hk)) 1
    _ ≤ 2 ^ (2 * E) + 2 ^ (2 * E) + 2 ^ (2 * E) := by
        have h1 : 2 ^ E ≤ 2 ^ (2 * E) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 2 ^ E * 2 ^ E = 2 ^ (2 * E) := by rw [← pow_add, two_mul]
        rw [h2]
        exact Nat.add_le_add (Nat.add_le_add_right h1 _) Nat.one_le_two_pow
    _ ≤ 4 * 2 ^ (2 * E) := by omega
    _ = 2 ^ (2 * E + 2) := by rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add, add_comm]

/-- **Singly exponential per-word width bound for universal URAs over nested equality atoms.** For
all $n_Q, r \in \mathbb{N}$, `nestedUniversalBoundNum`
$n_Q\,r \le 2^{\mathrm{nestedWidthExponent}(n_Q + r + 1)}$. -/
theorem nestedUniversalBoundNum_le_singlyExp (nQ r : ℕ) :
    nestedUniversalBoundNum nQ r ≤ 2 ^ nestedWidthExponent (nQ + r + 1) := by
  let n := nQ + r + 1
  have hn_eq : pairDimension nQ r 0 0 = n := rfl
  let l := nQ * (r * r + 1) ^ r
  let d := 2 * r
  let k := splitSupportBound (2 * d) l d
  let E := nestedRegExponent n
  have hl_eq : nestedPairOrbitBound nQ r 0 0 = l := by simp [nestedPairOrbitBound, l]
  have hd_eq : 2 * max r 0 = d := by simp [d]
  have hk : k ≤ 2 ^ E := by
    have h := nestedDetRegisterBound_le_singlyExp nQ r 0 0
    unfold nestedDetRegisterBound at h
    rw [hn_eq, hl_eq, hd_eq] at h
    exact (Nat.le_max_right 1 k).trans h
  have hl : l ≤ 2 ^ (n + 2 * n * n) := by
    have h := nestedPairOrbit_le nQ r 0 0
    rw [hn_eq, hl_eq] at h
    exact (Nat.le_succ l).trans h
  have hd_le : d ≤ 2 * n := by dsimp [d, n]; omega
  have hd1 : d + 1 ≤ 2 ^ n := by
    have h := two_max_succ_le_pow r 0 n (by omega) (by omega)
    simpa [hd_eq] using h
  have hu : (k + k * k) + 1 ≤ 2 ^ (2 * E + 2) := container_succ_le_pow hk
  have hterm1 : l * ((k + k * k) + 1) ^ d ≤ 2 ^ (n + 2 * n * n + 2 * n * (2 * E + 2)) := by
    calc l * ((k + k * k) + 1) ^ d
        ≤ 2 ^ (n + 2 * n * n) * (2 ^ (2 * E + 2)) ^ d :=
          Nat.mul_le_mul hl (Nat.pow_le_pow_left hu d)
      _ ≤ 2 ^ (n + 2 * n * n) * (2 ^ (2 * E + 2)) ^ (2 * n) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.two_pow_pos _) hd_le)
      _ = 2 ^ (n + 2 * n * n + 2 * n * (2 * E + 2)) := by
          rw [← pow_mul, ← pow_add, mul_comm (2 * E + 2) (2 * n)]
  have hterm2 : 2 * k * (d + 1) * k ≤ 2 ^ (1 + 2 * E + n) := by
    calc 2 * k * (d + 1) * k = 2 * (k * k) * (d + 1) := by ring
      _ ≤ 2 ^ 1 * (2 ^ E * 2 ^ E) * 2 ^ n :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hk hk)) hd1
      _ = 2 ^ (1 + 2 * E + n) := by rw [← pow_add, two_mul, ← pow_add, ← pow_add]
  let Mexp := n + 2 * n * n + 2 * n * (2 * E + 2) + 2 * E + n + 1
  have ht1 : l * ((k + k * k) + 1) ^ d ≤ 2 ^ Mexp :=
    hterm1.trans (Nat.pow_le_pow_right (by decide) (by dsimp [Mexp]; omega))
  have ht2 : 2 * k * (d + 1) * k ≤ 2 ^ Mexp :=
    hterm2.trans (Nat.pow_le_pow_right (by decide) (by dsimp [Mexp]; omega))
  change 2 * (l * ((k + k * k) + 1) ^ d + 2 * k * (d + 1) * k) ≤ 2 ^ nestedWidthExponent n
  calc 2 * (l * ((k + k * k) + 1) ^ d + 2 * k * (d + 1) * k)
      ≤ 2 * (2 ^ Mexp + 2 ^ Mexp) := Nat.mul_le_mul_left 2 (Nat.add_le_add ht1 ht2)
    _ = 2 ^ (Mexp + 2) := by ring
    _ = 2 ^ nestedWidthExponent n := by
        congr 1; dsimp [Mexp, nestedWidthExponent, E]; omega

/-- **Doubly exponential control-state bound for nested-equality determinization.** For all
$q_1, r_1, q_2, r_2 \in \mathbb{N}$, with $n = q_1 + r_1 + q_2 + r_2 + 1$ (`pairDimension`),
`nestedDetStateBound` $q_1\,r_1\,q_2\,r_2 \le 2^{2^{\mathrm{nestedStateExponent}(n)}}$. -/
theorem nestedDetStateBound_le_doublyExp (q₁ r₁ q₂ r₂ : ℕ) :
    nestedDetStateBound q₁ r₁ q₂ r₂ ≤
      2 ^ (2 ^ nestedStateExponent (pairDimension q₁ r₁ q₂ r₂)) := by
  let n := pairDimension q₁ r₁ q₂ r₂
  let l := nestedPairOrbitBound q₁ r₁ q₂ r₂
  let d := 2 * max r₁ r₂
  let k := splitSupportBound (2 * d) l d
  let r := nestedDetRegisterBound q₁ r₁ q₂ r₂
  let E := nestedRegExponent n
  have hr : r ≤ 2 ^ E := nestedDetRegisterBound_le_singlyExp q₁ r₁ q₂ r₂
  have hk : k ≤ 2 ^ E := (Nat.le_max_right 1 k).trans hr
  have hl : l ≤ 2 ^ (n + 2 * n * n) := (Nat.le_succ l).trans (nestedPairOrbit_le q₁ r₁ q₂ r₂)
  have hd_le : d ≤ 2 * n := by dsimp [d, n, pairDimension]; omega
  have hu : (k + k * k) + 1 ≤ 2 ^ (2 * E + 2) := container_succ_le_pow hk
  let e1 := n + 2 * n * n + 2 * n * (2 * E + 2)
  have horb_exp : l * ((k + k * k) + 1) ^ d ≤ 2 ^ e1 := by
    calc l * ((k + k * k) + 1) ^ d
        ≤ 2 ^ (n + 2 * n * n) * (2 ^ (2 * E + 2)) ^ (2 * n) :=
          Nat.mul_le_mul hl ((Nat.pow_le_pow_left hu d).trans
            (Nat.pow_le_pow_right (Nat.two_pow_pos _) hd_le))
      _ = 2 ^ e1 := by rw [← pow_mul, ← pow_add, mul_comm (2 * E + 2) (2 * n)]
  have h4r2 : 4 * r * r + 1 ≤ 2 ^ (2 * E + 3) := by
    have hr2 : 4 * r * r ≤ 4 * (2 ^ E * 2 ^ E) := by
      rw [mul_assoc 4 r r]
      exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul hr hr)
    have h1 : 1 ≤ 4 * (2 ^ E * 2 ^ E) := by
      have := Nat.one_le_two_pow (n := E); nlinarith
    calc 4 * r * r + 1 ≤ 4 * (2 ^ E * 2 ^ E) + 4 * (2 ^ E * 2 ^ E) := Nat.add_le_add hr2 h1
      _ = 8 * 2 ^ (2 * E) := by rw [← pow_add, two_mul]; ring
      _ = 2 ^ (2 * E + 3) := by rw [show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_add, add_comm]
  have hcfg : (4 * r * r + 1) ^ (2 * r) ≤ 2 ^ ((2 * r) * (2 * E + 3)) := by
    calc (4 * r * r + 1) ^ (2 * r) ≤ (2 ^ (2 * E + 3)) ^ (2 * r) := Nat.pow_le_pow_left h4r2 _
      _ = 2 ^ ((2 * r) * (2 * E + 3)) := by rw [← pow_mul, mul_comm]
  have he2 : (2 * r) * (2 * E + 3) ≤ 2 ^ (E + 1 + (2 * E + 3)) := by
    have h2r : 2 * r ≤ 2 ^ (E + 1) := by
      calc 2 * r ≤ 2 * 2 ^ E := Nat.mul_le_mul_left 2 hr
        _ = 2 ^ (E + 1) := (pow_succ' 2 E).symm
    have hlin : 2 * E + 3 ≤ 2 ^ (2 * E + 3) := Nat.lt_two_pow_self.le
    calc (2 * r) * (2 * E + 3) ≤ 2 ^ (E + 1) * 2 ^ (2 * E + 3) := Nat.mul_le_mul h2r hlin
      _ = 2 ^ (E + 1 + (2 * E + 3)) := (pow_add 2 _ _).symm
  let Sexp := nestedStateExponent n
  have he1_le : e1 ≤ 2 ^ (Sexp - 1) := by
    have : e1 + 1 ≤ Sexp := by dsimp [e1, Sexp, nestedStateExponent, E]; omega
    exact (by omega : e1 ≤ Sexp - 1).trans Nat.lt_two_pow_self.le
  have he2_le : E + 1 + (2 * E + 3) ≤ Sexp - 1 := by
    dsimp [Sexp, nestedStateExponent, E]; omega
  have hsum_exp : l * ((k + k * k) + 1) ^ d + (2 * r) * (2 * E + 3) ≤ 2 ^ Sexp := by
    have ha : l * ((k + k * k) + 1) ^ d ≤ 2 ^ (Sexp - 1) :=
      horb_exp.trans (Nat.pow_le_pow_right (by decide)
        (by dsimp [e1, Sexp, nestedStateExponent, E]; omega))
    have hb : (2 * r) * (2 * E + 3) ≤ 2 ^ (Sexp - 1) :=
      he2.trans (Nat.pow_le_pow_right (by decide) he2_le)
    have hpos : 1 ≤ Sexp := by dsimp [Sexp, nestedStateExponent]; omega
    calc l * ((k + k * k) + 1) ^ d + (2 * r) * (2 * E + 3)
        ≤ 2 ^ (Sexp - 1) + 2 ^ (Sexp - 1) := Nat.add_le_add ha hb
      _ = 2 * 2 ^ (Sexp - 1) := (two_mul _).symm
      _ = 2 ^ Sexp := by conv_rhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
  change 2 ^ (l * ((k + k * k) + 1) ^ d) * (4 * r * r + 1) ^ (2 * r) ≤ 2 ^ (2 ^ Sexp)
  calc 2 ^ (l * ((k + k * k) + 1) ^ d) * (4 * r * r + 1) ^ (2 * r)
      ≤ 2 ^ (l * ((k + k * k) + 1) ^ d) * 2 ^ ((2 * r) * (2 * E + 3)) :=
        Nat.mul_le_mul_left _ hcfg
    _ = 2 ^ (l * ((k + k * k) + 1) ^ d + (2 * r) * (2 * E + 3)) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (2 ^ Sexp) := Nat.pow_le_pow_right (by decide) hsum_exp

/-- **Determinization over nested equality atoms with singly exponential registers and doubly
exponential states.**
**Determinization over nested equality atoms with singly exponential registers and doubly
exponential states.** Let $\mathrm{Atom}_1$ and $\mathrm{Atom}_2$ be infinite and let $S$, $Q_1$,
$Q_2$ be finite. If register automata $A$ (states $Q_1$, $r_1$ registers) and $B$ (states $Q_2$,
$r_2$ registers) over $(\mathrm{Atom}_1 \times \mathrm{Atom}_2, =_1, =)$ recognize $L$ and its
complement, then, with $N = |Q_1| + r_1 + |Q_2| + r_2 + 1$, some deterministic register automaton
with $r \le 2^{\mathrm{nestedRegExponent}(N)}$ registers and
$n \le 2^{2^{\mathrm{nestedStateExponent}(N)}}$ control states recognizes $L$. -/
theorem exists_singlyExp_dra_nestedEq
    {Atom₁ Atom₂ S Q₁ Q₂ : Type*} [Infinite Atom₁] [Infinite Atom₂] [Finite S]
    [Finite Q₁] [Finite Q₂] {r₁ r₂ : ℕ} {L : Language (S × (Atom₁ × Atom₂))}
    (A : RegisterAutomaton (nestedEqStructure Atom₁ Atom₂) S Q₁ r₁)
    (B : RegisterAutomaton (nestedEqStructure Atom₁ Atom₂) S Q₂ r₂)
    (hAL : A.language = L) (hBL : B.language = Lᶜ) :
    let N := pairDimension (Nat.card Q₁) r₁ (Nat.card Q₂) r₂
    ∃ r ≤ 2 ^ nestedRegExponent N,
      ∃ n ≤ 2 ^ (2 ^ nestedStateExponent N),
        ∃ D : RegisterAutomaton (nestedEqStructure Atom₁ Atom₂) S (Fin n) r,
          D.IsDeterministic ∧ D.language = L := by
  intro N
  obtain ⟨n, hn, D, hDet, hLang⟩ := exists_dra_of_complementary_nras_nestedEq A B hAL hBL
  exact ⟨_, nestedDetRegisterBound_le_singlyExp _ _ _ _,
    n, hn.trans (nestedDetStateBound_le_doublyExp _ _ _ _), D, hDet, hLang⟩

end Cslib.Automata.Register

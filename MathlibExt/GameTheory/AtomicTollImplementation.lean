/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Tolls which implement integer social optima -/

@[expose] public section
namespace MathlibExt.GameTheory.AtomicTollImplementation

/-- **Unpriced total travel time.** With $n$ unit travelers and $k≤n$ on a variable route,
its time per traveler is $ak+b$; the other route always takes time $c$. Tolls are monetary
transfers and are not part of this objective. The polynomial below extends to real loads.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 8.10 and Figure 8.12, p. 168, use two
travelers, upper delay equal to load and lower delay two. The affine objective is defined here. -/
def cost (n a b c k : ℝ) := k * (a * k + b) + (n - k) * c

/-- **Individual stability at a specified toll schedule.** There are $n$ unit travelers; the
variable route has delay $ak+b$ at load $k$ and the other route has constant delay $c$, and
$t$ is the toll schedule on the variable route. A natural load $k$ is stable when $k\le n$,
$ak+b+t(k)\le c$ if $k>0$ (no user of the variable route gains by leaving), and
$c\le a(k+1)+b+t(k+1)$ if $k<n$ (no other traveler gains by joining). The inequalities are
weak, so indifferent travelers stay.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 8.10, p. 168, asks for equilibria without
tolls. The per-load tariff and weak individual stability convention are defined here. -/
def Stable (n k : ℕ) (a b c : ℝ) (t : ℕ → ℝ) := k ≤ n ∧
  (0 < k → a * k + b + t k ≤ c) ∧ (k < n → c ≤ a * ((k : ℝ) + 1) + b + t (k + 1))

/-- **Marginal-delay tolls implement exactly the global optimum.** Let $a≥0$ be the slope of
the variable latency and $b,c$ real constants. With $n$ unit travelers, charging each user
of the variable route $a(k-1)$ when its positive load is $k$ makes a load stable exactly
when it minimizes unpriced total time over all integers from zero through $n$. The value of
the tariff at zero is immaterial. The equivalence retains every optimal tie.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 8.10, p. 168, compares equilibria and an
optimum for an untolled instance. The exact toll implementation for general loads is proved here. -/
theorem implement (n k : ℕ) (a b c : ℝ) (ha : 0 ≤ a) :
    Stable n k a b c (fun j => a * ((j : ℝ) - 1)) ↔
      k ≤ n ∧ ∀ m ≤ n, cost n a b c k ≤ cost n a b c (m : ℕ) := by
  have diff (u v : ℝ) : cost n a b c v - cost n a b c u = (v - u) * (a * (u + v) + b - c) := by
    unfold cost; ring
  constructor
  · rintro ⟨cap, leave, join⟩; refine ⟨cap, ?_⟩; intro m hm
    rcases lt_trichotomy m k with less|rfl|more
    · have le := leave (by omega); have sep : (m : ℝ) + 1 ≤ k := by exact_mod_cast less
      have factor : a * ((k : ℝ) + m) + b - c ≤ 0 := by
        nlinarith [mul_nonneg ha (sub_nonneg.mpr sep)]
      nlinarith only [diff k m, mul_nonneg_of_nonpos_of_nonpos
        (show (m : ℝ) - k ≤ 0 by linarith) factor]
    · exact le_rfl
    · have ge := join (by omega); push_cast at ge
      have sep : (k : ℝ) + 1 ≤ m := by exact_mod_cast more
      have factor : 0 ≤ a * ((k : ℝ) + m) + b - c := by
        nlinarith [mul_nonneg ha (sub_nonneg.mpr sep)]
      nlinarith only [diff k m, mul_nonneg (show 0 ≤ (m : ℝ) - k by linarith) factor]
  · rintro ⟨cap, opt⟩; refine ⟨cap, ?_, ?_⟩
    · intro hk; obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have le := opt j (by omega); unfold cost at le; push_cast at *; nlinarith
    · intro hk; have le := opt (k + 1) hk; unfold cost at le; push_cast at *; nlinarith

/-- **Constant toll interval for an interior target.** Suppose $0<k<n$, the variable route
has slope $a>0$ and offset $b$, and the other delay is $c$. A flat tariff $t$ supports $k$
exactly on $[c-b-a(k+1),c-b-ak]$. It implements $k$ as the only stable load precisely in the
open interval. At either endpoint the target is stable but not uniquely so.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 8.10, p. 168, asks about multiple equilibria
without a toll. The sharp closed and open tariff intervals are proved here. -/
theorem flat_tariff (n k : ℕ) (a b c t : ℝ) (ha : 0 < a) (hk : 0 < k) (kn : k < n) :
    let L := c - b - a * ((k : ℝ) + 1); let U := c - b - a * k
    (Stable n k a b c (fun _ => t) ↔ t ∈ Set.Icc L U) ∧
    ((Stable n k a b c (fun _ => t) ∧ ∀ j, Stable n j a b c (fun _ => t) → j=k) ↔
      t ∈ Set.Ioo L U) := by
  intro L U
  have cond : Stable n k a b c (fun _ => t) ↔ t ∈ Set.Icc L U := by
    dsimp [L, U, Stable, Set.mem_Icc]; constructor
    · rintro ⟨_, x, y⟩; exact ⟨by linarith [y kn], by linarith [x hk]⟩
    · rintro ⟨x, y⟩; exact ⟨kn.le, fun _ => by linarith, fun _ => by linarith⟩
  refine ⟨cond, ?_⟩; constructor
  -- At the lower endpoint `k + 1` is also stable; at the upper endpoint `k - 1` is (this
  -- includes load `n` or `0` when the target is next to the end of the range).
  · rintro ⟨stable, only⟩; obtain ⟨low, high⟩ := cond.1 stable
    constructor
    · apply lt_of_le_of_ne low; intro eq
      have adj : Stable n (k + 1) a b c (fun _ => t) := by
        dsimp [L] at eq; refine ⟨kn, ?_, ?_⟩ <;> intro _ <;> push_cast <;> linarith
      have := only _ adj; omega
    · apply lt_of_le_of_ne high; intro eq
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have adj : Stable n j a b c (fun _ => t) := by
        dsimp [U] at eq; push_cast at eq; refine ⟨by omega, ?_, ?_⟩ <;> intro _ <;> linarith
      have := only _ adj; omega
  · rintro ⟨low, high⟩; refine ⟨cond.2 ⟨low.le, high.le⟩, ?_⟩
    rintro j ⟨cap, leave, enter⟩; rcases lt_trichotomy j k with lt|eq|lt
    · have h := enter (by omega); have d : (j : ℝ) + 1 ≤ k := by exact_mod_cast lt
      dsimp [U] at high; nlinarith [mul_nonneg ha.le (sub_nonneg.mpr d)]
    · exact eq
    · have h := leave (by omega); have d : (k : ℝ) + 1 ≤ j := by exact_mod_cast lt
      dsimp [L] at low; nlinarith [mul_nonneg ha.le (sub_nonneg.mpr d)]

end MathlibExt.GameTheory.AtomicTollImplementation

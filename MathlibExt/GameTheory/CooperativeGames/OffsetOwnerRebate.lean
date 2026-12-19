/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Crediting the unique offsetting member of a purchasing pool -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.OffsetOwnerRebate

/-- **Stability against independent imbalance settlement.** There are $n$ consumers
with unit demand and one producer with offset $B$. Each consumer pays the same fee $a$
and the producer receives a rebate $r$. The tariff is stable when $a≥0$, $r≥0$, and
$ja≤j$ and $ja-r≤|j-B|$ for every $j$ with $0≤j≤n$, the whole pool included: neither
$j$ consumers alone nor the same consumers with the producer are charged more than
they would owe outside ($j$, respectively $|j-B|$).

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 12.2, p. 205, compares group receipts
with group alternatives. The imbalance settlement and fees are specified here. -/
def stable (n : ℕ) (B a r : ℝ) := 0≤a ∧ 0≤r ∧ ∀ j≤n,
  (j : ℝ) * a≤j ∧ (j : ℝ) * a - r≤|(j : ℝ) - B|

/-- **Larger rebates move the binding exit from the lower to the upper neighboring size.**
Suppose $B=k+1/4$, where $k$ is a positive integer and $n>k+1$, and write
$\ell(g)=(1/4+g)/k$ and $h(g)=(3/4+g)/(k+1)$. A tariff $(a,r)$ is stable exactly when
$0≤a≤1$, $0≤r$, $a≤\ell(r)$ and $a≤h(r)$. Fix a rebate cap $0≤g≤B$ and let
$z=\min(\ell(g),h(g))$. Then $\ell(g)≤h(g)$ exactly when $g≤k/2-1/4$, the tariff $(z,g)$
is stable, and every stable tariff with $r≤g$ has net collection $na-r≤nz-g$, with
equality exactly when $(a,r)=(z,g)$. Finally, $nz-g=n-B$ exactly when $g=B$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 12.2, p. 205, supplies the stability
comparison. The rebate and exact secession bounds are derived here. -/
theorem tariffs (k n : ℕ) (size : 0 < k) (room : k + 1 < n) :
    let B : ℝ := k + 1 / 4; let T : ℝ := k / 2 - 1 / 4
    let lo := fun g : ℝ => (1 / 4 + g) / k; let hi := fun g : ℝ => (3 / 4 + g) / (k + 1)
    (∀ a r : ℝ, stable n B a r ↔ 0≤a ∧ 0≤r ∧ a≤1 ∧ a≤lo r ∧ a≤hi r) ∧
      ∀ g ∈ Set.Icc 0 B, let z := min (lo g) (hi g)
        (lo g≤hi g ↔ g≤T) ∧ stable n B z g ∧
        (∀ a r, stable n B a r → r≤g → n * a - r≤n * z - g ∧ (n * a - r=n * z - g ↔ a=z ∧ r=g)) ∧
        (n * z - g=n - B ↔ g=B) := by
  intro B T lo hi
  have kp : 0<(k : ℝ) := by exact_mod_cast size
  have ap : 0<(k : ℝ) + 1 := by linarith
  have nr : (k : ℝ) + 1<n := by exact_mod_cast room
  have cert a r : stable n B a r ↔ 0≤a ∧ 0≤r ∧ a≤1 ∧ a≤lo r ∧ a≤hi r := by
    constructor
    · rintro ⟨nn, rn, all⟩; have one := (all 1 (by omega)).1
      have l := (all k (by omega)).2; have h := (all (k + 1) (by omega)).2
      push_cast at one h; dsimp [B] at l h
      rw [abs_of_nonpos (by linarith)] at l; rw [abs_of_nonneg (by linarith)] at h
      exact ⟨nn, rn, by linarith, (le_div_iff₀ kp).2 (by linarith),
        (le_div_iff₀ ap).2 (by linarith)⟩
    · rintro ⟨nn, rn, atMost, l, h⟩; refine ⟨nn, rn, ?_⟩; intro j _
      have jn := (Nat.cast_nonneg j : (0 : ℝ)≤j)
      refine ⟨by nlinarith only [mul_le_mul_of_nonneg_left atMost jn], ?_⟩
      have lc := (le_div_iff₀ kp).1 l; have hc := (le_div_iff₀ ap).1 h
      by_cases lt : j≤k
      · have v : (j : ℝ)≤k := by exact_mod_cast lt
        dsimp [B]; rw [abs_of_nonpos (by linarith)]
        nlinarith only [lc, v, mul_le_mul_of_nonneg_right v nn]
      · have v : (k : ℝ) + 1≤j := by exact_mod_cast (show k + 1≤j by omega)
        dsimp [B]; rw [abs_of_nonneg (by linarith)]
        nlinarith only [hc, mul_nonneg (sub_nonneg.mpr v) (sub_nonneg.mpr atMost)]
  refine ⟨cert, ?_⟩; intro g hg z; have cap := hg.2; have gn := hg.1
  have changeAt : lo g≤hi g ↔ g≤T := by
    dsimp [lo, hi, T]; rw [div_le_div_iff₀ kp ap]; constructor <;> intro e <;> nlinarith only [e]
  have hn : hi g≤1 := (div_le_one ap).2 (by dsimp [B] at cap; linarith)
  have zn : 0≤z := le_min (div_nonneg (by linarith) kp.le) (div_nonneg (by linarith) ap.le)
  have l := min_le_left (lo g) (hi g); have h := min_le_right (lo g) (hi g)
  have good := (cert z g).2 ⟨zn, gn, h.trans hn, l, h⟩
  have bound (a r : ℝ) (ok : stable n B a r) (rg : r≤g) :
      n * a - r≤n * z - g ∧ (n * a - r=n * z - g → a=z ∧ r=g) := by
    obtain ⟨_, _, _, lc, hc⟩ := (cert a r).1 ok
    have small (v : ℝ) (vp : 0<v) (vn : v<n) (limit : v * (a - z)≤r - g) :
        n * a - r≤n * z - g ∧ (n * a - r=n * z - g → a=z ∧ r=g) := by
      have az : a≤z := by by_contra! bad; nlinarith only [limit, rg, mul_pos vp (sub_pos.mpr bad)]
      have s := mul_nonneg (sub_nonneg.mpr vn.le) (sub_nonneg.mpr az)
      refine ⟨by nlinarith only [limit, s], ?_⟩; intro e
      by_cases same : a=z
      · exact ⟨same, by rw [same] at e; linarith only [e]⟩
      · have strict := mul_pos (sub_pos.mpr vn) (sub_pos.mpr (lt_of_le_of_ne az same))
        exact False.elim (by nlinarith only [e, limit, strict])
    rcases le_total (lo g) (hi g) with a₀|a₁
    · apply small _ kp (by linarith); dsimp only [z]; rw [min_eq_left a₀]
      have eq : lo g * k=1 / 4 + g := div_mul_cancel₀ _ kp.ne'
      nlinarith only [eq, (le_div_iff₀ kp).1 lc]
    · apply small _ ap nr; dsimp only [z]; rw [min_eq_right a₁]
      have eq : hi g * (k + 1)=3 / 4 + g := div_mul_cancel₀ _ ap.ne'
      nlinarith only [eq, (le_div_iff₀ ap).1 hc]
  refine ⟨changeAt, good, ?_, ?_⟩
  · intro a r ok rg; obtain ⟨v, e⟩ := bound a r ok rg; exact ⟨v, e, fun ⟨az, rv⟩ => by rw [az, rv]⟩
  · constructor
    · intro e; have v := (le_div_iff₀ ap).1 h; change z * (k + 1)≤3 / 4 + g at v
      by_contra ne; have lt := lt_of_le_of_ne cap ne
      have below : z<1 := by
        exact lt_of_le_of_lt h ((div_lt_one ap).2 (by dsimp [B] at lt; linarith))
      dsimp [B] at e; nlinarith only [e, v, mul_pos (sub_pos.mpr nr) (sub_pos.mpr below)]
    · intro e; have eq : hi g=1 := (div_eq_iff ap.ne').2 (by rw [e]; dsimp [B]; ring)
      have lOne : 1≤lo g := (le_div_iff₀ kp).2 (by rw [e]; dsimp [B]; linarith)
      dsimp [z]; rw [eq, min_eq_right lOne, e]; ring

end MathlibExt.GameTheory.OffsetOwnerRebate

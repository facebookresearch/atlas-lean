/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import MathlibExt.RingTheory.RamificationInertia.UpperRamificationGroups

/-!
# The largest upper break of a finite abelian `p`-extension

Let `F : ℝ → Subgroup G` be a decreasing family of subgroups of a commutative group `G`. For a
subgroup `H`, `AbelianUpperBreak.upperBreak F H` is `inf {v ≥ 0 | F v ≤ H}`. For the upper
ramification groups `F v = G^v` of a totally ramified finite Galois extension `L / K` with group
`G`, `upperBreak F ⊥` is the largest upper break `v_G = inf {v ≥ 0 | G^v = 1}` of (1.56) in
Fontaine–Ouyang (2022 version), and, since the upper numbering passes to quotients,
`(G / H)^v = G^v H / H` (Fontaine–Ouyang, Proposition 1.73), `(G / H)^v = 1` exactly when
`G^v ≤ H`, so `upperBreak F H` is `v_{G / H}`.

Let `p > 1` be an integer and `e ≥ 0` a real number, and assume Sen's comparison (1.59) of `p`-th
powers with `F`: `s ^ p ∈ F (p v)` for `s ∈ F v` and `0 ≤ v ≤ e / (p - 1)`, and
`(F v) ^ p = F (v + e)` for `v > e / (p - 1)`. Write `G[n]` for the kernel of `s ↦ s ^ n`. Then,
as in Corollary 1.87 of Fontaine–Ouyang:

* if `v_G ≤ p / (p - 1) e`, then `p ^ m v_{G / G[p ^ m]} ≤ v_G` for every `m`;
* if `v_G > p / (p - 1) e`, then `v_G = v_{G / G[p]} + e`.

The proof of the first clause iterates (1.59) as a containment: for `s ∈ F v` with `v ≥ 0`,
`s ^ p ∈ F (min (p v) (v + e))`, by the first case of (1.59) when `v ≤ e / (p - 1)` and by the
second case otherwise, so that the steps where the iteration passes `e / (p - 1)` are covered as
well; the source's proof (pp. 33–34) writes this step as an equality of groups.

## Main results

* `AbelianUpperBreak.upperBreak_bot_eq_upperBreak_ker_of_map`: for `π : G →* Q` and families with
  `F' v = π (F v)`, the largest break of `F'` is `upperBreak F (ker π)`.
* `AbelianUpperBreak.pow_mul_upperBreak_ker_le`: the first clause, for any such family.
* `AbelianUpperBreak.upperBreak_bot_eq_upperBreak_ker_add`: the second clause.
* `AbelianUpperBreak.upperBreak_upperRamificationGroup`: both clauses for the upper ramification
  groups `Ideal.upperRamificationGroup G 𝔪_B` of a finite commutative group acting faithfully on a
  discrete valuation ring `B`, with (1.59) for these groups as a hypothesis.

## Scope

Property (1.59) (Fontaine–Ouyang, Proposition 1.85) is a hypothesis, not proved here. The break
`v_{G / H}` is expressed as `upperBreak F H`, through `G^v ≤ H`;
`AbelianUpperBreak.upperBreak_bot_eq_upperBreak_ker_of_map` shows that this is the largest break
of any family `F'` of subgroups of a quotient `π : G →* Q` with `F' v = π (F v)`, which
Proposition 1.73 (`IsDiscreteValuationRing.map_upperRamificationGroup_eq`) gives for the upper
ramification groups, under the hypotheses of Herbrand's theorem.

## References

* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, 2022 version (preface
  dated May 24, 2022),
  <https://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.1, (1.56), p. 32; Proposition 1.85, (1.59), p. 33; Corollary 1.87, pp. 33–34, with its
  proof.
-/

@[expose] public section

namespace AbelianUpperBreak

section Group

variable {G : Type*} [Group G]

/-- The **upper break of a filtration relative to a subgroup** (Fontaine–Ouyang, 2022 version,
(1.56)). For a family `F : ℝ → Subgroup G` and a subgroup `H`, `upperBreak F H` is the infimum of
the real numbers `v ≥ 0` with `F v ≤ H`; it is `0` when there is none. For the upper ramification
groups, `upperBreak F ⊥` is `v_G` and `upperBreak F H` is `v_{G / H}`. -/
noncomputable def upperBreak (F : ℝ → Subgroup G) (H : Subgroup G) : ℝ :=
  sInf {v : ℝ | 0 ≤ v ∧ F v ≤ H}

/-- The upper break `upperBreak F H` is nonnegative. -/
theorem upperBreak_nonneg (F : ℝ → Subgroup G) (H : Subgroup G) : 0 ≤ upperBreak F H :=
  Real.sInf_nonneg fun _ hv => hv.1

/-- If `v ≥ 0` and `F v ≤ H`, then `upperBreak F H ≤ v`. -/
theorem upperBreak_le_of_le {F : ℝ → Subgroup G} {H : Subgroup G} {v : ℝ} (hv : 0 ≤ v)
    (hF : F v ≤ H) : upperBreak F H ≤ v :=
  csInf_le ⟨0, fun _ hw => hw.1⟩ ⟨hv, hF⟩

/-- For a decreasing family `F` with `F v ≤ H` for some `v ≥ 0`, every `x > upperBreak F H` has
`F x ≤ H`. -/
theorem le_of_upperBreak_lt {F : ℝ → Subgroup G} (hF : Antitone F) {H : Subgroup G}
    (hne : {v : ℝ | 0 ≤ v ∧ F v ≤ H}.Nonempty) {x : ℝ} (hx : upperBreak F H < x) : F x ≤ H := by
  obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt hne hx
  exact (hF hyx.le).trans hy.2

/-- **Breaks of a quotient filtration.** Let `π : G →* Q` be a group homomorphism and let
`F : ℝ → Subgroup G` and `F' : ℝ → Subgroup Q` satisfy `π (F v) = F' v` for every `v`, as the
upper ramification groups of `G` and of a quotient `Q = G / H` do by Fontaine–Ouyang (2022
version), Proposition 1.73 (`IsDiscreteValuationRing.map_upperRamificationGroup_eq`). Then the
largest break of `F'` is the break of `F` relative to `ker π`:
`upperBreak F' ⊥ = upperBreak F (ker π)`, that is `v_{G / H} = upperBreak F H`. -/
theorem upperBreak_bot_eq_upperBreak_ker_of_map {Q : Type*} [Group Q] (π : G →* Q)
    {F : ℝ → Subgroup G} {F' : ℝ → Subgroup Q} (hF' : ∀ v, (F v).map π = F' v) :
    upperBreak F' ⊥ = upperBreak F π.ker := by
  unfold upperBreak
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, ← hF', le_bot_iff, Subgroup.map_eq_bot_iff]

end Group

variable {G : Type*} [CommGroup G]

-- The two cases of (1.59) together: `s ^ p ∈ F (min (p x) (x + e))` for `s ∈ F x`, `x ≥ 0`.
private theorem pow_mem_min {F : ℝ → Subgroup G} (hF : Antitone F) {p : ℕ} {e : ℝ}
    (h59a : ∀ v, 0 ≤ v → v ≤ e / ((p : ℝ) - 1) → ∀ s ∈ F v, s ^ p ∈ F (p * v))
    (h59b : ∀ v, e / ((p : ℝ) - 1) < v → (F v).map (powMonoidHom p) = F (v + e))
    {x : ℝ} (hx : 0 ≤ x) {s : G} (hs : s ∈ F x) : s ^ p ∈ F (min (p * x) (x + e)) := by
  by_cases h : x ≤ e / ((p : ℝ) - 1)
  · exact hF (min_le_left _ _) (h59a x hx h s hs)
  · have hmem : s ^ p ∈ (F x).map (powMonoidHom p) := Subgroup.mem_map.mpr ⟨s, hs, rfl⟩
    rw [h59b x (not_le.mp h)] at hmem
    exact hF (min_le_right _ _) hmem

-- The real inequality behind one step of the proof of the first clause: if
-- `V ≤ p / (p - 1) e`, `V ≥ 0` and `x > V / p ^ (k + 1)`, then `min (p x) (x + e) > V / p ^ k`.
private theorem div_pow_lt_min {p : ℕ} (hp : 1 < p) {e V x : ℝ} (k : ℕ)
    (hV : V ≤ p / ((p : ℝ) - 1) * e) (hV0 : 0 ≤ V) (hx : V / (p : ℝ) ^ (k + 1) < x) :
    V / (p : ℝ) ^ k < min (p * x) (x + e) := by
  set t := V / (p : ℝ) ^ (k + 1) with ht
  have hq1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hqk : (1 : ℝ) ≤ (p : ℝ) ^ k := one_le_pow₀ hq1.le
  have hVt : V = t * ((p : ℝ) ^ k * p) := by
    rw [ht, pow_succ]
    field_simp
  have hVk : V / (p : ℝ) ^ k = t * p := by
    rw [hVt]
    field_simp
  have ht0 : 0 ≤ t := by positivity
  have hpe : V * (p - 1) ≤ p * e := by
    have h1 : (0 : ℝ) < p - 1 := by linarith
    rw [show (p : ℝ) / (p - 1) * e = p * e / (p - 1) by ring, le_div_iff₀ h1] at hV
    exact hV
  rw [hVt] at hpe
  have h3 : t * (p - 1) * (p : ℝ) ^ k ≤ e := by nlinarith
  have h4 : 0 ≤ t * (p - 1) := by nlinarith
  rw [hVk, lt_min_iff]
  constructor <;> nlinarith

variable {F : ℝ → Subgroup G} {p : ℕ} {e : ℝ}

-- Iterating (1.59): if `v_G ≤ p / (p - 1) e`, `x > v_G / p ^ k` and `s ∈ F x`, then
-- `s ^ (p ^ k) = 1`.
private theorem pow_pow_eq_one (hF : Antitone F) (hp : 1 < p)
    (h59a : ∀ v, 0 ≤ v → v ≤ e / ((p : ℝ) - 1) → ∀ s ∈ F v, s ^ p ∈ F (p * v))
    (h59b : ∀ v, e / ((p : ℝ) - 1) < v → (F v).map (powMonoidHom p) = F (v + e))
    (hne : {v : ℝ | 0 ≤ v ∧ F v ≤ ⊥}.Nonempty) (hV : upperBreak F ⊥ ≤ p / ((p : ℝ) - 1) * e) :
    ∀ k : ℕ, ∀ x : ℝ, upperBreak F ⊥ / (p : ℝ) ^ k < x → ∀ s ∈ F x, s ^ p ^ k = 1 := by
  intro k
  induction k with
  | zero =>
    intro x hx s hs
    rw [pow_zero, div_one] at hx
    simpa using le_of_upperBreak_lt hF hne hx hs
  | succ k ih =>
    intro x hx s hs
    have hV0 := upperBreak_nonneg F ⊥
    have hx0 : 0 ≤ x := le_trans (by positivity) hx.le
    rw [pow_succ', pow_mul]
    exact ih _ (div_pow_lt_min hp k hV hV0 hx) _ (pow_mem_min hF h59a h59b hx0 hs)

/-- **First clause of Fontaine–Ouyang (2022 version), Corollary 1.87, for a filtration.** Let `F`
be a decreasing family of subgroups of a commutative group `G` with `F v = 1` for some `v ≥ 0`,
let `p > 1` be an integer and `e` a real number, and assume (1.59): `s ^ p ∈ F (p v)` for
`s ∈ F v` and `0 ≤ v ≤ e / (p - 1)`, and `(F v) ^ p = F (v + e)` for `v > e / (p - 1)`. If
`v_G = upperBreak F ⊥ ≤ p / (p - 1) e`, then `p ^ m v_{G / G[p ^ m]} ≤ v_G` for every `m`, where
`v_{G / G[p ^ m]} = upperBreak F G[p ^ m]` and `G[p ^ m]` is the kernel of `s ↦ s ^ (p ^ m)`. -/
theorem pow_mul_upperBreak_ker_le (hF : Antitone F) (hp : 1 < p)
    (h59a : ∀ v, 0 ≤ v → v ≤ e / ((p : ℝ) - 1) → ∀ s ∈ F v, s ^ p ∈ F (p * v))
    (h59b : ∀ v, e / ((p : ℝ) - 1) < v → (F v).map (powMonoidHom p) = F (v + e))
    (hfin : ∃ v, 0 ≤ v ∧ F v = ⊥) (hV : upperBreak F ⊥ ≤ p / ((p : ℝ) - 1) * e) (m : ℕ) :
    (p : ℝ) ^ m * upperBreak F (powMonoidHom (p ^ m) : G →* G).ker ≤ upperBreak F ⊥ := by
  obtain ⟨v, hv, hFv⟩ := hfin
  have hne : {v : ℝ | 0 ≤ v ∧ F v ≤ ⊥}.Nonempty := ⟨v, hv, hFv.le⟩
  have hpm : (0 : ℝ) < (p : ℝ) ^ m := by
    have : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    positivity
  rw [mul_comm, ← le_div_iff₀ hpm]
  refine le_of_forall_pos_le_add fun ε hε => upperBreak_le_of_le ?_ fun s hs => ?_
  · have := upperBreak_nonneg F ⊥
    positivity
  · rw [MonoidHom.mem_ker, powMonoidHom_apply]
    exact pow_pow_eq_one hF hp h59a h59b hne hV m _ (lt_add_of_pos_right _ hε) s hs

/-- **Second clause of Fontaine–Ouyang (2022 version), Corollary 1.87, for a filtration.** Let `F`
be a decreasing family of subgroups of a commutative group `G` with `F v = 1` for some `v ≥ 0`,
let `p > 1` be an integer and `e ≥ 0` a real number, and assume the second case of (1.59):
`(F v) ^ p = F (v + e)` for `v > e / (p - 1)`. If `v_G = upperBreak F ⊥ > p / (p - 1) e`, then
`v_G = v_{G / G[p]} + e`, where `v_{G / G[p]} = upperBreak F G[p]` and `G[p]` is the kernel of
`s ↦ s ^ p`. -/
theorem upperBreak_bot_eq_upperBreak_ker_add (hF : Antitone F) (hp : 1 < p) (he : 0 ≤ e)
    (h59b : ∀ v, e / ((p : ℝ) - 1) < v → (F v).map (powMonoidHom p) = F (v + e))
    (hfin : ∃ v, 0 ≤ v ∧ F v = ⊥) (hV : p / ((p : ℝ) - 1) * e < upperBreak F ⊥) :
    upperBreak F ⊥ = upperBreak F (powMonoidHom p : G →* G).ker + e := by
  obtain ⟨v, hv, hFv⟩ := hfin
  have hne : {v : ℝ | 0 ≤ v ∧ F v ≤ ⊥}.Nonempty := ⟨v, hv, hFv.le⟩
  have hq1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hsplit : (p : ℝ) / (p - 1) * e = e / (p - 1) + e := by
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have ht : e / ((p : ℝ) - 1) < upperBreak F ⊥ - e := by linarith
  have ht0 : 0 ≤ upperBreak F ⊥ - e := by
    have : 0 ≤ e / ((p : ℝ) - 1) := div_nonneg he (by linarith)
    linarith
  have hle : ∀ ε, 0 < ε → F (upperBreak F ⊥ - e + ε) ≤ (powMonoidHom p : G →* G).ker := by
    intro ε hε s hs
    have hmem : s ^ p ∈ (F (upperBreak F ⊥ - e + ε)).map (powMonoidHom p) :=
      Subgroup.mem_map.mpr ⟨s, hs, rfl⟩
    rw [h59b _ (by linarith)] at hmem
    have h1 := le_of_upperBreak_lt hF hne (x := upperBreak F ⊥ - e + ε + e) (by linarith) hmem
    rw [MonoidHom.mem_ker, powMonoidHom_apply]
    simpa using h1
  have h1 : upperBreak F (powMonoidHom p : G →* G).ker ≤ upperBreak F ⊥ - e :=
    le_of_forall_pos_le_add fun ε hε => upperBreak_le_of_le (by linarith) (hle ε hε)
  refine le_antisymm (le_of_not_gt fun hlt => ?_) (by linarith)
  have hlt' : max (upperBreak F (powMonoidHom p : G →* G).ker) (e / ((p : ℝ) - 1)) <
      upperBreak F ⊥ - e := max_lt (by linarith) ht
  obtain ⟨y, hy1, hy2⟩ := exists_between hlt'
  rw [max_lt_iff] at hy1
  have hneK : {v : ℝ | 0 ≤ v ∧ F v ≤ (powMonoidHom p : G →* G).ker}.Nonempty :=
    ⟨_, by linarith, hle 1 one_pos⟩
  have hFye : F (y + e) ≤ ⊥ := by
    rw [← h59b y hy1.2, Subgroup.map_le_iff_le_comap, MonoidHom.comap_bot]
    exact le_of_upperBreak_lt hF hneK hy1.1
  have hy0 : 0 ≤ y := (upperBreak_nonneg F _).trans hy1.1.le
  have := upperBreak_le_of_le (by linarith : 0 ≤ y + e) hFye
  linarith

open IsLocalRing Ideal in
/-- **The largest upper break of a finite abelian `p`-extension** (Fontaine–Ouyang, 2022 version,
Corollary 1.87), with (1.59) as a hypothesis. Let a finite commutative group `G` act faithfully
by ring automorphisms on a discrete valuation ring `B`, let `G^v = upperRamificationGroup G 𝔪_B v`
be its upper ramification groups, `v_G = upperBreak G^• ⊥ = inf {v ≥ 0 | G^v = 1}` and, for a
subgroup `H`, `v_{G / H} = upperBreak G^• H = inf {v ≥ 0 | G^v ≤ H}` (justified by
`upperBreak_bot_eq_upperBreak_ker_of_map` and Proposition 1.73). Let `p > 1` be an integer
and `e ≥ 0` a real number, and assume (1.59): `(G^v)^p ⊆ G^{p v}` for `0 ≤ v ≤ e / (p - 1)` and
`(G^v)^p = G^{v + e}` for `v > e / (p - 1)`. Then:
1. if `v_G ≤ p / (p - 1) e`, then `p ^ m v_{G / G[p ^ m]} ≤ v_G` for all `m ≥ 1`;
2. if `v_G > p / (p - 1) e`, then `v_G = v_{G / G[p]} + e`,
where `G[n]` is the kernel of `s ↦ s ^ n`. -/
theorem upperBreak_upperRamificationGroup {B : Type*} [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] [MulSemiringAction G B] [FaithfulSMul G B] [Finite G]
    (hp : 1 < p) (he : 0 ≤ e)
    (h59a : ∀ v, 0 ≤ v → v ≤ e / ((p : ℝ) - 1) →
      ∀ s ∈ upperRamificationGroup G (maximalIdeal B) v,
        s ^ p ∈ upperRamificationGroup G (maximalIdeal B) (p * v))
    (h59b : ∀ v, e / ((p : ℝ) - 1) < v →
      (upperRamificationGroup G (maximalIdeal B) v).map (powMonoidHom p) =
        upperRamificationGroup G (maximalIdeal B) (v + e)) :
    (upperBreak (upperRamificationGroup G (maximalIdeal B)) ⊥ ≤ p / ((p : ℝ) - 1) * e →
      ∀ m : ℕ, 1 ≤ m → (p : ℝ) ^ m * upperBreak (upperRamificationGroup G (maximalIdeal B))
          (powMonoidHom (p ^ m) : G →* G).ker ≤
        upperBreak (upperRamificationGroup G (maximalIdeal B)) ⊥) ∧
    (p / ((p : ℝ) - 1) * e < upperBreak (upperRamificationGroup G (maximalIdeal B)) ⊥ →
      upperBreak (upperRamificationGroup G (maximalIdeal B)) ⊥ =
        upperBreak (upperRamificationGroup G (maximalIdeal B))
          (powMonoidHom p : G →* G).ker + e) := by
  have hF := upperRamificationGroup_antitone G (maximalIdeal B)
  obtain ⟨v₀, hv₀⟩ := exists_upperRamificationGroup_eq_bot (G := G) (B := B)
  have hfin : ∃ v, 0 ≤ v ∧ upperRamificationGroup G (maximalIdeal B) v = ⊥ :=
    ⟨max v₀ 0, le_max_right _ _, hv₀ _ (le_max_left _ _)⟩
  exact ⟨fun hV m _ => pow_mul_upperBreak_ker_le hF hp h59a h59b hfin hV m,
    upperBreak_bot_eq_upperBreak_ker_add hF hp he h59b hfin⟩

end AbelianUpperBreak

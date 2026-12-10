/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Dimension.Free
public import MathlibExt.GroupTheory.PolynomialGrowth.KleinerGram
public import MathlibExt.GroupTheory.PolynomialGrowth.KleinerScales

/-!
# Lipschitz harmonic functions on a group of polynomial growth

Let `P` be a finite generating family of a group `G` with polynomial growth. Then the real vector
space `HL(G)` of Lipschitz harmonic functions is finite-dimensional (B. Kleiner, *A new proof of
Gromov's theorem on groups of polynomial growth*, J. Amer. Math. Soc. 23 (2010), 815–829,
§3; see also T. Tao, "A proof of Gromov's theorem", What's new (blog), 2010, and
Y. Shalom and T. Tao, *A finitary version of Gromov's polynomial growth theorem*, Geom. Funct.
Anal. 20 (2010), 1502–1547).

Let `u₁, …, u_D ∈ HL(G)` be linearly independent and let `t(R)` be the norm determinant of the
restriction map from their span to the functions on the ball `B(1, R)`. Along the scales
`R_j = 4 ^ (p + j₀ + j)`, `t(R_j)²` is eventually positive, nondecreasing, and grows at most
like `4 ^ ((d + 2) D j)` because the `uᵢ` grow linearly and the balls polynomially. At every
scale where the growth function has bounded doubling at two fixed ratios, the elliptic estimate
makes `t(R_{j+1})² ≥ 4 ^ (a (D - K')) t(R_j)²` with `a = 4 (d + 2) + 1`, and by the polynomial
growth at least half of the scales are of this kind. Hence `D ≤ 2 K'`, a bound that depends only
on `P`.

## Main results

* `MathlibExt.GroupTheory.PolynomialGrowth.finiteDimensional_lipschitzHarmonic`: `HL(G)` is
  finite-dimensional.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PolynomialGrowth

open Group Finset

variable {G ι : Type*} [Group G]

namespace Kleiner

/-- A function whose differences along the edges of the Cayley graph are at most `L` changes by at
most `L |x|_P` between `1` and `x`. -/
theorem abs_sub_one_le_mul_wordLength (P : Generators G ι) {f : G → ℝ} {L : ℝ}
    (hL : ∀ x s, |f (x * letter P s) - f x| ≤ L) (x : G) :
    |f x - f 1| ≤ L * P.wordLength x := by
  obtain ⟨l, hl, rfl⟩ := P.exists_isGeodesic x
  rw [hl.eq]
  clear hl
  induction l using List.reverseRecOn with
  | nil => simp [Generators.wordProd_nil]
  | append_singleton l s ih =>
    rw [Generators.wordProd_append, wordProd_singleton_eq_letter, List.length_append,
      List.length_singleton, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    calc |f (P.wordProd l * letter P s) - f 1|
        = |(f (P.wordProd l * letter P s) - f (P.wordProd l)) + (f (P.wordProd l) - f 1)| := by
          ring_nf
      _ ≤ |f (P.wordProd l * letter P s) - f (P.wordProd l)| + |f (P.wordProd l) - f 1| :=
          abs_add_le _ _
      _ ≤ L + L * l.length := add_le_add (hL _ s) ih
      _ = L * l.length + L := add_comm _ _

private theorem cancel_mul {d y z X : ℕ} (h : (d + 1) * y ≤ (d + 1) * z + X) : y ≤ z + X := by
  by_contra! h'
  nlinarith

private theorem arith {a D X g J s A γ d : ℕ} (ha : a = 4 * (d + 2) + 1) (hX : D + 1 ≤ 2 * X)
    (h1 : a * X * g ≤ s + D * A + D * (d + 2) * J) (h2 : 4 * J ≤ 8 * g + γ)
    (hJ : 16 * s + 16 * D * A + a * D * γ < J) (hD : 1 ≤ D) : False := by
  have e1 : a * D * (4 * J) ≤ a * D * (8 * g + γ) := Nat.mul_le_mul_left _ h2
  have e2 : a * D * (8 * g) ≤ 16 * (a * X * g) := by
    have : D ≤ 2 * X := by omega
    calc a * D * (8 * g) ≤ a * (2 * X) * (8 * g) := by gcongr
      _ = 16 * (a * X * g) := by ring
  have e3 : J ≤ D * J := Nat.le_mul_of_pos_left J hD
  subst ha
  nlinarith

private theorem mul_le_four_pow {X Y : ℝ} {x y : ℕ} (hX0 : 0 ≤ X) (hX : X ≤ 4 ^ x)
    (hY : Y ≤ 4 ^ y) : X * Y ≤ 4 ^ (x + y) := by
  rw [pow_add]
  calc X * Y ≤ X * 4 ^ y := mul_le_mul_of_nonneg_left hY hX0
    _ ≤ 4 ^ x * 4 ^ y := mul_le_mul_of_nonneg_right hX (by positivity)

/-- **Determinant gain at a good scale.** At a scale `ρ = 4 ^ n`, `R = 4 ^ (p + n)` where the
growth function satisfies `γ(4 ^ (n + 2)) ≤ 4 ^ κ γ(4 ^ n)` and
`γ(4 ^ (n + p + 1)) ≤ 4 ^ κ' γ(4 ^ n)`, and `16 |ι × Bool| 4 ^ (2κ) 4 ^ a ≤ 4 ^ (2p)`, we have
`4 ^ (a (D - 4 ^ κ')) t(R)² ≤ t(4R)²`. -/
private theorem good_step [Fintype ι] (P : Generators G ι) {D : ℕ} (u : Fin D → G → ℝ)
    (hu : ∀ i, IsHarmonic P (u i)) {κ a p κ' : ℕ}
    (hstrong : 16 * (Fintype.card (ι × Bool) : ℝ) * ((4 : ℝ) ^ κ) ^ 2 * 4 ^ a ≤
      ((4 : ℝ) ^ p) ^ 2)
    (hp : 2 ≤ p) (n : ℕ)
    (hb : (P.growth (4 ^ (n + 2)) : ℝ) ≤ 4 ^ κ * P.growth (4 ^ n))
    (hc : (P.growth (4 ^ (n + (p + 1))) : ℝ) ≤ 4 ^ κ' * P.growth (4 ^ n)) :
    (4 : ℝ) ^ (a * (D - 4 ^ κ')) * gramDet P u (4 ^ (p + n)) ^ 2 ≤
      gramDet P u (4 ^ (p + n + 1)) ^ 2 := by
  set ρ : ℕ := 4 ^ n with hρdef
  set R : ℕ := 4 ^ (p + n) with hRdef
  set k : ℝ := (Fintype.card (ι × Bool) : ℝ)
  set K : ℝ := (4 : ℝ) ^ κ
  have hρpos : 0 < ρ := by positivity
  have hRρ : R = 4 ^ p * ρ := pow_add 4 p n
  have h4p : 16 ≤ 4 ^ p := by
    calc 16 = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  have hVpos : ∀ r, (0 : ℝ) < P.growth r := fun r => by exact_mod_cast growth_pos' r
  have hVm : ∀ {r s : ℕ}, r ≤ s → (P.growth r : ℝ) ≤ P.growth s := fun h => by
    exact_mod_cast growth_mono h
  obtain ⟨Z, hZR, hZsep, hZcov⟩ := exists_separated_cover (P := P) ρ R
  have hK : (P.growth (8 * ρ) : ℝ) ≤ K * P.growth ρ := by
    refine (hVm ?_).trans hb
    rw [pow_add, hρdef]
    omega
  have hZcard : Z.card ≤ 4 ^ κ' := by
    have h1 := card_mul_growth_le hZR hZsep
    have h2 : R + ρ ≤ 4 ^ (n + (p + 1)) := by
      rw [hRρ, show n + (p + 1) = (p + 1) + n by ring, pow_add, pow_succ, hρdef]
      nlinarith
    have h3 : (Z.card : ℝ) * P.growth ρ ≤ ((4 ^ κ' : ℕ) : ℝ) * P.growth ρ := by
      calc (Z.card : ℝ) * P.growth ρ ≤ P.growth (R + ρ) := by exact_mod_cast h1
        _ ≤ P.growth (4 ^ (n + (p + 1))) := hVm h2
        _ ≤ _ := by push_cast; exact hc
    exact_mod_cast le_of_mul_le_mul_right h3 (hVpos ρ)
  have hR6 : 6 * ρ ≤ R := by rw [hRρ]; nlinarith
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  have hRsq : ((R : ℕ) : ℝ) ^ 2 = ((4 : ℝ) ^ p) ^ 2 * (ρ : ℝ) ^ 2 := by
    rw [hRρ]; push_cast; ring
  have hρ2 : (0 : ℝ) < (ρ : ℝ) ^ 2 := by positivity
  have h4a : (1 : ℝ) ≤ 4 ^ a := one_le_pow₀ (by norm_num)
  have hcR : 16 * k * K ^ 2 * (ρ : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by
    rw [hRsq]
    have : 16 * k * K ^ 2 ≤ ((4 : ℝ) ^ p) ^ 2 :=
      le_trans (le_mul_of_one_le_right (by positivity) h4a) hstrong
    exact mul_le_mul_of_nonneg_right this hρ2.le
  have main := gramDet_sq_le_of_elliptic u P hu hρpos hR6 hK hZR hZsep hZcov hcR
  rw [show 4 * R = 4 ^ (p + n + 1) by rw [hRdef, pow_succ, mul_comm]] at main
  set c : ℝ := 16 * k * K ^ 2 * (ρ : ℝ) ^ 2 / (R : ℝ) ^ 2 with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hca : 4 ^ a * c ≤ 1 := by
    rw [hcdef, hRsq, mul_div_assoc', div_le_one (by positivity)]
    calc 4 ^ a * (16 * k * K ^ 2 * (ρ : ℝ) ^ 2) = (16 * k * K ^ 2 * 4 ^ a) * (ρ : ℝ) ^ 2 := by
          ring
      _ ≤ ((4 : ℝ) ^ p) ^ 2 * (ρ : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hstrong hρ2.le
  have ht0 := sq_nonneg (gramDet P u (4 ^ (p + n + 1)))
  calc (4 : ℝ) ^ (a * (D - 4 ^ κ')) * gramDet P u R ^ 2
      ≤ (4 : ℝ) ^ (a * (D - 4 ^ κ')) * (c ^ (D - Z.card) * gramDet P u (4 ^ (p + n + 1)) ^ 2) :=
        mul_le_mul_of_nonneg_left main (by positivity)
    _ ≤ (4 : ℝ) ^ (a * (D - Z.card)) * (c ^ (D - Z.card) * gramDet P u (4 ^ (p + n + 1)) ^ 2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
          (Nat.mul_le_mul_left _ (by omega))) (by positivity)
    _ = (4 ^ a * c) ^ (D - Z.card) * gramDet P u (4 ^ (p + n + 1)) ^ 2 := by
        rw [mul_pow, pow_mul]; ring
    _ ≤ 1 * gramDet P u (4 ^ (p + n + 1)) ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) hca) ht0
    _ = _ := one_mul _

/-- **Polynomial bound on the determinants.** If `|uᵢ(x)| ≤ b + L |x|_P` with
`b + L + 1 ≤ 4 ^ β` and `γ(4 ^ r) ≤ 4 ^ (C + (r + 1) d)` for all `r`, then
`t(4 ^ r)² ≤ 4 ^ (D (1 + D + C + d + 2β + (d + 2) r))`. -/
private theorem gramDet_sq_le_four_pow [Finite ι] (P : Generators G ι) {D : ℕ}
    (u : Fin D → G → ℝ) (hD1 : 1 ≤ D) {b L : ℝ} (hb0 : 0 ≤ b) (hL : 0 ≤ L)
    (hgrow : ∀ i x, |u i x| ≤ b + L * P.wordLength x) {C d : ℕ}
    (hgrowth : ∀ r : ℕ, P.growth (4 ^ r) ≤ 4 ^ (C + (r + 1) * d)) {β : ℕ}
    (hβ : b + L + 1 ≤ 4 ^ β) (r : ℕ) :
    gramDet P u (4 ^ r) ^ 2 ≤ 4 ^ (D * (1 + D + C + d + 2 * β + (d + 2) * r)) := by
  have hR1 : (1 : ℝ) ≤ ((4 ^ r : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ 4 (by norm_num)
  set R : ℝ := ((4 ^ r : ℕ) : ℝ) with hR
  have hB : ∀ i, ∀ x ∈ ball P (4 ^ r), |u i x| ≤ b + L * R := fun i x hx =>
    (hgrow i x).trans (by gcongr; rw [hR]; exact_mod_cast mem_ball.1 hx)
  have h := gramDet_sq_le u P hB
  set V : ℝ := (P.growth (4 ^ r) : ℝ) with hV
  have hV1 : (1 : ℝ) ≤ V := by rw [hV]; exact_mod_cast growth_pos' (P := P) (4 ^ r)
  have hB' : b + L * R + 1 ≤ 4 ^ (β + r) := by
    rw [pow_add]
    calc b + L * R + 1 ≤ (b + L + 1) * R := by nlinarith
      _ ≤ 4 ^ β * 4 ^ r := by
        gcongr
        rw [hR]; push_cast; rfl
  have hVb : V ≤ 4 ^ (C + (r + 1) * d) := by rw [hV]; exact_mod_cast hgrowth r
  have hDb : (D : ℝ) ≤ 4 ^ D := by exact_mod_cast (Nat.lt_pow_self (by norm_num)).le
  have hD1' : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hsq : (b + L * R) ^ 2 ≤ (b + L * R + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hsq1 : (1 : ℝ) ≤ (b + L * R + 1) ^ 2 := one_le_pow₀ (by nlinarith)
  have hX : (1 : ℝ) ≤ D * V * (b + L * R + 1) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD1' hV1) hsq1
  have hbase : (D : ℝ) * V * (b + L * R) ^ 2 + 1 ≤
      4 ^ (1 + D + C + d + 2 * β + (d + 2) * r) := by
    calc (D : ℝ) * V * (b + L * R) ^ 2 + 1
        ≤ 4 * (D * V * (b + L * R + 1) ^ 2) := by
          nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ D * V)]
      _ ≤ 4 ^ 1 * (4 ^ D * 4 ^ (C + (r + 1) * d) * (4 ^ (β + r)) ^ 2) := by
          rw [pow_one]
          gcongr
      _ = 4 ^ (1 + D + C + d + 2 * β + (d + 2) * r) := by
          rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
          ring_nf
  calc gramDet P u (4 ^ r) ^ 2 ≤ ((D : ℝ) * V * (b + L * R) ^ 2 + 1) ^ D := h
    _ ≤ (4 ^ (1 + D + C + d + 2 * β + (d + 2) * r)) ^ D :=
        pow_le_pow_left₀ (by positivity) hbase D
    _ = _ := by rw [← pow_mul, mul_comm]

/-- **Most scales are good.** Let `w` be monotone with `1 ≤ w j ≤ 4 ^ (a₀ + d j)`, let `0 < m`,
and let `good j` hold whenever `w (j + 2) ≤ 4 ^ (8 (d + 1)) w j` and
`w (j + m) ≤ 4 ^ (4 m (d + 1)) w j`. Then among `j < J` at least `J / 2 - O(1)` are good:
`4 J ≤ 8 g + (2 a₀ + 4 d + 2 (a₀ + d m))`. -/
private theorem four_mul_le_card_good (w : ℕ → ℝ) (hw1 : ∀ j, 1 ≤ w j) (hmono : Monotone w)
    {a₀ d : ℕ} (hwb : ∀ j, w j ≤ 4 ^ (a₀ + d * j)) {m : ℕ} (hm : 0 < m) (J : ℕ)
    (good : ℕ → Prop) [DecidablePred good]
    (hgood : ∀ j, ¬ ((4 : ℝ) ^ (8 * (d + 1)) * w j < w (j + 2)) →
      ¬ ((4 : ℝ) ^ (4 * m * (d + 1)) * w j < w (j + m)) → good j) :
    4 * J ≤ 8 * ((range J).filter good).card + (2 * a₀ + 4 * d + 2 * (a₀ + d * m)) := by
  classical
  set g := ((range J).filter good).card
  set nb := ((range J).filter fun j => (4 : ℝ) ^ (8 * (d + 1)) * w j < w (j + 2)).card
  set nc := ((range J).filter fun j => (4 : ℝ) ^ (4 * m * (d + 1)) * w j < w (j + m)).card
  have hcover : J ≤ g + nb + nc := by
    calc J = (range J).card := (card_range J).symm
      _ ≤ ((range J).filter good ∪
          (range J).filter (fun j => (4 : ℝ) ^ (8 * (d + 1)) * w j < w (j + 2)) ∪
          (range J).filter (fun j => (4 : ℝ) ^ (4 * m * (d + 1)) * w j < w (j + m))).card := by
        refine card_le_card fun j hj => ?_
        simp only [mem_union, mem_filter]
        by_cases h1 : (4 : ℝ) ^ (8 * (d + 1)) * w j < w (j + 2)
        · exact Or.inl (Or.inr ⟨hj, h1⟩)
        by_cases h2 : (4 : ℝ) ^ (4 * m * (d + 1)) * w j < w (j + m)
        · exact Or.inr ⟨hj, h2⟩
        exact Or.inl (Or.inl ⟨hj, hgood j h1 h2⟩)
      _ ≤ _ := (card_union_le _ _).trans (by gcongr; exact card_union_le _ _)
  have hnb := mul_card_filter_le w hw1 hmono hwb (8 * (d + 1)) 2 J
  have hnc := mul_card_filter_le w hw1 hmono hwb (4 * m * (d + 1)) m J
  have hnb' : 8 * nb ≤ 2 * J + (2 * a₀ + 4 * d) := by
    apply cancel_mul (d := d)
    nlinarith
  have hnc' : 4 * nc ≤ J + (a₀ + d * m) := by
    apply cancel_mul (d := d)
    have : m * (4 * (d + 1) * nc) ≤ m * (a₀ + d * (J + m)) := by linarith
    have := Nat.le_of_mul_le_mul_left this hm
    nlinarith
  omega

/-- Iterating a gain `X` at the good scales and monotonicity at the others:
`X ^ g * t 0 ≤ t J`, where `g` counts the good `j < J`. -/
private theorem pow_card_mul_le {t : ℕ → ℝ} {X : ℝ} (hX : 0 ≤ X)
    (hmono : ∀ j, t j ≤ t (j + 1)) (good : ℕ → Prop) [DecidablePred good]
    (hgood : ∀ j, good j → X * t j ≤ t (j + 1)) (J : ℕ) :
    X ^ ((range J).filter good).card * t 0 ≤ t J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [range_add_one, filter_insert]
    split_ifs with hg
    · rw [card_insert_of_notMem (by simp), pow_succ]
      calc X ^ ((range J).filter good).card * X * t 0
          = X * (X ^ ((range J).filter good).card * t 0) := by ring
        _ ≤ X * t J := mul_le_mul_of_nonneg_left ih hX
        _ ≤ t (J + 1) := hgood J hg
    · exact ih.trans (hmono J)

/-- **Few independent Lipschitz harmonic functions.** If a finite generating family `P` of `G` has
polynomial growth, there is `D₀` such that every linearly independent family `u₁, …, u_D` of
Lipschitz harmonic functions satisfies `D ≤ D₀`. -/
theorem exists_card_le [Fintype ι] (P : Generators G ι) (hP : P.HasPolynomialGrowth) :
    ∃ D₀ : ℕ, ∀ (D : ℕ) (u : Fin D → G → ℝ), (∀ i, u i ∈ lipschitzHarmonic P) →
      LinearIndependent ℝ u → D ≤ D₀ := by
  classical
  obtain ⟨-, C, d, hC⟩ := hP
  obtain ⟨k, hk⟩ : ∃ k, k = Fintype.card (ι × Bool) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 8 * (d + 1) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 4 * (d + 2) + 1 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = 2 + k + 2 * κ + a := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = p + 1 := ⟨_, rfl⟩
  obtain ⟨κ', hκ'⟩ : ∃ κ', κ' = 4 * m * (d + 1) := ⟨_, rfl⟩
  refine ⟨2 * 4 ^ κ', fun D u hu hli => ?_⟩
  by_contra! hD
  have hD1 : 1 ≤ D := by omega
  -- The constants of the elliptic estimate.
  have hstrong : 16 * (Fintype.card (ι × Bool) : ℝ) * ((4 : ℝ) ^ κ) ^ 2 * 4 ^ a ≤
      ((4 : ℝ) ^ p) ^ 2 := by
    have hk' : (k : ℝ) ≤ 4 ^ k := by exact_mod_cast (Nat.lt_pow_self (by norm_num)).le
    have h1 : (1 : ℝ) ≤ 4 ^ p := one_le_pow₀ (by norm_num)
    rw [← hk]
    calc 16 * (k : ℝ) * ((4 : ℝ) ^ κ) ^ 2 * 4 ^ a
        ≤ 4 ^ 2 * 4 ^ k * ((4 : ℝ) ^ κ) ^ 2 * 4 ^ a := by gcongr; norm_num
      _ = 4 ^ p := by rw [hp]; ring
      _ ≤ (4 ^ p) ^ 2 := by nlinarith
  -- Lipschitz bounds for the `uᵢ`.
  have harm : ∀ i, IsHarmonic P (u i) := fun i => (hu i).1
  choose L hL using fun i => (hu i).2
  obtain ⟨Lt, hLtdef⟩ : ∃ Lt, Lt = ∑ i, |L i| := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b, b = ∑ i, |u i 1| := ⟨_, rfl⟩
  have hLt : 0 ≤ Lt := hLtdef ▸ sum_nonneg fun _ _ => abs_nonneg _
  have hb0 : 0 ≤ b := hbdef ▸ sum_nonneg fun _ _ => abs_nonneg _
  have hgrow : ∀ i x, |u i x| ≤ b + Lt * P.wordLength x := by
    intro i x
    have hLi : L i ≤ Lt := hLtdef ▸ (le_abs_self _).trans
      (single_le_sum (f := fun i => |L i|) (fun _ _ => abs_nonneg _) (mem_univ i))
    have h1 := abs_sub_one_le_mul_wordLength P (f := u i) (L := Lt)
      (fun x s => (hL i x s).trans hLi) x
    have h2 : |u i 1| ≤ b := hbdef ▸
      single_le_sum (f := fun i => |u i 1|) (fun _ _ => abs_nonneg _) (mem_univ i)
    calc |u i x| = |(u i x - u i 1) + u i 1| := by ring_nf
      _ ≤ |u i x - u i 1| + |u i 1| := abs_add_le _ _
      _ ≤ Lt * P.wordLength x + b := add_le_add h1 h2
      _ = _ := add_comm _ _
  have hgrowth : ∀ r : ℕ, P.growth (4 ^ r) ≤ 4 ^ (C + (r + 1) * d) := fun r => by
    calc P.growth (4 ^ r) ≤ C * (4 ^ r + 1) ^ d := hC _
      _ ≤ 4 ^ C * (4 ^ (r + 1)) ^ d := by
        gcongr
        · exact (Nat.lt_pow_self (by norm_num)).le
        · rw [pow_succ]; have := Nat.one_le_pow r 4 (by norm_num); omega
      _ = 4 ^ (C + (r + 1) * d) := by rw [← pow_mul, ← pow_add]
  -- The determinants along the scales `4 ^ (p + j₀ + j)`.
  obtain ⟨j₀, hR₀⟩ := exists_gramDet_pos u P hli
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, t = fun j => gramDet P u (4 ^ (p + (j₀ + j))) ^ 2 :=
    ⟨_, rfl⟩
  have ht0 : 0 < t 0 := by
    have h : j₀ ≤ 4 ^ (p + (j₀ + 0)) :=
      (Nat.lt_pow_self (by norm_num)).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [ht]
    exact pow_pos (hR₀.trans_le (gramDet_mono u P h)) 2
  have htmono : ∀ j, t j ≤ t (j + 1) := fun j => by
    rw [ht]
    exact pow_le_pow_left₀ (gramDet_nonneg u P _)
      (gramDet_mono u P (Nat.pow_le_pow_right (by norm_num) (by omega))) 2
  -- The growth function along the scales `4 ^ (j₀ + j)`.
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, w = fun j => (P.growth (4 ^ (j₀ + j)) : ℝ) := ⟨_, rfl⟩
  have hw1 : ∀ j, 1 ≤ w j := fun j => by
    simp only [hw]; exact_mod_cast growth_pos' (P := P) _
  have hwmono : Monotone w := fun i j hij => by
    simp only [hw]
    exact_mod_cast growth_mono (P := P) (Nat.pow_le_pow_right (by norm_num : 0 < 4) (by omega))
  have hwb : ∀ j, w j ≤ 4 ^ (C + (j₀ + 1) * d + d * j) := fun j => by
    have := hgrowth (j₀ + j)
    rw [show C + (j₀ + j + 1) * d = C + (j₀ + 1) * d + d * j by ring] at this
    simp only [hw]
    exact_mod_cast this
  -- Good scales gain a fixed factor.
  let good : ℕ → Prop := fun j =>
    ¬ ((4 : ℝ) ^ κ * w j < w (j + 2)) ∧ ¬ ((4 : ℝ) ^ κ' * w j < w (j + m))
  have hgood : ∀ j, good j → (4 : ℝ) ^ (a * (D - 4 ^ κ')) * t j ≤ t (j + 1) := by
    rintro j ⟨h1, h2⟩
    push Not at h1 h2
    have := good_step P u harm hstrong (by omega) (j₀ + j)
      (by simpa only [hw, add_assoc] using h1) (by simpa only [hw, add_assoc, hm] using h2)
    simpa only [ht, add_assoc] using this
  -- Polynomial upper bound on the determinants.
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, b + Lt + 1 ≤ 4 ^ β :=
    (pow_unbounded_of_one_lt (b + Lt + 1) (by norm_num : (1 : ℝ) < 4)).imp fun _ h => h.le
  obtain ⟨A₀, hA₀⟩ : ∃ A₀, A₀ = 1 + D + C + d + 2 * β + (d + 2) * (p + j₀) := ⟨_, rfl⟩
  have hup : ∀ J, t J ≤ 4 ^ (D * (A₀ + (d + 2) * J)) := fun J => by
    have := gramDet_sq_le_four_pow P u hD1 hb0 hLt hgrow hgrowth hβ (p + (j₀ + J))
    rw [ht]
    convert this using 3
    rw [hA₀]; ring
  -- The final count.
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt (1 / t 0) (by norm_num : (1 : ℝ) < 4)
  have hs' : 1 ≤ 4 ^ s * t 0 := by
    rw [div_lt_iff₀ ht0] at hs
    linarith
  obtain ⟨γ₀, hγ₀⟩ : ∃ γ₀, γ₀ = 2 * (C + (j₀ + 1) * d) + 4 * d +
      2 * (C + (j₀ + 1) * d + d * m) := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = 16 * s + 16 * D * A₀ + a * D * γ₀ + 1 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = ((range J).filter good).card := ⟨_, rfl⟩
  have h1 : a * (D - 4 ^ κ') * g ≤ s + D * A₀ + D * (d + 2) * J := by
    have hind := pow_card_mul_le (by positivity) htmono good hgood J
    rw [← pow_mul, ← hg] at hind
    have hle := hind.trans (hup J)
    have : (4 : ℝ) ^ (a * (D - 4 ^ κ') * g) ≤ 4 ^ (s + D * (A₀ + (d + 2) * J)) := by
      calc (4 : ℝ) ^ (a * (D - 4 ^ κ') * g) ≤ 4 ^ (a * (D - 4 ^ κ') * g) * (4 ^ s * t 0) :=
            le_mul_of_one_le_right (by positivity) hs'
        _ = 4 ^ s * (4 ^ (a * (D - 4 ^ κ') * g) * t 0) := by ring
        _ ≤ 4 ^ s * 4 ^ (D * (A₀ + (d + 2) * J)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = _ := (pow_add _ _ _).symm
    have := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 4)).1 this
    linarith [show D * (A₀ + (d + 2) * J) = D * A₀ + D * (d + 2) * J by ring]
  have h2 : 4 * J ≤ 8 * g + γ₀ := by
    rw [hg, hγ₀]
    refine four_mul_le_card_good w hw1 hwmono hwb (by omega) J good fun j h1 h2 => ?_
    exact ⟨hκ ▸ h1, hκ' ▸ h2⟩
  have hX : D + 1 ≤ 2 * (D - 4 ^ κ') := by omega
  exact arith ha hX h1 h2 (by omega) hD1

end Kleiner

open Kleiner in
/-- **Kleiner's theorem.** If a finite generating family `P` of a group `G` has polynomial growth,
then the real vector space of Lipschitz harmonic functions for `P` is finite-dimensional. -/
theorem finiteDimensional_lipschitzHarmonic {G ι : Type*} [Group G] [Fintype ι]
    (P : Group.Generators G ι) (hP : P.HasPolynomialGrowth) :
    FiniteDimensional ℝ (lipschitzHarmonic P) := by
  obtain ⟨D₀, hD₀⟩ := exists_card_le P hP
  have hrank : Module.rank ℝ (lipschitzHarmonic P) ≤ D₀ := by
    refine rank_le fun s hs => ?_
    let e := s.equivFin.symm
    refine hD₀ s.card (fun i => ((e i : lipschitzHarmonic P) : G → ℝ))
      (fun i => (e i : lipschitzHarmonic P).2) ?_
    exact (hs.comp e e.injective).map' (lipschitzHarmonic P).subtype (Submodule.ker_subtype _)
  exact Module.rank_lt_aleph0_iff.1 (hrank.trans_lt (Cardinal.natCast_lt_aleph0))

end MathlibExt.GroupTheory.PolynomialGrowth

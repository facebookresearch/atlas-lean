/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Real.GoldenRatio
public import MathlibExt.NumberTheory.GeneralizedHofstadterOrder
import Mathlib.NumberTheory.Rayleigh
import Mathlib.Tactic.LinearCombination

/-!
# Hofstadter's G-sequence and the golden ratio

Let `φ` be the golden ratio. Hofstadter's G-sequence `G = hofstadterF 2`, given by `G(0) = 0` and
`G(n) = n - G(G(n - 1))` for `n ≥ 1`, has the closed form `G(n) = ⌊(n + 1)/φ⌋`. It follows that
for all natural numbers `k` and `N`, `⌊kφ⌋ ≤ N` holds exactly when `k ≤ G(N)`: the positive
integers `k` with `⌊kφ⌋ ≤ N` are `1, …, G(N)`, so `G(N)` counts the lower Wythoff numbers `⌊kφ⌋`,
`k ≥ 1`, that are at most `N`.

## Main results

* `hofstadterF_two_eq_floor`: `G(n) = ⌊(n + 1)/φ⌋` for every natural number `n`.
* `floor_mul_goldenRatio_le_iff`: `⌊kφ⌋ ≤ N ↔ k ≤ G(N)` for all natural numbers `k` and `N`.

## Implementation notes

For an irrational `r > 0`, `⌊kr⌋ ≤ N` holds exactly when `k ≤ ⌊(N + 1)/r⌋`. Applied to `r = φ`
and `r = φ²`, this makes `L(N) = ⌊(N + 1)/φ⌋` and `U(N) = ⌊(N + 1)/φ²⌋` the counts of the lower
and upper Wythoff numbers up to `N`. Since `1/φ + 1/φ² = 1`, `L(N) + U(N) = N`.

The lemma `floor_floor_mul_goldenRatio_mul_goldenRatio` gives, for `m ≥ 1` and `q = ⌊mφ⌋`, the
identities `⌊qφ⌋ + 1 = ⌊mφ²⌋` and `⌊(q + 1)φ⌋ = ⌊mφ²⌋ + 1`. The first gives `U(n) = L(L(n - 1))`
for `n ≥ 1`, so `L` satisfies the recursion of `G`, and strong induction gives `G = L`. The lemma
is public, since `MathlibExt.Combinatorics.WythoffTerminalKomakHofstadter` uses it too, but has
no docstring: its first identity is the case `V = A` of Dekking's composition rule for
generalized Beatty sequences (2024, Lemma 3; see the References).

Four more public lemmas, about the lower and upper Wythoff sequences, have no docstrings either:
each is elementary or, for the last, a case of Mathlib's Rayleigh theorem. The modules
`MathlibExt.Combinatorics.WythoffTerminalKomakHofstadter` and
`MathlibExt.Combinatorics.WythoffTerminalKomakPPositions` use them. They are
`le_floor_mul_goldenRatio` (`k ≤ ⌊kφ⌋`), `strictMono_floor_mul_goldenRatio` (`k ↦ ⌊kφ⌋` is
strictly increasing), `floor_mul_goldenRatio_sq` (`⌊nφ²⌋ = ⌊nφ⌋ + n`) and
`xor_exists_floor_mul_goldenRatio`: every natural number `v ≥ 1` is `⌊kφ⌋` for some `k ≥ 1` or
`⌊kφ²⌋` for some `k ≥ 1`, but not both, by Mathlib's `Irrational.beattySeq_symmDiff_beattySeq_pos`.

## References

* F. M. Dekking, *On Hofstadter's G-Sequence*, Journal of Integer Sequences 26 (2023),
  Article 23.9.2: Equation (1), the closed form, which it credits to the two articles below,
  and Proposition 4 with Equation (2), which give the first identity of
  `floor_floor_mul_goldenRatio_mul_goldenRatio`.
* F. M. Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24 (2024), Article A24,
  Lemma 3, whose case `V = A` is the same identity.
* D. Gault and M. Clint, "Curiouser and curiouser" said Alice. Further reflections on an
  interesting recursive function, International Journal of Computer Mathematics 26 (1988),
  pp. 35–43.
* V. Granville and J.-P. Rasson, *A strange recursive relation*, Journal of Number Theory 30
  (1988), pp. 238–241.
-/

open scoped goldenRatio symmDiff

namespace MetaMathlibExt

-- For an irrational `r > 0`, `⌊kr⌋ ≤ N` holds exactly when `k ≤ ⌊(N + 1)/r⌋`.
private theorem floor_mul_le_iff_of_irrational {r : ℝ} (hr : 0 < r) (hirr : Irrational r)
    (k N : ℕ) : ⌊(k : ℝ) * r⌋₊ ≤ N ↔ k ≤ ⌊((N : ℝ) + 1) / r⌋₊ := by
  have hkr : (0 : ℝ) ≤ k * r := by positivity
  have hd : (0 : ℝ) ≤ ((N : ℝ) + 1) / r := by positivity
  rw [Nat.le_floor_iff hd, le_div_iff₀ hr, ← Nat.lt_add_one_iff, Nat.floor_lt hkr,
    Nat.cast_add_one]
  refine ⟨le_of_lt, fun h => lt_of_le_of_ne h ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.cast_zero, zero_mul]
    positivity
  · exact_mod_cast (hirr.natCast_mul hk.ne').ne_nat (N + 1)

-- Since `1/φ + 1/φ² = 1` and both `(N + 1)/φ` and `(N + 1)/φ²` are irrational, their floors add
-- up to `N`.
private theorem floor_div_goldenRatio_add_floor_div_sq (N : ℕ) :
    ⌊((N : ℝ) + 1) / φ⌋₊ + ⌊((N : ℝ) + 1) / φ ^ 2⌋₊ = N := by
  have hφ : 0 < φ := Real.goldenRatio_pos
  have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  set x := ((N : ℝ) + 1) / φ with hx
  set y := ((N : ℝ) + 1) / φ ^ 2 with hy
  have hsum : x + y = N + 1 := by
    rw [hx, hy, div_add_div _ _ hφ.ne' (by positivity), div_eq_iff (by positivity)]
    linear_combination (-((N : ℝ) + 1) * φ) * hsq
  have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
  have hxirr : Irrational x := by
    rw [hx, ← hcast]
    exact Real.goldenRatio_irrational.natCast_div N.succ_ne_zero
  have hyirr : Irrational y := by
    have h2 : Irrational (φ ^ 2) := by
      rw [hsq]
      exact_mod_cast Real.goldenRatio_irrational.add_natCast 1
    rw [hy, ← hcast]
    exact h2.natCast_div N.succ_ne_zero
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hx1 : (⌊x⌋₊ : ℝ) < x := lt_of_le_of_ne (Nat.floor_le hx0) (hxirr.ne_nat _).symm
  have hy1 : (⌊y⌋₊ : ℝ) < y := lt_of_le_of_ne (Nat.floor_le hy0) (hyirr.ne_nat _).symm
  have hx2 := Nat.lt_floor_add_one x
  have hy2 := Nat.lt_floor_add_one y
  have hlt : ((⌊x⌋₊ + ⌊y⌋₊ : ℕ) : ℝ) < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hgt : ((N : ℕ) : ℝ) < ((⌊x⌋₊ + ⌊y⌋₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h1 := Nat.cast_lt.mp hlt
  have h2 := Nat.cast_lt.mp hgt
  omega

-- For `m ≥ 1` and `q = ⌊mφ⌋`: `⌊qφ⌋ + 1 = ⌊mφ²⌋` and `⌊(q + 1)φ⌋ = ⌊mφ²⌋ + 1`. With the lower
-- and upper Wythoff sequences `A(m) = ⌊mφ⌋` and `B(m) = ⌊mφ²⌋ = ⌊mφ⌋ + m`, the first identity is
-- `A(A(m)) + 1 = B(m)`: the case `V = A` of F. M. Dekking, *The Structure of Base Phi
-- Expansions*, INTEGERS 24 (2024), Article A24, Lemma 3, and also F. M. Dekking, *On Hofstadter's
-- G-Sequence*, Journal of Integer Sequences 26 (2023), Article 23.9.2, Proposition 4 with
-- Equation (2). The second identity, `A(A(m) + 1) = B(m) + 1`, is derived here. Both proofs use
-- `φ² = φ + 1` and the irrationality of `φ`.
public theorem floor_floor_mul_goldenRatio_mul_goldenRatio {m : ℕ} (hm : 1 ≤ m) :
    ⌊(⌊(m : ℝ) * φ⌋₊ : ℝ) * φ⌋₊ + 1 = ⌊(m : ℝ) * φ ^ 2⌋₊ ∧
      ⌊((⌊(m : ℝ) * φ⌋₊ : ℝ) + 1) * φ⌋₊ = ⌊(m : ℝ) * φ ^ 2⌋₊ + 1 := by
  set q := ⌊(m : ℝ) * φ⌋₊ with hq
  have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have hφ1 : 1 < φ := Real.one_lt_goldenRatio
  have hφ2 : φ < 2 := Real.goldenRatio_lt_two
  have hx : (0 : ℝ) ≤ m * φ := by positivity
  have hq1 : (q : ℝ) ≤ m * φ := Nat.floor_le hx
  have hq2 : (m : ℝ) * φ < q + 1 := Nat.lt_floor_add_one _
  have hne : (m : ℝ) * φ ≠ q := (Real.goldenRatio_irrational.natCast_mul (by omega)).ne_nat q
  have hq1' : (q : ℝ) < m * φ := lt_of_le_of_ne hq1 (Ne.symm hne)
  -- `f = mφ - q` lies in `(0, 1)`, and `qφ = q + m - f(φ - 1)`.
  have key : (q : ℝ) * φ = q + m - (m * φ - q) * (φ - 1) := by
    linear_combination (m : ℝ) * hsq
  have hf0 : 0 < (m * φ - q) * (φ - 1) := mul_pos (by linarith) (by linarith)
  have hf1 : (m * φ - q) * (φ - 1) < φ - 1 := by nlinarith
  have hb : ⌊(m : ℝ) * φ ^ 2⌋₊ = q + m := by
    rw [Nat.floor_eq_iff (by positivity)]
    push_cast
    constructor <;> nlinarith
  rw [hb]
  constructor
  · rw [← Nat.floor_add_one (by positivity), Nat.floor_eq_iff (by positivity)]
    push_cast
    constructor <;> linarith
  · rw [Nat.floor_eq_iff (by positivity)]
    push_cast
    constructor <;> nlinarith

-- For `n ≥ 1`, `⌊(n + 1)/φ²⌋ = L(L(n - 1))`, where `L(N) = ⌊(N + 1)/φ⌋`.
private theorem floor_div_sq_eq (n : ℕ) (hn : 1 ≤ n) :
    ⌊((n : ℝ) + 1) / φ ^ 2⌋₊ =
      ⌊(((⌊(((n - 1 : ℕ) : ℝ) + 1) / φ⌋₊ : ℕ) : ℝ) + 1) / φ⌋₊ := by
  have hφ : 0 < φ := Real.goldenRatio_pos
  have hirr := Real.goldenRatio_irrational
  have hirr2 : Irrational (φ ^ 2) := by
    rw [Real.goldenRatio_sq]
    exact_mod_cast hirr.add_natCast 1
  have key (m : ℕ) : m ≤ ⌊((n : ℝ) + 1) / φ ^ 2⌋₊ ↔
      m ≤ ⌊(((⌊(((n - 1 : ℕ) : ℝ) + 1) / φ⌋₊ : ℕ) : ℝ) + 1) / φ⌋₊ := by
    rw [← floor_mul_le_iff_of_irrational (by positivity) hirr2,
      ← floor_mul_le_iff_of_irrational hφ hirr, ← floor_mul_le_iff_of_irrational hφ hirr]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [← (floor_floor_mul_goldenRatio_mul_goldenRatio hm).1]
      omega
  exact le_antisymm ((key _).1 le_rfl) ((key _).2 le_rfl)

/-- **Golden-ratio closed form of Hofstadter's G-sequence.** Let $\varphi$ be the golden ratio and
let $G$ be Hofstadter's $G$-sequence (OEIS A005206), the generalized Hofstadter function $F_2$ given
by $G(0) = 0$ and $G(n) = n - G(G(n - 1))$ for $n \ge 1$. Then
$G(n) = \lfloor (n + 1)/\varphi \rfloor$ for every natural number $n$.

Source: F. M. Dekking, *On Hofstadter's G-Sequence*, Journal of Integer Sequences 26 (2023),
Article 23.9.2, Equation (1), which credits it to D. Gault and M. Clint, International Journal of
Computer Mathematics 26 (1988), pp. 35–43, and to V. Granville and J.-P. Rasson, *A strange
recursive relation*, Journal of Number Theory 30 (1988), pp. 238–241. -/
public theorem hofstadterF_two_eq_floor (n : ℕ) :
    hofstadterF 2 n = ⌊((n : ℝ) + 1) / φ⌋₊ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hofstadterF_zero, eq_comm, Nat.floor_eq_zero, Nat.cast_zero, zero_add,
        div_lt_one Real.goldenRatio_pos]
      exact Real.one_lt_goldenRatio
    · rw [hofstadterF_eq 2 hn]
      have hle : hofstadterF 2 (n - 1) ≤ n - 1 := hofstadterFAux_le 2 (n - 1) (n - 1)
      have h1 := ih (n - 1) (by omega)
      have h2 := ih (hofstadterF 2 (n - 1)) (by omega)
      change n - hofstadterF 2 (hofstadterF 2 (n - 1)) = _
      rw [h2, h1, ← floor_div_sq_eq n hn]
      have := floor_div_goldenRatio_add_floor_div_sq n
      omega

/-- **Hofstadter's G-sequence counts the lower Wythoff numbers.** Let $\varphi$ be the golden ratio
and let $G$ be Hofstadter's $G$-sequence (OEIS A005206), the generalized Hofstadter function $F_2$
given by $G(0) = 0$ and $G(n) = n - G(G(n - 1))$ for $n \ge 1$. For all natural numbers $k$ and
$N$, $\lfloor k\varphi \rfloor \le N$ if and only if $k \le G(N)$. Equivalently, the positive
integers $k$ with $\lfloor k\varphi \rfloor \le N$ are exactly $1, \dots, G(N)$.

Source: derived here, from the closed form $G(N) = \lfloor (N + 1)/\varphi \rfloor$
(`hofstadterF_two_eq_floor`). Compare Dekking, *On Hofstadter's G-Sequence*, Journal of Integer
Sequences 26 (2023), Article 23.9.2, Equation (7), which Dekking obtains from a theorem of
Kimberling and Stolarsky (Theorem 1 there): $G(n) = G(n - 1) + 1$ exactly when $n$ is a lower
Wythoff number. -/
public theorem floor_mul_goldenRatio_le_iff (k N : ℕ) :
    ⌊(k : ℝ) * φ⌋₊ ≤ N ↔ k ≤ hofstadterF 2 N := by
  rw [hofstadterF_two_eq_floor]
  exact floor_mul_le_iff_of_irrational Real.goldenRatio_pos Real.goldenRatio_irrational k N

-- The lower Wythoff sequence `k ↦ ⌊kφ⌋` satisfies `k ≤ ⌊kφ⌋` and is strictly increasing, and the
-- upper one is `⌊nφ²⌋ = ⌊nφ⌋ + n`, since `φ² = φ + 1`.
public theorem le_floor_mul_goldenRatio (k : ℕ) : k ≤ ⌊(k : ℝ) * φ⌋₊ :=
  Nat.le_floor (le_mul_of_one_le_right (Nat.cast_nonneg k) Real.one_lt_goldenRatio.le)

public theorem strictMono_floor_mul_goldenRatio : StrictMono fun k : ℕ => ⌊(k : ℝ) * φ⌋₊ := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have h : (k : ℝ) * φ + 1 ≤ ((k + 1 : ℕ) : ℝ) * φ := by
    push_cast
    nlinarith [Real.one_lt_goldenRatio]
  calc ⌊(k : ℝ) * φ⌋₊ < ⌊(k : ℝ) * φ⌋₊ + 1 := Nat.lt_succ_self _
    _ = ⌊(k : ℝ) * φ + 1⌋₊ := (Nat.floor_add_one (by positivity)).symm
    _ ≤ ⌊((k + 1 : ℕ) : ℝ) * φ⌋₊ := Nat.floor_mono h

public theorem floor_mul_goldenRatio_sq (n : ℕ) : ⌊(n : ℝ) * φ ^ 2⌋₊ = ⌊(n : ℝ) * φ⌋₊ + n := by
  rw [Real.goldenRatio_sq, mul_add, mul_one, Nat.floor_add_natCast (by positivity)]

-- For a slope `r ≥ 0`, a natural number is a term `⌊kr⌋` with `k > 0` of the Beatty sequence of
-- `r`, indexed by the integers, exactly when it is `⌊kr⌋` for a natural number `k ≥ 1`.
private theorem natCast_mem_beattySeq_pos {r : ℝ} (hr : 0 ≤ r) (v : ℕ) :
    (v : ℤ) ∈ {beattySeq r k | k > 0} ↔ ∃ k : ℕ, 0 < k ∧ ⌊(k : ℝ) * r⌋₊ = v := by
  constructor
  · rintro ⟨k, hk, hkv⟩
    lift k to ℕ using hk.le
    refine ⟨k, by exact_mod_cast hk, ?_⟩
    rw [beattySeq, Int.cast_natCast, ← Int.natCast_floor_eq_floor (by positivity)] at hkv
    exact_mod_cast hkv
  · rintro ⟨k, hk, hkv⟩
    refine ⟨k, by exact_mod_cast hk, ?_⟩
    rw [beattySeq, Int.cast_natCast, ← Int.natCast_floor_eq_floor (by positivity), hkv]

-- Rayleigh's theorem for `φ` and `φ²`, from Mathlib's
-- `Irrational.beattySeq_symmDiff_beattySeq_pos`: every natural number `v ≥ 1` is `⌊kφ⌋` for some
-- `k ≥ 1` or `⌊kφ²⌋` for some `k ≥ 1`, but not both.
public theorem xor_exists_floor_mul_goldenRatio {v : ℕ} (hv : 0 < v) :
    Xor (∃ k : ℕ, 0 < k ∧ ⌊(k : ℝ) * φ⌋₊ = v) (∃ k : ℕ, 0 < k ∧ ⌊(k : ℝ) * φ ^ 2⌋₊ = v) := by
  have hc : Real.HolderConjugate φ (φ ^ 2) := by
    rw [Real.holderConjugate_iff]
    refine ⟨Real.one_lt_goldenRatio, ?_⟩
    rw [← inv_pow, Real.inv_goldenRatio]
    linear_combination Real.goldenConj_sq
  have hv' : (v : ℤ) ∈ {beattySeq φ k | k > 0} ∆ {beattySeq (φ ^ 2) k | k > 0} := by
    rw [Irrational.beattySeq_symmDiff_beattySeq_pos hc Real.goldenRatio_irrational,
      Set.mem_ofPred_eq]
    exact_mod_cast hv
  rwa [Set.mem_symmDiff, natCast_mem_beattySeq_pos Real.goldenRatio_pos.le,
    natCast_mem_beattySeq_pos (by positivity)] at hv'

end MetaMathlibExt

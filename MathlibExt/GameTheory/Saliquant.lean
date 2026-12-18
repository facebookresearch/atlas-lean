/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SpragueGrundyValues
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# Nimbers of Saliquant positions

The positive integer removed on a turn must not divide the starting number. In particular,
one cannot move from a positive position to zero. We use the same empty option set at zero
as Iannucci and Larsson. The value is that of a normal-play impartial game, not just its
winning or losing status.

Source: Douglas E. Iannucci and Urban Larsson, [*Game values of arithmetic functions*](https://arxiv.org/abs/2101.07608v3),
v3, 3 July 2021, §1.2.2, Theorem 4; Paul Ellis, Jason Shi, Thotsaporn Aek Thanatipanonda and
Andrew Tu, [*Two Games on Arithmetic Functions: SALIQUANT and NONTOTIENT*](https://arxiv.org/abs/2309.01231v1),
v1, 3 September 2023, §§2–3. All statements here concern SALIQUANT.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Saliquant

open Finset MetaMathlibExt MetaMathlibExt.SpragueGrundy

/-- **Legal nondivisor subtractions.**
For a natural position $n$, a turn goes to $m<n$ exactly when the positive amount $n-m$
does not divide $n$. Subtraction of natural numbers denotes $\max\{n-m,0\}$, with $m<n$
in this test. At zero there are no moves.

Source: Ellis, Shi, Thanatipanonda and Tu, [arXiv:2309.01231v1](https://arxiv.org/abs/2309.01231v1),
3 September 2023, §1(a), p. 1. -/
def moves (n : ℕ) : Finset ℕ := (range n).filter fun m => ¬ n - m ∣ n

/-- **Normal-play Saliquant game.**
From a natural number $n$ both players have the same options: subtract a positive amount
not exceeding the current number and not dividing it. The player who cannot move loses.
Zero is allowed as a terminal starting position.

Source: Iannucci and Larsson, [arXiv:2101.07608v3](https://arxiv.org/abs/2101.07608v3),
3 July 2021, §1.2.2, Theorem 4; Ellis et al., [arXiv:2309.01231v1](https://arxiv.org/abs/2309.01231v1),
3 September 2023, §1(a). -/
def game (n : ℕ) : ImpartialGame where
  Pos := ℕ
  eqDec := inferInstance
  moves := moves
  rank := id
  rank_lt := fun _ _ h => mem_range.mp (mem_filter.mp h).1
  start := n

/-- **Saliquant nimber.**
For a natural starting number $n$, use the size of the Nim heap equivalent to its normal-play
nondivisor subtraction game. Equivalence means identical outcome after addition of any other
impartial game. The mex rule determines this size from the legal options.

Source: Ellis et al., [arXiv:2309.01231v1](https://arxiv.org/abs/2309.01231v1),
3 September 2023, §1, p. 1. -/
noncomputable def nimber (n : ℕ) : ℕ := (sprague_grundy (game n)).choose

private theorem represents (n : ℕ) : SpragueGrundy.Equiv (game n) (nimHeap (nimber n)) :=
  (sprague_grundy (game n)).choose_spec

private theorem legal {n m : ℕ} : m ∈ moves n ↔ m < n ∧ ¬ n - m ∣ n := by simp [moves]

private theorem avoids {n m : ℕ} (h : m ∈ moves n) : nimber m ≠ nimber n := by
  intro he; exact (spragueGrundyValue_eq_mex_options (game n) _ (represents n)).1 m h
    (he ▸ represents m)

private theorem reaches {n g : ℕ} (h : g < nimber n) : ∃ m ∈ moves n, nimber m = g := by
  obtain ⟨m, hm, he⟩ := (spragueGrundyValue_eq_mex_options (game n) _ (represents n)).2 g h
  exact ⟨m, hm, ((equiv_nimHeap_iff_eq_of_equiv_nimHeap (represents m) g).mp he).symm⟩

/-- **Mex rule for Saliquant positions.**
At any natural starting position $n$ under normal play, a follower is reached by subtracting
a positive nondivisor at most $n$. No such follower has the original nimber, and every
natural value below the original nimber is attained by at least one follower.

Source: Ellis et al., [arXiv:2309.01231v1](https://arxiv.org/abs/2309.01231v1),
3 September 2023, §1, p. 1, the normal-play mex recurrence. -/
theorem nimber_mex (n : ℕ) :
    (∀ m ∈ moves n, nimber m ≠ nimber n) ∧ ∀ g < nimber n, ∃ m ∈ moves n, nimber m = g :=
  ⟨fun _ h => avoids h, fun _ h => reaches h⟩

private theorem step_bounds {n m : ℕ} (h : m ∈ moves n) : 0 < m ∧ m + 2 ≤ n := by
  obtain ⟨hl, hd⟩ := legal.mp h
  have hp : m ≠ 0 := by rintro rfl; simp at hd
  have h1 : n - m ≠ 1 := fun he => hd (he ▸ one_dvd n)
  omega

/-- **Zero has nimber zero.**
In normal-play Saliquant the natural position zero has no positive subtraction and is equivalent
to an empty Nim heap.

Source: Iannucci and Larsson, [arXiv:2101.07608v3](https://arxiv.org/abs/2101.07608v3),
3 July 2021, §1.2.2, Theorem 4. -/
theorem nimber_zero : nimber 0 = 0 := by
  by_contra h; obtain ⟨_, hm, _⟩ := reaches (Nat.pos_of_ne_zero h)
  simp [moves] at hm

/-- **The nimber is strictly less than half the position.**
For each positive natural position $n$ in normal-play Saliquant, twice its Sprague–Grundy
value is strictly smaller than $n$. The inequality is strict before rounding; no claim of
strictness at zero is made.

Source: Iannucci and Larsson, [arXiv:2101.07608v3](https://arxiv.org/abs/2101.07608v3),
3 July 2021, §1.2.2, Theorem 4; restated by Ellis et al., [arXiv:2309.01231v1](https://arxiv.org/abs/2309.01231v1),
3 September 2023, §2, Lemma 2.1, p. 1. -/
theorem twice_nimber_lt {n : ℕ} (hn : 0 < n) : 2 * nimber n < n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : nimber n = 0
    · simpa [hz] using hn
    obtain ⟨m, hm, he⟩ := reaches (show nimber n - 1 < nimber n by omega)
    obtain ⟨hp, hl⟩ := step_bounds hm
    have h := ih m (by omega) hp
    omega

/-- **Exact nimber at odd inputs.**
For each natural number $a$, starting at $2a+1$ in normal-play Saliquant gives the nimber $a$.
An option subtracts a positive nondivisor; in particular every smaller positive odd position
is reachable from this odd input.

Source: Iannucci and Larsson, [arXiv:2101.07608v3](https://arxiv.org/abs/2101.07608v3),
3 July 2021, §1.2.2, Theorem 4; Ellis et al., [arXiv:2309.01231v1](https://arxiv.org/abs/2309.01231v1),
3 September 2023, §2, Lemma 2.1, p. 1. -/
theorem nimber_odd (a : ℕ) : nimber (2 * a + 1) = a := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    have hu := twice_nimber_lt (n := 2 * a + 1) (by omega)
    by_contra h
    let g := nimber (2 * a + 1)
    have hlt : g < a := by dsimp [g]; omega
    have hm : 2 * g + 1 ∈ moves (2 * a + 1) := by
      apply legal.mpr; refine ⟨by omega, fun hd => ?_⟩
      have h2 : 2 ∣ (2 * a + 1) - (2 * g + 1) := by omega
      have := dvd_trans h2 hd; omega
    exact avoids hm (ih g hlt)

-- The unique odd heap of the same nimber cannot be a legal successor.
private theorem deficit_dvd {n g : ℕ} (he : nimber n = g) (hlt : 2 * g + 1 < n) :
    n - (2 * g + 1) ∣ n := by
  by_contra hd
  exact avoids (legal.mpr ⟨hlt, hd⟩) ((nimber_odd g).trans he.symm)

private theorem no_small_sub {n m : ℕ} (h6 : n % 6 = 0) (hm : m ∈ moves n) : m + 4 ≤ n := by
  obtain ⟨_, h⟩ := step_bounds hm
  have hnot := (legal.mp hm).2
  have h2 : 2 ∣ n := by omega
  have h3 : 3 ∣ n := by omega
  have hne2 : n - m ≠ 2 := fun he => hnot (he ▸ h2)
  have hne3 : n - m ≠ 3 := fun he => hnot (he ▸ h3)
  omega

/-- **Doubled primes in the residue class five modulo six.**
Let $p$ be a natural prime with remainder five on division by six. In normal-play Saliquant,
a turn subtracts a positive nondivisor no larger than the current number. The position $2p$
has Sprague–Grundy value $(p-1)/2$, with an exact integer quotient since $p$ is odd and at
least five.

Source: Ellis, Shi, Thanatipanonda and Tu, [arXiv:2309.01231v1](https://arxiv.org/abs/2309.01231v1),
3 September 2023, §2, Theorem 2.8, p. 2. -/
theorem nimber_twice_prime {p : ℕ} (hp : p.Prime) (hmod : p % 6 = 5) :
    nimber (2 * p) = (p - 1) / 2 := by
  let g := (p - 1) / 2
  have hodd : 2 * g + 1 = p := by dsimp [g]; omega
  have forbid : ∀ m ∈ moves (2 * p), nimber m ≠ g := by
    intro m hm hmg
    obtain ⟨hmpos, _⟩ := step_bounds hm
    obtain ⟨hl, hnot⟩ := legal.mp hm
    have hu := twice_nimber_lt hmpos
    have hne : m ≠ p := by
      rintro rfl; apply hnot
      rw [show 2 * m - m = m by omega]; exact Nat.dvd_mul_left ..
    have hd := deficit_dvd hmg (show 2 * g + 1 < m by omega)
    rw [hodd] at hd
    have dd : m - p ∣ p := (Nat.dvd_sub_iff_right (show p ≤ m by omega) hd).mp (dvd_refl _)
    rcases (Nat.dvd_prime hp).mp dd with h | h
    · have hm1 : m = p + 1 := by omega
      obtain ⟨j, hj, hjg⟩ := reaches (show g - 1 < nimber m by omega)
      have h4 := no_small_sub (n := m) (by omega) hj
      have hsmall := twice_nimber_lt (step_bounds hj).1
      omega
    · omega
  rcases lt_trichotomy (nimber (2 * p)) g with h | heq | h
  · let f := nimber (2 * p)
    have hl : 2 * f + 1 < p := by dsimp [f]; omega
    have hm : 2 * f + 1 ∈ moves (2 * p) := by
      apply legal.mpr; refine ⟨by omega, fun hd => ?_⟩
      have dd := (Nat.dvd_sub_iff_right (show 2 * f + 1 ≤ 2 * p by omega) hd).mp (dvd_refl _)
      exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega) dd)
    exact (avoids hm (nimber_odd f)).elim
  · exact heq
  · obtain ⟨m, hm, he'⟩ := reaches h; exact (forbid m hm he').elim

/-- **Odd-part divisor constraint for every even position.**
Let $a$ and $b$ be natural numbers and $N=(2a+1)2^{b+1}$. In normal-play Saliquant write $G$
for the nimber of $N$. There is a divisor $d$ of the odd part $2a+1$ with an odd cofactor
$2m+1$ such that $2G+d+1=N$. Thus the theorem describes a necessary arithmetic constraint;
it does not assert which divisor is chosen or that every divisor can occur.

Source: Ellis, Shi, Thanatipanonda and Tu, [arXiv:2309.01231v1](https://arxiv.org/abs/2309.01231v1),
3 September 2023, §3, Theorem 3.1, p. 4. The division-free formulation is proved here. -/
theorem even_odd_part (a b : ℕ) :
    ∃ d m : ℕ, d ∣ 2 * a + 1 ∧ d * (2 * m + 1) = 2 * a + 1 ∧
      2 * nimber ((2 * a + 1) * 2 ^ (b + 1)) + d + 1 = (2 * a + 1) * 2 ^ (b + 1) := by
  let N := (2 * a + 1) * 2 ^ (b + 1)
  let g := nimber N
  let d := N - (2 * g + 1)
  have hpos : 0 < N := by dsimp [N]; positivity
  have bound : 2 * g < N := twice_nimber_lt hpos
  have half : N = ((2 * a + 1) * 2 ^ b) * 2 := by dsimp [N]; rw [pow_succ, mul_assoc]
  have evenN : N % 2 = 0 := by rw [half]; omega
  have hodd : Odd d := Nat.odd_iff.mpr (by dsimp [d]; omega)
  have hdiv : d ∣ N := deficit_dvd (n := N) (g := g) rfl (by omega)
  have hfactor : d ∣ 2 * a + 1 :=
    ((Nat.coprime_two_right.mpr hodd).pow_right (b + 1)).dvd_of_dvd_mul_right hdiv
  obtain ⟨q, hq⟩ := hfactor
  have oddProduct : Odd (d * q) := hq ▸ (show Odd (2 * a + 1) from ⟨a, rfl⟩)
  obtain ⟨m, rfl⟩ := (Nat.odd_mul.mp oddProduct).2
  exact ⟨d, m, ⟨_, hq⟩, hq.symm, by change 2 * g + d + 1 = N; dsimp [d]; omega⟩

end MathlibExt.GameTheory.Saliquant

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic

/-!
# Exact equal-weight schedules for rational capped sources

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Lemma 6.10, pp. 173–174. Vadhan gives a convex mixture of uniform subset laws and a
rotating-circle proof for real probabilities. Here the mixture is required to have equiprobable
phases: the finite denominator criterion, fair-bit obstruction and deterministic prefix quotas are
separate results, not merely convex-mixture existence.
-/

@[expose] public section
namespace InformationTheory.CyclicFlatSourceSchedules
open Finset
variable {n k d : ℕ}

/-- **Index the counted copies by phase and within-phase position.** For integer counts summing
to $KD$, the $K$ positions at each of $D$ phases enumerate the counted copies of the letters.
The correspondence orders the copies of each letter consecutively.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, proof of Lemma 6.10, p. 174, uses spaced points and intervals. The finite indexing
equivalence is specified here. -/
def slots (a : Fin n → ℕ) (h : ∑ i, a i = k * d) :
    Fin k × Fin d ≃ (i : Fin n) × Fin (a i) :=
  finProdFinEquiv.trans ((finCongr h.symm).trans finSigmaFinEquiv.symm)

/-- **Starting position of an atom's block.** For integer atom counts on a linearly ordered
finite alphabet, sum all counts preceding the given letter. Zero counts are allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Lemma 6.10 and proof, pp. 173–174, use interval starts on a circle to decompose a capped
source. Here all lengths are integer counts. -/
def start (a : Fin n → ℕ) (i : Fin n) := ∑ j : Fin i.val, a (j.castLE (Nat.le_of_lt i.isLt))

private lemma residue (a : Fin n → ℕ) (h : ∑ i, a i = k * d) (i : Fin n) (j : Fin (a i)) :
    ((slots a h).symm ⟨i,j⟩).2.val = (start a i + j.val) % d := by
  change (finSigmaFinEquiv ⟨i,j⟩).val % d = _; rw [finSigmaFinEquiv_apply]; rfl

/-- **The subset selected by one discrete rotation.** Suppose the total integer count is
$KD$. For phase $s<D$ take the letters at slots $s,D+s,\ldots,(K-1)D+s$ in the block list.
Duplicates are removed when making the subset; the cap theorem proves there were none if
each count is at most $D$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Lemma 6.10, pp. 173–174, rotates equally spaced points in its proof for real laws. The
finite map on integer phases is defined here. -/
noncomputable def row (a : Fin n → ℕ) (h : ∑ i, a i = k * d) (s : Fin d) : Finset (Fin n) :=
  univ.image fun j : Fin k ↦ ((slots a h) (j,s)).1

private lemma unique (a : Fin n → ℕ) (h : ∑ i, a i = k * d) (cap : ∀ i, a i ≤ d)
    (i : Fin n) : Function.Injective (fun j : Fin (a i) ↦ ((slots a h).symm ⟨i,j⟩).2) := by
  intro j j' eq; have eq' := congrArg Fin.val eq
  simp only [residue] at eq'
  have off : j.val ≡ j'.val [MOD d] := (Nat.ModEq.refl (start a i)).add_left_cancel eq'
  exact Fin.ext (off.eq_of_lt_of_lt (j.isLt.trans_le (cap i)) (j'.isLt.trans_le (cap i)))

private lemma injective_slots (a : Fin n → ℕ) (h : ∑ i, a i = k * d) (cap : ∀ i, a i ≤ d)
    (s : Fin d) : Function.Injective (fun j : Fin k ↦ ((slots a h) (j,s)).1) := by
  let e := slots a h
  change Function.Injective (fun j : Fin k ↦ (e (j,s)).1)
  intro j l same
  generalize A : e (j,s) = p
  generalize B : e (l,s) = q
  rcases p with ⟨i,b⟩; rcases q with ⟨i',b'⟩
  change (e (j,s)).1 = (e (l,s)).1 at same
  rw [A,B] at same; dsimp at same; subst i'
  have H : b = b' := unique a h cap i (by
    change (e.symm _).2 = (e.symm _).2; rw [← A,← B]; simp)
  subst b'; exact congrArg Prod.fst (e.injective (A.trans B.symm))

/-- **No duplicate letter within a phase.** On $n$ ordered letters suppose nonnegative
integer block lengths sum to $KD$ and each is at most $D$. At every phase below $D$ the
selected subset has exactly $K$ letters, even when a block touches a phase boundary.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, proof of Lemma 6.10, p. 174, uses a half-open interval convention. The equal-cardinality
statement for this integer schedule is proved here. -/
theorem size (a : Fin n → ℕ) (h : ∑ i, a i = k * d) (cap : ∀ i, a i ≤ d) (s : Fin d) :
    (row a h s).card = k := by
  rw [row,card_image_of_injective _ (injective_slots a h cap s),card_univ,Fintype.card_fin]

/-- **Which phases contain a given letter.** For integer counts of total $KD$, at phase
$s<D$ a letter $i$ is selected precisely when $s$ is one of the residues of the consecutive
block beginning at its prefix sum and having length $a_i$. No cap is needed for this test.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Lemma 6.10, pp. 173–174, gives a circle construction. This modular membership criterion
and its use with a deterministic phase are proved here. -/
theorem phase (a : Fin n → ℕ) (h : ∑ i, a i = k * d) (s : Fin d) (i : Fin n) :
    i ∈ row a h s ↔ ∃ j : Fin (a i), (start a i + j.val) % d = s.val := by
  let e := slots a h
  constructor
  · intro hi; obtain ⟨l,_,eq⟩ := mem_image.mp hi
    generalize A : e (l,s) = p; rcases p with ⟨i',j⟩
    change (e (l,s)).1 = i at eq; rw [A] at eq; dsimp at eq; subst i'
    refine ⟨j,?_⟩; rw [← residue a h]; change (e.symm _).2.val = _; rw [← A]; simp
  · rintro ⟨j,hj⟩; let pair := e.symm ⟨i,j⟩
    have hs : pair.2 = s := Fin.ext ((residue a h i j).trans hj)
    apply mem_image.mpr; refine ⟨pair.1,mem_univ _,?_⟩
    change (e (pair.1,s)).1 = i; rw [← hs]; exact congrArg Sigma.fst (e.apply_symm_apply _)

/-- **Exact multiplicities in the equal-weight mixture.** For integer counts $a_i\le D$
summing to $KD$, exactly $a_i$ of the $D$ phases select letter $i$. Choosing a uniform phase
and then a uniform letter in its $K$-set therefore produces atom mass $a_i/(KD)$ for positive
$K,D$. There is no numerical approximation and the phase weights are all identical.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Lemma 6.10, pp. 173–174, gives a convex decomposition with unspecified mixture weights.
The exact count at denominator $D$ is proved here for integer data. -/
theorem multiplicity (a : Fin n → ℕ) (h : ∑ i, a i = k * d) (cap : ∀ i, a i ≤ d) (i : Fin n) :
    (univ.filter (fun s ↦ i ∈ row a h s)).card = a i := by
  let e := slots a h
  have A : univ.filter (fun s ↦ i ∈ row a h s) =
      univ.image (fun j : Fin (a i) ↦ (e.symm ⟨i,j⟩).2) := by
    ext s; simp only [mem_filter,mem_univ,true_and,mem_image]; rw [phase]; constructor
    · rintro ⟨j,hj⟩; exact ⟨j,Fin.ext ((residue a h i j).trans hj)⟩
    · rintro ⟨j,hj⟩; exact ⟨j,(residue a h i j).symm.trans (congrArg Fin.val hj)⟩
  rw [A,card_image_of_injective _ (unique a h cap i),card_univ,Fintype.card_fin]


/-- **Exact law represented by a schedule.** Fix integer counts $a_i$ on $n$ letters with
sum $KD$, where each count is at most $D$ and $K,D>0$. A schedule on $T>0$ equiprobable
phases represents the target if each phase holds $K$ distinct letters and the number of phases
containing letter $i$, divided by $T$, equals $a_i/D$. A subsequent uniform choice within
the phase then has the target law. The defining equations use only integer arithmetic.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Lemma 6.10, pp. 173–174, gives a convex mixture and does not prescribe a uniform finite
choice of component. The equal-phase criterion here is a separate restriction. -/
def Represents (a : Fin n → ℕ) (d k t : ℕ) (A : Fin t → Finset (Fin n)) : Prop :=
  (∀ s, (A s).card = k) ∧ ∀ i, (univ.filter fun s ↦ i ∈ A s).card * d = t * a i

private lemma reduced (d a t : ℕ) (hd : 0 < d) : d ∣ t * a ↔ d / d.gcd a ∣ t := by
  let g := d.gcd a
  have hg : 0 < g := Nat.gcd_pos_of_pos_left a hd
  have D : d / g * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have A : a / g * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have zz : g * (d/g) ∣ g * ((a/g) * t) ↔ d/g ∣ t :=
    (Nat.mul_dvd_mul_iff_left hg).trans (Nat.coprime_div_gcd_div_gcd hg).dvd_mul_left
  rwa [← Nat.mul_assoc, Nat.mul_comm g (a/g),A,Nat.mul_comm a t,Nat.mul_comm g (d/g),D] at zz

/-- **Least possible number of uniform phases.** On a finite ordered alphabet take integer
counts $a_i\le D$ with $D>0$. The least positive size of an equal-weight flat schedule is
the least common multiple of $D/\gcd(D,a_i)$ over the letters, provided the counts sum to
$KD$. This value divides $D$ and equals one for an already-flat source. The empty least common
multiple is taken as one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Lemma 6.10, pp. 173–174, decomposes capped sources. The common denominator and
divisibility criterion for uniform phases are introduced here. -/
def period (a : Fin n → ℕ) (d : ℕ) := univ.lcm fun i ↦ d / d.gcd (a i)

/-- **All feasible equal-weight schedule sizes.** Fix positive $D$ and integer counts on
$n$ letters of total $KD$, each no larger than $D$. A schedule of $T$ equally weighted
$K$-sets with the prescribed inclusion fractions exists exactly when the period divides $T$.
At $T=0$ the integer equations are vacuous and do not define a probability law. For $T>0$
the constructed schedule uses a cyclic interval of phases for each letter, not arbitrary
real mixture weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Lemma 6.10, pp. 173–174, proves existence of a mixture. The if-and-only-if for every
candidate denominator is proved here for rational inputs. -/
theorem feasible (a : Fin n → ℕ) (hd : 0 < d) (sum : ∑ i, a i = k * d) (cap : ∀ i, a i ≤ d)
    (t : ℕ) : (∃ A, Represents a d k t A) ↔ period a d ∣ t := by
  rw [period,Finset.lcm_dvd_iff]; constructor
  · rintro ⟨A,_,mul⟩ i _; apply (reduced _ _ _ hd).mp
    exact ⟨_,(mul i).symm.trans (Nat.mul_comm ..)⟩
  · intro div
    let b i := t * a i / d
    have H (i) : b i * d = t * a i :=
      Nat.div_mul_cancel ((reduced _ _ _ hd).mpr (div i (mem_univ i)))
    have hB : ∑ i, b i = k*t := by
      apply Nat.eq_of_mul_eq_mul_right hd; rw [sum_mul]; simp_rw [H]; rw [← mul_sum,sum]; ring
    have capB (i) : b i ≤ t :=
      Nat.le_of_mul_le_mul_right ((H i).le.trans (Nat.mul_le_mul_left t (cap i))) hd
    refine ⟨row b hB, size b hB capB,fun i ↦ ?_⟩; rw [multiplicity b hB capB]; exact H i

/-- **An exact fair-bit schedule exists precisely for a power-of-two period.** With positive
$D$ and capped integer counts summing to $KD$, an exactly uniform binary tape of some finite
width can select the flat component without rejection if and only if the period has no odd
prime factor. More precisely, the period must itself be a power of two, including one; if
its exponent is $b$, width $b$ suffices and every smaller width fails.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Lemma 6.10, pp. 173–174, does not require fair bits to select a mixture member. This
exact finite-bit obstruction for uniform phases is proved here. -/
theorem fair_bits (a : Fin n → ℕ) (hd : 0 < d) (sum : ∑ i, a i = k * d) (cap : ∀ i, a i ≤ d)
    (width : ℕ) : (∃ A, Represents a d k (2 ^ width) A) ↔ ∃ b ≤ width, period a d = 2^b := by
  rw [feasible a hd sum cap]; exact (Nat.dvd_prime_pow Nat.prime_two).trans (by simp [eq_comm])


private def padded (a : Fin n → ℕ) (m : ℕ) := if h : m < n then a ⟨m,h⟩ else 0

private lemma start_eq (a : Fin n → ℕ) (i : Fin n) : start a i = ∑ j ∈ range i.val, padded a j := by
  unfold start; rw [← Fin.sum_univ_eq_sum_range]; apply sum_congr rfl; intro j _
  simp [padded,j.isLt.trans i.isLt]; rfl

private lemma earlier (a : Fin n → ℕ) {i l : Fin n} (il : i < l) :
    start a i + a i ≤ start a l := by
  rw [start_eq,start_eq]; have sub : range (i.val + 1) ⊆ range l.val := range_mono il
  have L := sum_le_sum_of_subset (f := padded a) sub
  simpa [sum_range_succ,padded,i.isLt] using L

private lemma before (a : Fin n → ℕ) (h : ∑ i, a i = k * d) (j : Fin k) (s : Fin d) (i : Fin n) :
    ((slots a h) (j,s)).1 < i ↔ j.val*d + s.val < start a i := by
  let e := slots a h; let p := e (j,s)
  have H : j.val*d + s.val = start a p.1 + p.2.val := by
    have eq := congrArg Fin.val
      (finSigmaFinEquiv.apply_symm_apply ((finCongr h.symm) (finProdFinEquiv (j,s))))
    change (finSigmaFinEquiv p).val = _ at eq
    rw [finSigmaFinEquiv_apply] at eq
    change start a p.1 + p.2.val = s.val + d*j.val at eq
    simpa only [Nat.add_comm s.val, Nat.mul_comm d] using eq.symm
  change p.1 < i ↔ _; rw [H]; constructor
  · intro lt; exact (Nat.add_lt_add_left p.2.isLt _).trans_le (earlier a lt)
  · intro lt; by_contra! hi
    rcases lt_or_eq_of_le hi with lt' | eq
    · have := earlier a lt'; omega
    · have := congrArg (start a) eq; omega

private lemma below {m k : ℕ} (hm : m ≤ k) : (univ.filter fun j : Fin k ↦ j.val < m).card = m := by
  rcases lt_or_eq_of_le hm with lt | rfl
  · have E : (univ.filter fun j : Fin k ↦ j.val < m) = Iio (⟨m,lt⟩ : Fin k) := by
      ext; simp [Fin.lt_def]
    rw [E,Fin.card_Iio]
  · simp

/-- **Every prefix has rounding error less than one letter.** Suppose the integer counts
sum to $KD$ and are at most $D$. Fix a letter $i$, let $P$ be the total count of all earlier
letters, and take any phase $s<D$. The number of earlier letters in this phase equals
$\lfloor P/D\rfloor+1$ if $s<P\bmod D$, and $\lfloor P/D\rfloor$ otherwise. Thus all
alphabet prefixes have their rounded quotas simultaneously for every phase, including those
with integral quota, which are always exact.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, proof of Lemma 6.10, p. 174, rotates a grid on a circle. The simultaneous deterministic
prefix quota and its phase-by-phase formula are proved here. -/
theorem prefix_quota (a : Fin n → ℕ) (h : ∑ i, a i = k * d) (cap : ∀ i, a i ≤ d) (s : Fin d)
    (i : Fin n) : ((row a h s).filter (· < i)).card =
      start a i / d + if s.val < start a i % d then 1 else 0 := by
  let p := start a i
  let q := p / d
  let r := p % d
  have hd : 0 < d := by have := s.isLt; omega
  have decomp : q*d+r = p := by simpa [q,r,Nat.mul_comm] using Nat.div_add_mod p d
  have rem' : r < d := Nat.mod_lt p hd
  have limit : p ≤ k * d := by
    rw [← h]; change start a i ≤ _; rw [start_eq]
    calc
      _ ≤ ∑ j ∈ range n, padded a j := sum_le_sum_of_subset (range_mono i.isLt.le)
      _ = _ := by rw [← Fin.sum_univ_eq_sum_range]; simp [padded]
  let cut := q + if s.val < r then 1 else 0
  have cut_le : cut ≤ k := by
    dsimp [cut]; split_ifs with lt
    · by_contra! bad; have := Nat.mul_le_mul_right d (show k ≤ q by omega); omega
    · simp only [add_zero]; exact Nat.le_of_mul_le_mul_right (by omega : q*d ≤ k * d) hd
  have classify (j : Fin k) : j.val*d + s.val < p ↔ j.val < cut := by
    by_cases lo : j.val < q
    · have B := Nat.mul_le_mul_right d (Nat.succ_le_of_lt lo); rw [Nat.succ_mul] at B
      have := s.isLt; dsimp [cut]; split_ifs <;> omega
    by_cases hi : q < j.val
    · have B := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hi); rw [Nat.succ_mul] at B
      dsimp [cut]; split_ifs <;> omega
    have eq : j.val = q := by omega
    dsimp [cut]; rw [eq]; split_ifs <;> omega
  rw [row, filter_image,card_image_of_injective _ (injective_slots a h cap s)]
  change (univ.filter fun j : Fin k ↦ ((slots a h) (j,s)).1 < i).card = cut
  have eq : (univ.filter fun j : Fin k ↦ ((slots a h) (j,s)).1 < i) =
      univ.filter fun j : Fin k ↦ j.val < cut := by
    apply filter_congr; intro j _; exact (before a h j s i).trans (classify j)
  rw [eq]; exact below cut_le

end InformationTheory.CyclicFlatSourceSchedules

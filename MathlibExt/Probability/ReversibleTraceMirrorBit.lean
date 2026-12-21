/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Fair bits from mirrored walk arms

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–36; §6.1.1, biased-source extraction, pp. 167–168. Vadhan
motivates deterministic extraction from imperfect inputs. This finite trace calculation assumes
detailed balance and uses neither independence of successive states nor a universal extractor for
arbitrary Markov chains.
-/

@[expose] public section
namespace MathlibExt.Probability.ReversibleTraceMirrorBit
open Finset
variable {I : Type*} [Fintype I]

/-- **Forward weight of a walk arm.** The product $P(i,j_1)P(j_1,j_2)\cdots$ of the weights along
the listed successors $j_1,j_2,\ldots$ of $i$; an arm of length zero has weight one. For
nonnegative stochastic rows this is the probability of following the arm from $i$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–36; §6.1.1, biased-source extraction, pp. 167–168. Vadhan
builds a finite walk from transition steps. We use two equally long arms about a midpoint to
compare a trace with its reversal. -/
noncomputable def arm (P : I → I → ℝ) (i : I) : List I → ℝ
  | [] => 1
  | j::s => P i j*arm P j s

/-- **Chronological weight of the incoming half, including its starting mass.** The
argument list runs outwards from the midpoint. The weight is $\pi$ at the far end times the
weights $P$ along the list, traversed back towards the midpoint. For nonnegative stochastic
rows and an initial distribution $\pi$ this is the probability of arriving at the midpoint
along that arm.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–36; §6.1.1, biased-source extraction, pp. 167–168. The
source describes forward probabilities on graph walks. The incoming weight records the opposite
ordering without dividing by a potentially zero state mass. -/
noncomputable def incoming (π : I → ℝ) (P : I → I → ℝ) (i : I) : List I → ℝ
  | [] => π i
  | j::s => incoming π P j s*P j i

/-- **Squared-weight score.** Apply the entrywise squared transition table to the all-ones
terminal score, once for each outward step: $t_0=1$ and $t_{n+1}(i)=\sum_j P(i,j)^2t_n(j)$.
This is not the ordinary two-step transition table. For nonnegative stochastic rows,
$t_n(i)$ is the probability that two independent $n$-step arms from $i$ coincide.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–36; §6.1.1, biased-source extraction, pp. 167–168. Vadhan
discusses quadratic measures of randomness. Here the squared one-step probabilities sum
matching-arm masses, not independently redrawn midpoints. -/
noncomputable def ties (P : I → I → ℝ) : ℕ → I → ℝ
  | 0,_ => 1
  | n+1,i => ∑ j,(P i j)^2*ties P n j

/-- **Strict mirror comparisons give equal masses.** Let $\pi$ and $P$ satisfy
$\sum_jP(i,j)=1$, $\sum_i\pi_i=1$ and detailed balance. Split a trace with $2n$ steps about
its midpoint and compare the two outward arms by an injective integer rank. The raw masses
$\mathrm{lo}$ of small-before-large and $\mathrm{hi}$ of large-before-small are equal, and
$2\,\mathrm{lo}+\sum_i\pi_it_n(i)=1$, with $t_n$ the squared-weight score. For nonnegative
weights these are probabilities: a tie is a palindrome, whose probability is the midpoint
average of $t_n$, and if the chance $\mathrm{lo}+\mathrm{hi}$ of emitting a bit is positive,
conditioning on a strict comparison gives a fair bit. The identities need detailed balance,
not aperiodicity or strictly positive masses.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–36; §6.1.1, biased-source extraction, pp. 167–168. Vadhan
motivates exact extraction from biased coins and models finite walks. This stationary
reversible-trace extractor uses mirror symmetry instead of iid adjacent coin pairs. -/
theorem mirror (π : I → ℝ) (P : I → I → ℝ) (rows : ∀ i, (∑ j, P i j) = 1)
    (norm : ∑ i, π i = 1) (balance : ∀ i j, π i * P i j = π j * P j i)
    (n : ℕ) (rank : (Fin n → I) → ℕ) (inj : Function.Injective rank) :
    let mass := fun i (x y : Fin n → I) ↦ incoming π P i (List.ofFn x)*arm P i (List.ofFn y)
    let lo := ∑ i,∑ x,∑ y,if rank x < rank y then mass i x y else 0
    let hi := ∑ i,∑ x,∑ y,if rank y < rank x then mass i x y else 0
    lo=hi ∧ 2*lo+(∑ i,π i*ties P n i)=1 := by
  classical
  intro mass lo hi
  have rev i s : incoming π P i s=π i*arm P i s := by
    induction s generalizing i with
    | nil => simp [incoming,arm]
    | cons j s ih => simp only [incoming,arm,ih]; linear_combination (arm P j s)*balance j i
  have sumArm (i : I) (n : ℕ) : (∑ x : Fin n → I,arm P i (List.ofFn x))=1 := by
    induction n generalizing i with
    | zero => simp [arm]
    | succ n ih =>
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ ↦ I)),Fintype.sum_prod_type]
      simp_rw [List.ofFn_succ]; simp [arm,← mul_sum,ih,rows]
  have sumSq (i : I) (n : ℕ) : (∑ x : Fin n → I,(arm P i (List.ofFn x))^2)=ties P n i := by
    induction n generalizing i with
    | zero => simp [arm,ties]
    | succ n ih =>
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ ↦ I)),Fintype.sum_prod_type]
      simp_rw [List.ofFn_succ]; simp [arm,ties,mul_pow,← mul_sum,ih]
  have sym i x y : mass i x y=mass i y x := by dsimp [mass]; rw [rev,rev]; ring
  have same : lo=hi := by
    dsimp [lo,hi]; apply sum_congr rfl; intro i _; rw [sum_comm]
    apply sum_congr rfl; intro x _
    apply sum_congr rfl; intro y _; split_ifs; · exact sym ..
    rfl
  have diag i : (∑ x : Fin n → I,mass i x x)=π i*ties P n i := by
    simp only [mass,rev,mul_assoc,← sq,← mul_sum,sumSq]
  have total : (∑ i,∑ x,∑ y,mass i x y)=1 := by
    dsimp [mass]; simp_rw [rev,← mul_sum,sumArm,mul_one,← mul_sum,sumArm,mul_one,norm]
  have split i x y : mass i x y=(if rank x<rank y then mass i x y else 0)+
      (if rank y<rank x then mass i x y else 0)+(if x=y then mass i x x else 0) := by
    rcases lt_trichotomy (rank x) (rank y) with l|l|l
    · have ne : x ≠ y := fun h ↦ l.ne (congrArg rank h)
      simp [l,l.not_gt,ne]
    · have := inj l; subst y; simp
    · have ne : x ≠ y := fun h ↦ l.ne.symm (congrArg rank h)
      simp [l,l.not_gt,ne]
  have eq := total; conv_lhs at eq => arg 2; intro i; arg 2; intro x; arg 2; intro y; rw [split]
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,diag] at eq
  change lo+hi+(∑ i,π i*ties P n i)=1 at eq; exact ⟨same,by linarith⟩

end MathlibExt.Probability.ReversibleTraceMirrorBit

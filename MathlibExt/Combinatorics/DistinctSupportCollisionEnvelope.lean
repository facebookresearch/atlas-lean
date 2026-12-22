/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Distinct outputs of a sampler at fixed pair collisions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71; §6.2, p. 180. Vadhan describes sampled output positions and
collision probability. This frontier concerns finite mixtures of integer occupancy profiles at a
prescribed average collision count.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.DistinctSupportCollisionEnvelope
open Finset

/-- **Ordered collision pairs in one realized sampling profile.**
List the positive counts at occupied labels, omitting unused labels. The length
is the distinct output count, and the sum is the sample size. Each pair of
different positions with the same label is counted in both orders.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71; §6.2, p. 180. Vadhan defines a sampler through its output list
and discusses collisions of draws. These collisions are between distinct positions within one
realized list. -/
def pairs (w : List ℕ) : ℝ := (w.map fun c : ℕ ↦ (c:ℝ)*((c:ℝ)-1)).sum

/-- **Occupancies as equal as possible at fixed support size.**
For $0<k≤n$, distribute $n$ positions over $k$ labels: $n$ modulo $k$ labels get one
extra position above the common integer quotient. The formula uses natural division and
truncated subtraction. Only positive support sizes are used in the frontier.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71; §6.2, p. 180. Balanced profiles are used here to compare sampler
output counts. -/
def bal (n k : ℕ) := List.replicate (k-n%k) (n/k) ++ List.replicate (n%k) (n/k+1)

private theorem balance (n k : ℕ) (pk : 0 < k) (kn : k ≤ n) :
    let q := (n/k:ℕ); let w := bal n k
    w.length=k ∧ w.sum=n ∧ (∀ a∈w,0<a) ∧ pairs w=2*q*(n:ℝ)-q*(q+1:ℝ)*k := by
  intro q w; have lt := Nat.mod_lt n pk; have de := Nat.div_add_mod n k
  have cut := Nat.sub_add_cancel lt.le; have pos := Nat.div_pos kn pk
  have total : (k-n%k)*(n/k)+n%k*(n/k+1)=n := by nlinarith only [congrArg (·*(n/k)) cut,de]
  refine ⟨by simp [w,bal,cut],by simpa [w,bal] using total,?_,?_⟩
  · intro a ha
    simp only [w, bal, List.mem_append, List.mem_replicate] at ha
    rcases ha with ⟨_,rfl⟩|⟨_,rfl⟩ <;> omega
  · simp only [w,bal,pairs,List.map_append,List.map_replicate,List.sum_append,
      List.sum_replicate,nsmul_eq_mul]
    push_cast; dsimp only [q]; have eq : ((k-n%k:ℕ):ℝ)+(n%k:ℕ)=k := by exact_mod_cast cut
    have zz : (k:ℝ)*(n/k:ℕ)+(n%k:ℕ)=n := by exact_mod_cast de
    linear_combination ((n/k:ℕ):ℝ)*(((n/k:ℕ):ℝ)-1)*eq + 2*((n/k:ℕ):ℝ)*zz

private theorem supportLine (w : List ℕ) (q : ℕ) :
    2*(q:ℝ)*w.sum-q*(q+1:ℝ)*w.length≤pairs w := by
  induction w with
  | nil => simp [pairs]
  | cons a w ih =>
    have x : 0≤((a:ℝ)-q)*((a:ℝ)-q-1) := by
      rcases le_or_gt a q with lo|hi
      · have h : (a:ℝ)≤q := by exact_mod_cast lo
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have h : (q:ℝ)+1≤a := by exact_mod_cast hi
        exact mul_nonneg (by linarith) (by linarith)
    change _ ≤ (a:ℝ)*(a-1)+pairs w
    simp only [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    nlinarith only [ih,x]

/-- **Adjacent balanced supports realize the lower frontier at every intervening collision load.**
For $0<k$ with $k+1$ at most the alphabet size and the sample size $n$, let
$A,B$ be the ordered collision counts for balanced profiles on $k,k+1$ labels.
For a mixing fraction $s$ from zero to one, fix the average count at
$(1-s)A+sB$. Over arbitrary finite mixtures of positive occupancy lists
summing to $n$ and using at most the alphabet size, the least average number
of occupied labels is $k+s$. The optimum uses just the two balanced profiles.
There is no restriction on the seed probabilities or on divisibility of $n$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71; §6.2, p. 180. Vadhan studies the distribution of sampler outputs.
The extremum here fixes an average within-sample pair count, not a pairwise independence
assumption on the positions. -/
theorem envelope (n k M : ℕ) (pk : 0 < k) (kn : k + 1 ≤ n) (room : k + 1 ≤ M)
    (s : ℝ) (mix : s ∈ Set.Icc (0 : ℝ) 1) :
    let ok := fun w : List ℕ ↦ w.sum=n ∧ w.length≤M ∧ ∀ a∈w,0<a
    let x := bal n k; let y := bal n (k+1); let a := pairs x; let b := pairs y
    let target := (1-s)*a+s*b
    a>b ∧ ok x ∧ ok y ∧
    (∃ P : Bool → ℝ, (∀ i, 0 ≤ P i) ∧ (∑ i, P i)=1 ∧
      (∑ i, P i * pairs (if i then y else x))=target ∧
      (∑ i, P i * ((if i then y else x).length:ℝ))=k+s) ∧
    ∀ {I : Type} [Fintype I],∀ p : I → ℝ,∀ w : I → List ℕ,(∀ i,0≤p i ∧ ok (w i)) →
      (∑ i,p i)=1 → (∑ i,p i*pairs (w i))=target → (k:ℝ)+s≤∑ i,p i*(w i).length := by
  intro ok x y a b target
  have X := balance n k pk (by omega); have Y := balance n (k+1) (by omega) kn
  let u : ℝ := (n/k:ℕ); let v : ℝ := (n/(k+1):ℕ)
  have A : a=2*u*n-u*(u+1)*k := X.2.2.2
  have B : b=2*v*n-v*(v+1)*((k:ℝ)+1) := by simpa only [Nat.cast_add,Nat.cast_one] using Y.2.2.2
  have h := supportLine x (n/(k+1)); rw [X.1,X.2.1] at h
  have j := supportLine y (n/k); rw [Y.1,Y.2.1,Nat.cast_add,Nat.cast_one] at j
  change 2*v*n-v*(v+1)*k≤a at h; change 2*u*n-u*(u+1)*(k+1)≤b at j
  have lo : v*(v+1)≤a-b := by linarith only [h,B]
  have hi : a-b≤u*(u+1) := by linarith only [j,A]
  have pv : 0<v := by dsimp only [v]; exact_mod_cast Nat.div_pos kn (Nat.succ_pos k)
  have gap : 0<a-b := lt_of_lt_of_le (mul_pos pv (by linarith)) lo
  refine ⟨sub_pos.mp gap,⟨X.2.1,by rw [X.1]; omega,X.2.2.1⟩,⟨Y.2.1,Y.1 ▸ room,Y.2.2.1⟩,?_,?_⟩
  · refine ⟨fun i ↦ if i then s else 1-s,?_,?_,?_,?_⟩
    · intro i; cases i <;> simp only [Bool.false_eq_true,ite_false,ite_true]
      · exact sub_nonneg.mpr mix.2
      · exact mix.1
    · simp
    · simp [target,a,b]; ring
    · have hx : x.length = k := X.1
      have hy : y.length = k + 1 := Y.1
      simp [hx,hy]; ring
  · intro I _ p w valid norm E
    have line i : a+(a-b)*((k:ℝ)-(w i).length)≤pairs (w i) := by
      rcases le_or_gt (w i).length k with small|large
      · have z := supportLine (w i) (n/k); rw [(valid i).2.1] at z
        have l : ((w i).length:ℝ)≤k := by exact_mod_cast small
        change 2*u*n-u*(u+1)*(w i).length≤_ at z
        linarith only [z,A,mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr l)]
      · have z := supportLine (w i) (n/(k+1)); rw [(valid i).2.1] at z
        have l : (k:ℝ)+1≤(w i).length := by exact_mod_cast large
        change 2*v*n-v*(v+1)*(w i).length≤_ at z
        nlinarith only [z,B,mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr l)]
    have sum := sum_le_sum (s:=(univ:Finset I))
      (fun i _ ↦ mul_le_mul_of_nonneg_left (line i) (valid i).1)
    have term i : p i*(a+(a-b)*((k:ℝ)-(w i).length))=
        (a+(a-b)*k)*p i-(a-b)*(p i*(w i).length) := by ring
    simp only [term,sum_sub_distrib,←mul_sum,norm,mul_one,E] at sum; dsimp only [target] at sum
    apply (mul_le_mul_iff_right₀ gap).mp; linarith only [sum]

end MathlibExt.Combinatorics.DistinctSupportCollisionEnvelope

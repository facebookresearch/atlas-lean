/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Extremal dependence for paired votes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.1, Definition 8.3, pp. 288–289; §2.2.3, Proposition 2.22, pp. 22–23. Vadhan studies tails of
sums of independent Bernoulli variables. The within-pair dependence model, endpoint extrema and
response identity are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PairedVoteCouplingExtrema
open Finset

/-- **Score after adding one paired vote.** A pair has marginal success probabilities
$a,b$ and joint success probability $c$. Its total adds zero, one or two votes. Extend
a terminal count score by averaging over these three possibilities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.1, Definition 8.3, pp. 288–289; §2.2.3, Proposition 2.22, pp. 22–23. Vadhan defines tails for
independent Bernoulli trials. Here the two trials inside a pair may be dependent. -/
def pairStep (a b c : ℝ) (f : ℕ → ℝ) (t : ℕ) :=
  (1-a-b+c)*f t+(a+b-2*c)*f (t+1)+c*f (t+2)

/-- **Independent pairs with uncertain internal coupling.** A list contains the two
marginals and joint success probability for each pair. Apply their count laws to the
terminal score. A quorum indicator gives its acceptance probability for admissible inputs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.1, Definition 8.3, pp. 288–289; §2.2.3, Proposition 2.22, pp. 22–23. Vadhan formulates an
extremal question on count tails. This finite paired-count functional is defined here. -/
def value : List (ℝ × ℝ × ℝ) → (ℕ → ℝ) → ℕ → ℝ
  | [],f => f
  | x::xs,f => pairStep x.1 x.2.1 x.2.2 (value xs f)

/-- **Feasible joint-success interval.** Given two Bernoulli marginals in the unit
interval, nonnegative masses for all four outcomes restrict their joint success mass
to this closed interval.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.1, Definition 8.3, pp. 288–289; §2.2.3, Proposition 2.22, pp. 22–23. Vadhan studies
independent Bernoulli variables. These endpoints allow all couplings of two prescribed marginals.
-/
def ends (a b : ℝ) := (max 0 (a+b-1),min a b)

/-- **Endpoint coupling plans.** For an ordered finite list of marginal pairs,
list the plans taking a lower or an upper joint mass at each pair. Duplicates are harmless.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.1, Definition 8.3, pp. 288–289; §2.2.3, Proposition 2.22, pp. 22–23. Vadhan considers finite
vote counts. The endpoint plans refer to the paired model defined here. -/
def corners : List (ℝ × ℝ) → List (List (ℝ × ℝ × ℝ))
  | [] => [[]]
  | (a,b)::L => (corners L).flatMap fun tail ↦
      [(a,b,(ends a b).1)::tail,(a,b,(ends a b).2)::tail]

/-- **Admissibility of a paired vote.** The first two entries retain the prescribed
marginals and the third entry lies between the two feasible joint-success bounds.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.1, Definition 8.3, pp. 288–289; §2.2.3, Proposition 2.22, pp. 22–23. Vadhan studies tails of
independent votes. This relation allows within-pair dependence. -/
def ok (p : ℝ × ℝ) (x : ℝ × ℝ × ℝ) :=
  x.1=p.1 ∧ x.2.1=p.2 ∧ (ends p.1 p.2).1≤x.2.2 ∧ x.2.2≤(ends p.1 p.2).2

/-- **The joint-success interval is the set of valid couplings.** For real $a,b,c$, the joint
mass $c$ lies between the two endpoints of `ends a b` exactly when the four outcome masses
$1-a-b+c$, $a-c$, $b-c$ and $c$ are all nonnegative. In that case the three weights
$1-a-b+c$, $a+b-2c$ and $c$ used by `pairStep` are nonnegative, and these three weights
always sum to one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.1, Definition 8.3, pp. 288–289; §2.2.3, Proposition 2.22, pp. 22–23. Vadhan studies
independent Bernoulli variables. The description of the couplings of two marginals is the
two-event Fréchet inequality, with every value in the interval attained: Fréchet, *Fundamenta
Mathematicae* 25 (1935), 379–387 (not read; unverified). The statement about the `pairStep`
weights is derived here. -/
theorem ends_iff_masses (a b c : ℝ) :
    ((ends a b).1 ≤ c ∧ c ≤ (ends a b).2 ↔
      0 ≤ 1 - a - b + c ∧ 0 ≤ a - c ∧ 0 ≤ b - c ∧ 0 ≤ c) ∧
    ((ends a b).1 ≤ c ∧ c ≤ (ends a b).2 →
      0 ≤ 1 - a - b + c ∧ 0 ≤ a + b - 2 * c ∧ 0 ≤ c) ∧
    (1 - a - b + c) + (a + b - 2 * c) + c = 1 := by
  have key : (ends a b).1 ≤ c ∧ c ≤ (ends a b).2 ↔
      0 ≤ 1 - a - b + c ∧ 0 ≤ a - c ∧ 0 ≤ b - c ∧ 0 ≤ c := by
    simp only [ends, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨⟨h0, h1⟩, ha, hb⟩; exact ⟨by linarith, by linarith, by linarith, h0⟩
    · rintro ⟨h1, ha, hb, h0⟩; exact ⟨⟨h0, by linarith⟩, by linarith, by linarith⟩
  refine ⟨key, fun h => ?_, by ring⟩
  obtain ⟨h1, ha, hb, h0⟩ := key.1 h
  exact ⟨h1, by linarith, h0⟩

/-- **Endpoint pair couplings attain the extremal count scores.** For finitely
many independent pairs with Bernoulli marginals in the unit interval, fix a terminal
real score and an initial vote count. There is a single all-endpoint choice minimizing
the score over every feasible coupling and another maximizing it. An endpoint sets the
within-pair joint mass to either $\max(0,a+b-1)$ or $\min(a,b)$. Changing the joint mass
of the first pair in the list changes the score by that increment times the second count
difference of the score of the remaining pairs. This covers quorum probabilities without
requiring monotonicity or convexity of the terminal score.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.1, Definition 8.3, pp. 288–289; §2.2.3, Proposition 2.22, pp. 22–23. Vadhan takes a supremum
over independent Bernoulli marginals. The attained extrema for fixed marginals and variable
within-pair couplings are proved here. -/
theorem extrema (P : List (ℝ × ℝ))
    (valid : ∀ p ∈ P, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1)
    (f : ℕ → ℝ) (t : ℕ) :
    (∀ a b c d L,value ((a,b,d)::L) f t-value ((a,b,c)::L) f t=
      (d-c)*(value L f (t+2)-2*value L f (t+1)+value L f t)) ∧
    ∃ lo ∈ corners P,∃ hi ∈ corners P,P.Forall₂ ok lo ∧ P.Forall₂ ok hi ∧
      ∀ L,P.Forall₂ ok L → value lo f t≤value L f t ∧ value L f t≤value hi f t := by
  classical
  have shift a b c d (g : ℕ → ℝ) u : pairStep a b d g u-pairStep a b c g u=
      (d-c)*(g (u+2)-2*g (u+1)+g u) := by dsimp [pairStep]; ring
  have comm a b c x y z (g : ℕ → ℝ) :
      pairStep a b c (pairStep x y z g)=pairStep x y z (pairStep a b c g) := by
    funext u; dsimp [pairStep]; ring
  have push a b c L g : value L (pairStep a b c g)=pairStep a b c (value L g) := by
    induction L with
    | nil => rfl
    | cons x L ih => dsimp [value]; rw [ih,comm]
  have snap (L : List (ℝ × ℝ × ℝ)) (feas : P.Forall₂ ok L) (g : ℕ → ℝ) :
      (∃ lo ∈ corners P,value lo g t≤value L g t) ∧
      (∃ hi ∈ corners P,value L g t≤value hi g t) := by
    clear valid
    induction feas generalizing g with
    | nil => exact ⟨⟨[],by simp [corners],le_rfl⟩,⟨[],by simp [corners],le_rfl⟩⟩
    | @cons p x P L okx rest ih =>
      obtain ⟨s,hs,u⟩ := (ih (pairStep p.1 p.2 x.2.2 g)).1
      obtain ⟨v,hv,w⟩ := (ih (pairStep p.1 p.2 x.2.2 g)).2
      obtain ⟨a,b,c⟩ := x; obtain ⟨pa,pb,lb,ub⟩ := okx; dsimp at pa pb lb ub; subst a; subst b
      simp only [push] at u w
      let low := (ends p.1 p.2).1
      let high := (ends p.1 p.2).2
      have lim (z : List (ℝ × ℝ × ℝ)) (hz : z ∈ corners P) (k : ℝ) (hk : k=low ∨ k=high) :
          (p.1,p.2,k)::z ∈ corners (p::P) := by
        apply List.mem_flatMap.mpr; refine ⟨z,hz,?_⟩; rcases hk with rfl|rfl <;> simp [low,high]
      have choice (z : List (ℝ × ℝ × ℝ)) :
          let g' := value z g; let phi := fun q ↦ pairStep p.1 p.2 q g' t
          (phi low ≤ phi c ∧ phi c ≤ phi high) ∨ (phi high ≤ phi c ∧ phi c ≤ phi low) := by
        intro g' phi; let curvature := g' (t+2)-2*g' (t+1)+g' t
        have hl : phi c-phi low=(c-low)*curvature := shift ..
        have hh : phi high-phi c=(high-c)*curvature := shift ..
        by_cases sign : 0≤curvature
        · left; constructor <;> linarith [mul_nonneg (sub_nonneg.mpr lb) sign,
            mul_nonneg (sub_nonneg.mpr ub) sign]
        · right; have sn := le_of_not_ge sign
          constructor <;> linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr lb) sn,
            mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ub) sn]
      constructor
      · rcases choice s with h|h
        · exact ⟨_,lim s hs low (Or.inl rfl),h.1.trans u⟩
        · exact ⟨_,lim s hs high (Or.inr rfl),h.1.trans u⟩
      · rcases choice v with h|h
        · exact ⟨_,lim v hv high (Or.inr rfl),w.trans h.2⟩
        · exact ⟨_,lim v hv low (Or.inl rfl),w.trans h.2⟩
  have existsCorner : (corners P).toFinset.Nonempty := by
    clear snap valid
    induction P with
    | nil => simp [corners]
    | cons p P ih => rcases ih with ⟨s,hs⟩; exact ⟨_,List.mem_toFinset.mpr (List.mem_flatMap.mpr
        ⟨s,List.mem_toFinset.mp hs,List.mem_cons_self⟩)⟩
  have feasible L (hL : L ∈ corners P) : P.Forall₂ ok L := by
    clear snap existsCorner
    induction P generalizing L with
    | nil => have nilL : L=[] := by simpa [corners] using hL
             subst L; exact .nil
    | cons p P ih =>
      obtain ⟨u,hu,mem⟩ := List.mem_flatMap.mp hL
      have ja := valid p (by simp); have le : (ends p.1 p.2).1 ≤ (ends p.1 p.2).2 := by
        dsimp [ends]; exact max_le (le_min ja.1.1 ja.2.1)
          (le_min (by linarith [ja.2.2]) (by linarith [ja.1.2]))
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;>
        exact .cons ⟨rfl,rfl,by first | rfl | exact le,by first | rfl | exact le⟩
          (ih (fun q h ↦ valid q (by simp [h])) _ hu)
  obtain ⟨lo,hlo,minimal⟩ := exists_min_image _ (fun L ↦ value L f t) existsCorner
  obtain ⟨hi,hhi,maximal⟩ := exists_max_image _ (fun L ↦ value L f t) existsCorner
  refine ⟨fun a b c d L ↦ shift a b c d _ _,lo,List.mem_toFinset.mp hlo,hi,List.mem_toFinset.mp hhi,
    feasible _ (List.mem_toFinset.mp hlo),feasible _ (List.mem_toFinset.mp hhi),?_⟩
  intro L okL; obtain ⟨⟨u,hu,lower⟩,⟨v,hv,upper⟩⟩ := snap L okL f
  exact ⟨(minimal _ (List.mem_toFinset.mpr hu)).trans lower,
    upper.trans (maximal _ (List.mem_toFinset.mpr hv))⟩

end MathlibExt.Probability.PairedVoteCouplingExtrema

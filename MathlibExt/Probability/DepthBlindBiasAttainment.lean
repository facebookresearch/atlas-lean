/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# When independent depth biases attain a weak-source envelope

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, independent-bit and unpredictable-bit sources, pp. 170–171. Vadhan distinguishes sources
with independent bits from prefix-dependent bit biases. The simultaneous equality test for general
payoff trees is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.DepthBlindBiasAttainment

/-- **Finite payoff tree for a weak bit source.** A node reads one more bit, with
zero going left and one right. Leaves pay a real score. Branch-specific biases may use
the observed prefix; a depth-only bias uses no information about the values already seen.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, independent-bit and unpredictable-bit sources, pp. 170–171. Vadhan distinguishes
independent and prefix-dependent bit biases. This finite payoff model is defined here. -/
inductive Tree where
  | leaf (x : ℝ)
  | node (l r : Tree)

/-- **Expected payoff for one branch choice.** The right subtree receives weight $p$
and the left subtree weight $1-p$. For a probabilistic reading the bias must lie in $[0,1]$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, independent-bit and unpredictable-bit sources, pp. 170–171. Vadhan models the next bit by
a conditional probability. This affine score is the one-step conditional expectation. -/
def mix (p x y : ℝ) := (1-p)*x+p*y

/-- **Prefix-dependent payoff envelope.** At each node both subtrees may choose their
own continuation policies and the probability of taking the right child ranges from $l$ to $h$.
An affine score on a closed interval has its maximum at an endpoint.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, independent-bit and unpredictable-bit sources, pp. 170–171. Vadhan allows the next bit to
depend on the prefix. The payoff envelope is defined here. -/
noncomputable def envelope (l h : ℝ) : Tree → ℝ
  | .leaf x => x
  | .node a b =>
    max (mix l (envelope l h a) (envelope l h b)) (mix h (envelope l h a) (envelope l h b))

/-- **Expected payoff with one common bias at each depth.** The right probability
at a node of depth $d$ is $p_d$ and does not depend on the earlier bit values.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, independent-bit and unpredictable-bit sources, pp. 170–171. Vadhan discusses independent
bit sources. The depth-dependent score is defined here. -/
def score (p : ℕ → ℝ) (d : ℕ) : Tree → ℝ
  | .leaf x => x
  | .node a b => mix (p d) (score p (d+1) a) (score p (d+1) b)

/-- **Compatibility of a depth schedule with all strict branch preferences.**
At each node compare the two robust subtree payoffs. Require the upper endpoint for a
right advantage and the lower endpoint for a left advantage; ties impose no condition.
The criterion includes the corresponding requirements in both children.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, independent-bit and unpredictable-bit sources, pp. 170–171. Vadhan distinguishes
independent from prefix-dependent bits. This simultaneous equality condition is defined here. -/
def compatible (l h : ℝ) (p : ℕ → ℝ) (d : ℕ) : Tree → Prop
  | .leaf _ => True
  | .node a b => compatible l h p (d+1) a ∧ compatible l h p (d+1) b ∧
      (envelope l h a < envelope l h b → p d=h) ∧ (envelope l h b < envelope l h a → p d=l)

/-- **The robust tree value permits a depth-only optimum exactly at compatible nodes.**
At each node let the next right probability range between fixed endpoints strictly inside
zero and one. At the robust child values a strict right advantage requires the high endpoint,
and a strict left advantage the low endpoint. For a specified feasible sequence of biases,
its expected score reaches the prefix-adaptive maximum exactly when those requirements hold
at every node, including descendants of the less valuable child. The two-bit unequal-bits
payoff separates depth-only choices from adaptive ones at endpoints one quarter and three quarters.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, independent-bit and unpredictable-bit sources, pp. 170–171. Vadhan discusses
unpredictable bits and the parity obstruction. The all-node equality criterion for arbitrary real
payoff trees is proved here. -/
theorem attainment (T : Tree) (l h : ℝ) (interval : 0 < l ∧ l ≤ h ∧ h < 1) :
    let best := envelope l h; let pay := score; let valid := compatible l h
    (∀ p : ℕ → ℝ,(∀ i,l ≤ p i ∧ p i ≤ h) → pay p 0 T ≤ best T ∧
      (pay p 0 T=best T ↔ valid p 0 T)) ∧
      (∀ u v : ℝ,u∈Set.Icc (1/4:ℝ) (3/4) → v∈Set.Icc (1/4:ℝ) (3/4) →
        mix u (mix v 0 1) (mix v 1 0) < (3/4:ℝ)) ∧
      mix (1/2) (mix (3/4) 0 1) (mix (1/4) 1 0)=(3/4:ℝ) := by
  intro best pay valid
  have step (p x y : ℝ) (ok : l ≤ p ∧ p ≤ h) :
      let m := max (mix l x y) (mix h x y)
      mix p x y ≤ m ∧ (mix p x y=m ↔ (x < y → p=h) ∧ (y < x → p=l)) := by
    intro m; rcases lt_trichotomy x y with lt|eq|gt
    · have mono : StrictMono (fun t ↦ mix t x y) := by
        intro a b ab; dsimp [mix]; nlinarith [mul_pos (sub_pos.mpr ab) (sub_pos.mpr lt)]
      dsimp only [m]; rw [max_eq_right (mono.monotone interval.2.1)]
      exact ⟨mono.monotone ok.2,⟨fun e ↦ ⟨fun _ ↦ mono.injective e,fun g ↦ (lt.asymm g).elim⟩,
        fun e ↦ congrArg (fun t ↦ mix t x y) (e.1 lt)⟩⟩
    · subst y; have e t : mix t x x=x := by dsimp [mix]; ring
      simp [m,e]
    · have anti : StrictAnti (fun t ↦ mix t x y) := by
        intro a b ab; dsimp [mix]; nlinarith [mul_pos (sub_pos.mpr ab) (sub_pos.mpr gt)]
      dsimp only [m]; rw [max_eq_left (anti.antitone interval.2.1)]
      exact ⟨anti.antitone ok.1,⟨fun e ↦ ⟨fun g ↦ (gt.asymm g).elim,fun _ ↦ anti.injective e⟩,
        fun e ↦ congrArg (fun t ↦ mix t x y) (e.2 gt)⟩⟩
  constructor
  · intro p ok
    have go (T : Tree) (d : ℕ) : pay p d T ≤ best T ∧ (pay p d T=best T ↔ valid p d T) := by
      induction T generalizing d with
      | leaf x => exact ⟨le_rfl,by constructor <;> intro _ <;> trivial⟩
      | node a b ia ib =>
        obtain ⟨al,ae⟩ := ia (d+1); obtain ⟨bl,be⟩ := ib (d+1)
        obtain ⟨sl,se⟩ := step (p d) (best a) (best b) (ok d)
        let x := pay p (d+1) a; let y := pay p (d+1) b
        have pos := interval.1.trans_le (ok d).1; have lt := (ok d).2.trans_lt interval.2.2
        have diff : mix (p d) x y ≤ mix (p d) (best a) (best b) := by
          dsimp [mix,x,y]
          exact add_le_add (mul_le_mul_of_nonneg_left al (by linarith))
            (mul_le_mul_of_nonneg_left bl pos.le)
        refine ⟨diff.trans sl,?_⟩
        change mix (p d) x y=_ ↔ _ ∧ _ ∧ _ ∧ _
        constructor
        · intro eq; have same := diff.antisymm (sl.trans_eq eq.symm)
          have delta : (1-p d)*(best a-x)+p d*(best b-y)=0 := by
            dsimp [mix] at same; linear_combination -same
          have ax : x=best a := by
            by_contra! ne
            nlinarith [mul_pos (by linarith : 0 < 1-p d) (sub_pos.mpr (lt_of_le_of_ne al ne)),
              mul_nonneg pos.le (sub_nonneg.mpr bl)]
          have by' : y=best b := by
            by_contra ne; rw [ax,sub_self,mul_zero,zero_add] at delta
            exact (mul_pos pos (sub_pos.mpr (lt_of_le_of_ne bl ne))).ne' delta
          exact ⟨ae.mp ax,be.mp by',se.mp (same.symm.trans eq)⟩
        · rintro ⟨aa,bb,c⟩; rw [show x=best a from ae.mpr aa,show y=best b from be.mpr bb]
          exact se.mpr c
    exact go T 0
  · constructor; swap; · norm_num [mix]
    intro u v hu hv; dsimp [mix]; obtain ⟨u0,u1⟩ := hu; obtain ⟨v0,v1⟩ := hv
    nlinarith [mul_nonneg (sub_nonneg.mpr u0) (sub_nonneg.mpr v0),
      mul_nonneg (sub_nonneg.mpr u1) (sub_nonneg.mpr v1)]

end MathlibExt.Probability.DepthBlindBiasAttainment

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic

/-!
# The discrete Pitman transform with a hidden initial barrier

Walks are finite words read in chronological order. A probability for a word of length $n$
is therefore a full history probability, not just an endpoint probability.
-/

public section
namespace ProbabilityTheory.Pitman
open Finset
open scoped ENNReal NNReal

/-- **Lazy nearest-neighbour increments.** The three possible steps of the integer walk.

Source: W. Bryc and J. Wesołowski, *Pitman's discrete $2M-X$ theorem for arbitrary initial laws*,
[§1, (1.3)](https://arxiv.org/pdf/2304.07144v2#page=2). -/
inductive Step | up | hold | down deriving DecidableEq
open Step

/-- **Displacement of a walk word.** From zero, an up-step adds one, a down-step subtracts
one, and a holding step leaves the position unchanged.

Source: Bryc and Wesołowski, [§1, (1.3)](https://arxiv.org/pdf/2304.07144v2#page=2). -/
@[expose] def position : List Step → ℤ
  | [] => 0
  | up :: w => 1 + position w
  | hold :: w => position w
  | down :: w => -1 + position w

/-- **Running maximum of a walk word.** The maximum includes the initial position zero.

Source: Bryc and Wesołowski, [§1, (1.5)](https://arxiv.org/pdf/2304.07144v2#page=3). -/
@[expose] def peak : List Step → ℤ
  | [] => 0
  | up :: w => max 0 (1 + peak w)
  | hold :: w => peak w
  | down :: w => max 0 (-1 + peak w)

private lemma peak_nn (w : List Step) : 0 ≤ peak w := by
  induction w with
  | nil => rfl
  | cons s w ih => cases s <;> simp [peak, ih]

/-- **One Pitman step.** Given the present drawdown and the input increment, return the
observed increment and next drawdown. A new upward record is itself observed as an up-step.

Source: Bryc and Wesołowski, [§2.1, (2.5)](https://arxiv.org/pdf/2304.07144v2#page=8),
for the path transform. This is its one-step implementation. -/
@[expose] def step : ℕ → Step → Step × ℕ
  | 0, up => (up, 0)
  | d + 1, up => (down, d)
  | d, hold => (hold, d)
  | d, down => (up, d + 1)
private def undoStep : Step → ℕ → ℕ × Step
  | up, 0 => (0, up)
  | up, d + 1 => (d, down)
  | hold, d => (d, hold)
  | down, d => (d + 1, up)
private lemma left_step (d : ℕ) (s : Step) : undoStep (step d s).1 (step d s).2 = (d, s) := by
  cases s <;> cases d <;> simp [step, undoStep]
private lemma right_step (s : Step) (d : ℕ) : step (undoStep s d).1 (undoStep s d).2 = (s, d) := by
  cases s <;> cases d <;> simp [step, undoStep]

/-- **Pitman transform with an initial barrier.** Starting with drawdown $d$, return the
observed increments and final drawdown. At zero an upward input increases the maximum;
away from zero it decreases both the observed height and the drawdown. A downward input
always increases the drawdown and a holding input changes neither coordinate.

Source: Bryc and Wesołowski, [§1, (1.5); §2.1, (2.5)](https://arxiv.org/pdf/2304.07144v2#page=8),
for the generalized maximum transform. The word and terminal-drawdown encoding is used here. -/
@[expose] def transform (d : ℕ) : List Step → List Step × ℕ
  | [] => ([], d)
  | s :: w => let p := step d s
              let z := transform p.2 w
              (p.1 :: z.1, z.2)

private def decode (z : ℕ) : List Step → ℕ × List Step
  | [] => (z,[])
  | o :: w => let a := decode z w
              let b := undoStep o a.1
              (b.1, b.2 :: a.2)

private lemma decode_transform (w : List Step) (d : ℕ) :
    decode (transform d w).2 (transform d w).1 = (d, w) := by
  induction w generalizing d with
  | nil => rfl
  | cons s w ih => simp only [transform, decode, ih, left_step]
private lemma transform_decode (w : List Step) (z : ℕ) :
    transform (decode z w).1 (decode z w).2 = (w, z) := by
  induction w with
  | nil => rfl
  | cons o w ih => simp only [decode, transform, right_step, ih]

/-- **Inverse with a terminal drawdown.** Giving the initial drawdown and the input word
is equivalent to giving the output word and the terminal drawdown, with both drawdowns
allowed to range over the natural numbers. In particular, the output with its final drawdown
recovers the entire hidden input, not only its endpoint.

Source: Pitman, [§3, Lemma 3.1 and
proof](https://www.math.ku.dk/bibliotek/arkivet/preprints-fra-ims/1974/preprint_1974_-_no_6_pitman__j.w._-_one-dimensional_brownian_motion_and_the_three-dimensioal_bessel_process.pdf#page=20),
starts at one: his height $j$ is $h+1$ here. The full observed history and terminal maximum
recover the hidden path in the fair case. Bryc and Wesołowski, [Proposition 2.4,
(2.8)–(2.11)](https://arxiv.org/pdf/2304.07144v2#page=9), describe the inverse fibers of the
generalized transform. Here the terminal drawdown supplies the auxiliary data for unrestricted
input and output words. -/
def transformEquiv : (ℕ × List Step) ≃ (List Step × ℕ) where
  toFun p := transform p.1 p.2
  invFun p := decode p.2 p.1
  left_inv p := decode_transform p.2 p.1
  right_inv p := transform_decode p.1 p.2

/-- **Path formula for the discrete Pitman transform.** For any input prefix with endpoint
$S$ and running maximum $M$, the observed displacement equals $2(M-d)^+-S$ and the remaining
drawdown is $\max(d,M)-S$. In particular $d=0$ gives $2M-S$.

Source: Bryc and Wesołowski, [§1, (1.5)](https://arxiv.org/pdf/2304.07144v2#page=3), for the
observed displacement. The terminal-drawdown identity is recorded here as well. -/
theorem transform_position (d : ℕ) (w : List Step) :
    position (transform d w).1 = 2 * max 0 (peak w - d) - position w ∧
      ((transform d w).2 : ℤ) = max (d : ℤ) (peak w) - position w := by
  induction w generalizing d with
  | nil => simp [transform, position, peak]
  | cons s w ih =>
    have pos := peak_nn w
    cases s <;> cases d <;> simp only [transform, step, position, peak] <;>
      rw [(ih _).1, (ih _).2] <;> push_cast <;> simp only [max_def] <;>
      (try split_ifs) <;> (first | trivial | omega)

/-- **Valid observed path.** Starting from nonnegative height $g$, a word may not step below
zero. Its value is the final height when it is valid and `none` otherwise.

Source: Bryc and Wesołowski, [§1, (1.4)](https://arxiv.org/pdf/2304.07144v2#page=3). -/
@[expose] def finish (g : ℕ) : List Step → Option ℕ
  | [] => some g
  | up :: w => finish (g + 1) w
  | hold :: w => finish g w
  | down :: w => match g with | 0 => none | k + 1 => finish k w

/-- **Height of an admissible word.** On every valid path, the final height is the starting
height plus the sum of the observed increments.

Source: Bryc and Wesołowski, [§2.1, (2.2)](https://arxiv.org/pdf/2304.07144v2#page=7),
where the path is written as displacements from its initial level. -/
theorem finish_position {g h : ℕ} {w : List Step} (e : finish g w = some h) :
    (h : ℤ) = g + position w := by
  induction w generalizing g with
  | nil => simpa [finish, position] using congrArg (Option.map (fun n : ℕ ↦ (n : ℤ))) e.symm
  | cons s w ih =>
    cases s <;> cases g <;> simp only [finish, position] at e ⊢ <;>
      first | contradiction | (have H := ih e; push_cast at H ⊢; omega)

private lemma range_decode (g z : ℕ) (w : List Step) : (decode z w).1 ≤ g ↔
    ∃ h, finish g w = some h ∧ z ≤ h := by
  induction w generalizing g with
  | nil => simp [decode, finish]
  | cons o w ih =>
    cases o with
    | hold => simpa only [decode, undoStep, finish] using ih g
    | up => cases e : (decode z w).1 with
      | zero => simp [decode, undoStep, e, finish, ← ih]
      | succ k => simp [decode, undoStep, e, finish, ← ih]
    | down => cases g <;> simp [decode, undoStep, finish, ← ih]

private lemma length_decode (z : ℕ) (w : List Step) : (decode z w).2.length = w.length := by
  induction w <;> simp [decode, *]

private def delta : Step → ℤ | up => 1 | hold => 0 | down => -1
private lemma pos_cons (s : Step) (w : List Step) : position (s::w) = delta s + position w := by
  cases s <;> simp [position, delta]
private lemma peak_cons (s : Step) (w : List Step) : peak (s::w) = max 0 (delta s + peak w) := by
  cases s <;> simp [peak, delta, peak_nn w]

/-- **Maximum over all prefixes.** The running maximum of a finite word is attained by
some prefix, and no prefix has a higher position. The empty prefix is included.

Source: Bryc and Wesołowski, [§1, definition of $M_t$](https://arxiv.org/pdf/2304.07144v2#page=1),
using prefixes as the discrete time index. -/
theorem peak_isGreatest (w : List Step) :
    IsGreatest {x : ℤ | ∃ u : List Step, u <+: w ∧ position u = x} (peak w) := by
  induction w with
  | nil => simp [position, peak, IsGreatest, upperBounds]
  | cons s w ih =>
    obtain ⟨⟨u, hu, eq⟩, high⟩ := ih
    rw [peak_cons]; constructor
    · by_cases h : 0 ≤ delta s + peak w
      · exact ⟨s::u, (List.prefix_cons_inj s).2 hu, by rw [pos_cons, eq, max_eq_right h]⟩
      · exact ⟨[], List.nil_prefix, by rw [max_eq_left (le_of_not_ge h)]; rfl⟩
    · rintro _ ⟨v, hv, rfl⟩; cases v with
      | nil => exact le_max_left ..
      | cons t v =>
        obtain ⟨rfl, sub⟩ := List.cons_prefix_cons.1 hv
        have small : position v ≤ peak w := high ⟨v, sub, rfl⟩
        rw [pos_cons]; exact (add_le_add_right small _).trans (le_max_right ..)

/-- **Consistency under extending a path.** Processing a suffix resumes from the drawdown
at the end of the prefix. In particular the observed word on any prefix agrees with the
corresponding prefix of the longer transformed word.

Source: Bryc and Wesołowski, [§2, (2.5)](https://arxiv.org/pdf/2304.07144v2#page=8),
for the running-maximum transform; the compositional word formulation is derived here. -/
theorem transform_append (d : ℕ) (u v : List Step) : transform d (u++v) =
    ((transform d u).1 ++ (transform (transform d u).2 v).1,
      (transform (transform d u).2 v).2) := by
  induction u generalizing d with
  | nil => simp [transform]
  | cons s u ih => simp [transform, ih]

noncomputable section

/-- **Independent input word.** Read $n$ independent increments, each with mass function $p$,
in chronological order.

Source: Bryc and Wesołowski, [§1, (1.3)](https://arxiv.org/pdf/2304.07144v2#page=2). -/
@[expose] def iidWord (p : PMF Step) : ℕ → PMF (List Step)
  | 0 => PMF.pure []
  | n + 1 => p.bind fun s ↦ (iidWord p n).map (List.cons s)

/-- **Independent-increment path weight.** The product of the masses of the observed letters;
this is the untransformed walk's probability for that word at its own horizon.

Source: Bryc and Wesołowski, [§1, (1.3)](https://arxiv.org/pdf/2304.07144v2#page=2). -/
@[expose] def weight (p : PMF Step) (w : List Step) : ℝ≥0∞ := (w.map (fun s ↦ p s)).prod

private lemma cons_atom (μ : PMF (List Step)) (s t : Step) (w : List Step) :
    μ.map (List.cons s) (t::w) = if t = s then μ w else 0 := by
  classical
  rw [PMF.map_apply]; by_cases h : t = s <;> simp [h]
private lemma iid_atom (p : PMF Step) (n : ℕ) (w : List Step) :
    iidWord p n w = if w.length = n then weight p w else 0 := by
  classical
  induction n generalizing w with
  | zero => cases w <;> simp [iidWord, PMF.pure_apply, weight]
  | succ n ih => cases w with
    | nil => simp [iidWord, PMF.bind_apply, PMF.map_apply]
    | cons s w =>
      rw [iidWord, PMF.bind_apply]; simp only [cons_atom, mul_ite, mul_zero, ih]
      split_ifs <;> simp_all [weight]

private def Z (q : ℝ≥0) (h : ℕ) : ℝ≥0 := ∑ i ∈ range (h + 1), q ^ i
private lemma Zpos (q : ℝ≥0) (h : ℕ) : 0 < Z q h := by
  exact Finset.sum_pos' (fun _ _ ↦ bot_le) ⟨0, by simp, by simp⟩

/-- **Barrier distribution at initial height $g$.** For each integer $0\le d\le g$, the atom
$\Pr(D=d)$ has mass $q^d/(1+q+\cdots+q^g)$. Larger values have mass zero, so $\Pr(D\le g)=1$.
At $q=1$ the distribution is uniform.

Source: Bryc and Wesołowski, [Theorem 1.2, (1.6) and (1.9)](https://arxiv.org/pdf/2304.07144v2#page=3),
give the positive-ratio law with $q=\rho^2$. The displayed finite formula also covers $q=0$. -/
def barrier (q : ℝ≥0) (g : ℕ) : PMF ℕ :=
  PMF.ofFinset (fun z ↦ if z ≤ g then ↑(q ^ z / Z q g) else 0) (range (g + 1)) (by
    calc _ = ∑ z ∈ range (g + 1), (↑(q ^ z / Z q g) : ℝ≥0∞) := sum_congr rfl fun z hz ↦ by
               simp [show z ≤ g from Nat.lt_succ_iff.1 (mem_range.1 hz)]
         _ = 1 := by exact_mod_cast (show ∑ z ∈ range (g + 1), q ^ z / Z q g = 1 by
                       rw [← sum_div]; exact div_self (Zpos q g).ne'))
    (fun z hz ↦ by simp [show ¬ z ≤ g by simpa using hz])

/-- **Barrier atom.** At height parameter $g$, the mass at $z\le g$ is $q^z/(1+\cdots+q^g)$;
it is zero for $z>g$. The parameter is the initial height for a prior. It is the terminal
height when this family describes the drawdown conditioned on an observed history.

Source: Bryc and Wesołowski, [Theorem 1.2, (1.6) and (1.9)](https://arxiv.org/pdf/2304.07144v2#page=3),
give the positive-ratio law with $q=\rho^2$. The displayed finite formula also covers $q=0$. -/
theorem barrier_apply (q : ℝ≥0) (g z : ℕ) : barrier q g z =
    if z ≤ g then ↑(q ^ z / ∑ i ∈ range (g + 1), q ^ i) else 0 := by
  unfold barrier; rw [PMF.ofFinset_apply]; unfold Z; rfl

/-- **Joint transformed-path law.** Draw an initial drawdown independently of the $n$ iid
increments and retain the transformed word together with its terminal drawdown.

Source: Bryc and Wesołowski, [§1, (1.5); §2.1, (2.5)](https://arxiv.org/pdf/2304.07144v2#page=8),
for the independent barrier and transformed walk. The joint output also retains the hidden state. -/
@[expose] def joint (p : PMF Step) (prior : PMF ℕ) (n : ℕ) : PMF (List Step × ℕ) :=
  (prior.bind fun d ↦ (iidWord p n).map (Prod.mk d)).map fun x ↦ transform x.1 x.2

private lemma prod_atom (ν : PMF ℕ) (μ : PMF (List Step)) (z : ℕ) (w : List Step) :
    (ν.bind fun d ↦ μ.map (Prod.mk d)) (z, w) = ν z * μ w := by
  classical
  have g (d : ℕ) : μ.map (Prod.mk d) (z, w) = if z = d then μ w else 0 := by
    rw [PMF.map_apply]; by_cases h : z = d <;> simp [h]
  simp [PMF.bind_apply, g, mul_ite]
private lemma raw (p : PMF Step) (ν : PMF ℕ) (w : List Step) (z : ℕ) :
    joint p ν w.length (w, z) = ν (decode z w).1 * weight p (decode z w).2 := by
  classical
  change ((ν.bind fun d ↦ (iidWord p w.length).map (Prod.mk d)).map transformEquiv) (w, z) = _
  rw [PMF.map_apply, tsum_eq_single (transformEquiv.symm (w, z))]
  · simp only [Equiv.apply_symm_apply, ite_true]
    change (ν.bind fun d ↦ (iidWord p w.length).map (Prod.mk d))
      ((decode z w).1, (decode z w).2) = _
    rw [prod_atom, iid_atom, length_decode]; simp
  · intro a ha; exact ite_eq_right (fun h ↦ ha (transformEquiv.injective (by simpa using h.symm)))

private lemma weighted_inverse (p : PMF Step) (q : ℝ≥0)
    (bias : p down = q * p up) (w : List Step) (z : ℕ) :
    (q : ℝ≥0∞) ^ (decode z w).1 * weight p (decode z w).2 = weight p w * (q : ℝ≥0∞) ^ z := by
  have oneStep (s : Step) (j : ℕ) :
      (q : ℝ≥0∞) ^ (undoStep s j).1 * p (undoStep s j).2 = p s * (q : ℝ≥0∞) ^ j := by
    cases s <;> cases j <;> simp [undoStep, bias, pow_succ] <;> ring
  induction w with
  | nil => simp [decode, weight]
  | cons s w ih =>
    simp only [decode, weight, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc, oneStep, mul_assoc, ih, mul_assoc]

/-- **Joint fiber formula for the generalized Pitman transform.** Suppose down-steps have
$q$ times the mass of up-steps, and start with the truncated geometric barrier at $g$.
For an observed word $w$ ending validly at height $h$, the probability of $w$ and terminal
drawdown $z\le h$ is its independent-step weight times $q^z/(1+\cdots+q^g)$; all other
pairs have probability zero. Holding steps are allowed.

Source: Pitman, [§3, Lemma 3.1 and
proof](https://www.math.ku.dk/bibliotek/arkivet/preprints-fra-ims/1974/preprint_1974_-_no_6_pitman__j.w._-_one-dimensional_brownian_motion_and_the_three-dimensioal_bessel_process.pdf#page=20),
starts at one: his height $j$ is $h+1$ here. The full observed history and terminal maximum
recover the hidden path in the fair case. Bryc and Wesołowski, [Proposition 2.4,
(2.8)–(2.11)](https://arxiv.org/pdf/2304.07144v2#page=9), describe the inverse fibers of the
generalized transform. Bryc and Wesołowski, [Propositions
2.1–2.2](https://arxiv.org/pdf/2304.07144v2#page=7), give the observable word laws. The finite
joint formula records the terminal drawdown and includes the endpoint $q=0$. -/
theorem joint_apply (p : PMF Step) (q : ℝ≥0) (bias : p down = q * p up)
    (g : ℕ) (w : List Step) (z : ℕ) :
    joint p (barrier q g) w.length (w, z) =
      if ∃ h, finish g w = some h ∧ z ≤ h then
        weight p w * ↑(q ^ z / ∑ i ∈ range (g + 1), q ^ i) else 0 := by
  rw [raw]
  change (if (decode z w).1 ≤ g then (↑(q ^ (decode z w).1 / Z q g) : ℝ≥0∞) else 0) * _ = _
  split_ifs with h₁ h₂ h₂
  · change (↑(q ^ (decode z w).1 / Z q g):ℝ≥0∞) * _ = _ * (↑(q ^ z / Z q g):ℝ≥0∞)
    simp only [div_eq_mul_inv, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv (Zpos q g).ne'];
    calc _ = ((q : ℝ≥0∞) ^ (decode z w).1 * weight p (decode z w).2) * ((Z q g : ℝ≥0∞))⁻¹ := by ring
         _ = _ := by rw [weighted_inverse p q bias]; unfold Z; ring
  · exact (h₂ ((range_decode g z w).1 h₁)).elim
  · exact (h₁ ((range_decode g z w).2 h₂)).elim
  · simp

/-- **Probability of an observed Pitman history.** This is the mass of the transformed word
at its own horizon, with its terminal drawdown unobserved.

Source: Bryc and Wesołowski, [§2.1, Proposition 2.2](https://arxiv.org/pdf/2304.07144v2#page=8),
for the observable finite-dimensional law with an independent random barrier. -/
@[expose] def historyMass (p : PMF Step) (prior : PMF ℕ) (w : List Step) : ℝ≥0∞ :=
  ((joint p prior w.length).map Prod.fst) w

private lemma history_sum (p : PMF Step) (ν : PMF ℕ) (w : List Step) :
    historyMass p ν w = ∑' z : ℕ, joint p ν w.length (w, z) := by
  classical
  rw [historyMass, PMF.map_apply, tsum_prod', tsum_eq_single w]
  · simp
  · intro b hb; simp [Ne.symm hb]

private lemma factor (p : PMF Step) (q : ℝ≥0) (bias : p down = q * p up)
    (g h : ℕ) (w : List Step) (hw : finish g w = some h) (z : ℕ) :
    joint p (barrier q g) w.length (w, z) = (weight p w * ↑(Z q h / Z q g)) * barrier q h z := by
  rw [joint_apply _ _ bias, hw]; simp only [Option.some.injEq, exists_eq_left']
  change (if z ≤ h then _ else 0) = (_ * (↑(Z q h / Z q g):ℝ≥0∞)) *
    (if z ≤ h then (↑(q ^ z / Z q h):ℝ≥0∞) else 0)
  by_cases hz : z ≤ h
  · simp only [hz, ite_true, mul_assoc, ← ENNReal.coe_mul]; congr 2
    change q ^ z / Z q g = Z q h / Z q g * (q ^ z / Z q h)
    field_simp [(Zpos q g).ne', (Zpos q h).ne']
  · simp [hz]

/-- **Cylinder probabilities and the conditional drawdown.** At height $g$, initialize the
independent barrier with weights $1,q,\ldots,q^g$; down-steps have $q$ times the mass of
up-steps. For any admissible observed history ending at $h$, its mass is its raw step
weight times $(1+\cdots+q^h)/(1+\cdots+q^g)$. Joint mass with terminal drawdown $z$
factors as that history mass times the same barrier law at $h$. Thus the conditional law
given a positive-probability history depends only on the terminal height. For a symmetric
walk it is uniform on $0,\ldots,h$.

Source: Pitman, [§3, Lemma 3.1 and
proof](https://www.math.ku.dk/bibliotek/arkivet/preprints-fra-ims/1974/preprint_1974_-_no_6_pitman__j.w._-_one-dimensional_brownian_motion_and_the_three-dimensioal_bessel_process.pdf#page=20),
starts at one: his height $j$ is $h+1$ here. The full observed history and terminal maximum
recover the hidden path in the fair case. [Chapon and Chhaibi, Theorem
1.1](https://arxiv.org/pdf/1904.00894v4#page=2) states the fair conditional endpoint law with
the reflected sign convention. Bryc and Wesołowski, [proof of Theorem
1.1](https://arxiv.org/pdf/2304.07144v2#page=2), identify the uniform conditional drawdown, and
[Proposition 2.1, (2.2)](https://arxiv.org/pdf/2304.07144v2#page=7), gives the general path
mass. The geometric joint factorization here uses the finite-word encoding. -/
theorem history_and_drawdown (p : PMF Step) (q : ℝ≥0) (bias : p down = q * p up)
    {g h : ℕ} {w : List Step} (hw : finish g w = some h) :
    historyMass p (barrier q g) w = weight p w * ↑((∑ i ∈ range (h + 1), q ^ i) /
      (∑ i ∈ range (g + 1), q ^ i)) ∧ ∀ z, joint p (barrier q g) w.length (w, z) =
        historyMass p (barrier q g) w * barrier q h z := by
  have mass : historyMass p (barrier q g) w = weight p w * ↑(Z q h / Z q g) := by
    rw [history_sum]; simp_rw [factor p q bias g h w hw]
    rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  exact ⟨mass, fun z ↦ mass ▸ factor p q bias g h w hw z⟩

private lemma finish_append (g : ℕ) (w u : List Step) :
    finish g (w++u) = (finish g w).bind (fun h ↦ finish h u) := by
  induction w generalizing g with
  | nil => rfl
  | cons s w ih => cases s <;> cases g <;> simp [finish, ih]
private lemma impossible (p : PMF Step) (q : ℝ≥0) (bias : p down = q * p up)
    {g : ℕ} {w : List Step} (hw : finish g w = none) : historyMass p (barrier q g) w = 0 := by
  rw [history_sum]; simp_rw [joint_apply p q bias, hw]; simp

/-- **Discrete Pitman transition rule, including the boundary.** Conditional on any
positive-probability transformed history ending at height $h$, the chance of next letter $s$
is its input probability times the ratio of geometric sums at the new and old heights.
A down-step from zero has probability zero. The joint-mass formulation also holds on null
histories and does not require dividing by their probability.

Source: Pitman, [§3, Lemma 3.1 and
proof](https://www.math.ku.dk/bibliotek/arkivet/preprints-fra-ims/1974/preprint_1974_-_no_6_pitman__j.w._-_one-dimensional_brownian_motion_and_the_three-dimensioal_bessel_process.pdf#page=20),
starts at one: his height $j$ is $h+1$ here. The full observed history and terminal maximum
recover the hidden path in the fair case. Bryc and Wesołowski, [§1,
(1.1)–(1.4)](https://arxiv.org/pdf/2304.07144v2#page=1), credit Miyazaki and Tanaka, Proposition
2, for the biased nonholding transition. Their [Theorem
1.2](https://arxiv.org/pdf/2304.07144v2#page=3) covers positive up and down masses with holding
allowed; the zero-ratio endpoint is included here. -/
theorem history_snoc (p : PMF Step) (q : ℝ≥0) (bias : p down = q * p up)
    {g h : ℕ} {w : List Step} (hw : finish g w = some h) (s : Step) :
    historyMass p (barrier q g) (w ++ [s]) = historyMass p (barrier q g) w *
      (match finish h [s] with
       | none => 0
       | some k => p s * ↑((∑ i ∈ range (k + 1), q ^ i) / (∑ i ∈ range (h + 1), q ^ i))) := by
  have cat := finish_append g w [s]; rw [hw] at cat; simp only [Option.bind_some] at cat
  cases e : finish h [s] with
  | none => rw [impossible p q bias (cat.trans e), mul_zero]
  | some k =>
    rw [(history_and_drawdown p q bias (cat.trans e)).1, (history_and_drawdown p q bias hw).1]
    have prod : weight p (w++[s]) = weight p w * p s := by simp [weight]
    rw [prod]; change _ * (↑(Z q k / Z q g):ℝ≥0∞) = _ * (_ * (↑(Z q k / Z q h):ℝ≥0∞))
    have scale : (Z q k / Z q g) = (Z q h / Z q g) * (Z q k / Z q h) := by
      field_simp [(Zpos q h).ne', (Zpos q g).ne']
    rw [scale, ENNReal.coe_mul]; unfold Z; ring

/-- **Classical Pitman probabilities.** For a symmetric nearest-neighbour walk without
holding, after any observed history ending at $h$ the next transformed step has up
probability $(h+2)/(2(h+1))$ and down probability $h/(2(h+1))$. The factors multiply
the full history mass, so the identities also make sense on a null history. This holds
from any initial height $g$ with the hidden barrier uniform on $0,\ldots,g$.

Source: Pitman, [§3, Lemma 3.1 and
proof](https://www.math.ku.dk/bibliotek/arkivet/preprints-fra-ims/1974/preprint_1974_-_no_6_pitman__j.w._-_one-dimensional_brownian_motion_and_the_three-dimensioal_bessel_process.pdf#page=20),
starts at one: his height $j$ is $h+1$ here. The full observed history and terminal maximum
recover the hidden path in the fair case. [Chapon and Chhaibi, Theorem
1.1](https://arxiv.org/pdf/1904.00894v4#page=2) gives the reflected transition and the
conditional endpoint. Bryc and Wesołowski, [Theorem
1.1](https://arxiv.org/pdf/2304.07144v2#page=2), cover arbitrary fixed initial height with a
uniform barrier. -/
theorem fair_history_snoc (p : PMF Step) (hu : p up = 1 / 2) (hd : p down = 1 / 2)
    {g h : ℕ} {w : List Step} (hw : finish g w = some h) :
    historyMass p (barrier 1 g) (w ++ [up]) = historyMass p (barrier 1 g) w *
        (↑(((h : ℝ≥0) + 2) / (2 * (h + 1))) : ℝ≥0∞) ∧
    historyMass p (barrier 1 g) (w ++ [down]) = historyMass p (barrier 1 g) w *
        (↑((h : ℝ≥0) / (2 * (h + 1))) : ℝ≥0∞) := by
  have bias : p down = (1 : ℝ≥0) * p up := by simp [hu, hd]
  have half : (1 / 2 : ℝ≥0∞) = ↑(1 / 2 : ℝ≥0) := by norm_num
  constructor
  · rw [history_snoc p 1 bias hw, hu, half]; congr 1
    simp only [finish, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, ← ENNReal.coe_mul]
    norm_cast; push_cast; field_simp; ring
  · rw [history_snoc p 1 bias hw]; congr 1; cases h with
    | zero => norm_num [finish]
    | succ h =>
      simp only [finish, hd, half, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one,
        ← ENNReal.coe_mul]
      norm_cast; push_cast; field_simp

private lemma down_decode (n z : ℕ) :
    decode z (List.replicate n down) = (z + n, List.replicate n up) := by
  induction n with
  | zero => simp [decode]
  | succ n ih => simp [List.replicate_succ, decode, ih, undoStep, Nat.add_assoc]
/-- **Downward runs read the barrier tail.** For an arbitrary independent initial drawdown,
$n$ consecutive observed down-steps have probability $p_+^n\Pr(G\ge n)$. No constraint
on the other two step probabilities is needed.

Source: Bryc and Wesołowski, [§2.1, (2.4)](https://arxiv.org/pdf/2304.07144v2#page=8),
for the generalized transform path law. This special history identity is derived here,
including zero-probability steps. -/
theorem historyMass_replicate_down (p : PMF Step) (ν : PMF ℕ) (n : ℕ) :
    historyMass p ν (List.replicate n down) = (∑' z : ℕ, ν (z + n)) * p up ^ n := by
  rw [history_sum]; simp_rw [raw, down_decode]
  simp only [weight, List.map_replicate, List.prod_replicate]
  rw [ENNReal.tsum_mul_right]

/-- **Identification of the initial barrier.** If an up-step has positive probability, the
probabilities of *only the all-down output words*, at every length, determine the entire law
of an independent nonnegative integer initial barrier. Two such laws agree if and only if
all these history probabilities agree. No assumed finite support is needed.

Source: Bryc and Wesołowski, [Proposition 2.2, (2.4)](https://arxiv.org/pdf/2304.07144v2#page=8).
Specializing to an all-down word gives the barrier tail for positive step ratios. Identification
using just these words, for arbitrary priors and any positive up mass, follows here by taking
successive tail differences. -/
theorem prior_eq_iff_down_histories (p : PMF Step) (hp : p up ≠ 0) (μ ν : PMF ℕ) :
    μ = ν ↔ ∀ n : ℕ, historyMass p μ (List.replicate n down) =
      historyMass p ν (List.replicate n down) := by
  constructor
  · rintro rfl n; rfl
  · intro e
    let tail (ρ : PMF ℕ) (n : ℕ) := ∑' z : ℕ, ρ (z + n)
    have same (n : ℕ) : tail μ n = tail ν n := by
      have E := e n; rw [historyMass_replicate_down, historyMass_replicate_down] at E
      exact (ENNReal.mul_left_inj (pow_ne_zero _ hp)
        (ENNReal.pow_ne_top (PMF.apply_ne_top _ _))).1 E
    have stepTail (ρ : PMF ℕ) (n : ℕ) : tail ρ n = ρ n + tail ρ (n + 1) := by
      change (∑' j : ℕ, ρ (j + n)) = ρ n + ∑' j : ℕ, ρ (j + (n + 1))
      rw [tsum_eq_zero_add' (f := fun j : ℕ ↦ ρ (j + n)) CompleteLattice.summable]
      simp only [Nat.zero_add]
      congr 1; apply tsum_congr; intro j; congr 1; omega
    have finiteTail (ρ : PMF ℕ) (n : ℕ) : tail ρ n ≠ ⊤ := by
      induction n with
      | zero => simp [tail, PMF.tsum_coe]
      | succ n ih => intro eq; rw [stepTail, eq, add_top] at ih; exact ih rfl
    ext n; have E := same n; rw [stepTail μ n, stepTail ν n, same (n + 1)] at E
    exact (ENNReal.add_left_inj (finiteTail ν _)).1 E

private lemma mix_history (p : PMF Step) (π : PMF ℕ) (ν : ℕ → PMF ℕ) (w : List Step) :
    historyMass p (π.bind ν) w = ∑' g, π g * historyMass p (ν g) w := by
  simp_rw [history_sum, raw, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]; apply tsum_congr; intro g; apply tsum_congr; intro z; rw [mul_assoc]

/-- **Pitman's discrete representation for an arbitrary initial law.** Let $\pi$ be a law
on the nonnegative initial height and let the increment masses satisfy $p_- = q p_+$ with
$p_+>0$. Start the generalized Pitman transform with an independent barrier of law $\nu$.
Its observed increments have the finite-history probabilities of the geometric-sum Markov
walk started with law $\pi$ exactly when $\nu$ is the mixture under $\pi$ of the truncated
geometric barrier laws. Invalid paths from a given height contribute zero to the mixture.

Source: Bryc and Wesołowski, [Theorem 1.2, (1.4)–(1.6), and Proposition 2.1, (2.2)](https://arxiv.org/pdf/2304.07144v2#page=3),
for strictly positive up and down probabilities, including a possible holding probability.
The zero down-probability case and the finite-word PMF formulation are included here. -/
theorem initial_law_iff (p : PMF Step) (hp : p up ≠ 0) (q : ℝ≥0) (bias : p down = q * p up)
    (π ν : PMF ℕ) :
    (∀ w : List Step, historyMass p ν w = ∑' g, π g * (match finish g w with
      | none => 0
      | some h => weight p w * ↑((∑ i ∈ range (h + 1), q ^ i) / (∑ i ∈ range (g + 1), q ^ i)))) ↔
    ν = π.bind (barrier q) := by
  have path (w : List Step) : historyMass p (π.bind (barrier q)) w =
      ∑' g, π g * (match finish g w with
      | none => 0
      | some h => weight p w * ↑((∑ i ∈ range (h + 1), q ^ i) / (∑ i ∈ range (g + 1), q ^ i))) := by
    rw [mix_history]; apply tsum_congr; intro g; congr 1
    cases e : finish g w with
    | none => exact impossible p q bias e
    | some h => exact (history_and_drawdown p q bias e).1
  constructor
  · intro E; apply (prior_eq_iff_down_histories p hp _ _).2
    intro n; exact (E _).trans (path _).symm
  · rintro rfl; exact path

end
end ProbabilityTheory.Pitman

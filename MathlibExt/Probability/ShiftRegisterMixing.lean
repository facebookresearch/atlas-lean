/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import MathlibExt.Combinatorics.SimpleGraph.SpectralExpander
public import MathlibExt.Probability.MarkovMixing
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic

/-!
# Finite-time mixing of the uniform shift register

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Theorem 4.6 and Lemma 4.8, pp. 85–86. Vadhan relates collision mass, support and singular
expansion on regular directed graphs. The shift-register kernel, exact endpoint law and
finite-time mixing profile are proved here rather than consequences attributed to the theorem.
-/

public section

namespace MathlibExt.Probability.ShiftRegister

open Finset Matrix MathlibExt.Combinatorics.SpectralExpander

variable {A : Type*} {n t : ℕ}

/-- **Terminal register after a specified input word.** For an alphabet, a register $x$ of
length $n$, and $t$ chronologically ordered fresh symbols $w$, keep the last $n$ symbols of
the concatenation $xw$. This includes empty registers and inputs longer than the register.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Theorem 4.6, p. 85, treats general regular digraphs; the explicit shift-register dynamics
are constructed here. -/
@[expose] def run (x : Fin n → A) (w : Fin t → A) (i : Fin n) : A :=
  if h : i.val + t < n then x ⟨i.val + t, h⟩ else w ⟨i.val + t - n, by omega⟩

private abbrev shift (x : Fin n → A) (a : A) := run x (fun _ : Fin 1 ↦ a)

private lemma snoc (x : Fin n → A) (w : Fin t → A) (a : A) :
    run x (Fin.snoc w a) = shift (run x w) a := by
  funext i; by_cases old : i.val + 1 < n
  · dsimp only [shift, run]; rw [dite_eq_left old]
    by_cases h : i.val + (t + 1) < n
    · rw [dite_eq_left h, dite_eq_left (by omega)]; congr 1; ext; simp; omega
    · rw [dite_eq_right h, dite_eq_right (by omega)]
      let j : Fin t := ⟨i.val + 1 + t - n, by omega⟩
      have e : (⟨i.val + (t + 1) - n, by omega⟩ : Fin (t + 1)) = j.castSucc := by
        ext; dsimp [j]; omega
      rw [e, Fin.snoc_castSucc]
  · dsimp only [shift, run]; rw [dite_eq_right old, dite_eq_right (by omega)]
    have e : (⟨i.val + (t + 1) - n, by omega⟩ : Fin (t + 1)) = Fin.last t := by ext; simp; omega
    rw [e, Fin.snoc_last]

private lemma short_inj (x : Fin n → A) (h : t ≤ n) : Function.Injective (run x (t := t)) := by
  intro w v e; funext j
  let i : Fin n := ⟨n - t + j.val, by omega⟩
  have z := congrFun e i
  simp only [run, dite_eq_right (show ¬i.val + t < n by dsimp [i]; omega)] at z
  convert z using 1 <;> congr 1 <;> ext <;> dsimp [i] <;> omega

variable (A) [Fintype A] [DecidableEq A] [Nonempty A]
omit [DecidableEq A] in
private lemma qpos : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos

/-- **Normalized one-step shift kernel.** On words of length $n$ over a finite nonempty alphabet
of size $q$ with decidable equality, append one uniformly sampled letter, dropping the oldest.
Each entry counts producing letters divided by $q$; even at $n=0$ all letters are counted.
Rows are origins, columns destinations, and matrix times a column acts on future observables.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Theorem 4.6, p. 85, concerns directed regular walks; this specific normalized kernel is
supplied here, not stated in the source. -/
@[expose] noncomputable def kernel (n : ℕ) : Matrix (Fin n → A) (Fin n → A) ℝ := fun x y ↦
  (∑ a : A, if run x (fun _ : Fin 1 ↦ a) = y then (1 : ℝ) else 0) / (Fintype.card A : ℝ)

omit [Nonempty A] in
private lemma once (f : (Fin n → A) → ℝ) (x : Fin n → A) :
    (kernel A n *ᵥ f) x = (∑ a : A, f (shift x a)) / (Fintype.card A : ℝ) := by
  simp only [mulVec, dotProduct, kernel, div_mul_eq_mul_div, ← sum_div, sum_mul,
    ite_mul, one_mul, zero_mul]
  rw [sum_comm]; simp

omit [Nonempty A] in
/-- **Matrix powers sum an observable over input streams.** Let $A$ be a finite alphabet of size
$q$ with decidable equality (it may be empty), $P$ the one-step kernel on length-$n$ words, $f$
a real observable on those words, $x$ a start and $t \ge 0$. Then $(P^t f)(x)$ equals the sum of
$f(\mathrm{run}(x, w))$ over all ordered input words $w \in A^t$, divided by $q^t$ (with
division by zero read as zero). The probabilistic reading is in `row_law`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Theorem 4.6, p. 85, provides the general spectral-walk context. This exact path evaluation
follows by appending one independent letter at a time. -/
theorem action (f : (Fin n → A) → ℝ) (x : Fin n → A) (t : ℕ) :
    (kernel A n ^ t *ᵥ f) x = (∑ w : Fin t → A, f (run x w)) / ((Fintype.card A : ℝ)) ^ t := by
  induction t generalizing f with
  | zero =>
    have z (w : Fin 0 → A) : run x w = x := by funext i; simp [run]
    simp [z]
  | succ t ih =>
    rw [pow_succ, ← mulVec_mulVec, ih]; simp_rw [once]
    rw [← (Fin.snocEquiv (fun _ : Fin (t + 1) ↦ A)).sum_comp, Fintype.sum_prod_type_right]
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk, snoc, ← sum_div, div_div, pow_succ]; ring

/-- **Reachable cylinder.** On finite words over a finite alphabet with decidable equality,
the cylinder of $x$ at time $t$ is the set of words $\mathrm{run}(x, w)$ for all input words
$w$ of length $\min(t,n)$, that is, the words obtained from $x$ by shifting and filling the last
$\min(t,n)$ symbols freely.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Definition 4.7, p. 85, defines the positive support. For a nonempty alphabet, `row_law`
identifies this cylinder with that support. -/
@[expose] def cylinder (x : Fin n → A) (t : ℕ) := univ.image (run x (t := min t n))

omit [Nonempty A] in
/-- **Suffix-prefix compatibility and cylinder size.** For a finite alphabet of size $q$ with
decidable equality (it may be empty), a length-$n$ word $y$ belongs to the cylinder of $x$ at time
$t$ exactly when $y_i=x_{i+t}$ for every $i$ with $i+t<n$, and the cylinder has $q^{\min(t,n)}$
elements, for every $t≥0$. This is a counting statement only; its link with transition
probabilities is `row_law`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Definition 4.7 and Lemma 4.8, pp. 85–86, concern support and collision. The suffix
criterion and size are computed for this register here. -/
theorem support (x y : Fin n → A) (t : ℕ) :
    (y ∈ cylinder A x t ↔ ∀ (i : Fin n) (h : i.val + t < n), y i = x ⟨i.val + t, h⟩) ∧
    (cylinder A x t).card = (Fintype.card A) ^ (min t n) := by
  let m := min t n
  have hm : m ≤ n := min_le_right ..
  constructor
  · constructor
    · rintro hy i h; obtain ⟨w, _, rfl⟩ := mem_image.mp hy
      have ht : t ≤ n := by omega
      simp [min_eq_left ht, run, h]
    · intro hy; let w (j : Fin m) := y ⟨n - m + j.val, by omega⟩
      apply mem_image.mpr ⟨w, mem_univ _, ?_⟩; funext i; change run x w i = y i
      dsimp only [run]; split_ifs with h
      · have ht : t ≤ n := by dsimp [m] at h; omega
        have eq : m = t := min_eq_left ht
        rw [hy i (by omega)]; congr 1; ext; dsimp; omega
      · dsimp [w]; congr 1; ext; dsimp; omega
  · rw [cylinder, card_image_of_injective _ (short_inj x (min_le_right t n))]; simp

omit [Nonempty A] in
private lemma indicator (M : Matrix (Fin n → A) (Fin n → A) ℝ) (x y : Fin n → A) :
    (M *ᵥ (fun z ↦ if z = y then 1 else 0)) x = M x y := by simp [mulVec, dotProduct, mul_ite]

omit [Nonempty A] in
private lemma short (x y : Fin n → A) (t : ℕ) (ht : t ≤ n) :
    (kernel A n ^ t) x y = if y ∈ cylinder A x t then ((Fintype.card A : ℝ) ^ t)⁻¹ else 0 := by
  have S : cylinder A x t = univ.image (run x (t := t)) := by unfold cylinder; rw [min_eq_left ht]
  rw [← indicator A (kernel A n ^ t) x y, action, S]; split_ifs with h
  · obtain ⟨v, _, rfl⟩ := mem_image.mp h
    simp only [(short_inj x ht).eq_iff]; simp
  · have e (w : Fin t → A) : run x w ≠ y := by
      intro eq; apply h; exact mem_image.mpr ⟨w, mem_univ _, eq⟩
    simp [e]

private lemma sat (x y : Fin n → A) (s : ℕ) :
    (kernel A n ^ (s + n)) x y = ((Fintype.card A : ℝ) ^ n)⁻¹ := by
  have law (z : Fin n → A) : (kernel A n ^ n) z y = ((Fintype.card A : ℝ) ^ n)⁻¹ := by
    rw [short A z y n le_rfl, ite_eq_left]; apply ((support A z y n).1).mpr; intro i h; omega
  rw [pow_add, Matrix.mul_apply]; simp_rw [law, ← sum_mul]
  have tot := action A (fun _ : Fin n → A ↦ (1 : ℝ)) x s
  simp only [mulVec, dotProduct, mul_one, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow] at tot
  rw [tot]; field_simp [(qpos A).ne']

/-- **Exact row law at every time.** For every length $n$, time $t$, and register start $x$
over a finite nonempty alphabet of size $q$ with decidable equality, the entry $(P^t)_{x,y}$ is
$q^{-\min(t,n)}$ if $y$ lies in the cylinder of $x$ at time $t$ and $0$ otherwise. By `action`,
this row is the law of the register started at $x$ after $t$ independent uniform letters, so
that law is uniform on the cylinder; in particular every row of $P^t$ is uniform for $t \ge n$,
including on the unique empty word at $n=0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Definition 4.7 and Lemma 4.8, pp. 85–86, give general support and collision notions; this
full time profile follows from the actual register powers. -/
theorem row_law (x y : Fin n → A) (t : ℕ) : (kernel A n ^ t) x y =
    if y ∈ cylinder A x t then ((Fintype.card A : ℝ) ^ (min t n))⁻¹ else 0 := by
  rcases le_total t n with h | h
  · simpa [min_eq_left h] using short A x y t h
  · have eq := sat A x y (t - n); rw [Nat.sub_add_cancel h] at eq
    rw [eq, min_eq_right h, ite_eq_left]; apply ((support A x y t).1).mpr; intro i hi; omega

/-- **Exact collision and total-variation profiles.** For a length-$n$ shift register over a
finite nonempty alphabet of size $q$ with decidable equality, put $m=\min(t,n)$. From every
point start the collision probability after $t$ steps is $1/q^m$, and the total variation
distance `MarkovMixing.tvDist` from the time-$t$ row to the uniform law is $1-q^m/q^n$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Definition 4.7 and Lemma 4.8, pp. 85–86, define collision probability and characterize
equality in the support bound. The time-dependent collision and variation formulas for this
concrete register are obtained here. -/
theorem profiles (x : Fin n → A) (t : ℕ) : let k := (Fintype.card A : ℝ) ^ (min t n)
    let N := (Fintype.card A : ℝ) ^ n; let p := (kernel A n ^ t) x
    (∑ y, p y ^ 2) = k⁻¹ ∧ MarkovMixing.tvDist p (fun _ ↦ N⁻¹) = 1 - k / N := by
  intro k N p; let S := cylinder A x t
  have cc : (S.card : ℝ) = k := by dsimp [S, k]; exact_mod_cast (support A x x t).2
  have tot : (Fintype.card (Fin n → A) : ℝ) = N := by simp [N]
  have hk : 0 < k := pow_pos (qpos A) _; have hN : 0 < N := pow_pos (qpos A) _
  have bound : k ≤ N := by rw [← cc, ← tot]; exact_mod_cast S.card_le_univ
  have co : (Sᶜ.card : ℝ) = N - k := by rw [card_compl, Nat.cast_sub S.card_le_univ, cc, tot]
  have on (y) (h : y ∈ S) : p y = k⁻¹ := (row_law A x y t).trans (ite_eq_left h)
  have off (y) (h : y ∈ Sᶜ) : p y = 0 := (row_law A x y t).trans (ite_eq_right (mem_compl.mp h))
  constructor
  · rw [← sum_add_sum_compl S]; simp +contextual [on, off, cc]
    field_simp
  · rw [MarkovMixing.tvDist_eq_sum_abs_sub_div_two, ← sum_add_sum_compl S]
    simp +contextual [on, off, cc, co, abs_of_nonneg (inv_nonneg.mpr hN.le),
      abs_of_nonneg (sub_nonneg.mpr ((inv_le_inv₀ hN hk).mpr bound))]
    field_simp; ring

private lemma rows (s : ℕ) (x : Fin n → A) : ∑ y, (kernel A n ^ s) x y = 1 := by
  have h := action A (fun _ : Fin n → A ↦ (1 : ℝ)) x s
  simpa [mulVec, dotProduct,(qpos A).ne'] using h

private lemma late (x y : Fin n → A) (ht : n ≤ t) :
    (kernel A n ^ t) x y = ((Fintype.card A : ℝ) ^ n)⁻¹ := by
  simpa [Nat.sub_add_cancel ht] using sat A x y (t - n)

/-- **The uniform law is stationary.** On the finite word space of any length over a finite
nonempty alphabet with decidable equality, the normalized register kernel has nonnegative
entries and both its row and column sums are one. No symmetry is asserted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Theorem 4.6, p. 85, treats regular directed walks. Here double stochasticity of the actual
kernel follows from its uniform power. -/
theorem stochastic (n : ℕ) : kernel A n ∈ doublyStochastic ℝ (Fin n → A) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun x y ↦ ?_, fun x ↦ by simpa using rows A 1 x, fun y ↦ ?_⟩
  · unfold kernel; positivity
  · let x : Fin n → A := Classical.arbitrary _
    have e := late A x y (Nat.le_succ n); rw [pow_succ, Matrix.mul_apply] at e
    simp_rw [late A x _ le_rfl, ← mul_sum] at e
    have hn : ((Fintype.card A : ℝ) ^ n)⁻¹ ≠ 0 := by positivity
    exact mul_left_cancel₀ hn (e.trans (mul_one _).symm)

/-- **Nilpotence on centered real observables.** With a finite nonempty alphabet and decidable
equality, the $n$th power of the length-$n$ kernel sends every real zero-sum observable to
zero. Thus any eigenvalue attached to a nonzero centered real eigenfunction is zero, even
though this need not give strict singular contraction before time $n$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Theorem 4.6, p. 85, uses spectral contraction for directed walks. The exact annihilation
and eigenvalue obstruction are derived here. -/
theorem collapse (f : (Fin n → A) → ℝ) (hf : ∑ x, f x = 0) :
    kernel A n ^ n *ᵥ f = 0 ∧ ∀ r : ℝ, f ≠ 0 → kernel A n *ᵥ f = r • f → r = 0 := by
  have zero : kernel A n ^ n *ᵥ f = 0 := by
    funext x
    simp only [mulVec, dotProduct, late A _ _ le_rfl, ← mul_sum, hf, mul_zero, Pi.zero_apply]
  refine ⟨zero, fun r hn he ↦ ?_⟩
  have e (k : ℕ) : kernel A n ^ k *ᵥ f = r ^ k • f := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, he, smul_smul, pow_succ]
  by_contra hr; exact hn ((smul_eq_zero.mp ((e n).symm.trans zero)).resolve_left (pow_ne_zero _ hr))

omit [Nonempty A] [DecidableEq A] in
private lemma coord (i : Fin n) (g : A → ℝ) :
    (∑ x : Fin n → A, g (x i)) = (Fintype.card A : ℝ) ^ (n - 1) * ∑ a, g a := by
  rw [← (Equiv.piSplitAt i (fun _ ↦ A)).symm.sum_comp, Fintype.sum_prod_type]
  simp [Equiv.piSplitAt_symm_apply, Fintype.card_subtype_compl, ← mul_sum]

/-- **An explicit old-symbol mode is isometric up to the last shift.** For a finite nonempty
alphabet with decidable equality and distinct letters $a,b$, take $t<n$. The observable that
scores $+1$ for $a$, $-1$ for $b$, and zero otherwise at the first coordinate has mean zero
and positive squared norm. Its $t$-step image reads exactly the same score at coordinate $t$
of the starting word. The squared counting norms are equal.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Theorem 4.6, p. 85, uses a centered spectral parameter. This singular obstruction for the
register is proved here using a retained coordinate. -/
theorem witness (a b : A) (hab : a ≠ b) (ht : t < n) :
    let g (z : A) : ℝ := (if z = a then 1 else 0) - (if z = b then 1 else 0)
    let f (x : Fin n → A) := g (x ⟨0, by omega⟩)
    let u := kernel A n ^ t *ᵥ f
    (∑ x, f x) = 0 ∧ 0 < f ⬝ᵥ f ∧ u = (fun x ↦ g (x ⟨t, ht⟩)) ∧ u ⬝ᵥ u = f ⬝ᵥ f := by
  intro g f u
  have e : u = (fun x ↦ g (x ⟨t, ht⟩)) := by
    funext x; rw [show u x = _ from action A f x t]
    simp [f, run, ht,(qpos A).ne']
  refine ⟨?_, ?_, e, ?_⟩
  · dsimp only [f]; rw [coord]; simp [g, sum_sub_distrib]
  · apply sum_pos' (fun _ _ ↦ mul_self_nonneg _)
    exact ⟨fun _ ↦ a, mem_univ _, by simp [f, g, hab]⟩
  · rw [e]; change (∑ x : Fin n → A, (fun z ↦ g z * g z) (x ⟨t, ht⟩)) =
      ∑ x : Fin n → A, (fun z ↦ g z * g z) (x ⟨0, by omega⟩)
    exact (coord A (⟨t, ht⟩ : Fin n) (fun z ↦ g z * g z)).trans
      (coord A (⟨0, by omega⟩ : Fin n) _).symm

open scoped Matrix.Norms.L2Operator in
omit [Nonempty A] in
/-- **Least centered singular bound for every matrix power.** On length-$n$ words over a
finite alphabet with at least two letters and decidable equality, the smallest nonnegative
Euclidean contraction bound for $P^t$ on real zero-sum observables equals one if $t<n$ and
zero if $t≥n$. This includes $n=0$ and makes no identification of singular and eigenvalues.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Theorem 4.6, p. 85, gives an implication from singular contraction to expansion. This exact
threshold is calculated here for the shift register. -/
theorem optimal [Nontrivial A] (n t : ℕ) :
    IsLeast {l : ℝ | 0 ≤ l ∧ IsSpectralBound (kernel A n ^ t) l} (if t < n then 1 else 0) := by
  split_ifs with ht
  · have ds := (doublyStochastic ℝ _).pow_mem (stochastic A n) t
    refine ⟨⟨zero_le_one, fun x _ ↦ ?_⟩, ?_⟩
    · have h := Matrix.l2_opNorm_mulVec (kernel A n ^ t) ((EuclideanSpace.equiv _ ℝ).symm x)
      have h' := h.trans (mul_le_of_le_one_left (norm_nonneg _)
        (Matrix.l2_opNorm_le_one_of_mem_doublyStochastic ds))
      have sq := pow_le_pow_left₀ (norm_nonneg _) h' 2
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at sq
      simpa [dotProduct, pow_two] using sq
    · intro l hl; obtain ⟨a, b, hab⟩ := exists_pair_ne A
      obtain ⟨hm, pos, _, eq⟩ := witness A a b hab ht
      have z := hl.2 _ hm; rw [eq] at z
      have one : 1 ≤ l ^ 2 := (le_mul_iff_one_le_left pos).mp z
      exact (sq_le_sq₀ zero_le_one hl.1).mp (by simpa using one)
  · refine ⟨⟨le_rfl, fun f hf ↦ ?_⟩, fun _ h ↦ h.1⟩
    have h : kernel A n ^ t *ᵥ f = 0 := by
      funext x; simp only [mulVec, dotProduct, late A _ _ (Nat.le_of_not_gt ht),
        ← mul_sum, hf, mul_zero, Pi.zero_apply]
    simp [h]

end MathlibExt.Probability.ShiftRegister

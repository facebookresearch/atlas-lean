/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
# A finite chain observed at successive returns to a subset

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and the random-walk matrix, pp. 35–36. Vadhan defines a half-probability
hitting threshold and describes one-step graph-walk evolution. The return kernel and its
stationary-law calculations are proved here and are not identified with the hitting threshold.
-/

public section

namespace MathlibExt.Probability.ObservedReturn

open Matrix Finset

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable (P : Matrix (A ⊕ B) (A ⊕ B) ℝ)
private abbrev U := P.toBlocks₁₁
private abbrev V := P.toBlocks₁₂
private abbrev W := P.toBlocks₂₁
private abbrev Q := P.toBlocks₂₂

/-- **Escape test on hidden states.** Split finite states into observed $A$ and hidden $B$,
with decidable equality, and let $Q=P_{BB}$ be the hidden block of a real matrix $P$. The test
asks that for every hidden start $x \in B$, including hidden states that no observed state
reaches, there is a finite $k$ (depending on $x$) at which the row sum of $Q^k$ at $x$ is
strictly less than one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 p. 35 uses visits by a fixed horizon. This killed-block escape test for
the embedded-chain calculation is supplied here. -/
@[expose] def Escapes : Prop := ∀ x : B, ∃ k : ℕ, ∑ y, (P.toBlocks₂₂ ^ k) x y < 1

/-- **Weight from a hidden vertex through prescribed hidden arrivals to the observed exit.**
For a finite row kernel on $A⊕B$, starting at $x∈B$, multiply transition probabilities along
$n$ further hidden vertices and the final step to $j∈A$. For $n=0$ this is the direct exit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 p. 36 describes row transitions; this hidden-only word weight encodes first rather than
unrestricted return paths. -/
@[expose] def exitWord (j : A) : (n : ℕ) → B → (Fin n → B) → ℝ
  | 0, x, _ => P (.inr x) (.inl j)
  | n + 1, x, w => P (.inr x) (.inr (w 0)) * exitWord j n (w 0) (fun k ↦ w k.succ)

/-- **Kernel at positive return times.** For any real matrix $P$ on the finite split $A⊕B$
with decidable equality, with blocks $U=P_{AA}$, $V=P_{AB}$, $W=P_{BA}$ and $Q=P_{BB}$, this is
the matrix $U+V(I-Q)^{-1}W$ on $A$, where $(I-Q)^{-1}$ is Mathlib's matrix inverse (the zero
matrix when $I-Q$ is singular). Only when $P$ is stochastic and passes the escape test on every
hidden start do `excursions` and `stochastic` identify it with the sum of first-return path
weights after at least one step and show it is stochastic; outside these hypotheses it is not
identified with a return law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 pp. 35–36 gives the hitting and transition conventions; this return-kernel formula is
derived here. -/
@[expose] noncomputable def observed : Matrix A A ℝ :=
  P.toBlocks₁₁ + P.toBlocks₁₂ * ((1 - P.toBlocks₂₂)⁻¹ * P.toBlocks₂₁)

omit [Fintype A] [DecidableEq A] in
private lemma word (j : A) (n : ℕ) (x : B) :
    (∑ w, exitWord P j n x w) = (Q P ^ n * W P) x j := by
  induction n generalizing x with
  | zero => simp [exitWord]; rfl
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ B)).sum_comp, Fintype.sum_prod_type]
    rw [pow_succ', Matrix.mul_assoc, Matrix.mul_apply]; apply sum_congr rfl; intro y _
    change ∑ w, exitWord P j (n + 1) x (Fin.cons y w) = _
    simp only [exitWord, Fin.cons_zero, Fin.cons_succ, ← mul_sum, ih]; rfl

private lemma positive (hp : P ∈ rowStochastic ℝ _) (n : ℕ) (x y : B) : 0 ≤ (Q P ^ n) x y := by
  induction n generalizing x with
  | zero => simp [Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]; exact sum_nonneg fun _ _ ↦
      mul_nonneg (nonneg_of_mem_rowStochastic hp) (ih _)

private lemma inverse (hp : P ∈ rowStochastic ℝ _) (he : Escapes P) : IsUnit (1 - Q P).det := by
  apply ((1 - Q P).isUnit_iff_isUnit_det).mp; apply mulVec_injective_iff_isUnit.mp
  suffices ker : ∀ f : B → ℝ, (1 - Q P) *ᵥ f = 0 → f = 0 by
    intro x y e; exact sub_eq_zero.mp (ker _ (by rw [mulVec_sub, e, sub_self]))
  intro f hf; by_contra hn; obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
  let _ : Nonempty B := ⟨x⟩; obtain ⟨m, hm⟩ := Finite.exists_max fun b ↦ |f b|
  have pos : 0 < |f m| := (abs_pos.mpr hx).trans_le (hm x)
  have fix : Q P *ᵥ f = f := (sub_eq_zero.mp (by simpa only [sub_mulVec, one_mulVec] using hf)).symm
  have e (k : ℕ) : Q P ^ k *ᵥ f = f := by
    induction k with | zero => simp | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, fix]
  obtain ⟨k, hk⟩ := he m
  have b : |f m| ≤ (∑ z, (Q P ^ k) m z)*|f m| := by
    conv_lhs => rw [← e k]
    apply (abs_sum_le_sum_abs ..).trans; rw [sum_mul]; apply sum_le_sum; intro i _
    rw [abs_mul, abs_of_nonneg (positive P hp ..)]
    exact mul_le_mul_of_nonneg_left (hm _) (positive P hp ..)
  nlinarith only [b, mul_pos (sub_pos.mpr hk) pos]

private abbrev H (n : ℕ) := Q P ^ n * W P
private noncomputable abbrev Z := (1 - Q P)⁻¹ * W P
private lemma nonnegH (hp : P ∈ rowStochastic ℝ _) (n : ℕ) (x : B) (j : A) : 0 ≤ H P n x j :=
  sum_nonneg fun _ _ ↦ mul_nonneg (positive P hp ..) (nonneg_of_mem_rowStochastic hp)
private lemma rowOut (hp : P ∈ rowStochastic ℝ _) (x : B) :
    (∑ j, W P x j) + ∑ y, Q P x y = 1 :=
  (Fintype.sum_sum_type _).symm.trans (sum_row_of_mem_rowStochastic hp (.inr x))
private lemma rowIn (hp : P ∈ rowStochastic ℝ _) (i : A) :
    (∑ j, U P i j) + ∑ y, V P i y = 1 :=
  (Fintype.sum_sum_type _).symm.trans (sum_row_of_mem_rowStochastic hp (.inl i))

private lemma summableH (hp : P ∈ rowStochastic ℝ _) (x : B) (j : A) :
    Summable fun n ↦ H P n x j := by
  have fin (n : ℕ) : (∑ k ∈ range n, H P k *ᵥ 1) + Q P ^ n *ᵥ 1 = (1 : B → ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have out : W P *ᵥ 1 + Q P *ᵥ 1 = 1 := funext fun a ↦ by
        simpa only [Pi.add_apply, mulVec, dotProduct, Pi.one_apply, mul_one] using rowOut P hp a
      have part := congrArg (fun v ↦ Q P ^ n *ᵥ v) out
      simp only [mulVec_add, mulVec_mulVec, ← pow_succ] at part
      rw [sum_range_succ, add_assoc]; exact part ▸ ih
  apply summable_of_sum_range_le (fun n ↦ nonnegH P hp n x j) (c := 1); intro n
  have e := congrFun (fin n) x
  simp only [Pi.add_apply, Finset.sum_apply, mulVec, dotProduct, Pi.one_apply, mul_one] at e
  apply (sum_le_sum (fun k _ ↦ single_le_sum (fun a _ ↦ nonnegH P hp k x a) (mem_univ j))).trans
  linarith only [e, sum_nonneg (s := univ) (fun y _ ↦ positive P hp n x y)]

private lemma sums (hp : P ∈ rowStochastic ℝ _) (he : Escapes P) :
    (fun (x : B) (j : A) ↦ ∑' n, H P n x j) = Z P := by
  let S : Matrix B A ℝ := fun x j ↦ ∑' n, H P n x j
  have id : (1 - Q P) * S = W P := by
    rw [Matrix.sub_mul, Matrix.one_mul]; ext x j; rw [Matrix.sub_apply]; apply sub_eq_iff_eq_add.mpr
    change (∑' n, H P n x j) = _
    rw [(summableH P hp x j).tsum_eq_zero_add]; simp only [H, pow_zero, Matrix.one_mul]; congr 1
    have split n : (Q P ^ (n + 1) * W P) x j = ∑ y, Q P x y * H P n y j := by
      rw [pow_succ', Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [split]; rw [Summable.tsum_finsetSum (fun y _ ↦ (summableH P hp y j).mul_left _)]
    simp only [tsum_mul_left]; rfl
  change S = (1 - Q P)⁻¹ * W P
  rw [← id, ← Matrix.mul_assoc, nonsing_inv_mul _ (inverse P hp he), Matrix.one_mul]

/-- **Excursion sum for the observed kernel.** For finite observed and hidden state types
with decidable equalities, a nonnegative stochastic row kernel and hidden escape, $I-Q$ is
invertible. An entry of the observed kernel is its direct one-step probability plus the
sum over a first hidden vertex, all numbers of further hidden steps, and all hidden-only
words, of the product of the step probabilities through the first observed exit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 p. 35 uses the event of a visit. The positive-return path sum and identification with the
inverse outside block are derived here, not stated there. -/
theorem excursions (hp : P ∈ rowStochastic ℝ _) (he : Escapes P) :
    (1 - P.toBlocks₂₂).det ≠ 0 ∧ (∀ x j, Summable (fun n ↦ ∑ w, exitWord P j n x w)) ∧
    ∀ i j : A, observed P i j = P (.inl i) (.inl j) +
      ∑ y : B, P (.inl i) (.inr y) * ∑' n, ∑ w, exitWord P j n y w := by
  refine ⟨(inverse P hp he).ne_zero,(fun x j ↦ ?_), fun i j ↦ ?_⟩
  · simpa only [word] using summableH P hp x j
  · simp_rw [word]; have s := sums P hp he
    change U P i j + (V P * Z P) i j = _; rw [Matrix.mul_apply]; congr 1
    apply sum_congr rfl; intro y _; rw [← congrFun (congrFun s y) j]; rfl

private lemma solve (hp : P ∈ rowStochastic ℝ _) (he : Escapes P) :
    (1 - Q P) * Z P = W P := mul_nonsing_inv_cancel_left _ _ (inverse P hp he)

/-- **Almost sure exit and a stochastic return kernel.** For finite observed and hidden states
with decidable equality and a stochastic real row matrix satisfying the finite escape test,
the hidden first-exit matrix $(I-Q)^{-1}W$ is nonnegative and each row sums to one. Thus the
next observation exists with probability one, and its transition matrix is stochastic.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 pp. 35–36 gives finite-walk context. The normalization and termination proof for arbitrary
finite hidden blocks are supplied here. -/
theorem stochastic (hp : P ∈ rowStochastic ℝ _) (he : Escapes P) :
    let F := (1 - P.toBlocks₂₂)⁻¹ * P.toBlocks₂₁
    (∀ x j, 0 ≤ F x j) ∧ (∀ x, ∑ j, F x j = 1) ∧ observed P ∈ rowStochastic ℝ A := by
  intro F
  have pos (x j) : 0 ≤ F x j := by
    rw [← show Z P x j = F x j from rfl, ← congrFun (congrFun (sums P hp he) x) j]
    exact tsum_nonneg fun n ↦ nonnegH P hp n x j
  have ones : F *ᵥ 1 = 1 := by
    apply mulVec_injective_iff_isUnit.mpr ((1 - Q P).isUnit_iff_isUnit_det.mpr (inverse P hp he))
    rw [mulVec_mulVec, show (1 - Q P) * F = _ from solve P hp he, sub_mulVec, one_mulVec]
    funext x; simp only [mulVec, dotProduct, Pi.one_apply, Pi.sub_apply, mul_one]
    exact eq_sub_of_add_eq (rowOut P hp x)
  refine ⟨pos, fun x ↦ by
    simpa only [mulVec, dotProduct, Pi.one_apply, mul_one] using congrFun ones x,
    mem_rowStochastic_iff_sum.mpr ⟨fun i j ↦ ?_, fun i ↦ ?_⟩⟩
  · exact add_nonneg (nonneg_of_mem_rowStochastic hp) (sum_nonneg fun x _ ↦
      mul_nonneg (nonneg_of_mem_rowStochastic hp) (pos x j))
  · have e : (observed P *ᵥ 1) i = 1 := by
      change ((U P + V P * F) *ᵥ 1) i = _
      rw [add_mulVec, ← mulVec_mulVec, ones]; simpa [mulVec, dotProduct] using rowIn P hp i
    simpa only [mulVec, dotProduct, Pi.one_apply, mul_one] using e

/-- **Stationarity of the renormalized restriction.** On finite split states with decidable
equality, suppose a real stochastic kernel passes hidden escape and a nonnegative stationary
probability row $π$ gives the observed set mass $m>0$. Then $π_i/m$ on observed states is a
nonnegative stationary probability row for the positive-return kernel. No detailed balance
or irreducibility is assumed. The proof does not use the unit total mass of $π$; it does use
stochasticity and the escape test, through the invertibility of $I-Q$, together with
stationarity, nonnegativity and positive mass on the observed set.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 p. 36 describes row evolution. The preservation of the restricted stationary law through
arbitrarily long hidden excursions is derived here. -/
theorem stationary (hp : P ∈ rowStochastic ℝ _) (he : Escapes P) (π : A ⊕ B → ℝ)
    (hn : ∀ x, 0 ≤ π x) (_h1 : ∑ x, π x = 1) (hs : π ᵥ* P = π)
    (hm : 0 < ∑ i : A, π (.inl i)) :
    let u (i : A) := π (.inl i) / ∑ k : A, π (.inl k)
    (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1 ∧ u ᵥ* observed P = u := by
  intro u; let a (i : A) := π (.inl i); let b (j : B) := π (.inr j)
  have inEq : a ᵥ* U P + b ᵥ* W P = a := by
    funext i; have e := congrFun hs (.inl i)
    rw [vecMul, dotProduct, Fintype.sum_sum_type] at e; exact e
  have outEq : a ᵥ* V P = b ᵥ* (1 - Q P) := by
    rw [vecMul_sub, vecMul_one]; apply eq_sub_of_add_eq
    funext j; have e := congrFun hs (.inr j)
    rw [vecMul, dotProduct, Fintype.sum_sum_type] at e; exact e
  have keep : a ᵥ* observed P = a := by
    change a ᵥ* (U P + V P * Z P) = _
    rw [vecMul_add, ← vecMul_vecMul, outEq, vecMul_vecMul, solve, inEq] <;> assumption
  refine ⟨fun _ ↦ div_nonneg (hn _) hm.le, by simp [u, ← sum_div, hm.ne'], ?_⟩
  have eq : u = (∑ k, a k)⁻¹ • a := by funext i; simp [u, a, div_eq_inv_mul]
  rw [eq, smul_vecMul, keep]

/-- **Reversibility survives observation.** On finite observed and hidden sets with decidable
equality, take a real stochastic kernel passing the escape test. Any real weights satisfying
detailed balance for the full kernel satisfy it, on restriction, for the positive-return
kernel. For a probability law, dividing both sides by the same observed mass gives detailed
balance with the conditional stationary law; no division by individual weights is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 p. 36 gives row-walk context only. The detailed-balance identity for the induced kernel is
proved here from the hidden-block equations. -/
theorem reversible (hp : P ∈ rowStochastic ℝ _) (he : Escapes P) (π : A ⊕ B → ℝ)
    (h : ∀ x y, π x * P x y = π y * P y x) (i j : A) :
    π (.inl i) * observed P i j = π (.inl j) * observed P j i := by
  let X := diagonal (fun i : A ↦ π (.inl i)); let Y := diagonal (fun j : B ↦ π (.inr j))
  have u : X * U P = (U P)ᵀ * X := by
    ext i j; rw [diagonal_mul, mul_diagonal]; exact (h _ _).trans (mul_comm ..)
  have v : X * V P = (W P)ᵀ * Y := by
    ext i j; rw [diagonal_mul, mul_diagonal]; exact (h _ _).trans (mul_comm ..)
  have w : Y * W P = (V P)ᵀ * X := by
    ext i j; rw [diagonal_mul, mul_diagonal]; exact (h _ _).trans (mul_comm ..)
  have q : Y * Q P = (Q P)ᵀ * Y := by
    ext i j; rw [diagonal_mul, mul_diagonal]; exact (h _ _).trans (mul_comm ..)
  let L := 1 - Q P
  have l : Y * L = Lᵀ * Y := by simp [L, mul_sub, sub_mul, transpose_sub, q]
  have ht : IsUnit Lᵀ.det := by rw [det_transpose]; exact inverse P hp he
  have inv : Y * L⁻¹ = L⁻¹ᵀ * Y := calc
    _ = Lᵀ⁻¹ * (Lᵀ * (Y * L⁻¹)) := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ ht, one_mul]
    _ = L⁻¹ᵀ * Y := by
      rw [← Matrix.mul_assoc Lᵀ Y, ← l, mul_nonsing_inv_cancel_right _ _ (inverse P hp he),
        transpose_nonsing_inv]
  have full : X * observed P = (observed P)ᵀ * X := by
    change X * (U P + V P * (L⁻¹ * W P)) = (U P + V P * (L⁻¹ * W P))ᵀ * X
    rw [mul_add, transpose_add, add_mul, u]; congr 1
    rw [← Matrix.mul_assoc, v, Matrix.mul_assoc, ← Matrix.mul_assoc Y, inv, Matrix.mul_assoc, w]
    simp [transpose_mul, Matrix.mul_assoc]
  have eq := congrFun (congrFun full i) j
  rw [diagonal_mul, mul_diagonal, transpose_apply, mul_comm (observed P j i)] at eq; exact eq

/-- **Eliminating one state explicitly sums its holding loop.** For a finite observed type
with decidable equality, a stochastic real row kernel on $A⊕\{h\}$ and $P_{hh}<1$, its observed
entry is $P_{ij}+P_{ih}P_{hj}/(1-P_{hh})$. The second term includes arbitrarily many holds
at the hidden state before the next observed sample; the escape test holds in one step.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 pp. 35–36 gives the graph-walk setting, not this explicit elimination formula, which is
computed here. -/
theorem single (M : Matrix (A ⊕ Unit) (A ⊕ Unit) ℝ) (hp : M ∈ rowStochastic ℝ _)
    (h : M (.inr ()) (.inr ()) < 1) (i j : A) : observed M i j = M (.inl i) (.inl j) +
      M (.inl i) (.inr ()) * M (.inr ()) (.inl j) / (1 - M (.inr ()) (.inr ())) := by
  have esc : Escapes M := by intro x; cases x; use 1; rw [pow_one, Fintype.sum_unique]; exact h
  let F : Matrix Unit A ℝ := Z M
  have mat : (1 - Q M) * F = W M := solve M hp esc
  have eq := congrFun (congrFun mat ()) j
  rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.sub_apply, Matrix.one_apply_eq] at eq
  change (1 - M (.inr ()) (.inr ())) * Z M () j = M (.inr ()) (.inl j) at eq
  have sol := (eq_div_iff (sub_pos.mpr h).ne').mpr ((mul_comm ..).trans eq)
  change U M i j + (V M * Z M) i j = _
  rw [Matrix.mul_apply, Fintype.sum_unique, sol, mul_div_assoc]; rfl

/-- **Order independence of two successive single-state eliminations.** Let $M$ be a real
square matrix indexed by any type $T$, and let $a,b,i,j \in T$ be arbitrary indices. Write
$T_h(M)_{xy}=M_{xy}+M_{xh}M_{hy}/(1-M_{hh})$. If $1-M_{aa}$, $1-M_{bb}$ and
$(1-M_{aa})(1-M_{bb})-M_{ab}M_{ba}$ are positive, then $1-T_a(M)_{bb}$ and $1-T_b(M)_{aa}$ are
positive and $T_b(T_a(M))_{ij}=T_a(T_b(M))_{ij}$. No finiteness, stochasticity or
distinctness is assumed. In the walk interpretation, $M$ is a stochastic kernel, $a$ and $b$
are distinct hidden states and $i,j$ are retained endpoints.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 pp. 35–36 gives row-walk context; the commutation of the two excursion eliminations is
derived here. -/
theorem two_orders {T : Type*} (M : Matrix T T ℝ) (a b i j : T)
    (ha : 0 < 1 - M a a) (hb : 0 < 1 - M b b)
    (det : 0 < (1 - M a a) * (1 - M b b) - M a b * M b a) :
    let cut (N : Matrix T T ℝ) (h : T) : Matrix T T ℝ :=
      fun x y ↦ N x y + N x h * N h y / (1 - N h h)
    0 < 1 - cut M a b b ∧ 0 < 1 - cut M b a a ∧ cut (cut M a) b i j = cut (cut M b) a i j := by
  intro cut; let D := (1 - M a a) * (1 - M b b) - M a b * M b a
  have da : 1 - cut M a b b = D / (1 - M a a) := by dsimp [cut, D]; field_simp; ring
  have db : 1 - cut M b a a = D / (1 - M b b) := by dsimp [cut, D]; field_simp; ring
  refine ⟨da ▸ div_pos det ha, db ▸ div_pos det hb, ?_⟩
  change _ + _ / (1 - cut M a b b) = _ + _ / (1 - cut M b a a)
  rw [da, db]; dsimp only [cut]; field_simp [show D ≠ 0 from det.ne']; dsimp [D]; ring

end MathlibExt.Probability.ObservedReturn

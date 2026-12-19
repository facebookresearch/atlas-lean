/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RotationMap
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-!
# Short returns on the prime cycle with inverse chords

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.1, Construction 4.26, p. 104. Vadhan gives the adjacency rule with zero fixed under inversion
and describes expansion. The short-return identities and exceptional-prime counts are local
results; this formalization does not prove a uniform spectral gap.

Readings of the trace identities (not part of their statements): by `return_probability`, the
trace of the $n$th power of the adjacency matrix is the number of pairs of a start and a word of
$n$ port labels that returns to the start. In these counts the three immediate backtracks at each
vertex give the term $3p$ of the second moment, and both oriented choices of a pair of coincident
ports are counted. For the third moment, the all-forward and all-backward words close only at
$p=3$, and words with two translations and one inversion bring in the discriminant eight. At
$p=2$ the adjacency matrix has one inversion loop at each vertex and two labels to the other
vertex, and the traces $2,10,26$ do not come from the odd-prime formulas evaluated at two.
-/

public section

namespace MathlibExt.Combinatorics.InverseChord

open Finset Matrix RotationMap

variable (p : ℕ) [Fact p.Prime]

/-- **Translation and inversion ports.**
On the residues modulo a prime $p$, the two Boolean shift labels go to $x+1$ and $x-1$ and
return on each other's labels. The third port goes to $x^{-1}$ (zero fixed) and returns on
itself. Degree is three even if moves coincide; each fixed port contributes one to its row.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.1, Construction 4.26, p. 104, specifies the three neighbors and the zero convention. Here
port incidences are retained as a multigraph. -/
@[expose] def graph : RotationMap (ZMod p) (Option Bool) where
  rot
    | (x, none) => (x⁻¹, none)
    | (x, some true) => (x + 1, some false)
    | (x, some false) => (x - 1, some true)
  rot_rot := by rintro ⟨x, _ | b⟩; · simp
                cases b <;> simp

private abbrev F := ZMod p
private noncomputable abbrev A := (graph p).adjMatrix
private noncomputable def tab (f : F p → F p) : Matrix (F p) (F p) ℝ :=
  fun x y ↦ if f x = y then 1 else 0
private noncomputable abbrev shift (a : F p) := tab p (· + a)
private noncomputable abbrev flip := tab p (·⁻¹)
private noncomputable abbrev cycle := shift p 1 + shift p (-1)

private lemma tab_mul (f g : F p → F p) : tab p f * tab p g = tab p (g ∘ f) := by
  ext x y; simp only [Matrix.mul_apply, tab, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ,
    ite_true, Function.comp_apply]

private lemma shifts (a b : F p) : shift p a * shift p b = shift p (a + b) := by
  rw [shift, shift, tab_mul]; congr 1; funext x; exact add_assoc ..

private lemma shift_zero : shift p 0 = 1 := by ext x y; simp [shift, tab, Matrix.one_apply]
private lemma flip_flip : flip p * flip p = 1 := by
  rw [tab_mul]; ext x y; simp [tab, Matrix.one_apply]

private lemma matrix_eq : A p = cycle p + flip p := by
  apply Matrix.ext_iff_mulVec.mpr; intro f; funext u
  rw [adjMatrix_mulVec_apply]; simp only [Fintype.sum_option, Fintype.sum_bool, graph, cycle,
    Matrix.add_apply, add_mul, sum_add_distrib, shift, flip, tab, mulVec, dotProduct, ite_mul,
    one_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true, sub_eq_add_neg]; ring

/-- **Inverse chords giving loops or coincident translation ports.**
For any residue $x$ modulo a prime, inversion fixes exactly $0,1,-1$ (a set, not three distinct
vertices in characteristic two). For each nonzero shift $a$, the inverse and translation
endpoints coincide exactly when $x^2+ax=1$. Taking $a=1,-1$ gives the two collision tests.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.1, Construction 4.26, p. 104, defines the endpoints; the loop classification and
endpoint-coincidence equations are derived here. -/
theorem collisions (x : ZMod p) : (x⁻¹ = x ↔ x = 0 ∨ x = 1 ∨ x = -1) ∧
    ∀ a : ZMod p, a ≠ 0 → (x⁻¹ = x + a ↔ x ^ 2 + a * x = 1) := by
  by_cases hx : x = 0
  · subst x; simp [eq_comm]
  have eq (y : F p) : x⁻¹ = y ↔ x * y = 1 := by
    constructor
    · rintro rfl; exact mul_inv_cancel₀ hx
    · intro e; calc x⁻¹ = x⁻¹ * (x * y) := by rw [e, mul_one]
                    _ = y := by rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul]
  constructor
  · simp only [eq, ← sq, sq_eq_one_iff, hx, false_or]
  · intro a _; rw [eq]; ring_nf

/-- **Two-step return count at a fixed residue.**
For a prime $p$ and start $x$, exactly three label pairs immediately retrace their first
port. Add two for each equality $x^{-1}=x+1$ or $x^{-1}=x-1$, and two more when $2=0$
in the field. This is the diagonal entry at $x$ of the square of the adjacency matrix of
`graph p`, which counts port multiplicities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.1, Construction 4.26, p. 104, defines three moves. The fixed-start coincidence corrections
here count ports rather than distinct neighbors. -/
theorem local_second (x : ZMod p) : ((graph p).adjMatrix ^ 2) x x =
    3 + (if (2 : ZMod p) = 0 then 2 else 0) + (if x⁻¹ = x + 1 then 2 else 0) +
      (if x⁻¹ = x - 1 then 2 else 0) := by
  have act (y : F p) (f : F p → ℝ) : (A p *ᵥ f) y = f (y⁻¹) + (f (y + 1) + f (y - 1)) := by
    rw [adjMatrix_mulVec_apply, Fintype.sum_option, Fintype.sum_bool]; rfl
  have pp : x + 1 + 1 = x ↔ (2 : F p) = 0 := by constructor <;> intro h <;> linear_combination h
  have mm : x - 1 - 1 = x ↔ (2 : F p) = 0 := by constructor <;> intro h <;> linear_combination -h
  have a : x⁻¹ + 1 = x ↔ x⁻¹ = x - 1 := by constructor <;> intro h <;> linear_combination h
  have b : x⁻¹ - 1 = x ↔ x⁻¹ = x + 1 := by constructor <;> intro h <;> linear_combination h
  have key := congrFun (mulVec_single_one ((A p) ^ 2) x) x
  rw [sq, ← mulVec_mulVec] at key
  simp only [act, Pi.single_apply, inv_inv, sub_add_cancel, add_sub_cancel_right, ite_true,
    pp, mm, a, b, inv_eq_iff_eq_inv (a := x + 1), inv_eq_iff_eq_inv (a := x - 1),
    eq_comm (a := x + 1) (b := x⁻¹), eq_comm (a := x - 1) (b := x⁻¹)] at key
  change ((A p) ^ 2) x x = _; rw [sq]; change _ = (A p * A p) x x at key
  rw [← key]; split_ifs <;> norm_num

private lemma shift_trace (a : F p) : (shift p a).trace = if a = 0 then p else 0 := by
  by_cases h : a = 0
  · simp [h, shift_zero, Matrix.trace_one]
  · simp [Matrix.trace, Matrix.diag, shift, tab, h]

private lemma fixed_trace (hp : p ≠ 2) : (flip p).trace = 3 := by
  classical
  have hne : (-1 : ZMod p) ≠ 1 :=
    Ring.neg_one_ne_one_of_char_ne_two (by simpa only [ZMod.ringChar_zmod_n] using hp)
  have eq : (univ.filter fun x : F p ↦ x⁻¹ = x) = {0, 1, -1} := by
    ext x; simpa only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      using (collisions p x).1
  change (∑ x : F p, if x⁻¹ = x then (1 : ℝ) else 0) = 3
  rw [sum_boole, eq]; simp [hne.symm]

-- Complete the square; 2x - a is a bijection even at the repeated - root prime p = 5.
private lemma mixed (hp : p ≠ 2) (a : F p) (ha : a ≠ 0) (t : ℤ) (ht : (t : F p) = a ^ 2 + 4) :
    (flip p * shift p a).trace = 1 + (legendreSym p t : ℝ) := by
  classical
  have h2 : (2 : F p) ≠ 0 := Ring.two_ne_zero (by simpa only [F, ZMod.ringChar_zmod_n] using hp)
  let e := (Equiv.mulLeft₀ (2 : F p) h2).trans (Equiv.addRight (-a))
  have he (x : F p) : e x = 2 * x - a := by simp [e, sub_eq_add_neg, Equiv.addRight]
  have hc : (univ.filter fun x : F p ↦ x⁻¹ + a = x).card =
      {x : F p | x ^ 2 = (t : F p)}.toFinset.card := by
    apply card_equiv e; intro x
    simp only [mem_filter, mem_univ, true_and, Set.mem_toFinset, Set.mem_ofPred_eq, he, ht]
    have co := (collisions p x).2 (-a) (neg_ne_zero.mpr ha)
    rw [show x⁻¹ + a = x ↔ x⁻¹ = x + (-a) by constructor <;> intro h <;> linear_combination h, co]
    constructor
    · intro h; linear_combination 4 * h
    · intro h; apply (mul_left_cancel₀ (mul_ne_zero h2 h2)); linear_combination h
  have hh := legendreSym.card_sqrts p hp t
  rw [← hc] at hh
  rw [tab_mul]; change (∑ x : F p, if x⁻¹ + a = x then (1 : ℝ) else 0) = _
  rw [sum_boole]; exact_mod_cast (hh.trans (add_comm ..))

private lemma sq_trace (X Y : Matrix (F p) (F p) ℝ) : ((X + Y) ^ 2).trace =
    (X * X).trace + 2 * (Y * X).trace + (Y * Y).trace := by
  simp only [sq, add_mul, mul_add, trace_add]; rw [trace_mul_comm X Y]; ring

private lemma cube_trace (X Y : Matrix (F p) (F p) ℝ) : ((X + Y) ^ 3).trace =
    (X ^ 3).trace + 3 * ((X * X) * Y).trace + 3 * ((Y * Y) * X).trace + (Y ^ 3).trace := by
  simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, trace_add]
  have a := trace_mul_cycle X Y X; have b := trace_mul_cycle Y X X
  have c := trace_mul_cycle X Y Y; have d := trace_mul_cycle Y X Y
  linarith

private lemma cycle_sq : cycle p * cycle p = shift p 2 + shift p (-2) + 1 + 1 := by
  simp only [cycle, add_mul, mul_add, shifts]; norm_num [shift_zero]; abel

/-- **First and second trace moments at odd primes.**
For the three-port adjacency $A$ on an odd prime cycle with inverse chords,
$\operatorname{tr} A=3$ and $\operatorname{tr}(A^2)=3p+4(1+(5/p))$, where $(5/p)$ is the
Legendre symbol (zero when $p=5$). Here $A$ is the adjacency matrix of `graph p`, which counts
port multiplicities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.1, Construction 4.26, p. 104, defines the three moves. These exact finite traces and the
discriminant-five correction are proved here. -/
theorem first_two (hp : p ≠ 2) : (graph p).adjMatrix.trace = 3 ∧
    ((graph p).adjMatrix ^ 2).trace = 3 * (p : ℝ) + 4 * (1 + (legendreSym p 5 : ℝ)) := by
  have h2 : (2 : F p) ≠ 0 := Ring.two_ne_zero (by simpa only [F, ZMod.ringChar_zmod_n] using hp)
  have h1 := mixed p hp 1 one_ne_zero 5 (by norm_num)
  have hn := mixed p hp (-1) (neg_ne_zero.mpr one_ne_zero) 5 (by norm_num)
  rw [← show A p = (graph p).adjMatrix from rfl, matrix_eq]; constructor
  · simp [cycle, trace_add, shift_trace, fixed_trace p hp]
  · rw [sq_trace, cycle_sq, flip_flip]; simp only [cycle, mul_add, trace_add, h1, hn,
      trace_one, ZMod.card, shift_trace, h2, neg_ne_zero.mpr h2, ite_false]; ring

/-- **Third labeled return moment at odd primes.**
For an odd prime $p$, the trace of the cube of the three-port adjacency is
$27+6(8/p)+2p\,\mathbf1_{p=3}$, where $(8/p)$ is the Legendre symbol and the adjacency matrix
of `graph p` counts port multiplicities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.1, Construction 4.26, p. 104, specifies the graph. The three-step moment, cyclic word
classification, and exceptional terms are computed here. -/
theorem third (hp : p ≠ 2) : ((graph p).adjMatrix ^ 3).trace =
    27 + 6 * (legendreSym p 8 : ℝ) + (if p = 3 then 2 * (p : ℝ) else 0) := by
  have h2 : (2 : F p) ≠ 0 := Ring.two_ne_zero (by simpa only [F, ZMod.ringChar_zmod_n] using hp)
  have one := mixed p hp 2 h2 8 (by norm_num)
  have neg := mixed p hp (-2) (neg_ne_zero.mpr h2) 8 (by norm_num)
  have hc : (cycle p).trace = 0 := by simp [cycle, trace_add, shift_trace]
  have h3 : (3 : F p) = 0 ↔ p = 3 := by
    rcases eq_or_ne p 3 with rfl | h
    · exact ⟨fun _ ↦ rfl, fun _ ↦ by exact_mod_cast ZMod.natCast_self 3⟩
    · simpa [h] using (show (3 : F p) ≠ 0 by exact_mod_cast ZMod.prime_ne_zero p 3 h)
  have hc3 : ((cycle p) ^ 3).trace = if p = 3 then 2 * (p : ℝ) else 0 := by
    rw [pow_succ, sq, cycle_sq, cycle]; simp only [add_mul, mul_add, one_mul, shifts, trace_add]
    norm_num [shift_trace, h3]; split_ifs <;> simp_all; ring
  have hi3 : ((flip p) ^ 3).trace = 3 := by rw [pow_succ, sq, flip_flip, one_mul, fixed_trace p hp]
  rw [← show A p = (graph p).adjMatrix from rfl, matrix_eq, cube_trace, hc3, hi3, flip_flip,
    one_mul, hc, trace_mul_comm, cycle_sq]
  simp only [mul_add, trace_add, mul_one, one, neg, fixed_trace p hp]; ring

/-- **The second adjacency moment by residue modulo five.**
For every odd prime $p$, the trace of the square of the adjacency matrix of `graph p` (port
multiplicities counted, not normalized by three) is $3p$ plus eight if $p\equiv1,4\pmod5$, plus
four if $p\equiv0\pmod5$ (the prime five), and plus zero otherwise.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.1, Construction 4.26, p. 104, specifies the graph. The mod-five split follows here from the
calculated discriminant and quadratic reciprocity. -/
theorem second_by_residue (hp : p ≠ 2) : ((graph p).adjMatrix ^ 2).trace =
    3 * (p : ℝ) + (if p % 5 = 0 then 4 else if p % 5 = 1 ∨ p % 5 = 4 then 8 else 0) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have lr := legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by decide) hp
  rw [legendreSym.mod 5 (p : ℤ)] at lr
  rw [← Int.natCast_mod p 5] at lr
  have cases : p % 5 = 0 ∨ p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
  rw [(first_two p hp).2]; rcases cases with h | h | h | h | h <;> rw [h] at lr ⊢ <;>
    norm_num at lr ⊢ <;> rw [lr] <;> norm_num

/-- **Characteristic two has coincident translations everywhere.**
At $p=2$, the traces of the first three powers of the adjacency matrix of `graph 2` are
$2,10,26$, respectively.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.1, Construction 4.26, p. 104. This is a direct count for the three-port interpretation at
the exceptional prime, not a claim about expansion. -/
theorem characteristic_two : (graph 2).adjMatrix.trace = 2 ∧ ((graph 2).adjMatrix ^ 2).trace = 10 ∧
    ((graph 2).adjMatrix ^ 3).trace = 26 := by
  have mat : (graph 2).adjMatrix = (!![1, 2; 2, 1] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> change ((_ : ℕ) : ℝ) = _ <;>
      norm_num <;> exact_mod_cast (by decide +kernel : _)
  rw [mat]; let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, 1]
  have evaluated : M.trace = 2 ∧ (M ^ 2).trace = 10 ∧ (M ^ 3).trace = 26 := by
    rw [show M ^ 3 = M ^ 2 * M from pow_succ .., sq]
    norm_num [M, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  exact evaluated

/-- **Endpoint of a labeled inverse-chord word.**
For a fixed prime and initial vertex $x$, evaluate the supplied labels chronologically. The
empty word fixes $x$. Repeated targets do not identify their labels.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.1, Construction 4.26, p. 104. This evaluator is defined here to interpret the trace
calculations as exact uniform label-word return probabilities. -/
@[expose] def follow (x : ZMod p) : (n : ℕ) → (Fin n → Option Bool) → ZMod p
  | 0, _ => x
  | n + 1, w => follow ((graph p).rot (x, w 0)).1 n (fun k ↦ w k.succ)

private lemma action (n : ℕ) (x : F p) (f : F p → ℝ) :
    ((A p) ^ n *ᵥ f) x = ∑ w : Fin n → Option Bool, f (follow p x n w) := by
  induction n generalizing x with
  | zero => simp [follow]
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec, adjMatrix_mulVec_apply,
      ← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Option Bool)).sum_comp, Fintype.sum_prod_type]
    apply sum_congr rfl; intro a _; rw [ih]; rfl

/-- **Normalized trace as an actual average return probability.**
For a prime $p$ and any length $n$, choose the initial residue uniformly and the $n$ port labels
independently uniformly. The probability of returning to the initial residue is the sum of the
per-vertex returning-word counts divided by $p3^n$, or equivalently the trace of the $n$th
power of the normalized walk matrix divided by $p$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.1, Construction 4.26, p. 104. This exact label count for finite walks on the specified graph
supplies the normalization of its short moments. -/
theorem return_probability (n : ℕ) :
    (((1 / 3 : ℝ) • (graph p).adjMatrix) ^ n).trace / p =
      (∑ x : ZMod p, ((univ.filter fun w : Fin n → Option Bool ↦ follow p x n w = x).card : ℝ)) /
        ((p : ℝ) * 3 ^ n) := by
  have e (x : F p) := action p n x (Pi.single x 1)
  simp only [mulVec_single_one, col_apply, Pi.single_apply, sum_boole] at e
  rw [smul_pow, trace_smul, smul_eq_mul]; simp only [Matrix.trace, Matrix.diag, e]
  rw [div_pow, one_pow]; field_simp

end MathlibExt.Combinatorics.InverseChord

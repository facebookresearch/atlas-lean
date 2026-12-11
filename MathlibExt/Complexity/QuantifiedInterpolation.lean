/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.Tuple.Reflection
import MathlibExt.Complexity.SumCheck
import Mathlib.Tactic

/-!
# Degree control for alternating Boolean sums and products

Arithmetize an existential choice by a sum and a universal choice by a product. A product
can double individual degrees before the next variable is processed. Insert a sweep of
two-point interpolations after each choice: a probe of a previously multilinear expression
then has degree at most two, and a completed sweep restores degree one. The proof works with
univariate polynomial witnesses on affine coordinate lines, so the degree assertion applies
at non-Boolean challenges, not merely to a truth table.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, 8 January 2007
web draft, §8.5.3, equation (11) and Remark 8.19, equation (12), pp. 160–161,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
-/

@[expose] public section

namespace ComplexityTheory.QuantifiedInterpolation

open Polynomial Function
open scoped Polynomial

variable {n : ℕ} {R : Type*} [CommRing R]

/-- **Individual degree certified on each coordinate line.**
A function of $n$ ring variables has line degree at most $d$ in coordinate $i$ when, after
arbitrarily fixing the other inputs, its values as $i$ varies agree everywhere with some
univariate polynomial of degree at most $d$. No uniqueness of representation is required.

Source: Arora and Barak, 8 January 2007 draft, Remark 8.19, p. 161,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the semantic degree bound used
here for the univariate messages described in the source. -/
def LineDegree (f : (Fin n → R) → R) (i : Fin n) (d : ℕ) : Prop :=
  ∀ x, ∃ p : R[X], p.natDegree ≤ d ∧ ∀ t, p.eval t = f (update x i t)

/-- **Interpolating between the Boolean endpoints of one coordinate.**
At a point $x$ and a chosen coordinate $i$, take $x_i$ times the value with that coordinate
set to one, plus $(1-x_i)$ times its value with the coordinate set to zero. This operation
leaves both endpoints unchanged and has degree at most one in the chosen coordinate.

Source: Arora and Barak, 8 January 2007 draft, Remark 8.19, equation (12), p. 161,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the displayed coordinate
linearization, defined here as an operator on functions. -/
def interpolate (i : Fin n) (f : (Fin n → R) → R) (x : Fin n → R) : R :=
  x i * f (update x i 1) + (1 - x i) * f (update x i 0)

private theorem own (f : (Fin n → R) → R) (i : Fin n) : LineDegree (interpolate i f) i 1 := by
  intro x
  let a := f (update x i 1); let b := f (update x i 0)
  refine ⟨C (a-b) * X + C b, (natDegree_add_le ..).trans (max_le ?_ (by simp)), fun t ↦ ?_⟩
  · exact (natDegree_C_mul_le ..).trans natDegree_X_le
  · simp [interpolate,a,b]; ring

private theorem other {f : (Fin n → R) → R} {i j : Fin n} (hne : i ≠ j) {d : ℕ}
    (h : LineDegree f j d) : LineDegree (interpolate i f) j d := by
  intro x; obtain ⟨p,hp,ep⟩ := h (update x i 1); obtain ⟨q,hq,eq⟩ := h (update x i 0)
  refine ⟨C (x i) * p + C (1-x i) * q,
    (natDegree_add_le ..).trans (max_le ((natDegree_C_mul_le ..).trans hp)
      ((natDegree_C_mul_le ..).trans hq)), fun t ↦ ?_⟩
  simp only [eval_add,eval_mul,eval_C,ep,eq,interpolate,update_of_ne hne]
  rw [update_comm hne (1 : R) t x, update_comm hne (0 : R) t x]

/-- **Successive interpolation of a list of coordinates.**
Apply the two-endpoint interpolation operator in the given order. Every coordinate that has
been processed has degree at most one, even when the starting function was not a polynomial.
Only the values of the function on the Boolean cube are preserved in general.

Source: Arora and Barak, 8 January 2007 draft, Remark 8.19, equation (12), p. 161,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source composes the coordinate
operators across all variables. The list form also describes the intermediate sweeps. -/
def sweep (is : List (Fin n)) (f : (Fin n → R) → R) :=
  is.foldl (fun g i ↦ interpolate i g) f

private theorem degree_raise {f : (Fin n → R) → R} {i : Fin n} {d e : ℕ}
    (h : LineDegree f i d) (he : d ≤ e) : LineDegree f i e := by
  intro x; obtain ⟨p,hp,hf⟩ := h x; exact ⟨p,hp.trans he,hf⟩

private theorem sweep_keep (is : List (Fin n)) {f : (Fin n → R) → R} {i : Fin n} {d : ℕ}
    (hd : 1 ≤ d) (h : LineDegree f i d) : LineDegree (sweep is f) i d := by
  induction is generalizing f with
  | nil => exact h
  | cons j js ih =>
    apply ih; by_cases he : j = i
    · subst j; exact degree_raise (own f i) hd
    · exact other he h

private theorem sweep_one (is : List (Fin n)) (f : (Fin n → R) → R) (i : Fin n) (hi : i ∈ is) :
    LineDegree (sweep is f) i 1 := by
  induction is generalizing f with
  | nil => simp at hi
  | cons j js ih =>
    rcases List.mem_cons.mp hi with rfl | h
    · exact sweep_keep js le_rfl (own f _)
    · exact ih (interpolate j f) h

private theorem sweep_cube (is : List (Fin n)) (f : (Fin n → R) → R) (x : Fin n → R)
    (hx : ∀ j, x j = 0 ∨ x j = 1) : sweep is f x = f x := by
  induction is generalizing f with
  | nil => rfl
  | cons i is ih =>
    change sweep is (interpolate i f) x = _; rw [ih]; unfold interpolate
    rcases hx i with he | he
    · have hu : update x i 0 = x := he ▸ update_eq_self i x
      simp [he,hu]
    · have hu : update x i 1 = x := he ▸ update_eq_self i x
      simp [he,hu]

/-- **Arithmetic elimination of one Boolean quantifier.**
Given coordinate $i$, combine the two endpoint values of a function by multiplication for a
universal choice and addition for an existential choice. For nonnegative integer values,
positivity after the operation expresses conjunction or disjunction, respectively.

Source: Arora and Barak, 8 January 2007 draft, §8.5.3, equation (11), p. 160,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is one of the summation or product
operations in the source's quantified arithmetization. -/
def eliminate (universal : Bool) (i : Fin n) (f : (Fin n → R) → R) (x : Fin n → R) : R :=
  let a := f (update x i 0); let b := f (update x i 1)
  if universal then a*b else a+b

private theorem fixed_degree {f : (Fin n → R) → R} {i j : Fin n} (v : R)
    (h : LineDegree f j 1) : LineDegree (fun x ↦ f (update x i v)) j 1 := by
  intro x; by_cases he : i = j
  · subst j; exact ⟨C (f (update x i v)),by simp,fun t ↦ by simp [update_idem]⟩
  · obtain ⟨p,hp,ep⟩ := h (update x i v)
    exact ⟨p,hp,fun t ↦ (ep t).trans (by rw [update_comm he])⟩

private theorem combined (b : Bool) (i : Fin n) {f : (Fin n → R) → R}
    (h : ∀ j, LineDegree f j 1) (j : Fin n) : LineDegree (eliminate b i f) j 2 := by
  intro x; obtain ⟨p,hp,ep⟩ := fixed_degree (i := i) 0 (h j) x
  obtain ⟨q,hq,eq⟩ := fixed_degree (i := i) 1 (h j) x
  cases b
  · exact ⟨p+q,(natDegree_add_le ..).trans (by omega),fun t ↦ by simp [eliminate,ep,eq]⟩
  · exact ⟨p*q,natDegree_mul_le.trans (by omega),fun t ↦ by simp [eliminate,ep,eq]⟩

/-- **Schedule for degree-controlled quantified arithmetization.**
Start with a multilinear matrix function and a list of quantifiers, innermost first. After each
Boolean sum or product, interpolate all $n$ coordinates before continuing. This padded schedule
uses exactly $n$ coordinate interpolations per quantifier, hence $n^2$ for $n$ quantifiers.
The count is of operators, not the cost of expanding or evaluating the resulting polynomial.

Source: Arora and Barak, 8 January 2007 draft, Remark 8.19, p. 161,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source inserts $O(n^2)$ unary
linearizations into equation (11). Here eliminated coordinates may harmlessly be swept again. -/
def reduce (qs : List (Bool × Fin n)) (f : (Fin n → R) → R) : ((Fin n → R) → R) × ℕ :=
  match qs with
  | [] => (f,0)
  | (b,i) :: rest =>
    let (g,c) := reduce rest (sweep (List.finRange n) (eliminate b i f))
    (g,n+c)

/-- **Bounds throughout each interpolation sweep, and the exact operator count.**
For a multilinear input function on $n$ variables, after a Boolean sum or product every
coordinate line of every partially swept intermediate function is represented by a polynomial
of degree at most two. After the full sweep, and after the remaining quantifiers have run, the
individual bound is one. A schedule of $m$ quantifiers uses $nm$ unary interpolations, even
when different positions name the same variable.

Source: Arora and Barak, 8 January 2007 draft, Remark 8.19, p. 161,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source bounds univariate messages
by degree two. These bounds are established here for all coordinate-line evaluations. -/
theorem schedule_bounds (b : Bool) (i : Fin n) (qs : List (Bool × Fin n))
    (f : (Fin n → R) → R) (hf : ∀ j, LineDegree f j 1) :
    (∀ ks : List (Fin n), ∀ j, LineDegree (sweep ks (eliminate b i f)) j 2) ∧
    (∀ j, LineDegree (reduce ((b,i)::qs) f).1 j 1) ∧
    (reduce ((b,i)::qs) f).2 = n * (qs.length + 1) := by
  have aux (l : List (Bool × Fin n)) (g : (Fin n → R) → R) (hg : ∀ j, LineDegree g j 1) :
      (∀ j, LineDegree (reduce l g).1 j 1) ∧ (reduce l g).2 = n * l.length := by
    induction l generalizing g with
    | nil => exact ⟨hg,by simp [reduce]⟩
    | cons p ps ih =>
      obtain ⟨u,j⟩ := p
      have ht := ih (sweep (List.finRange n) (eliminate u j g)) (fun k ↦ sweep_one _ _ k (by simp))
      exact ⟨ht.1,by simp [reduce,ht.2,Nat.mul_add,Nat.add_comm]⟩
  exact ⟨fun ks j ↦ sweep_keep ks (by decide) (combined b i hf j), aux _ f hf⟩

/-- **Truth evaluation of an ordered Boolean quantifier schedule.**
For a Boolean matrix predicate and an innermost-first schedule, replace the selected variable
by each bit. A universal step uses the AND of the two evaluations, and an existential step
the OR. The resulting function still accepts assignments to any coordinates left free.

Source: Arora and Barak, 8 January 2007 draft, §8.5.3, equation (11), p. 160,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the Boolean meaning of the
alternating quantifiers whose truth the arithmetic sum and product represent. -/
def truth (qs : List (Bool × Fin n)) (f : (Fin n → Bool) → Bool) : (Fin n → Bool) → Bool :=
  qs.foldl (fun g (u,i) x ↦ if u then g (update x i false) && g (update x i true)
    else g (update x i false) || g (update x i true)) f

/-- **Positivity of the reduced integer expression decides the quantified matrix.**
Suppose that on Boolean points an integer matrix function is nonnegative and positive exactly
at the satisfying assignments of a Boolean predicate. For any innermost-first list of existential
and universal eliminations, with interpolation after each elimination, the resulting integer
function has the same two properties for the quantified predicate. This does not require the
integer value to remain zero or one. An arbitrary finite field cannot replace the integers in
the positivity criterion, since a nonzero count can vanish modulo the characteristic.

Source: Arora and Barak, 8 January 2007 draft, equation (11), p. 160 and Remark 8.19, p. 161,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source inserts equation (12) into
an alternating sum/product expression without changing truth. Here positivity is proved for
the full schedule, including functions with free variables and schedules of length zero. -/
theorem reduce_truth (qs : List (Bool × Fin n)) (p : (Fin n → Bool) → Bool)
    (f : (Fin n → ℤ) → ℤ) (hf : ∀ z : Fin n → Bool,
      let v := f (fun i ↦ if z i then 1 else 0)
      0 ≤ v ∧ (0 < v ↔ p z = true)) (z : Fin n → Bool) :
    let v := (reduce qs f).1 (fun i ↦ if z i then 1 else 0)
    0 ≤ v ∧ (0 < v ↔ truth qs p z = true) := by
  induction qs generalizing f p with
  | nil => exact hf z
  | cons q qs ih =>
    obtain ⟨u,i⟩ := q
    apply ih
    intro y
    let x (j : Fin n) : ℤ := if y j then 1 else 0
    have hx (j) : x j = 0 ∨ x j = 1 := by simp [x]
    have comm (b : Bool) : (fun j ↦ if update y i b j then (1 : ℤ) else 0) =
        update x i (if b then 1 else 0) := by
      funext j; by_cases he : j = i <;> simp [he,update_of_ne,x]
    have h0 := hf (update y i false); have h1 := hf (update y i true)
    simp only [comm, Bool.false_eq_true, ite_false, ite_true] at h0 h1
    change 0 ≤ sweep _ (eliminate u i f) x ∧ (0 < sweep _ (eliminate u i f) x ↔ _)
    rw [sweep_cube _ _ _ hx]
    cases u
    · simp only [eliminate, Bool.false_eq_true, ite_false, Bool.or_eq_true]
      rw [← h0.2, ← h1.2]
      omega
    · simp only [eliminate, ite_true, Bool.and_eq_true]
      refine ⟨mul_nonneg h0.1 h1.1, ?_⟩
      simp [mul_pos_iff, not_lt_of_ge h0.1, h0.2, h1.2]

/-- **A full initial sweep prepares an arbitrary matrix function.**
Starting with any ring-valued function on $n$ variables, sweeping all coordinates produces a
function of individual line degree at most one. It agrees with the original function at every
zero-one assignment, without assuming that the original function had bounded degree. This
optional preparation adds $n$ interpolations before any quantifier is processed.

Source: Arora and Barak, 8 January 2007 draft, Remark 8.19, equation (12), p. 161,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source composes all coordinate
operators on a polynomial. Here the proof starts with an arbitrary matrix function. -/
theorem prepare (f : (Fin n → R) → R) :
    (∀ i, LineDegree (sweep (List.finRange n) f) i 1) ∧
    ∀ x, (∀ i, x i = 0 ∨ x i = 1) → sweep (List.finRange n) f x = f x :=
  ⟨fun i ↦ sweep_one _ _ i (by simp), fun x ↦ sweep_cube _ _ x⟩

/-- **Checking a claimed interpolation value with a degree-two message.**
Over a finite field, fix a point $x$, a coordinate $i$ and a function with coordinate-line
degree at most two there. An honest degree-two-or-less restriction agrees at every challenge
and its weighted endpoint value equals the interpolation at $x$. If a proposed polynomial of
degree at most two gives a different weighted endpoint value, it agrees with the true line
at no more than two challenges. This counts a single faulty round, not a complete protocol.

Source: Arora and Barak, 8 January 2007 draft, Remark 8.19, p. 161 with §8.5.2, pp. 159–160,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source prescribes a degree-two
message for each interpolation. Here its affine endpoint check and per-round bound are proved. -/
theorem interpolation_check {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (f : (Fin n → K) → K) (i : Fin n) (x : Fin n → K) (h : LineDegree f i 2) :
    (∃ p : K[X], p.natDegree ≤ 2 ∧ (∀ r, p.eval r = f (update x i r)) ∧
      x i * p.eval 1 + (1 - x i) * p.eval 0 = interpolate i f x) ∧
    ∀ q : K[X], q.natDegree ≤ 2 → x i * q.eval 1 + (1 - x i) * q.eval 0 ≠ interpolate i f x →
      (Finset.univ.filter fun r ↦ q.eval r = f (update x i r)).card ≤ 2 := by
  obtain ⟨p,hp,he⟩ := h x
  have valid : x i * p.eval 1 + (1 - x i) * p.eval 0 = interpolate i f x := by
    simp [interpolate,he]
  refine ⟨⟨p,hp,he,valid⟩, fun q hq bad ↦ ?_⟩
  have hne : q ≠ p := fun eq ↦ bad (eq ▸ valid)
  simpa only [he] using MathlibExt.Complexity.SumCheck.card_agree_le p q 2 hp hq hne

end ComplexityTheory.QuantifiedInterpolation

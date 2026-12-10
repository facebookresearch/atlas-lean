/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.TQBF.Hardness
public import CSLibExt.Complexity.TQBF.ReduceEq

/-!
# TQBF is PSPACE-hard

The reduction `Machine.reduce c b` is the canonical encoding of its explicit form
`Explicit.reduceN c b` (`Explicit.reduce_eq`), which is computed through raw encodings from the
input, its length and the ranges of a few polynomially bounded sizes (`Explicit.polyRep_reduceN`).
Hence every reduction is polynomial-time computable (`reducePolyTime`), and every decision problem
in PSPACE polynomial-time many-one reduces to TQBF (`polyManyOneRed_tqbfDec`).

Source: L. J. Stockmeyer and A. R. Meyer, "Word problems requiring exponential time", STOC 1973,
1-9; S. Arora and B. Barak, Computational Complexity: A Modern Approach, 2009, Theorem 4.13;
M. Sipser, Introduction to the Theory of Computation, 3rd ed., 2013, Theorem 8.9.
-/

@[expose] public section

namespace Cslib.Complexity.TQBF

open Cslib.Turing.MultiTapeTM Cslib.Complexity.Classes Cslib.Complexity.TQBF.Poly
open MetaMathlibExt MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.TQBFPSPACEComplete

namespace Machine.Explicit

variable {k : ℕ} (c : Code k) (b : Bounds)

theorem le_eval_encode (F : ℕ → ℕ) (p : Polynomial ℕ) (hp : ∀ n, F n ≤ p.eval n)
    (x : List Bool) : F x.length ≤ p.eval (bitEncode x).length :=
  (hp _).trans (eval_mono' p (by rw [length_encode_bits']; omega))

/-- A polynomial for the window size. -/
noncomputable def polyD : Polynomial ℕ :=
  2 * (2 * (Polynomial.C b.c₁ * Polynomial.X ^ b.d + Polynomial.C b.c₂)) + 1

/-- A polynomial for the number of block bits. -/
noncomputable def polyW : Polynomial ℕ :=
  Polynomial.C c.stateBound + (Polynomial.X + 2) + 2 + 2 * (Polynomial.C k * polyD b)

theorem mN_le (n : ℕ) : mN n ≤ (Polynomial.X + 2 : Polynomial ℕ).eval n := by
  simp [mN]

theorem DN_le (n : ℕ) : DN b n ≤ (polyD b).eval n := by
  simp [DN, RN, polyD]

theorem WN_le (n : ℕ) : WN c b n ≤ (polyW c b).eval n := by
  simp [WN, mN, DN, RN, polyW, polyD]

theorem twoWN_le (n : ℕ) : 2 * WN c b n ≤ (2 * polyW c b).eval n := by
  have := WN_le c b n
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat]
  omega

theorem IN_le (n : ℕ) : IN b n ≤
    (Polynomial.X ^ b.D + Polynomial.C b.A + Polynomial.C b.B + 1 : Polynomial ℕ).eval n := by
  simp [IN]

theorem GN_le (n : ℕ) : GN c b n ≤ (16 * ((Polynomial.C c.table.length + (Polynomial.X + 2) +
    Polynomial.C k + polyD b + 8) ^ 2 + 1) ^ 2 : Polynomial ℕ).eval n := by
  simp [GN, mN, DN, RN, polyD]

theorem polyRep_rangeM : PolyRep (fun x : List Bool => List.range (mN x.length)) :=
  polyRep_range_of_le (by fun_prop) _ (le_eval_encode _ _ mN_le)

theorem polyRep_rangeD : PolyRep (fun x : List Bool => List.range (DN b x.length)) :=
  polyRep_range_of_le (by fun_prop) _ (le_eval_encode _ _ (DN_le b))

theorem polyRep_rangeW : PolyRep (fun x : List Bool => List.range (WN c b x.length)) :=
  polyRep_range_of_le (by fun_prop) _ (le_eval_encode _ _ (WN_le c b))

theorem polyRep_range2W : PolyRep (fun x : List Bool => List.range (2 * WN c b x.length)) :=
  polyRep_range_of_le (n := fun x : List Bool => 2 * WN c b x.length) (by fun_prop) _
    (le_eval_encode (fun n => 2 * WN c b n) _ (twoWN_le c b))

theorem polyRep_rangeI : PolyRep (fun x : List Bool => List.range (IN b x.length)) :=
  polyRep_range_of_le (by fun_prop) _ (le_eval_encode _ _ (IN_le b))

theorem polyRep_rangeG : PolyRep (fun x : List Bool => List.range (GN c b x.length)) :=
  polyRep_range_of_le (by fun_prop) _ (le_eval_encode _ _ (GN_le c b))

theorem polyRep_prefixN' {α : Type} [BitstringEncoding α] {f : α → ℕ}
    {r₁ r₂ r₃ r₄ : α → List ℕ} (hf : PolyRep f) (h₁ : PolyRep r₁) (h₂ : PolyRep r₂)
    (h₃ : PolyRep r₃) (h₄ : PolyRep r₄) :
    PolyRep (fun a => prefixN c b (f a) (r₁ a) (r₂ a) (r₃ a) (r₄ a)) := by
  unfold prefixN
  fun_prop

theorem polyRep_prefixPart : PolyRep (fun x : List Bool => prefixN c b x.length
    (List.range (WN c b x.length)) (List.range (2 * WN c b x.length))
    (List.range (IN b x.length)) (List.range (GN c b x.length))) :=
  polyRep_prefixN' c b (polyRep_length polyRep_id) (polyRep_rangeW c b) (polyRep_range2W c b)
    (polyRep_rangeI b) (polyRep_rangeG c b)

theorem polyRep_matrixPart : PolyRep (fun x : List Bool => matrixN c b x.length x
    (List.range (mN x.length)) (List.range (DN b x.length)) (List.range (WN c b x.length))
    (List.range (IN b x.length))) :=
  polyRep_comp (f := fun e : ℕ × List Bool × List ℕ × List ℕ × List ℕ × List ℕ =>
      matrixN c b e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2)
    (g := fun x : List Bool => (x.length, x, List.range (mN x.length),
      List.range (DN b x.length), List.range (WN c b x.length), List.range (IN b x.length)))
    (polyRep_matrixN c b)
    (polyRep_pair (polyRep_length polyRep_id) (polyRep_pair polyRep_id
      (polyRep_pair polyRep_rangeM (polyRep_pair (polyRep_rangeD b)
        (polyRep_pair (polyRep_rangeW c b) (polyRep_rangeI b))))))

/-- **The explicit form of the reduction is computed through raw encodings.** -/
theorem polyRep_reduceN : PolyRep (reduceN c b) :=
  polyRep_pair (polyRep_prefixPart c b) (polyRep_matrixPart c b)

end Machine.Explicit

/-- **The reductions to TQBF are polynomial-time computable.** For every code $c$ and resource
constants $b$, $x \mapsto \mathrm{reduce}(c, b, x)$ is polynomial-time computable. -/
theorem reducePolyTime : ReducePolyTime := by
  intro k c b
  have h := ((Machine.Explicit.polyRep_reduceN c b).isPolyTime).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
  have e : Machine.reduce c b = fun x => bitEncode (Machine.Explicit.reduceN c b x) :=
    funext (Machine.Explicit.reduce_eq c b)
  rw [e]
  exact h

/-- **TQBF is PSPACE-hard.** Every decision problem $L$ in PSPACE has a polynomial-time many-one
reduction to TQBF: $L \le_p \mathrm{TQBF}$. -/
theorem polyManyOneRed_tqbfDec :
    ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
      L ∈ PSPACE → Cslib.CookLevin.PolyManyOneRed L tqbfDec :=
  polyManyOneRed_tqbfDec_of_reducePolyTime reducePolyTime

end Cslib.Complexity.TQBF

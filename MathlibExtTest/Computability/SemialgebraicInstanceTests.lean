/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Computability.SemialgebraicInstance
public meta import Mathlib.Tactic.NormNum

@[expose] public section

namespace MathlibExtTest.Computability.SemialgebraicInstanceTests

open MetaMathlibExt.SemialgebraicInstance

/-- Test instance with coefficient `1`. -/
def I1 : Instance := ⟨1, [⟨[{coeff := 1, exps := ![0]}]⟩], .tt⟩

/-- Test instance with coefficient `2 ^ 100`. -/
def I2 : Instance := ⟨1, [⟨[{coeff := 2 ^ 100, exps := ![0]}]⟩], .tt⟩

/-- Coefficients `1` and `2 ^ 100` give different sizes. -/
theorem coeff_size_differs : I1.size ≠ I2.size := by decide

/-- Constant test polynomial of degree `0`. -/
def pDeg0 : Poly 1 := ⟨[{coeff := 5, exps := ![0]}]⟩

/-- Cubic test polynomial of degree `3`. -/
def pDeg3 : Poly 1 := ⟨[{coeff := 1, exps := ![3]}]⟩

/-- Test instance with degrees `0` and `3`. -/
def Ideg : Instance := ⟨1, [pDeg0, pDeg3], .tt⟩

/-- Total degree of a single-monomial polynomial with nonzero
coefficient. -/
theorem totalDegree_single {n : ℕ} (c : ℚ) (e : Fin n → ℕ) (hc : c ≠ 0) :
    (Poly.eval ⟨[{coeff := c, exps := e}]⟩).totalDegree = ∑ v, e v := by
  unfold Poly.eval
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [MvPolynomial.totalDegree_monomial _ hc, Finsupp.equivFunOnFinite_symm_sum]

/-- The second, larger degree determines `d`. -/
theorem deg_second_max : (Poly.eval pDeg0).totalDegree < (Poly.eval pDeg3).totalDegree ∧
    Ideg.d = (Poly.eval pDeg3).totalDegree := by
  have h0 : (Poly.eval pDeg0).totalDegree = 0 := by
    show (Poly.eval ⟨[{coeff := (5 : ℚ), exps := ![0]}]⟩).totalDegree = 0
    rw [totalDegree_single _ _ (by norm_num), Fin.sum_univ_one]
    rfl
  have h3 : (Poly.eval pDeg3).totalDegree = 3 := by
    show (Poly.eval ⟨[{coeff := (1 : ℚ), exps := ![3]}]⟩).totalDegree = 3
    rw [totalDegree_single _ _ (by norm_num), Fin.sum_univ_one]
    rfl
  have hd : Ideg.d = 3 := by
    show (([pDeg0, pDeg3].map fun p => (Poly.eval p).totalDegree).max?.getD 0) = 3
    simp only [List.map_cons, List.map_nil]
    rw [h0, h3]
    rfl
  refine ⟨by omega, by rw [hd, h3]⟩

/-- Disc polynomial `x ^ 2 + y ^ 2 - 4`. -/
def pDisc : Poly 2 :=
  ⟨[{coeff := 1, exps := ![2, 0]}, {coeff := 1, exps := ![0, 2]},
    {coeff := -4, exps := ![0, 0]}]⟩

/-- Disc instance `x ^ 2 + y ^ 2 - 4 ≤ 0`. -/
def Idisc : Instance := ⟨2, [pDisc], .atom 0⟩

/-- Evaluation of a single monomial. -/
theorem eval_monomial_eq {n : ℕ} (x : Fin n → ℝ) (c : ℚ) (e : Fin n → ℕ) :
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) x
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) c) =
      (algebraMap ℚ ℝ) c * ∏ v, x v ^ e v := by
  rw [MvPolynomial.eval₂_monomial,
    Finsupp.prod_fintype _ (fun n e => x n ^ e) (fun i => pow_zero _)]
  simp

/-- Evaluation of the `x ^ 2` monomial. -/
theorem disc_e1 (x : Fin 2 → ℝ) : MvPolynomial.eval₂ (algebraMap ℚ ℝ) x
      (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![2, 0]) 1) = x 0 ^ 2 := by
  rw [eval_monomial_eq, Fin.prod_univ_two]
  simp

/-- Evaluation of the `y ^ 2` monomial. -/
theorem disc_e2 (x : Fin 2 → ℝ) : MvPolynomial.eval₂ (algebraMap ℚ ℝ) x
      (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![0, 2]) 1) = x 1 ^ 2 := by
  rw [eval_monomial_eq, Fin.prod_univ_two]
  simp

/-- Evaluation of the constant `-4` monomial. -/
theorem disc_e3 (x : Fin 2 → ℝ) : MvPolynomial.eval₂ (algebraMap ℚ ℝ) x
      (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![0, 0]) (-4)) = -4 := by
  rw [eval_monomial_eq, Fin.prod_univ_two]
  simp

/-- Evaluation of the disc polynomial. -/
theorem disc_eval (x : Fin 2 → ℝ) :
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) x (Poly.eval pDisc) = x 0 ^ 2 + x 1 ^ 2 - 4 := by
  unfold pDisc Poly.eval
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    MvPolynomial.eval₂_add, disc_e1, disc_e2, disc_e3,
    add_zero, sub_eq_add_neg, add_assoc]

/-- The origin satisfies the disc constraint. -/
theorem disc_mem : ![0, 0] ∈ Idisc.denote := by
  show ∃ p, [pDisc][0]? = some p ∧
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) ![0, 0] (Poly.eval p) ≤ 0
  refine ⟨pDisc, rfl, ?_⟩
  rw [disc_eval]
  show (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 - 4 ≤ 0
  norm_num

/-- A point outside the disc violates the constraint. -/
theorem disc_not_mem : ![3, 0] ∉ Idisc.denote := by
  show ¬ ∃ p, [pDisc][0]? = some p ∧
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) ![3, 0] (Poly.eval p) ≤ 0
  intro h
  obtain ⟨p, hp, hle⟩ := h
  have h2 : some pDisc = some p := hp
  have h3 := Option.some_inj.mp h2
  subst h3
  rw [disc_eval] at hle
  have hle' : (3 : ℝ) ^ 2 + (0 : ℝ) ^ 2 - 4 ≤ 0 := hle
  norm_num at hle'

/-- Empty-polynomial test instance. -/
def Iempty : Instance := ⟨2, [⟨[]⟩], .atom 0⟩

/-- Tests on the empty-polynomial instance. -/
theorem empty_tests : Iempty.m = 1 ∧ Iempty.d = 0 ∧ 1 ≤ Iempty.size ∧
    Iempty.denote = Set.univ := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · show (([⟨[]⟩].map fun p => (Poly.eval p).totalDegree).max?.getD 0) = 0
    simp only [List.map_cons, List.map_nil]
    rw [eval_nil, MvPolynomial.totalDegree_zero]
    rfl
  · have hm : Iempty.m = 1 := rfl
    have h := m_le_size Iempty
    omega
  · ext x
    constructor
    · intro _
      trivial
    · intro _
      show ∃ p, [⟨[]⟩][0]? = some p ∧
        MvPolynomial.eval₂ (algebraMap ℚ ℝ) x (Poly.eval p) ≤ 0
      refine ⟨⟨[]⟩, rfl, ?_⟩
      simp [eval_nil]

/-- Single monomial at dimension `2`. -/
def If2 : Instance := ⟨2, [⟨[{coeff := 1, exps := ![0, 0]}]⟩], .tt⟩

/-- Same monomial embedded at dimension `3`. -/
def If3 : Instance := ⟨3, [⟨[{coeff := 1, exps := ![0, 0, 0]}]⟩], .tt⟩

/-- Exponent framing adds exactly one per-variable unit (the bit length of
`n` is unchanged between `2` and `3`, so only the extra variable's
`1 + bits 0` unit appears). -/
theorem framing : If2.size = 11 ∧ If3.size = 12 := by decide

/-- The three polynomial-free instance facts at `n = 3`: size,
degree, and denotation. -/
theorem s4_at_3 : (⟨3, [], Formula.tt⟩ : Instance).size = 1 + Nat.size 3 + 1 ∧
    (⟨3, [], Formula.tt⟩ : Instance).d = 0 ∧
    (⟨3, [], Formula.tt⟩ : Instance).denote = Set.univ :=
  ⟨size_empty_size 3, size_empty_d 3, size_empty_denote 3⟩

/-- `ff` denotes the empty set on a concrete instance. -/
theorem ff_empty : (⟨2, [⟨[]⟩], Formula.ff⟩ : Instance).denote = ∅ :=
  denote_ff 2 [⟨[]⟩]

/-- Round-trip test instance with negative and fractional coefficients. -/
def Irt : Instance :=
  ⟨2, [⟨[{coeff := -1, exps := ![1, 0]},
    {coeff := 1 / 2, exps := ![0, 1]}]⟩], .and (.atom 0) (.atom 0)⟩

/-- The test instance survives a bitstring round trip. -/
theorem roundTrip_concrete :
    MetaMathlibExt.BitstringEncoding.bitDecode
        (MetaMathlibExt.BitstringEncoding.bitEncode Irt) = some Irt :=
  instance_roundTrip Irt

/-- Decoding an encoded three-element list at `Fin 2 → ℕ` fails. -/
theorem decode_wrong_length_none :
    (MetaMathlibExt.BitstringEncoding.bitDecode
        (MetaMathlibExt.BitstringEncoding.bitEncode [1, 2, 3]) :
        Option (Fin 2 → ℕ)) = none := by
  rw [bitDecode_finFun]
  have hlist : (MetaMathlibExt.BitstringEncoding.bitDecode
      (MetaMathlibExt.BitstringEncoding.bitEncode [1, 2, 3]) :
      Option (List ℕ)) = some [1, 2, 3] :=
    MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode _
  rw [hlist, Option.bind_some]
  simp

/-- Decoding the pair `(1, 0)` as a rational fails. -/
theorem decode_rat_zero_den_none :
    (MetaMathlibExt.BitstringEncoding.bitDecode
        (MetaMathlibExt.BitstringEncoding.bitEncode ((1 : ℤ), (0 : ℕ))) :
        Option ℚ) = none := by
  show Option.bind (MetaMathlibExt.BitstringEncoding.bitDecode
      (MetaMathlibExt.BitstringEncoding.bitEncode ((1 : ℤ), (0 : ℕ))) :
      Option (ℤ × ℕ)) (fun (p : ℤ × ℕ) =>
        let q₀ := (p.1 : ℚ) / (p.2 : ℚ)
        if q₀.num = p.1 ∧ q₀.den = p.2 then some q₀ else none) = none
  rw [MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode, Option.bind_some]
  show (if (((1 : ℤ) : ℚ) / ((0 : ℕ) : ℚ)).num = (1 : ℤ) ∧
      (((1 : ℤ) : ℚ) / ((0 : ℕ) : ℚ)).den = (0 : ℕ)
    then some ((((1 : ℤ) : ℚ) / ((0 : ℕ) : ℚ))) else none) = none
  have h10 : ((1 : ℤ) : ℚ) / ((0 : ℕ) : ℚ) = 0 := by
    rw [Int.cast_one, Nat.cast_zero, div_zero]
  have hfalse : ¬ ((((1 : ℤ) : ℚ) / ((0 : ℕ) : ℚ)).num = (1 : ℤ) ∧
      (((1 : ℤ) : ℚ) / ((0 : ℕ) : ℚ)).den = (0 : ℕ)) := by
    rw [h10, Rat.num_zero]
    intro h
    exact zero_ne_one h.1
  exact ite_eq_right hfalse

/-- Decoding the non-canonical pair `(2, 4)` as a rational fails. -/
theorem decode_rat_noncanon_none :
    (MetaMathlibExt.BitstringEncoding.bitDecode
        (MetaMathlibExt.BitstringEncoding.bitEncode ((2 : ℤ), (4 : ℕ))) :
        Option ℚ) = none := by
  show Option.bind (MetaMathlibExt.BitstringEncoding.bitDecode
      (MetaMathlibExt.BitstringEncoding.bitEncode ((2 : ℤ), (4 : ℕ))) :
      Option (ℤ × ℕ)) (fun (p : ℤ × ℕ) =>
        let q₀ := (p.1 : ℚ) / (p.2 : ℚ)
        if q₀.num = p.1 ∧ q₀.den = p.2 then some q₀ else none) = none
  rw [MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode, Option.bind_some]
  show (if (((2 : ℤ) : ℚ) / ((4 : ℕ) : ℚ)).num = (2 : ℤ) ∧
      (((2 : ℤ) : ℚ) / ((4 : ℕ) : ℚ)).den = (4 : ℕ)
    then some ((((2 : ℤ) : ℚ) / ((4 : ℕ) : ℚ))) else none) = none
  have hfalse : ¬ ((((2 : ℤ) : ℚ) / ((4 : ℕ) : ℚ)).num = (2 : ℤ) ∧
      (((2 : ℤ) : ℚ) / ((4 : ℕ) : ℚ)).den = (4 : ℕ)) := by
    intro h
    have hred := Rat.reduced ((((2 : ℤ) : ℚ) / ((4 : ℕ) : ℚ)))
    rw [h.1, h.2] at hred
    exact absurd hred (by decide)
  exact ite_eq_right hfalse

/-- Decoding the pair `(0, 2)` as a rational fails: the numerator
matches the canonical form but the denominator does not. -/
theorem decode_rat_zero_num_none :
    (MetaMathlibExt.BitstringEncoding.bitDecode
        (MetaMathlibExt.BitstringEncoding.bitEncode ((0 : ℤ), (2 : ℕ))) :
        Option ℚ) = none
  := by
  show Option.bind (MetaMathlibExt.BitstringEncoding.bitDecode
      (MetaMathlibExt.BitstringEncoding.bitEncode ((0 : ℤ), (2 : ℕ))) :
      Option (ℤ × ℕ)) (fun (p : ℤ × ℕ) =>
        let q₀ := (p.1 : ℚ) / (p.2 : ℚ)
        if q₀.num = p.1 ∧ q₀.den = p.2 then some q₀ else none) = none
  rw [MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode, Option.bind_some]
  show (if (((0 : ℤ) : ℚ) / ((2 : ℕ) : ℚ)).num = (0 : ℤ) ∧
      (((0 : ℤ) : ℚ) / ((2 : ℕ) : ℚ)).den = (2 : ℕ)
    then some ((((0 : ℤ) : ℚ) / ((2 : ℕ) : ℚ))) else none) = none
  have h02 : ((0 : ℤ) : ℚ) / ((2 : ℕ) : ℚ) = 0 := by
    rw [Int.cast_zero, zero_div]
  have hfalse : ¬ ((((0 : ℤ) : ℚ) / ((2 : ℕ) : ℚ)).num = (0 : ℤ) ∧
      (((0 : ℤ) : ℚ) / ((2 : ℕ) : ℚ)).den = (2 : ℕ)) := by
    rw [h02, Rat.num_zero]
    intro h
    have hden : (0 : ℚ).den = 1 := Rat.den_zero
    omega
  exact ite_eq_right hfalse

/-- A valid token prefix with leftovers does not parse. -/
theorem parse_leftover_none : Formula.parse [0, 1] = none := by
  decide

/-- An incomplete atom token does not parse. -/
theorem parse_incomplete_atom_none : Formula.parse [2] = none := by
  decide

#print axioms m_le_size
#print axioms size_empty_size
#print axioms size_empty_d
#print axioms size_empty_denote
#print axioms instance_roundTrip
#print axioms d_le_two_pow_size

end MathlibExtTest.Computability.SemialgebraicInstanceTests

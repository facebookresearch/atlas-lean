/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Nat.Size
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Bitstring encoding of semialgebraic constraint systems used in planning

This module defines a bitstring encoding of semialgebraic constraint
systems used in planning: rational polynomial constraints over `n`
variables, with `m` polynomials of degree at most `d` (see LaValle,
*Planning Algorithms*, §3.1.2 and §6.5). Only the constraint geometry
is encoded; initial and goal configurations and reachability between
them are not part of the data.

The list representation of polynomials and the size framing below are explicit
modeling choices, not a source-mandated byte layout. The denotation of an instance
is a plain set of points; there is no semialgebraic-set predicate or bridge lemma.
-/

@[expose] public section

namespace MetaMathlibExt.SemialgebraicInstance

/-- A monomial in `n` variables: a rational coefficient and one exponent per variable. -/
structure Monomial (n : ℕ) where
  /-- The rational coefficient. -/
  coeff : ℚ
  /-- The exponent of each variable. -/
  exps : Fin n → ℕ
deriving DecidableEq

/-- A polynomial in `n` variables as a list of monomials; the empty list denotes `0`. -/
structure Poly (n : ℕ) where
  /-- The monomials of the polynomial. -/
  monomials : List (Monomial n)
deriving DecidableEq

/-- Evaluate a `Poly` to a multivariate polynomial, summing `monomial` over the list. -/
noncomputable def Poly.eval {n : ℕ} (p : Poly n) : MvPolynomial (Fin n) ℚ :=
  (p.monomials.map fun m =>
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m.exps) m.coeff).sum

/-- The empty polynomial evaluates to `0`. -/
@[simp] theorem eval_nil {n : ℕ} : Poly.eval (⟨[]⟩ : Poly n) = 0 := rfl

/-- Boolean combinations of polynomial constraints, naming `Instance.polys` by index. -/
inductive Formula where
  | tt : Formula
  | ff : Formula
  | atom : ℕ → Formula
  | and : Formula → Formula → Formula
  | or : Formula → Formula → Formula
  | not : Formula → Formula
deriving DecidableEq, Repr

/-- A semialgebraic constraint system used in planning: dimension,
polynomials, and formula. Query endpoints are not recorded. -/
structure Instance where
  /-- The number of variables. -/
  n : ℕ
  /-- The constraint polynomials. -/
  polys : List (Poly n)
  /-- The Boolean combination selecting the feasible set. -/
  formula : Formula
deriving DecidableEq

/-- The number `m` of constraint polynomials. -/
def Instance.m (I : Instance) : ℕ := I.polys.length

/-- The atom indices occurring in a formula. -/
def Formula.atoms : Formula → List ℕ
  | .tt | .ff => []
  | .atom i => [i]
  | .and l r | .or l r => l.atoms ++ r.atoms
  | .not f => f.atoms

/-- Every atom index in the formula is a valid index into `polys`. -/
def Instance.WellFormed (I : Instance) : Prop :=
  ∀ i ∈ I.formula.atoms, i < I.m

/-- The maximum total degree `d` over the polynomials (`0` if there are none). -/
noncomputable def Instance.d (I : Instance) : ℕ :=
  (I.polys.map fun p => (Poly.eval p).totalDegree).max?.getD 0

/-- Modeled structural cost of a monomial: framing plus coefficient
bits (`1 + bits coeff.num.natAbs` and `bits coeff.den`) plus
per-variable exponent costs (`1 + bits (exps v)`). This is a
structural size measure, not the length of the encoded bitstring. -/
def Monomial.size {n : ℕ} (m : Monomial n) : ℕ :=
  1 + (1 + Nat.size m.coeff.num.natAbs) + Nat.size m.coeff.den +
    Finset.univ.sum fun v => (1 + Nat.size (m.exps v))

/-- Modeled structural cost of a polynomial: framing plus the sum of
its monomial costs. -/
def Poly.size {n : ℕ} (p : Poly n) : ℕ :=
  1 + (p.monomials.map Monomial.size).sum

/-- Modeled structural cost of a formula: every node costs `1`,
`atom i` costs an extra `bits i`. -/
def Formula.size : Formula → ℕ
  | .tt | .ff => 1
  | .atom i => 1 + Nat.size i
  | .and l r | .or l r => 1 + l.size + r.size
  | .not f => 1 + f.size

/-- Modeled structural cost of an instance: `1 + bits I.n` plus
polynomial and formula costs. -/
def Instance.size (I : Instance) : ℕ :=
  1 + Nat.size I.n + (I.polys.map Poly.size).sum + I.formula.size

/-- The set of points satisfying the formula; `atom i` means
`polys[i] ≤ 0`, and a failed atom lookup (index out of range) denotes
the empty set. -/
noncomputable def Instance.denote (I : Instance) : Set (Fin I.n → ℝ) :=
  go I.formula
where
  /-- Auxiliary recursion for `Instance.denote`. -/
  go : Formula → Set (Fin I.n → ℝ)
    | .tt => Set.univ
    | .ff => ∅
    | .atom i =>
      {x | ∃ p, I.polys[i]? = some p ∧
        MvPolynomial.eval₂ (algebraMap ℚ ℝ) x (Poly.eval p) ≤ 0}
    | .and l r => go l ∩ go r
    | .or l r => go l ∪ go r
    | .not f => (go f)ᶜ

/-- The `ff` formula denotes the empty set. -/
@[simp] theorem denote_ff (n : ℕ) (ps : List (Poly n)) :
    (⟨n, ps, Formula.ff⟩ : Instance).denote = ∅ := rfl

/-- The number of polynomials is bounded by the instance size. -/
theorem m_le_size (I : Instance) : I.m ≤ I.size := by
  have h1 : ∀ i ∈ I.polys.map Poly.size, 1 ≤ i := by
    intro i hi
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hi
    unfold Poly.size
    omega
  have h2 := List.length_le_sum_of_one_le _ h1
  rw [List.length_map] at h2
  unfold Instance.m Instance.size
  omega

/-- For a monomial `m` of a polynomial `p` in `I.polys`, the two
separate coefficient bounds hold: sign plus numerator magnitude bits
and denominator bits are each at most `I.size`. -/
theorem coeff_bits_le_size {I : Instance} {p : Poly I.n} {m : Monomial I.n}
    (hp : p ∈ I.polys) (hm : m ∈ p.monomials) :
    1 + Nat.size m.coeff.num.natAbs ≤ I.size ∧
      Nat.size m.coeff.den ≤ I.size := by
  have hmono : Monomial.size m ≤ I.size := by
    have h1 : Monomial.size m ≤ (p.monomials.map Monomial.size).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hm)
    have h2 : Poly.size p ≤ (I.polys.map Poly.size).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hp)
    have h3 : (p.monomials.map Monomial.size).sum ≤ Poly.size p := by
      unfold Poly.size
      omega
    unfold Instance.size
    omega
  have hnum : 1 + Nat.size m.coeff.num.natAbs ≤ Monomial.size m := by
    unfold Monomial.size
    omega
  have hden : Nat.size m.coeff.den ≤ Monomial.size m := by
    unfold Monomial.size
    omega
  exact ⟨le_trans hnum hmono, le_trans hden hmono⟩

/-- Size of the polynomial-free instance `⟨n, [], tt⟩`. -/
theorem size_empty_size (n : ℕ) :
    (⟨n, [], Formula.tt⟩ : Instance).size = 1 + Nat.size n + 1 := rfl

/-- Degree of the polynomial-free instance `⟨n, [], tt⟩`. -/
theorem size_empty_d (n : ℕ) : (⟨n, [], Formula.tt⟩ : Instance).d = 0 := rfl

/-- Denotation of the polynomial-free instance `⟨n, [], tt⟩`. -/
theorem size_empty_denote (n : ℕ) :
    (⟨n, [], Formula.tt⟩ : Instance).denote = Set.univ := rfl

/-- Bitstring encoding of integers via a sign bit and the absolute value. -/
instance : BitstringEncoding ℤ where
  toEncoding :=
    { encode := fun z => BitstringEncoding.bitEncode (decide (z < 0), z.natAbs)
      decode := fun bits =>
        (BitstringEncoding.bitDecode bits : Option (Bool × ℕ)).map
          fun (p : Bool × ℕ) => if p.1 then -(p.2 : ℤ) else (p.2 : ℤ)
      decode_encode := fun z => by
        show Option.map
            (fun (p : Bool × ℕ) => if p.1 then -(p.2 : ℤ) else (p.2 : ℤ))
            (BitstringEncoding.bitDecode
              (BitstringEncoding.bitEncode (decide (z < 0), z.natAbs))) =
            some z
        rw [BitstringEncoding.bitDecode_bitEncode, Option.map_some]
        by_cases h : z < 0
        · have hnat : (z.natAbs : ℤ) = -z := by
            rw [← Int.natAbs_neg]
            exact Int.natAbs_of_nonneg (le_of_lt (neg_pos.mpr h))
          simp [h, hnat]
        · have hnat : (z.natAbs : ℤ) = z :=
            Int.natAbs_of_nonneg (le_of_not_gt h)
          simp [h, hnat]
    }

/-- Bitstring encoding of rationals via numerator and denominator. -/
instance : BitstringEncoding ℚ where
  toEncoding :=
    { encode := fun q => BitstringEncoding.bitEncode (q.num, q.den)
      decode := fun bits =>
        (BitstringEncoding.bitDecode bits : Option (ℤ × ℕ)).bind fun (p : ℤ × ℕ) =>
          let q₀ := (p.1 : ℚ) / (p.2 : ℚ)
          if q₀.num = p.1 ∧ q₀.den = p.2 then some q₀ else none
      decode_encode := fun q => by
        show Option.bind (BitstringEncoding.bitDecode
            (BitstringEncoding.bitEncode (q.num, q.den)) : Option (ℤ × ℕ))
            (fun (p : ℤ × ℕ) =>
              let q₀ := (p.1 : ℚ) / (p.2 : ℚ)
              if q₀.num = p.1 ∧ q₀.den = p.2 then some q₀ else none) = some q
        rw [BitstringEncoding.bitDecode_bitEncode, Option.bind_some]
        simp [Rat.num_div_den]
    }

/-- Bitstring encoding of exponent vectors via the list of values. -/
instance (n : ℕ) : BitstringEncoding (Fin n → ℕ) where
  toEncoding :=
    { encode := fun e => BitstringEncoding.bitEncode (List.ofFn e)
      decode := fun bits =>
        (BitstringEncoding.bitDecode bits : Option (List ℕ)).bind
          fun (xs : List ℕ) =>
            if h : xs.length = n then
              some fun (i : Fin n) => xs[i.val]'(by rw [h]; exact i.2)
            else none
      decode_encode := fun e => by
        change Option.bind (BitstringEncoding.bitDecode
            (BitstringEncoding.bitEncode (List.ofFn e)) : Option (List ℕ))
            (fun (xs : List ℕ) =>
              if h : xs.length = n then
                some fun (i : Fin n) => xs[i.val]'(by rw [h]; exact i.2)
              else none) = some e
        rw [BitstringEncoding.bitDecode_bitEncode, Option.bind_some,
          dite_eq_left List.length_ofFn]
        congr 1
        funext i
        exact List.getElem_ofFn (by rw [List.length_ofFn]; exact i.2)
    }

/-- Decoding at `Fin n → ℕ` runs the list decoder and checks the length. -/
theorem bitDecode_finFun (n : ℕ) (bits : List Bool) :
    (BitstringEncoding.bitDecode bits : Option (Fin n → ℕ)) =
      ((BitstringEncoding.bitDecode bits : Option (List ℕ)).bind
        fun (xs : List ℕ) =>
          if h : xs.length = n then
            some fun (i : Fin n) => xs[i.val]'(by rw [h]; exact i.2)
          else none) := rfl

/-- Bitstring encoding of monomials via coefficient and exponents. -/
instance (n : ℕ) : BitstringEncoding (Monomial n) where
  toEncoding :=
    { encode := fun m => BitstringEncoding.bitEncode (m.coeff, m.exps)
      decode := fun bits =>
        (BitstringEncoding.bitDecode bits : Option (ℚ × (Fin n → ℕ))).map
          fun (p : ℚ × (Fin n → ℕ)) => (⟨p.1, p.2⟩ : Monomial n)
      decode_encode := fun m => by
        show Option.map (fun (p : ℚ × (Fin n → ℕ)) => (⟨p.1, p.2⟩ : Monomial n))
            (BitstringEncoding.bitDecode
              (BitstringEncoding.bitEncode (m.coeff, m.exps))) = some m
        simp only [BitstringEncoding.bitDecode_bitEncode, Option.map_some]
    }

/-- Bitstring encoding of polynomials via the monomial list. -/
instance (n : ℕ) : BitstringEncoding (Poly n) where
  toEncoding :=
    { encode := fun p => BitstringEncoding.bitEncode p.monomials
      decode := fun bits =>
        (BitstringEncoding.bitDecode bits : Option (List (Monomial n))).map
          fun (ms : List (Monomial n)) => (⟨ms⟩ : Poly n)
      decode_encode := fun p => by
        show Option.map (fun (ms : List (Monomial n)) => (⟨ms⟩ : Poly n))
            (BitstringEncoding.bitDecode
              (BitstringEncoding.bitEncode p.monomials)) = some p
        simp only [BitstringEncoding.bitDecode_bitEncode, Option.map_some]
    }

/-- Token list of a formula in prefix order. -/
def Formula.toTokens : Formula → List ℕ
  | .tt => [0]
  | .ff => [1]
  | .atom i => [2, i]
  | .and l r => 3 :: (l.toTokens ++ r.toTokens)
  | .or l r => 4 :: (l.toTokens ++ r.toTokens)
  | .not f => 5 :: f.toTokens

/-- Fuel-bounded recursive descent parser for `Formula.toTokens`. -/
def Formula.parseTokensAux : ℕ → List ℕ → Option (Formula × List ℕ)
  | 0, _ => none
  | _ + 1, [] => none
  | f + 1, tag :: rest =>
      if tag = 0 then some (.tt, rest)
      else if tag = 1 then some (.ff, rest)
      else if tag = 2 then
        match rest with
        | [] => none
        | i :: rest' => some (.atom i, rest')
      else if tag = 3 then
        match parseTokensAux f rest with
        | none => none
        | some (l, rest₁) =>
            match parseTokensAux f rest₁ with
            | none => none
            | some (r, rest₂) => some (.and l r, rest₂)
      else if tag = 4 then
        match parseTokensAux f rest with
        | none => none
        | some (l, rest₁) =>
            match parseTokensAux f rest₁ with
            | none => none
            | some (r, rest₂) => some (.or l r, rest₂)
      else if tag = 5 then
        match parseTokensAux f rest with
        | none => none
        | some (g, rest₁) => some (.not g, rest₁)
      else none

/-- Parse a token list into a formula and the remaining tokens. -/
def Formula.parseTokens (toks : List ℕ) : Option (Formula × List ℕ) :=
  Formula.parseTokensAux toks.length toks

/-- The fuel-bounded parser inverts `toTokens` with sufficient fuel. -/
theorem Formula.parseTokensAux_toTokens_append (f : Formula) :
    ∀ (fuel : ℕ) (rest : List ℕ),
      f.toTokens.length ≤ fuel →
      Formula.parseTokensAux fuel (f.toTokens ++ rest) = some (f, rest) := by
  induction f with
  | tt =>
      intro fuel rest hf
      cases fuel with
      | zero =>
          simp only [Formula.toTokens, List.length_cons, List.length_nil] at hf
          omega
      | succ f => simp [Formula.toTokens, Formula.parseTokensAux]
  | ff =>
      intro fuel rest hf
      cases fuel with
      | zero =>
          simp only [Formula.toTokens, List.length_cons, List.length_nil] at hf
          omega
      | succ f => simp [Formula.toTokens, Formula.parseTokensAux]
  | atom i =>
      intro fuel rest hf
      cases fuel with
      | zero =>
          simp only [Formula.toTokens, List.length_cons, List.length_nil] at hf
          omega
      | succ f => simp [Formula.toTokens, Formula.parseTokensAux]
  | and l r ihl ihr =>
      intro fuel rest hf
      cases fuel with
      | zero =>
          simp only [Formula.toTokens, List.length_cons, List.length_append] at hf
          omega
      | succ f =>
          have hl : l.toTokens.length ≤ f := by
            simp only [Formula.toTokens, List.length_cons, List.length_append] at hf
            omega
          have hr : r.toTokens.length ≤ f := by
            simp only [Formula.toTokens, List.length_cons, List.length_append] at hf
            omega
          simp [Formula.toTokens, Formula.parseTokensAux, ihl f _ hl, ihr f _ hr]
  | or l r ihl ihr =>
      intro fuel rest hf
      cases fuel with
      | zero =>
          simp only [Formula.toTokens, List.length_cons, List.length_append] at hf
          omega
      | succ f =>
          have hl : l.toTokens.length ≤ f := by
            simp only [Formula.toTokens, List.length_cons, List.length_append] at hf
            omega
          have hr : r.toTokens.length ≤ f := by
            simp only [Formula.toTokens, List.length_cons, List.length_append] at hf
            omega
          simp [Formula.toTokens, Formula.parseTokensAux, ihl f _ hl, ihr f _ hr]
  | not g ih =>
      intro fuel rest hf
      cases fuel with
      | zero =>
          simp only [Formula.toTokens, List.length_cons] at hf
          omega
      | succ f =>
          have hg : g.toTokens.length ≤ f := by
            simp only [Formula.toTokens, List.length_cons] at hf
            omega
          simp [Formula.toTokens, Formula.parseTokensAux, ih f _ hg]

/-- The parser inverts `toTokens`, leaving trailing tokens untouched. -/
theorem Formula.parseTokens_toTokens_append (f : Formula) (rest : List ℕ) :
    Formula.parseTokens (f.toTokens ++ rest) = some (f, rest) := by
  unfold Formula.parseTokens
  apply Formula.parseTokensAux_toTokens_append
  rw [List.length_append]
  omega

/-- Parse a token list into a formula, requiring full consumption. -/
def Formula.parse (toks : List ℕ) : Option Formula :=
  match Formula.parseTokens toks with
  | some (f, []) => some f
  | _ => none

/-- Parsing tokenized output recovers the formula. -/
theorem Formula.parse_toTokens (f : Formula) :
    Formula.parse f.toTokens = some f := by
  have h := Formula.parseTokens_toTokens_append f []
  rw [List.append_nil] at h
  simp [Formula.parse, h]

/-- Bitstring encoding of formulas via the token list. -/
instance : BitstringEncoding Formula where
  toEncoding :=
    { encode := fun f => BitstringEncoding.bitEncode f.toTokens
      decode := fun bits =>
        (BitstringEncoding.bitDecode bits : Option (List ℕ)).bind Formula.parse
      decode_encode := fun f => by
        show Option.bind (BitstringEncoding.bitDecode
            (BitstringEncoding.bitEncode f.toTokens) : Option (List ℕ))
            Formula.parse = some f
        simp [BitstringEncoding.bitDecode_bitEncode, Formula.parse_toTokens]
    }

/-- Bitstring encoding of instances via dimension, polynomial bits, formula. -/
instance : BitstringEncoding Instance where
  toEncoding :=
    { encode := fun I =>
        BitstringEncoding.bitEncode
          (I.n, (BitstringEncoding.bitEncode I.polys, I.formula))
      decode := fun bits =>
        (BitstringEncoding.bitDecode bits :
          Option (ℕ × (List Bool × Formula))).bind
          fun (p : ℕ × (List Bool × Formula)) =>
            (BitstringEncoding.bitDecode p.2.1 : Option (List (Poly p.1))).bind
              fun (polys : List (Poly p.1)) =>
                some (⟨p.1, polys, p.2.2⟩ : Instance)
      decode_encode := fun I => by
        show Option.bind (BitstringEncoding.bitDecode
            (BitstringEncoding.bitEncode
              (I.n, (BitstringEncoding.bitEncode I.polys, I.formula))) :
            Option (ℕ × (List Bool × Formula)))
            (fun (p : ℕ × (List Bool × Formula)) =>
              Option.bind (BitstringEncoding.bitDecode p.2.1 :
                Option (List (Poly p.1)))
                fun (polys : List (Poly p.1)) =>
                  some (⟨p.1, polys, p.2.2⟩ : Instance)) = some I
        simp [BitstringEncoding.bitDecode_bitEncode]
    }

/-- Decoding the encoding of an instance returns the instance. -/
theorem instance_roundTrip (I : Instance) :
    BitstringEncoding.bitDecode (BitstringEncoding.bitEncode I) = some I :=
  BitstringEncoding.bitDecode_bitEncode I

/-- A sum of natural-valued `e : ι → ℕ` over a finset is bounded by
the product of successors. -/
theorem sum_le_prod_add_one {ι : Type*} (s : Finset ι)
    (e : ι → ℕ) : ∑ v ∈ s, e v ≤ ∏ v ∈ s, (e v + 1) := by
  classical
  refine Finset.induction ?_ ?_ s
  · simp
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hP : 1 ≤ ∏ v ∈ s, (e v + 1) :=
      Finset.one_le_prod fun v _ => by omega
    have hea : e a ≤ e a * ∏ v ∈ s, (e v + 1) :=
      le_mul_of_one_le_right (Nat.zero_le _) hP
    calc e a + ∑ v ∈ s, e v
        ≤ e a * ∏ v ∈ s, (e v + 1) + ∏ v ∈ s, (e v + 1) := by omega
      _ = (e a + 1) * ∏ v ∈ s, (e v + 1) := by rw [add_mul, one_mul]

/-- For a monomial `m` of a polynomial `p` in `I.polys`, the monomial
size is at most `I.size`. -/
theorem monomial_size_le {I : Instance} {p : Poly I.n} {m : Monomial I.n}
    (hp : p ∈ I.polys) (hm : m ∈ p.monomials) : Monomial.size m ≤ I.size := by
  have h1 : Monomial.size m ≤ (p.monomials.map Monomial.size).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hm)
  have h2 : Poly.size p ≤ (I.polys.map Poly.size).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hp)
  have h3 : (p.monomials.map Monomial.size).sum ≤ Poly.size p := by
    unfold Poly.size
    omega
  unfold Instance.size
  omega

/-- For a monomial `m` of a polynomial `p` in `I.polys`, the exponent
sum is at most `2 ^ I.size`. -/
theorem expSum_le_two_pow_size {I : Instance} {p : Poly I.n} {m : Monomial I.n}
    (hp : p ∈ I.polys) (hm : m ∈ p.monomials) :
    ∑ v, m.exps v ≤ 2 ^ I.size := by
  have hprod : ∏ v, (m.exps v + 1) ≤ ∏ v, 2 ^ Nat.size (m.exps v) :=
    Finset.prod_le_prod fun v _ => by
      have h := Nat.lt_size_self (m.exps v)
      omega
  have hexp : ∏ v, 2 ^ Nat.size (m.exps v) = 2 ^ ∑ v, Nat.size (m.exps v) :=
    Finset.prod_pow_eq_pow_sum Finset.univ _ 2
  have hsum : ∑ v, m.exps v ≤ ∏ v, (m.exps v + 1) :=
    sum_le_prod_add_one Finset.univ m.exps
  have hsize : ∑ v, Nat.size (m.exps v) ≤ Monomial.size m := by
    have hle : ∑ v, Nat.size (m.exps v) ≤ ∑ v, (1 + Nat.size (m.exps v)) :=
      Finset.sum_le_sum fun v _ => by omega
    have hM : ∑ v, (1 + Nat.size (m.exps v)) ≤ Monomial.size m := by
      unfold Monomial.size
      omega
    omega
  have hmono := monomial_size_le hp hm
  calc ∑ v, m.exps v ≤ ∏ v, (m.exps v + 1) := hsum
    _ ≤ ∏ v, 2 ^ Nat.size (m.exps v) := hprod
    _ = 2 ^ ∑ v, Nat.size (m.exps v) := hexp
    _ ≤ 2 ^ Monomial.size m := pow_le_pow_right₀ (by omega) hsize
    _ ≤ 2 ^ I.size := pow_le_pow_right₀ (by omega) hmono

/-- A monomial term has degree at most its exponent sum. -/
theorem termDegree_le_expSum {n : ℕ} (m : Monomial n) :
    (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m.exps)
      m.coeff).totalDegree ≤ ∑ v, m.exps v := by
  by_cases hc : m.coeff = 0
  · rw [hc, MvPolynomial.monomial_zero, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _
  · rw [MvPolynomial.totalDegree_monomial _ hc,
      Finsupp.equivFunOnFinite_symm_sum]

/-- For a list of rational polynomials in `Fin n` variables with a
common natural bound `B` on term degrees, the sum's degree is at most
`B`. -/
theorem totalDegree_list_sum_le {n : ℕ}
    (l : List (MvPolynomial (Fin n) ℚ)) :
    ∀ (B : ℕ), (∀ t ∈ l.map MvPolynomial.totalDegree, t ≤ B) →
      l.sum.totalDegree ≤ B := by
  induction l with
  | nil =>
      intro B _
      simp only [List.sum_nil, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le B
  | cons a l ih =>
      intro B h
      rw [List.sum_cons]
      have ha : a.totalDegree ≤ B := h _ (by simp)
      have hmem : ∀ t ∈ l.map MvPolynomial.totalDegree,
          t ∈ (a :: l).map MvPolynomial.totalDegree := by
        intro t ht
        rw [List.map_cons]
        exact List.mem_cons_of_mem _ ht
      have hl : l.sum.totalDegree ≤ B := ih B (fun t ht => h t (hmem t ht))
      calc (a + l.sum).totalDegree ≤ max a.totalDegree l.sum.totalDegree :=
            MvPolynomial.totalDegree_add a l.sum
        _ ≤ B := max_le ha hl

/-- For `l : List ℕ` and `B : ℕ`, `l.max?.getD 0` is at most `B` when
every element is. -/
theorem max_getD_le (l : List ℕ) (B : ℕ) (h : ∀ x ∈ l, x ≤ B) :
    l.max?.getD 0 ≤ B := by
  match hm : l.max? with
  | none => simp
  | some m =>
      simp only [Option.getD_some]
      exact h m (List.max?_mem hm)

/-- The degree `d` is at most exponential in the instance size. -/
theorem d_le_two_pow_size (I : Instance) : I.d ≤ 2 ^ I.size := by
  have hpoly : ∀ p ∈ I.polys, (Poly.eval p).totalDegree ≤ 2 ^ I.size := by
    intro p hp
    have hterms : ∀ t ∈ ((p.monomials.map fun m =>
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m.exps)
          m.coeff).map MvPolynomial.totalDegree), t ≤ 2 ^ I.size := by
      intro t ht
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
      calc (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m.exps)
              m.coeff).totalDegree ≤ ∑ v, m.exps v := termDegree_le_expSum m
        _ ≤ 2 ^ I.size := expSum_le_two_pow_size hp hm
    have hsum := totalDegree_list_sum_le _ (2 ^ I.size) hterms
    simpa [Poly.eval] using hsum
  unfold Instance.d
  apply max_getD_le
  intro t ht
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
  exact hpoly p hp

end MetaMathlibExt.SemialgebraicInstance

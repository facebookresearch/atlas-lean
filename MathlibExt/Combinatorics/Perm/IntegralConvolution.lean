/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



module

public import MathlibExt.Data.Fin.Tuple.StableSort
public import MathlibExt.Combinatorics.Perm.EulerianLabelings
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Tactic.Ring

/-!
# Integral convolution and parameter signs

For a commutative ring `R`, define `C_n(m)` in `R[S_n]` by summing every labeling `f : Fin n →
Fin m`, with contribution `sign(sort f) [sort f]`. Its coefficient at `σ` is the size of the
sorting fiber at `σ`, multiplied by `sign σ`.

These elements satisfy `C_n(a)C_n(b)=C_n(ab)` for all natural parameters. The empty word gives
`C_0(m)=1`; a positive word with empty alphabet gives `C_n(0)=0`.

The parameter-signed element is `Λ_n(m)=(-1)^(m-1) C_n(m)`, with subtraction in `ℕ`. Its
composition law is `Λ_n(l)Λ_n(m)=(-1)^((l-1)(m-1)) Λ_n(lm)` for positive `l,m`. This
definition specifies its parameter sign directly.

The multiplication identity is the tensor-bialgebra form of the composition law for
convolution powers of the identity, with odd generators giving the permutation signs.
For that law in commutative or cocommutative graded bialgebras, see F. Patras,
*La décomposition en poids des algèbres de Hopf*, Ann. Inst. Fourier 43 (1993),
1067–1087, Proposition 1.4, credited there to Gerstenhaber and Schack.
-/

@[expose] public section
noncomputable section

open scoped BigOperators

universe u

namespace Equiv.Perm

variable (R : Type u) [CommRing R]

/-- Let `R` be a commutative ring and `n,m : ℕ`. Define `C_n(m) = ∑ f : Fin n → Fin m, sign(sort
f) [sort f]` in `R[S_n]`, with integer signs cast to `R`. `integralConvolutionElement R n m`
is this finite sum, with each labeling contributing its stable-sorting permutation. -/
def integralConvolutionElement (n m : ℕ) : MonoidAlgebra R (Perm (Fin n)) :=
  ∑ f : Fin n → Fin m, MonoidAlgebra.single (Tuple.sort f) (((Tuple.sort f).sign : ℤ) : R)

/-- Let `R` be a commutative ring and `n,m : ℕ`. Define `C_n(m) = ∑ f : Fin n → Fin m, sign(sort
f) [sort f]` in `R[S_n]`, with integer signs cast to `R`. `C_n(m) = ∑ σ ∈ S_n, |{f : Fin n →
Fin m | sort f=σ}| * sign(σ) [σ]`, with the cardinality and sign cast to `R`. -/
theorem integralConvolutionElement_eq_fiber_sum (n m : ℕ) :
    integralConvolutionElement R n m =
      ∑ σ : Perm (Fin n), MonoidAlgebra.single σ
        ((Fintype.card {f : Fin n → Fin m // Tuple.sort f = σ} : R) * (((σ.sign : ℤ) : R))) := by
  classical
  let e := Equiv.sigmaFiberEquiv (fun f : Fin n → Fin m => Tuple.sort f)
  rw [integralConvolutionElement,
    ← e.sum_comp (fun f => MonoidAlgebra.single (Tuple.sort f) (((Tuple.sort f).sign : ℤ) : R)),
    Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro σ _
  have hconst (f : {f : Fin n → Fin m // Tuple.sort f = σ}) :
      MonoidAlgebra.single (Tuple.sort (e ⟨σ, f⟩)) (((Tuple.sort (e ⟨σ, f⟩)).sign : ℤ) : R) =
        MonoidAlgebra.single σ (((σ.sign : ℤ) : R)) := by
    change MonoidAlgebra.single (Tuple.sort f.val) (((Tuple.sort f.val).sign : ℤ) : R) = _
    rw [f.property]
  simp_rw [hconst]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R,
    MonoidAlgebra.smul_single, smul_eq_mul]

/-- Let `R` be a commutative ring and `n,m : ℕ`. Define `C_n(m) = ∑ f : Fin n → Fin m, sign(sort
f) [sort f]` in `R[S_n]`, with integer signs cast to `R`. For `σ ∈ S_n`, the coefficient of
`[σ]` is `|{f : Fin n → Fin m | sort f=σ}| * sign(σ)` in `R`. -/
theorem integralConvolutionElement_coefficient (n m : ℕ) (σ : Perm (Fin n)) :
    (integralConvolutionElement R n m).coeff σ =
      (Fintype.card {f : Fin n → Fin m // Tuple.sort f = σ} : R) * (((σ.sign : ℤ) : R)) := by
  classical
  rw [integralConvolutionElement_eq_fiber_sum]
  simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Let `R` be a commutative ring, `n,m : ℕ`, and `σ ∈ S_(n+1)`. The coefficient of `[σ]` in
`integralConvolutionElement R (n+1) m` is `Nat.choose (n+m-descentNumber σ) (n+1) * sign(σ)`,
with both integer factors cast to `R`. -/
theorem integralConvolutionElement_coefficient_succ (n m : ℕ) (σ : Perm (Fin (n + 1))) :
    (integralConvolutionElement R (n + 1) m).coeff σ =
      (((n + m - descentNumber σ).choose (n + 1) : ℕ) : R) * (((σ.sign : ℤ) : R)) := by
  rw [integralConvolutionElement_coefficient, card_sortFiber]

variable {S : Type*} [CommRing S]

/-- For commutative rings `R,S`, a ring homomorphism `f : R →+* S`, and `n,m : ℕ`, the
coefficient-wise group-ring map sends `integralConvolutionElement R n m` to
`integralConvolutionElement S n m`. -/
theorem map_integralConvolutionElement (f : R →+* S) (n m : ℕ) :
    (MonoidAlgebra.mapRingHom (Perm (Fin n)) f) (integralConvolutionElement R n m) =
      integralConvolutionElement S n m := by
  classical
  rw [integralConvolutionElement, map_sum, integralConvolutionElement]
  simp only [MonoidAlgebra.mapRingHom_single, map_intCast]

/-- For a commutative ring `R` and `n,a,b : ℕ`, `integralConvolutionElement R n a *
integralConvolutionElement R n b = integralConvolutionElement R n (a*b)` in `R[S_n]`. -/
theorem integralConvolutionElement_mul (n a b : ℕ) :
    integralConvolutionElement R n a * integralConvolutionElement R n b =
      integralConvolutionElement R n (a * b) := by
  classical
  let e := Tuple.successiveStableFinLabelsEquiv n a b
  conv_rhs => rw [Nat.mul_comm a b]
  unfold integralConvolutionElement
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single]
  have hsign (f : Fin n → Fin a) (g : Fin n → Fin b) :
      (((Tuple.sort f).sign : ℤ) : R) * (((Tuple.sort g).sign : ℤ) : R) =
        (((Tuple.sort f * Tuple.sort g).sign : ℤ) : R) := by
    rw [Equiv.Perm.sign_mul]
    simp only [Units.val_mul, Int.cast_mul]
  simp_rw [hsign]
  rw [← Fintype.sum_prod_type' (fun (f : Fin n → Fin a) (g : Fin n → Fin b) =>
    MonoidAlgebra.single (Tuple.sort f * Tuple.sort g)
      (((Tuple.sort f * Tuple.sort g).sign : ℤ) : R))]
  rw [← e.symm.sum_comp (fun z => MonoidAlgebra.single (Tuple.sort z.1 * Tuple.sort z.2)
    (((Tuple.sort z.1 * Tuple.sort z.2).sign : ℤ) : R))]
  apply Finset.sum_congr rfl
  intro h _
  have hp := Tuple.sort_successiveStableFinLabelsEquiv n a b (e.symm h)
  rw [show Tuple.successiveStableFinLabelsEquiv n a b (e.symm h) = h from
    e.apply_symm_apply h] at hp
  rw [← hp]

/-- For a commutative ring `R` and every `m : ℕ`, `integralConvolutionElement R 0 m = 1` in
`R[S_0]`, since there is one empty labeling. -/
theorem integralConvolutionElement_degree_zero (m : ℕ) :
    integralConvolutionElement R 0 m = 1 := by
  classical
  let : Unique (Fin 0 → Fin m) :=
    { default := Fin.elim0, uniq := fun f => funext (fun i => Fin.elim0 i) }
  have hs : Tuple.sort (default : Fin 0 → Fin m) = 1 := Subsingleton.elim _ _
  rw [integralConvolutionElement, Fintype.sum_unique, hs]
  simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, ← MonoidAlgebra.one_def]

/-- For a commutative ring `R` and `n : ℕ` with `0<n`, `integralConvolutionElement R n 0 = 0`
because no labeling `Fin n → Fin 0` exists. -/
theorem integralConvolutionElement_zero_parameter (n : ℕ) (hn : 0 < n) :
    integralConvolutionElement R n 0 = 0 := by
  classical
  let : IsEmpty (Fin n → Fin 0) :=
    ⟨fun f => Fin.elim0 (f ⟨0, hn⟩)⟩
  rw [integralConvolutionElement, Finset.univ_eq_empty, Finset.sum_empty]

/-- For a commutative ring `R` and `n,m : ℕ`, multiply the signed stable-sort sum `C_n(m)` by
the parameter sign `(-1:R)^(m-1)`. Subtraction is in `ℕ`, so the element is defined also at
`m = 0`; positivity is needed only for its composition law. -/
def parameterSignedConvolutionElement (n m : ℕ) : MonoidAlgebra R (Perm (Fin n)) :=
  (-1 : R) ^ (m - 1) • integralConvolutionElement R n m

/-- For every parameter `m : ℕ`, the degree-zero parameter-signed element is
`(-1:R)^(m-1) • 1` in `R[S_0]`. -/
theorem parameterSignedConvolutionElement_degree_zero (m : ℕ) :
    parameterSignedConvolutionElement R 0 m =
      (-1 : R) ^ (m - 1) • (1 : MonoidAlgebra R (Perm (Fin 0))) := by
  rw [parameterSignedConvolutionElement, integralConvolutionElement_degree_zero]

/-- For a positive word length, the parameter-signed element at the empty alphabet is zero. -/
theorem parameterSignedConvolutionElement_zero_parameter (n : ℕ) (hn : 0 < n) :
    parameterSignedConvolutionElement R n 0 = 0 := by
  rw [parameterSignedConvolutionElement, integralConvolutionElement_zero_parameter R n hn,
    smul_zero]

private theorem trueLambda_sign_composition (a b : ℕ) :
    (-1 : R) ^ a * (-1 : R) ^ b =
      (-1 : R) ^ (a * b) * (-1 : R) ^ ((a + 1) * (b + 1) - 1) := by
  have he : (a + 1) * (b + 1) - 1 = a * b + a + b := by
    calc
      _ = (a * b + a + b + 1) - 1 := by congr 1; ring
      _ = a * b + a + b := Nat.add_sub_cancel _ _
  have ht : a * b + (a * b + a + b) = 2 * (a * b) + (a + b) := by ring
  rw [he]
  conv_lhs => rw [← pow_add]
  conv_rhs => rw [← pow_add, ht, pow_add, pow_mul]
  simp only [neg_one_sq, one_pow, one_mul]

/-- For a commutative ring `R` and positive parameters `l,m`, the parameter-signed elements
satisfy `Λ_n(l) * Λ_n(m) = (-1:R)^((l-1)*(m-1)) • Λ_n(l*m)`. -/
theorem parameterSignedConvolutionElement_mul (n l m : ℕ) (hl : 0 < l) (hm : 0 < m) :
    parameterSignedConvolutionElement R n l * parameterSignedConvolutionElement R n m =
      (-1 : R) ^ ((l - 1) * (m - 1)) • parameterSignedConvolutionElement R n (l * m) := by
  cases l with
  | zero => omega
  | succ a =>
    cases m with
    | zero => omega
    | succ b =>
      rw [parameterSignedConvolutionElement, parameterSignedConvolutionElement,
        smul_mul_assoc, mul_smul_comm, integralConvolutionElement_mul, smul_smul,
        parameterSignedConvolutionElement, smul_smul]
      simp only [Nat.succ_sub_one]
      rw [trueLambda_sign_composition]

/-- For a commutative ring `R`, `n,m : ℕ`, and `hm : 0 < m`,
`trueLambdaElement R n m hm = (-1:R)^(m-1) • integralConvolutionElement R n m`.
The proof parameter retains the original positive-parameter call signature. -/
@[deprecated "Use `parameterSignedConvolutionElement` without the positivity proof."
  (since := "2026-12-03")]
abbrev trueLambdaElement (n m : ℕ) (_hm : 0 < m) : MonoidAlgebra R (Perm (Fin n)) :=
  parameterSignedConvolutionElement R n m

/-- For a commutative ring `R`, `m : ℕ`, and `hm : 0 < m`,
`trueLambdaElement R 0 m hm = (-1:R)^(m-1) • 1` in `R[S_0]`. -/
@[deprecated "Use `parameterSignedConvolutionElement_degree_zero` without the positivity proof."
  (since := "2026-12-03")]
theorem trueLambdaElement_degree_zero (m : ℕ) (hm : 0 < m) :
    trueLambdaElement R 0 m hm =
      (-1 : R) ^ (m - 1) • (1 : MonoidAlgebra R (Perm (Fin 0))) :=
  parameterSignedConvolutionElement_degree_zero R m

/-- For a commutative ring `R`, `n,l,m : ℕ`, and positive-parameter proofs `hl` and `hm`,
`trueLambdaElement R n l hl * trueLambdaElement R n m hm` equals
`(-1:R)^((l-1)*(m-1)) • trueLambdaElement R n (l*m) (Nat.mul_pos hl hm)`. -/
@[deprecated "Use `parameterSignedConvolutionElement_mul`." (since := "2026-12-03")]
theorem trueLambdaElement_mul (n l m : ℕ) (hl : 0 < l) (hm : 0 < m) :
    trueLambdaElement R n l hl * trueLambdaElement R n m hm =
      (-1 : R) ^ ((l - 1) * (m - 1)) • trueLambdaElement R n (l * m) (Nat.mul_pos hl hm) :=
  parameterSignedConvolutionElement_mul R n l m hl hm

end Equiv.Perm

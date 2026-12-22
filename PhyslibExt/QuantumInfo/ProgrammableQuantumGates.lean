/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.States.Mixed.MState
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Deterministic and probabilistic programmable quantum gates

## i. Overview

A fixed unitary processor receives a data ket and a program ket. If the processor implements
one gate exactly on every data ket, the residual program ket cannot carry information about
the data. If it implements two unitaries that are not equal up to a global phase, their input
programs must be orthogonal. Hence a program register of dimension $N$ can implement at most
$N$ pairwise phase-inequivalent gates deterministically.

The processor preserves inner products of two inputs even when their data kets differ. Taking
all pairs of basis kets gives a matrix identity: the input program overlap times the identity
is the output program overlap times $U^*V$. This determines the off-diagonal entries as well as
the diagonal, without dividing by an inner product that might be zero.

A heralded processor evades the deterministic bound. Encode a qubit unitary $U$ in the program
$(I\otimes U)|\Phi^+\rangle$. Project the data and the first program qubit onto $\Phi^+$.
On this branch, of probability $1/4$, the normalized last qubit is exactly $U|d\rangle$.
This is the single-qubit success branch, not a claim about optimal success probabilities.

## ii. Key results

* `ProgrammableGates.fixed_residual` removes the apparent dependence on the data ket.
* `ProgrammableGates.no_programming` proves orthogonality for inequivalent deterministic gates.
* `ProgrammableGates.program_capacity` bounds the size of any finite family of such gates.
* `ProgrammableGates.heralded_qubit_gate` computes the actual Bell projection and its output.

## iii. Table of contents

* A. Inner products and deterministic processor programs
* B. A Bell program and a heralded qubit gate

## iv. References

M. A. Nielsen and I. L. Chuang, *Programmable Quantum Gate Arrays*, Phys. Rev. Lett. 79 (1997),
no. 2, 321–324, [DOI](https://doi.org/10.1103/PhysRevLett.79.321), read in
[arXiv:quant-ph/9703032v1](https://arxiv.org/pdf/quant-ph/9703032v1): processor model (1)–(5),
p. 1; dimension bound and (6)–(10), p. 2; Bell program and branches (11)–(17), p. 2, and
success probability on p. 3.
-/

@[expose] public section

noncomputable section

open Matrix Finset Complex Braket
open scoped Matrix Kronecker ComplexOrder

namespace ProgrammableGates

/-! ## A. Inner products and deterministic processor programs -/

/-- Unitary matrices on a finite complex data or program register. -/
private abbrev Uni (d : Type*) [Fintype d] [DecidableEq d] :=
  Matrix.unitaryGroup d ℂ

/-- Conjugate-linear first slot of the computational inner product. -/
private def ip {d : Type*} [Fintype d] (x y : d → ℂ) :=
  star x ⬝ᵥ y

/-- Tensor product of amplitude vectors, with the left register first. -/
private def tens {d p : Type*} (x : d → ℂ) (y : p → ℂ) (t : d × p) :=
  x t.1 * y t.2

private lemma ip_tens {d p : Type*} [Fintype d] [Fintype p] (x y : d → ℂ) (a b : p → ℂ) :
    ip (tens x a) (tens y b) = ip x y * ip a b := by
  simp only [ip, tens, dotProduct, Pi.star_apply, Fintype.sum_prod_type, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  ring

private lemma ipU {d : Type*} [Fintype d] [DecidableEq d] (U : Uni d) (x y : d → ℂ) :
    ip (U.val *ᵥ x) (U.val *ᵥ y) = ip x y := by
  rw [ip, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    show U.valᴴ * U.val = 1 from U.property.1, Matrix.one_mulVec]
  rfl

private lemma self {d : Type*} [Fintype d] (x : Ket d) : ip x.vec x.vec = 1 :=
  Braket.dot_self_eq_one x

/-- Processor action with a specified input program and one fixed residual ket. -/
private def computes {d p : Type*} [Fintype d] [Fintype p] [DecidableEq d] [DecidableEq p]
    (G : Uni (d × p)) (U : Uni d) (a b : Ket p) :=
  ∀ x : Ket d, G.val *ᵥ tens x.vec a.vec = tens (U.val *ᵥ x.vec) b.vec

private lemma basisIp {d : Type*} [Fintype d] (i : d) (v : d → ℂ) :
    ip (Ket.basis i).vec v = v i := by
  classical
  simp [ip, dotProduct, Ket.basis, apply_ite (star (R := ℂ)), ite_mul]

private lemma colU {d : Type*} [Fintype d] [DecidableEq d] (U : Uni d) (i : d) (j : d) :
    (U.val *ᵥ (Ket.basis i).vec) j = U.val j i := by
  simp [Matrix.mulVec, dotProduct, Ket.basis, mul_ite]

private lemma cross {d p : Type*} [Fintype d] [Fintype p] [DecidableEq d] [DecidableEq p]
    {G : Uni (d × p)} {U V : Uni d} {a b c e : Ket p} (hu : computes G U a b)
    (hv : computes G V c e) (x y : Ket d) :
    ip x.vec y.vec * ip a.vec c.vec =
      ip (U.val *ᵥ x.vec) (V.val *ᵥ y.vec) * ip b.vec e.vec :=
  by
  have h := ipU G (tens x.vec a.vec) (tens y.vec c.vec)
  rw [hu x, hv y, ip_tens, ip_tens] at h; exact h.symm

private lemma phaseNorm {d : Type*} [Fintype d] [Nonempty d] [DecidableEq d] {U V : Uni d}
    (z : ℂ) (h : V.val = z • U.val) : ‖z‖ = 1 := by
  let i : d := Classical.arbitrary d
  have a := Matrix.unitaryGroup_row_norm V i; have b := Matrix.unitaryGroup_row_norm U i
  change ∑ j, ‖V.val j i‖ ^ 2 = 1 at a; rw [h] at a
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum, b,
    mul_one] at a
  nlinarith [norm_nonneg z]

private lemma orthogonal {d p : Type*} [Fintype d] [Fintype p] [Nonempty d]
    [DecidableEq d] [DecidableEq p] {G : Uni (d × p)} {U V : Uni d} {a b c e : Ket p}
    (hu : computes G U a b) (hv : computes G V c e)
    (hne : ¬∃ z : ℂ, ‖z‖ = 1 ∧ V.val = z • U.val) :
    ip a.vec c.vec = 0 ∧ ip b.vec e.vec = 0 := by
  let τ := ip a.vec c.vec; let σ := ip b.vec e.vec
  have he (i j : d) : (1 : Matrix d d ℂ) i j * τ = (U.valᴴ * V.val) i j * σ := by
    have h := cross hu hv (Ket.basis i) (Ket.basis j); rw [basisIp] at h
    simp only [ip, dotProduct, Pi.star_apply, colU] at h
    simpa [Ket.basis, Matrix.one_apply, τ, σ, ip, dotProduct, Matrix.mul_apply,
      Matrix.conjTranspose_apply, eq_comm] using h
  have hs : σ = 0 := by
    by_contra hs; let z := τ / σ
    have hm : U.valᴴ * V.val = z • (1 : Matrix d d ℂ) := by
      ext i j; have h := he i j
      change _ = z * _; unfold z; field_simp; linear_combination -h
    have hvv : V.val = z • U.val := by
      have h := congrArg (fun A : Matrix d d ℂ ↦ U.val * A) hm
      change U.val * (U.valᴴ * V.val) = U.val * (z • 1) at h
      rw [← Matrix.mul_assoc, show U.val * U.valᴴ = 1 from U.property.2, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one] at h
      exact h
    exact hne ⟨z, phaseNorm z hvv, hvv⟩
  have h := he (Classical.arbitrary d) (Classical.arbitrary d)
  rw [hs, mul_zero, Matrix.one_apply_eq, one_mul] at h; exact ⟨h, hs⟩

private lemma dim_bound {ι d p : Type*} [Fintype ι] [Fintype d] [Fintype p] [Nonempty d]
    [DecidableEq d] [DecidableEq p] (G : Uni (d × p)) (F : ι → Uni d) (a b : ι → Ket p)
    (hh : ∀ i, computes G (F i) (a i) (b i))
    (sep : ∀ i j, i ≠ j → ¬∃ z : ℂ, ‖z‖ = 1 ∧ (F j).val = z • (F i).val) :
    Fintype.card ι ≤ Fintype.card p := by
  classical
  let T : Matrix p ι ℂ := .of fun r i ↦ a i r
  have e : Tᴴ * T = 1 := by
    ext i j; change ip (a i).vec (a j).vec = _; by_cases h : i = j
    · subst j; simpa using self (a i)
    · simpa [Matrix.one_apply, h] using (orthogonal (hh i) (hh j) (sep i j h)).1
  have rank := (Matrix.rank_mul_le_right Tᴴ T).trans T.rank_le_card_height
  rw [e, Matrix.rank_one] at rank; exact rank

private lemma ket_eq {d : Type*} [Fintype d] {p q : Ket d} (h : ip p.vec q.vec = 1) :
    p = q := by
  have hs : ip q.vec p.vec = star (ip p.vec q.vec) := by simp [ip, dotProduct, mul_comm]
  rw [h, star_one] at hs
  have hh : star (p.vec - q.vec) ⬝ᵥ (p.vec - q.vec) = 0 := by
    rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    change ip p.vec p.vec - ip p.vec q.vec - (ip q.vec p.vec - ip q.vec q.vec) = 0
    rw [self, self, h, hs]; ring
  exact Ket.ext (congrFun (sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp hh)))

private lemma common {d p : Type*} [Fintype d] [Fintype p] [Nonempty d] [DecidableEq d]
    [DecidableEq p] {G : Uni (d × p)} {U : Uni d} {a : Ket p}
    (hyp :
      ∀ x : Ket d, ∃ b : Ket p, G.val *ᵥ tens x.vec a.vec = tens (U.val *ᵥ x.vec) b.vec) :
    ∃ b, computes G U a b := by
  choose f hf using hyp
  have fixed (x y : Ket d) (hne : ip x.vec y.vec ≠ 0) : f x = f y := by
    have e := ipU G (tens x.vec a.vec) (tens y.vec a.vec)
    rw [hf x, hf y, ip_tens, ip_tens, ipU, self] at e
    exact ket_eq (mul_left_cancel₀ hne e)
  -- Orthogonal inputs cannot be cancelled against each other. Each data ket overlaps
  -- a basis ket, and every basis ket overlaps the same uniform superposition.
  let χ : Ket d := uniform_superposition
  have nz (i : d) : χ i ≠ 0 := by
    simp [χ, uniform_superposition, Ket.normalize, Ket.apply, Fintype.card_ne_zero]
  refine ⟨f χ, ?_⟩; intro x; rw [hf x]; obtain ⟨i, hi⟩ := x.exists_ne_zero
  have ex := fixed (Ket.basis i) x (by rw [basisIp]; exact hi)
  have ey := fixed (Ket.basis i) χ (by rw [basisIp]; exact nz i)
  rw [← ex, ey]


/-- **Exact deterministic program.** Let the data and program registers be finite-dimensional
complex spaces. A unitary processor $G$ implements a data unitary $U$ with input program $a$
if, for every normalized data ket $x$, the output factors as $(Ux)\otimes b$ with a normalized
residual program ket $b$ that may depend on $x$. The data register comes first.

Source: M. A. Nielsen and I. L. Chuang, *Programmable Quantum Gate Arrays*, Phys. Rev. Lett. 79
(1997), no. 2, 321–324, [DOI](https://doi.org/10.1103/PhysRevLett.79.321), read in
[arXiv:quant-ph/9703032v1, (1)–(5), p. 1](https://arxiv.org/pdf/quant-ph/9703032v1#page=1).
Nielsen and Chuang use qubit registers. The general finite-dimensional model is defined here. -/
def Implements {d p : Type*} [Fintype d] [Fintype p] [DecidableEq d] [DecidableEq p]
    (G : Matrix.unitaryGroup (d × p) ℂ) (U : Matrix.unitaryGroup d ℂ) (a : Ket p) : Prop :=
  ∀ x : Ket d, ∃ b : Ket p, G.val *ᵥ (x.prod a).vec = fun z ↦ (U.val *ᵥ x.vec) z.1 * b z.2

/-- **Data-independent residual program.** Let the data and program registers be finite-dimensional
complex spaces, with the data register of positive dimension. If a fixed unitary processor $G$
with pure program $a$ implements $U$ exactly on every normalized data ket $x$, one residual
program ket $b$ works for them all: $G(x\otimes a)=(Ux)\otimes b$.

Source: M. A. Nielsen and I. L. Chuang, *Programmable Quantum Gate Arrays*, Phys. Rev. Lett. 79
(1997), no. 2, 321–324, [DOI](https://doi.org/10.1103/PhysRevLett.79.321), read in
[arXiv:quant-ph/9703032v1, (1)–(5), p. 1](https://arxiv.org/pdf/quant-ph/9703032v1#page=1).
Nielsen and Chuang use qubit registers. The arbitrary finite-dimensional case is proved here. -/
theorem fixed_residual {d p : Type*} [Fintype d] [Fintype p] [Nonempty d]
    [DecidableEq d] [DecidableEq p] (G : Matrix.unitaryGroup (d × p) ℂ)
    (U : Matrix.unitaryGroup d ℂ) (a : Ket p) (h : Implements G U a) :
    ∃ b : Ket p, ∀ x : Ket d, G.val *ᵥ (x.prod a).vec =
      fun z ↦ (U.val *ᵥ x.vec) z.1 * b z.2 := common h

/-- **No-programming theorem.** Let a fixed unitary processor act on finite-dimensional complex
data and program registers, with the data register of positive dimension. Suppose it implements
$U,V$ exactly on every data ket using pure programs $a,c$. If no unit complex scalar $z$
satisfies $V=zU$, then $\langle a|c\rangle=0$.

Source: M. A. Nielsen and I. L. Chuang, *Programmable Quantum Gate Arrays*, Phys. Rev. Lett. 79
(1997), no. 2, 321–324, [DOI](https://doi.org/10.1103/PhysRevLett.79.321), read in
[arXiv:quant-ph/9703032v1, Result and (6)–(10),
p. 2](https://arxiv.org/pdf/quant-ph/9703032v1#page=2).
Nielsen and Chuang use qubit registers. The arbitrary finite-dimensional case is proved here. -/
theorem no_programming {d p : Type*} [Fintype d] [Fintype p] [Nonempty d]
    [DecidableEq d] [DecidableEq p] (G : Matrix.unitaryGroup (d × p) ℂ)
    (U V : Matrix.unitaryGroup d ℂ) (a c : Ket p) (hu : Implements G U a)
    (hv : Implements G V c) (hne : ¬∃ z : ℂ, ‖z‖ = 1 ∧ V.val = z • U.val) :
    Braket.dot (a : Bra p) c = 0 := by
  obtain ⟨b, hb⟩ := fixed_residual G U a hu; obtain ⟨e, he⟩ := fixed_residual G V c hv
  exact (orthogonal (a := a) (b := b) (c := c) (e := e) hb he hne).1

/-- Let a fixed unitary processor act on a positive-dimensional finite data register and an
$N$-dimensional program register. If it implements a finite family of pairwise phase-inequivalent
data unitaries exactly with pure programs, the family has at most $N$ members. Both registers
are complex Hilbert spaces.

Source: M. A. Nielsen and I. L. Chuang, *Programmable Quantum Gate Arrays*, Phys. Rev. Lett. 79
(1997), no. 2, 321–324, [DOI](https://doi.org/10.1103/PhysRevLett.79.321), read in
[arXiv:quant-ph/9703032v1, Result and (6)–(10),
p. 2](https://arxiv.org/pdf/quant-ph/9703032v1#page=2).
Nielsen and Chuang use qubit registers. The arbitrary finite-dimensional case is proved here. -/
theorem program_capacity {ι d p : Type*} [Fintype ι] [Fintype d] [Fintype p] [Nonempty d]
    [DecidableEq d] [DecidableEq p] (G : Matrix.unitaryGroup (d × p) ℂ)
    (F : ι → Matrix.unitaryGroup d ℂ) (a : ι → Ket p) (hs : ∀ i, Implements G (F i) (a i))
    (hne : ∀ i j, i ≠ j → ¬∃ z : ℂ, ‖z‖ = 1 ∧ (F j).val = z • (F i).val) :
    Fintype.card ι ≤ Fintype.card p := by
  choose b hb using fun i ↦ fixed_residual G (F i) (a i) (hs i)
  exact dim_bound G F a b hb hne

/-! ## B. A Bell program and a heralded qubit gate -/

/-- Qubit basis. -/
private abbrev Q :=
  Fin 2

/-- Two-qubit program labels. -/
private abbrev Pair :=
  Q × Q

/-- Three-register labels with the measured pair grouped together. -/
private abbrev Triple :=
  Pair × Q

/-- The positive Bell amplitude $1/\sqrt2$. -/
private def c : ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

private lemma cc : c * c = 1 / 2 := by
  rw [c, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The positive-phase maximally entangled pair. -/
private def φ : Ket Pair :=
  Ket.MES Q

private lemma bell (x y : Q) : φ (x, y) = if x = y then c else 0 := by
  simp [φ, Ket.MES, Ket.apply, c, Q, one_div]

/-- Normalized columns of a qubit unitary as two-qubit amplitudes. -/
private def pg (U : Uni Q) : Ket Pair
    where
  vec x := c * U.val x.2 x.1
  normalized' := by
    simp [Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum, Matrix.unitaryGroup_row_norm,
      c, Q, inv_pow, Real.sq_sqrt]

private lemma encoded (U : Uni Q) : (pg U).vec = ((1 : Matrix Q Q ℂ) ⊗ₖ U.val) *ᵥ φ.vec :=
  by
  funext ⟨i, j⟩
  change c * U.val j i = ∑ x : Pair, ((1 : Matrix Q Q ℂ) ⊗ₖ U.val) (i, j) x * φ x
  simp [Matrix.kroneckerMap_apply, Fintype.sum_prod_type, bell, Matrix.one_apply, ite_mul,
    mul_comm]

/-- Normalized ket produced by applying a unitary to the data. -/
private def applied {d : Type*} [Fintype d] [DecidableEq d] (U : Uni d) (x : Ket d) :
    Ket d where
  vec := U.val *ᵥ x.vec
  normalized' := by
    have mass (v : d → ℂ) : ip v v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
      unfold ip
      push_cast; simp only [dotProduct, Pi.star_apply]; apply sum_congr rfl; intro i _
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_conj_mul_self]
      rfl
    have hz := ipU U x.vec x.vec; rw [mass, mass] at hz
    exact (Complex.ofReal_injective hz).trans x.normalized'

/-- Data/program input in the order (data, measured program qubit), output qubit. -/
private def full (U : Uni Q) (x : Ket Q) (z : Triple) :=
  x z.1.1 * pg U (z.1.2, z.2)

/-- The positive Bell projector tensored with identity on the output qubit. -/
private def proj : Matrix Triple Triple ℂ :=
  (MState.pure φ).m ⊗ₖ (1 : Matrix Q Q ℂ)

private lemma projOK : proj.IsHermitian ∧ proj * proj = proj := by
  constructor
  · change projᴴ = proj
    rw [proj, Matrix.conjTranspose_kronecker, (MState.pure φ).Hermitian.eq,
      Matrix.conjTranspose_one]
  · rw [proj, ← Matrix.mul_kronecker_mul, MState.pure_mul_self, one_mul]; rfl

private lemma branch (U : Uni Q) (x : Ket Q) :
    proj *ᵥ full U x = (1 / 2 : ℂ) • (φ.prod (applied U x)).vec := by
  funext ⟨⟨a, b⟩, j⟩
  change (∑ y : Triple, proj ((a, b), j) y * full U x y) = _
  simp only [Fintype.sum_prod_type, proj, full, Matrix.kroneckerMap_apply,
    Matrix.one_apply, MState.pure_apply, ite_mul, mul_ite]
  change _ = (1 / 2 : ℂ) * (φ (a, b) * (∑ i : Q, U.val j i * x i))
  fin_cases a <;> fin_cases b <;>
          norm_num [Fin.sum_univ_two, φ, Ket.MES, Q, pg, Ket.apply, c, Complex.star_def,
            one_div] <;>
        have hh := cc <;>
      unfold c at hh <;>
    linear_combination (norm := ring)
      ((Real.sqrt 2 : ℂ)⁻¹ * ((U.val j 0) * x.vec 0 + (U.val j 1) * x.vec 1)) * hh

/-- Born probability of the projected measurement branch. -/
private def prob (U : Uni Q) (x : Ket Q) : ℝ :=
  ∑ z : Triple, Complex.normSq ((proj *ᵥ full U x) z)

private lemma born (U : Uni Q) (x : Ket Q) : prob U x = 1 / 4 := by
  rw [prob, branch]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, ← Finset.mul_sum]
  rw [show (∑ i, Complex.normSq ((φ.prod (applied U x)).vec i)) = 1 from
      (φ.prod (applied U x)).normalized]
  norm_num [Complex.normSq_apply]
/-- **Bell-pair gate program.** For a qubit unitary $U$, the two-qubit program is
$(I\otimes U)|\Phi^+\rangle$. At coordinates $(i,j)$ its amplitude is $U_{ji}/\sqrt2$;
the first qubit is measured with the data, while the second carries the successful output.

Source: M. A. Nielsen and I. L. Chuang, *Programmable Quantum Gate Arrays*, Phys. Rev. Lett. 79
(1997), no. 2, 321–324, [DOI](https://doi.org/10.1103/PhysRevLett.79.321), read in
[arXiv:quant-ph/9703032v1, Fig. 2 and (11)–(17),
p. 2](https://arxiv.org/pdf/quant-ph/9703032v1#page=2),
with the success probability on p. 3. -/
def bellProgram (U : Matrix.unitaryGroup (Fin 2) ℂ) : Ket (Fin 2 × Fin 2) where
  vec x := (↑(Real.sqrt 2) : ℂ)⁻¹ * U.val x.2 x.1
  normalized' := by exact (pg U).normalized'

/-- **Successful branch of the programmable gate.** Start with data $x$ and the program
$(I\otimes U)|\Phi^+\rangle$ and project the data and first program qubit onto
$\Phi^+$. The branch probability is $1/4$ independently of $U,x$. Dividing the projected
vector by the square root of this probability leaves the measured pair in $\Phi^+$ and the
last qubit in $Ux$. The other Bell outcomes are not counted as successes.

Source: M. A. Nielsen and I. L. Chuang, *Programmable Quantum Gate Arrays*, Phys. Rev. Lett. 79
(1997), no. 2, 321–324, [DOI](https://doi.org/10.1103/PhysRevLett.79.321), read in
[arXiv:quant-ph/9703032v1, Fig. 2 and (11)–(17),
p. 2](https://arxiv.org/pdf/quant-ph/9703032v1#page=2),
with the success probability on p. 3. -/
theorem heralded_qubit_gate (U : Matrix.unitaryGroup (Fin 2) ℂ) (x : Ket (Fin 2)) :
    let Φ := Ket.MES (Fin 2)
    let R := (MState.pure Φ).m ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let v := fun z : (Fin 2 × Fin 2) × Fin 2 ↦ x z.1.1 * bellProgram U (z.1.2, z.2)
    let post := R *ᵥ v
    let p := ∑ z, Complex.normSq (post z)
    (bellProgram U).vec = ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U.val) *ᵥ Φ.vec ∧
      R.IsHermitian ∧ R * R = R ∧ p = 1 / 4 ∧
      ∃ y : Ket (Fin 2), y.vec = U.val *ᵥ x.vec ∧
        post = (1 / 2 : ℂ) • (Φ.prod y).vec ∧
        ((↑(Real.sqrt p) : ℂ)⁻¹) • post = (Φ.prod y).vec := by
  refine ⟨encoded U, projOK.1, projOK.2, born U x, applied U x, rfl, branch U x, ?_⟩
  change ((↑(Real.sqrt (prob U x)) : ℂ)⁻¹) • (proj *ᵥ full U x) = _
  rw [born, branch, smul_smul]; norm_num [Real.sqrt_div, φ]

end ProgrammableGates

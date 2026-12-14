/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Operators.Unitary
public import QuantumInfo.ForMathlib.Isometry
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Two coherent communication circuits

## i. Overview

A coherent dit copies the computational label by the isometry $|x\rangle\mapsto|x,x\rangle$.
It does not clone arbitrary states: linearity keeps a superposition over the diagonal. Two
such copies can be implemented by transmitting one qudit and consuming one shared pair.
Conversely, two coherent dits and one shared pair teleport a qudit and leave two independent
shared pairs. Here each pair is the positive-phase state $d^{-1/2}\sum_x|x,x\rangle$.
These are exact finite circuit identities, not asymptotic capacity statements.

Use labels in $\mathbb Z/d$, the positive Fourier transform $F_{b,x}=\omega^{bx}/\sqrt d$,
$\omega=\exp(2\pi i/d)$, and $W_{a,b}=X^aZ^b$. In dense coding Alice keeps the controls
$(a,b)$ and applies $W_{a,b}$ to her half of the pair. She sends that qudit to Bob, who
subtracts the second label from the first and applies $F^*$ to the second. In teleportation
Alice instead subtracts her input $x$ from her resource label $t$, orders the controls as
$(t-x,x)$ and applies $F$ to the second. Each branch $(a,b)$ then has operator $W_{a,b}/d$
on Bob's qudit. After both controls are copied, Bob uses only his copies to apply
$W_{a,b}^*=Z^{-b}X^{-a}$. The order cancels *all* phases, including relative branch phases.

## ii. Key results

* `CoherentQudit.coherent_dense_coding` and `CoherentQudit.coherent_teleportation` are
  equalities of isometric matrices, not just equalities on classical distributions.
* `CoherentQudit.dense_with_reference` and `CoherentQudit.teleport_with_reference` give
  amplitudes for arbitrary joint input vectors, without a product-state assumption.

## iii. Table of contents

* A. Fourier, Weyl and controlled-subtraction gates
* B. Encoding, label copying and decoding
* C. Isometry identities with arbitrary reference systems

## iv. References

A. W. Harrow, *Coherent Communication of Classical Messages*, Phys. Rev. Lett. 92 (2004),
097902, [DOI](https://doi.org/10.1103/PhysRevLett.92.097902), read in
[arXiv:quant-ph/0307091v3](https://arxiv.org/pdf/quant-ph/0307091v3), pp. 1–2:
“Sources of coherent communication” through (1), and “Uses of coherent communication”
through (4). Harrow credits superdense coding to [7], teleportation to [13], and the earlier
coherent teleportation proposal to [14], as attributed (not read). Harrow's circuits there
are for qubits; the cyclic-qudit conventions, proofs and reference-register checks are derived here.
-/

public section

noncomputable section

open Matrix Complex Finset
open scoped Matrix Kronecker

namespace CoherentQudit

variable {d : ℕ} [NeZero d]

local notation "Q" => ZMod
local notation "L" n:max => (ZMod n × ZMod n)

/-! ## A. Fourier, Weyl and controlled-subtraction gates -/

/-- Positive real normalization $1/\sqrt d$ embedded in the complex numbers. -/
private def g (d : ℕ) : ℂ :=
  ((Real.sqrt d : ℝ) : ℂ)⁻¹

private lemma barG (d : ℕ) : star (g d) = g d := by simp [g]

private lemma balance (n : ℕ) [NeZero n] : g n * g n * (n : ℂ) = 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  unfold g; rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hn.le]
  simp [NeZero.ne (n : ℂ)]

private lemma gprod (d : ℕ) [NeZero d] : g d * g d = (d : ℂ)⁻¹ := by
  rw [← one_div, eq_div_iff (NeZero.ne (d : ℂ))]
  exact balance d

private lemma chrBar (u : Q d) : star (ZMod.stdAddChar u) = ZMod.stdAddChar (-u) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj _).symm

private lemma orth (a b : Q d) :
    (∑ j : Q d, ZMod.stdAddChar ((a - b) * j)) = if a = b then (d : ℂ) else 0 := by
  by_cases e : a = b
  · simp [e, ZMod.card]
  · rw [ite_eq_right e]
    exact
      AddChar.sum_eq_zero_of_ne_one
        (ZMod.isPrimitive_stdAddChar d (sub_ne_zero.mpr e))

/-- **Positive Fourier gate.** In positive dimension $d$, the entry from input $x$ to
output $b$ is $\omega^{bx}/\sqrt d$, with $\omega=\exp(2\pi i/d)$. Character orthogonality makes
the matrix unitary even for composite $d$.

Source: A. W. Harrow, *Coherent Communication of Classical Messages*, Phys. Rev. Lett. 92 (2004),
097902, [DOI](https://doi.org/10.1103/PhysRevLett.92.097902), read in
[arXiv:quant-ph/0307091v3](https://arxiv.org/pdf/quant-ph/0307091v3#page=1),
“Sources of coherent communication”, dense-coding circuit and (1), p. 1.
Harrow cites superdense coding [7], as attributed (not read).
The arbitrary-dimension formulation is defined here. -/
@[expose] def fourier (d : ℕ) [NeZero d] : Matrix.unitaryGroup (Q d) ℂ :=
  ⟨Matrix.of fun k j ↦ ((Real.sqrt d : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (k * j),
    by
    apply Matrix.mem_unitaryGroup_iff.mpr; ext k l
    change
      (∑ j : Q d,
          g d * ZMod.stdAddChar (k * j) * star (g d * ZMod.stdAddChar (l * j))) =
        _
    have pt (j : Q d) :
      g d * ZMod.stdAddChar (k * j) * star (g d * ZMod.stdAddChar (l * j)) =
        (g d * g d) * ZMod.stdAddChar ((k - l) * j) := by
      rw [star_mul', barG, chrBar, sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring
    simp_rw [pt]; rw [← mul_sum, orth, Matrix.one_apply]; split <;> simp [balance]⟩

/-- **Shift after phase.** On input $|x\rangle$, $W_{a,b}=X^aZ^b$ gives
$\omega^{bx}|x+a\rangle$. The chosen order is part of the protocol: reversing the factors
without compensating their phase would change coherent superpositions of the controls.

Source: A. W. Harrow, *Coherent Communication of Classical Messages*, Phys. Rev. Lett. 92 (2004),
097902, [DOI](https://doi.org/10.1103/PhysRevLett.92.097902), read in
[arXiv:quant-ph/0307091v3](https://arxiv.org/pdf/quant-ph/0307091v3#page=1),
“Sources of coherent communication”, dense-coding circuit and (1), p. 1.
Harrow cites superdense coding [7], as attributed (not read).
The arbitrary-dimension formulation is defined here. -/
@[expose] def weyl (a b : Q d) : Matrix.unitaryGroup (Q d) ℂ :=
  ⟨Matrix.of fun u x ↦ if u = x + a then ZMod.stdAddChar (b * x) else 0,
    by
    apply Matrix.mem_unitaryGroup_iff'.mpr; ext i j
    change
      (∑ k : Q d,
          star (if k = i + a then ZMod.stdAddChar (b * i) else 0) *
            (if k = j + a then ZMod.stdAddChar (b * j) else 0)) =
        _
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      add_left_inj, Matrix.one_apply]
    by_cases e : i = j
    · subst j
      simp only [ite_true, chrBar, ← AddChar.map_add_eq_mul, neg_add_cancel,
        AddChar.map_zero_eq_one]
    · simp [e, Ne.symm e]⟩

/-- Kronecker delta on basis labels. -/
private def delta {α : Type} [DecidableEq α] (j k : α) : ℂ :=
  if j = k then 1 else 0

/-- Permutation unitary specified by the input label belonging to each output row. -/
private def perm {α : Type} [Fintype α] [DecidableEq α] (e : Equiv.Perm α) :
    Matrix.unitaryGroup α ℂ :=
  ⟨Equiv.Perm.permMatrix ℂ e, Equiv.Perm.permMatrix_mem_unitaryGroup e⟩

private lemma permE {α : Type} [Fintype α] [DecidableEq α] (e : Equiv.Perm α)
    (i j : α) : (perm e).val i j = delta (e i) j := by
  simp [perm, Equiv.Perm.permMatrix, PEquiv.toMatrix, delta, eq_comm]

/-- Row-to-column map of inverse controlled addition, with second register as control. -/
private def subperm (d : ℕ) : Equiv.Perm (L d) where
  toFun j := (j.1 + j.2, j.2)
  invFun j := (j.1 - j.2, j.2)
  left_inv _ := by simp
  right_inv _ := by simp

private lemma timesPerm {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ)
    (e : Equiv.Perm α) (i j : α) : (A * (perm e).val) i j = A i (e.symm j) := by
  simp [Matrix.mul_apply, permE, delta, ← e.eq_symm_apply, mul_ite]

/-- **Receiver's dense decoder.** Starting with the transmitted qudit and Bob's half
of the shared pair, map $(u,v)$ to $(u-v,v)$ by inverse controlled addition, then apply the
inverse Fourier transform to the second register. The two decoded labels are shift then phase.

Source: A. W. Harrow, *Coherent Communication of Classical Messages*, Phys. Rev. Lett. 92 (2004),
097902, [DOI](https://doi.org/10.1103/PhysRevLett.92.097902), read in
[arXiv:quant-ph/0307091v3](https://arxiv.org/pdf/quant-ph/0307091v3#page=1),
“Sources of coherent communication”, dense-coding circuit and (1), p. 1.
Harrow cites superdense coding [7], as attributed (not read).
The arbitrary-dimension formulation is defined here. -/
def denseDecoder (d : ℕ) [NeZero d] :=
  ((1 : Matrix.unitaryGroup (Q d) ℂ) ⊗ᵤ (star (fourier d))) * perm (subperm d)

/-- **Sender's coherent Bell analysis.** With input $x$ and Alice's entanglement
register $t$, permute to $(t,x)$, apply inverse controlled addition to get $(t-x,x)$, then
apply the positive Fourier transform to the second register. No Bell measurement is made.

Source: A. W. Harrow, *Coherent Communication of Classical Messages*, Phys. Rev. Lett. 92 (2004),
097902, [DOI](https://doi.org/10.1103/PhysRevLett.92.097902), read in
[arXiv:quant-ph/0307091v3](https://arxiv.org/pdf/quant-ph/0307091v3#page=2),
“Uses of coherent communication”, teleportation paragraph through (4), p. 2.
Harrow cites teleportation [13] and coherent teleportation [14], as attributed (not read).
The arbitrary-dimension formulation is defined here. -/
def bellAnalyzer (d : ℕ) [NeZero d] :=
  ((1 : Matrix.unitaryGroup (Q d) ℂ) ⊗ᵤ fourier d) * perm (subperm d) *
    perm (Equiv.prodComm (Q d) (Q d))

private lemma decE (a b u v : Q d) :
    (denseDecoder d).val (a, b) (u, v) =
      if a = u - v then g d * ZMod.stdAddChar (-(b * v)) else 0 := by
  change
    (((1 : Matrix.unitaryGroup (Q d) ℂ) ⊗ᵤ (star (fourier d))).val * (perm (subperm d)).val)
        (a, b) (u, v) =
      _
  rw [timesPerm]
  change (1 : Matrix _ _ ℂ) a (u - v) * star (g d * ZMod.stdAddChar (v * b)) = _
  rw [Matrix.one_apply, star_mul', barG, chrBar, mul_comm v b]; split <;> simp

private lemma anaE (a b x t : Q d) :
    (bellAnalyzer d).val (a, b) (x, t) =
      if a = t - x then g d * ZMod.stdAddChar (b * x) else 0 := by
  change
    ((((1 : Matrix.unitaryGroup (Q d) ℂ) ⊗ᵤ fourier d).val * (perm (subperm d)).val) *
          (perm (Equiv.prodComm (Q d) (Q d))).val)
        (a, b) (x, t) =
      _
  rw [timesPerm, timesPerm]
  change (1 : Matrix _ _ ℂ) a (t - x) * (g d * ZMod.stdAddChar (b * x)) = _
  rw [Matrix.one_apply]; split <;> simp

private lemma bell (x y : Q d) :
    (Ket.MES (Q d)).vec (x, y) = if x = y then g d else 0 := by
  simp [Ket.MES, g, ZMod.card, one_div]

/-! ## B. Encoding, label copying and decoding -/

/-- Block control: preserve the control register and apply its chosen matrix to the target. -/
private def ctrl {α β γ : Type} [DecidableEq α] (A : α → Matrix β γ ℂ) :
    Matrix (α × β) (α × γ) ℂ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then A i.1 i.2 j.2 else 0

private lemma ctrlApp {α β γ δ : Type} [DecidableEq α] [Fintype α] [Fintype γ]
    (A : α → Matrix β γ ℂ) (B : Matrix (α × γ) δ ℂ) (k : α) (v : β) (x : δ) :
    (ctrl A * B) (k, v) x = ∑ z, A k v z * B (k, z) x := by
  simp [ctrl, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, Finset.sum_ite_irrel]

/-- **Coherent transmission of one basis label.** The sender retains $|j\rangle$ and
the receiver gets $|j\rangle$, defining a linear isometry on amplitudes. A superposition is
not mapped to two independent copies of the input state.

Source: A. W. Harrow, *Coherent Communication of Classical Messages*, Phys. Rev. Lett. 92 (2004),
097902, [DOI](https://doi.org/10.1103/PhysRevLett.92.097902), read in
[arXiv:quant-ph/0307091v3](https://arxiv.org/pdf/quant-ph/0307091v3#page=1),
“Beyond qubits and cbits”, coherent-bit definition, p. 1.
Harrow defines the qubit primitive there.
The arbitrary-dimension formulation is defined here. -/
@[expose] def coherentCopy (α : Type) [DecidableEq α] : Matrix (α × α) α ℂ :=
  Matrix.of fun i j ↦ if i = (j, j) then 1 else 0

private lemma copyIso (α : Type) [DecidableEq α] [Fintype α] : (coherentCopy α).Isometry := by
  change ((coherentCopy α)ᴴ * (coherentCopy α)) = 1; ext i j
  simp [coherentCopy, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_ite, Matrix.one_apply,
    eq_comm]

/-- Keep the two label controls and encode the entangled pair with the Weyl gate. -/
private def encoded (d : ℕ) [NeZero d] : Matrix (L d × L d) (L d) ℂ :=
  Matrix.of fun i l ↦
    if i.1 = l then
      (((weyl l.1 l.2).val ⊗ₖ (1 : Matrix (Q d) (Q d) ℂ)) *ᵥ (Ket.MES (Q d)).vec) i.2
    else 0

/-- **Coherent dense-coding circuit.** From a label pair $(a,b)$ and one shared
maximally entangled pair, Alice applies the controlled Weyl gate, retains the label pair,
and transmits her entanglement register to Bob. Bob then acts on the transmitted register
and his own half with the dense decoder. Output order is Alice's two labels, then Bob's.

Source: A. W. Harrow, *Coherent Communication of Classical Messages*, Phys. Rev. Lett. 92 (2004),
097902, [DOI](https://doi.org/10.1103/PhysRevLett.92.097902), read in
[arXiv:quant-ph/0307091v3](https://arxiv.org/pdf/quant-ph/0307091v3#page=1),
“Sources of coherent communication”, dense-coding circuit and (1), p. 1.
Harrow cites superdense coding [7], as attributed (not read).
The arbitrary-dimension formulation is defined here. -/
def denseCircuit (d : ℕ) [NeZero d] : Matrix (L d × L d) (L d) ℂ :=
  ctrl (fun _ : L d ↦ (denseDecoder d).val) * encoded d

private lemma encE (j l : L d) (u v : Q d) :
    (encoded d) (j, (u, v)) l =
      if j = l then (if u = v + l.1 then ZMod.stdAddChar (l.2 * v) * g d else 0)
      else 0 := by
  simp only [encoded, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, bell, mul_ite,
    mul_zero, ite_mul, zero_mul, mul_one, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.sum_ite_eq']
  by_cases h : j = l
  · rw [ite_eq_left h, ite_eq_left h]
    change (if u = v + l.1 then ZMod.stdAddChar (l.2 * v) else 0) * g d = _
    rw [ite_mul, zero_mul]
  · simp [h]

private lemma denseEq (d : ℕ) [NeZero d] : denseCircuit d = coherentCopy (L d) := by
  ext ⟨j, a, b⟩ ⟨u, v⟩; rw [denseCircuit, ctrlApp, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [encE, decE]; by_cases hj : j = (u, v)
  · subst j
    simp only [ite_true, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    simp only [add_sub_cancel_left]; by_cases ha : a = u
    · subst a; simp only [ite_true]
      have term (t : Q d) :
        (g d * ZMod.stdAddChar (-(b * t))) * (ZMod.stdAddChar (v * t) * g d) =
          (g d * g d) * ZMod.stdAddChar ((v - b) * t) :=
        by rw [sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul]; ring
      simp_rw [term]; rw [← mul_sum, orth]; by_cases e : v = b
      · subst v; simp [coherentCopy, balance]
      · simp [coherentCopy, e, Ne.symm e]
    · simp [coherentCopy, ha]
  · simp [coherentCopy, hj]

/-- **Bell analysis with the shared pair.** Apply Alice's two-qudit analyzer to the
input and her component of a maximally entangled pair. Keep the two coherent branch labels
and Bob's untouched qudit. This is the map before communication or correction.

Source: A. W. Harrow, *Coherent Communication of Classical Messages*, Phys. Rev. Lett. 92 (2004),
097902, [DOI](https://doi.org/10.1103/PhysRevLett.92.097902), read in
[arXiv:quant-ph/0307091v3](https://arxiv.org/pdf/quant-ph/0307091v3#page=2),
“Uses of coherent communication”, teleportation paragraph through (4), p. 2.
Harrow cites teleportation [13] and coherent teleportation [14], as attributed (not read).
The arbitrary-dimension formulation is defined here. -/
def bellBranch (d : ℕ) [NeZero d] : Matrix (L d × Q d) (Q d) ℂ :=
  Matrix.of fun z x ↦
    ∑ t : Q d, (bellAnalyzer d).val z.1 (x, t) * (Ket.MES (Q d)).vec (t, z.2)

/-- **Exact uncorrected branch operator.** For Alice's labels $(a,b)$, Bob's amplitude
from $x$ to $v$ is $W_{a,b}[v,x]/d$, with positive prefactor and no label-dependent phase.
The prefactor arises once from the entangled pair and once from the Fourier gate.

Source: A. W. Harrow, *Coherent Communication of Classical Messages*, Phys. Rev. Lett. 92 (2004),
097902, [DOI](https://doi.org/10.1103/PhysRevLett.92.097902), read in
[arXiv:quant-ph/0307091v3](https://arxiv.org/pdf/quant-ph/0307091v3#page=2),
“Uses of coherent communication”, teleportation paragraph through (4), p. 2.
Harrow cites teleportation [13] and coherent teleportation [14], as attributed (not read).
The arbitrary-dimension formulation is derived here. -/
lemma bell_branch_entry (j : L d) (v x : Q d) :
    (bellBranch d) (j, v) x = (d : ℂ)⁻¹ * (weyl j.1 j.2).val v x := by
  rw [← gprod]
  rcases j with ⟨a, b⟩
  simp only [bellBranch, Matrix.of_apply, bell, mul_ite, mul_zero, sum_ite_eq', mem_univ,
    ite_true, anaE]
  change (if a = v - x then _ else 0) * g d = _ * (if v = x + a then _ else 0)
  by_cases e : v = x + a
  · subst v; simp [add_sub_cancel_left]; ring
  · have h : a ≠ v - x := by intro h; apply e; linear_combination -h
    simp [e, h]

/-- Two coherent label copies, acting as identity on the uncorrected data. -/
private def duplicate (d : ℕ) : Matrix (L d × (L d × Q d)) (L d × Q d) ℂ :=
  ((coherentCopy (L d)) ⊗ₖ (1 : Matrix (Q d) (Q d) ℂ)).submatrix
    (fun z ↦ ((z.1, z.2.1), z.2.2)) id

private lemma dupApp {α : Type} (A : Matrix (L d × Q d) α ℂ) (j k : L d) (y : Q d)
    (i : α) : (duplicate d * A) (j, (k, y)) i = if k = j then A (j, y) i else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  change
    (∑ l : L d,
        ∑ t : Q d,
          (coherentCopy (L d) (j, k) l * (1 : Matrix (Q d) (Q d) ℂ) y t) * A (l, t) i) =
      _
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true]
  change (∑ l : L d, (if (j, k) = (l, l) then (1 : ℂ) else 0) * A (l, y) i) = _
  simp only [Prod.mk.injEq, ite_mul, one_mul, zero_mul]
  by_cases h : k = j
  · subst k; simp
  · rw [ite_eq_right h]; apply Finset.sum_eq_zero; intro z _
    rw [ite_eq_right]; rintro ⟨e, f⟩; exact h (f.trans e.symm)

/-- **Coherent teleportation circuit.** From one input and one shared pair, Alice
performs a coherent Bell analysis. Two coherent dits duplicate its two labels onto Bob's
side; Bob corrects his data qudit by the adjoint Weyl gate controlled only by his copies.
The output registers are Alice's labels and Bob's labels followed by his data qudit.

Source: A. W. Harrow, *Coherent Communication of Classical Messages*, Phys. Rev. Lett. 92 (2004),
097902, [DOI](https://doi.org/10.1103/PhysRevLett.92.097902), read in
[arXiv:quant-ph/0307091v3](https://arxiv.org/pdf/quant-ph/0307091v3#page=2),
“Uses of coherent communication”, teleportation paragraph through (4), p. 2.
Harrow cites teleportation [13] and coherent teleportation [14], as attributed (not read).
The arbitrary-dimension formulation is defined here. -/
def teleportCircuit (d : ℕ) [NeZero d] : Matrix (L d × (L d × Q d)) (Q d) ℂ :=
  ctrl (fun _ : L d ↦ ctrl (fun j : L d ↦ (weyl j.1 j.2).valᴴ)) *
    (duplicate d * bellBranch d)

/-- **Two shared pairs and an undisturbed data register.** Append two independent,
positive-phase maximally entangled pairs and send the data register to Bob unchanged. The
first components of the two parties' label pairs form one shared pair; the second components
form the other. The tensor factors are interleaved to match the circuit output order.

Source: A. W. Harrow, *Coherent Communication of Classical Messages*, Phys. Rev. Lett. 92 (2004),
097902, [DOI](https://doi.org/10.1103/PhysRevLett.92.097902), read in
[arXiv:quant-ph/0307091v3](https://arxiv.org/pdf/quant-ph/0307091v3#page=2),
“Uses of coherent communication”, teleportation paragraph through (4), p. 2.
Harrow cites teleportation [13] and coherent teleportation [14], as attributed (not read).
The arbitrary-dimension formulation is defined here. -/
@[expose] def twoPairsAndData (d : ℕ) [NeZero d] : Matrix (L d × (L d × Q d)) (Q d) ℂ :=
  Matrix.of fun z x ↦
    (Ket.MES (Q d)).vec (z.1.1, z.2.1.1) * (Ket.MES (Q d)).vec (z.1.2, z.2.1.2) *
      (1 : Matrix (Q d) (Q d) ℂ) z.2.2 x

private lemma teleEq (d : ℕ) [NeZero d] : teleportCircuit d = twoPairsAndData d := by
  ext ⟨j, k, y⟩ x; rw [teleportCircuit, ctrlApp, Fintype.sum_prod_type]
  simp only [ctrl, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, mem_univ, ite_true]
  simp_rw [dupApp]; by_cases h : k = j
  · subst k; simp only [ite_true, bell_branch_entry]
    rw [← gprod]
    simp_rw [mul_left_comm _ (g d * g d), ← mul_sum]
    change _ * ((weyl j.1 j.2).valᴴ * (weyl j.1 j.2).val) y x = _
    have uw : (weyl j.1 j.2).valᴴ * (weyl j.1 j.2).val = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (weyl j.1 j.2).property
    rw [uw]; simp [twoPairsAndData, bell]
  · simp only [h, ite_false, mul_zero, sum_const_zero]; rcases j with ⟨a, b⟩
    rcases k with ⟨u, v⟩; simp [twoPairsAndData, bell]
    by_cases e : a = u <;> by_cases f : b = v <;> simp_all

private lemma retIso (d : ℕ) [NeZero d] : (twoPairsAndData d).Isometry := by
  change (twoPairsAndData d)ᴴ * twoPairsAndData d = 1; ext x y
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, twoPairsAndData,
    Matrix.conjTranspose_apply, Matrix.of_apply, bell, Matrix.one_apply, star_mul',
    apply_ite, star_zero, barG, ite_mul, zero_mul, mul_zero, mul_one,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.mem_univ,
    ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases h : x = y <;> simp [h, Ne.symm]
  linear_combination (g d * g d * (d : ℂ) + 1) * balance d

/-! ## C. Isometry identities with arbitrary reference systems -/

/-- **Two coherent dits.** Copying an ordered pair of cyclic labels has matrix entries
equal to the product of the individual coherent-copy entries, in the output order that groups
the two sender registers and the two receiver registers. No quantum channel carrying a single
label of dimension $d^2$ is assumed available in the teleportation circuit.

Source: A. W. Harrow, *Coherent Communication of Classical Messages*, Phys. Rev. Lett. 92 (2004),
097902, [DOI](https://doi.org/10.1103/PhysRevLett.92.097902), read in
[arXiv:quant-ph/0307091v3](https://arxiv.org/pdf/quant-ph/0307091v3#page=1),
“Beyond qubits and cbits”, coherent-bit definition, p. 1.
Harrow defines the qubit primitive there.
The arbitrary-dimension formulation is derived here. -/
lemma copy_two_labels {n : ℕ} (j k l : L n) :
    coherentCopy (L n) (j, k) l =
      coherentCopy (Q n) (j.1, k.1) l.1 * coherentCopy (Q n) (j.2, k.2) l.2 := by
  rcases j with ⟨a, b⟩; rcases k with ⟨c, e⟩; rcases l with ⟨s, t⟩
  simp only [coherentCopy, Matrix.of_apply, Prod.mk.injEq]; split_ifs <;> simp_all

/-- **Coherent superdense coding.** For every positive dimension $d$, keeping the two
control labels, consuming one shared maximally entangled pair and sending one qudit implements
exactly two coherent dits. The circuit is an isometry and equals the basis-copy matrix on
ordered label pairs, with no branch or global phase.

Source: A. W. Harrow, *Coherent Communication of Classical Messages*, Phys. Rev. Lett. 92 (2004),
097902, [DOI](https://doi.org/10.1103/PhysRevLett.92.097902), read in
[arXiv:quant-ph/0307091v3](https://arxiv.org/pdf/quant-ph/0307091v3#page=1),
“Sources of coherent communication”, dense-coding circuit and (1), p. 1.
Harrow cites superdense coding [7], as attributed (not read).
The arbitrary-dimension formulation is derived here. -/
theorem coherent_dense_coding (d : ℕ) [NeZero d] :
    (denseCircuit d).Isometry ∧ denseCircuit d = coherentCopy (L d) :=
  ⟨by rw [denseEq]; exact copyIso _, denseEq d⟩

/-- **Coherent teleportation.** For every positive dimension $d$, two coherent dits and
one initially shared maximally entangled pair suffice to transmit a qudit and produce two
independent positive-phase shared pairs. The circuit is an isometry and equals that target
operator exactly, not merely after discarding the labels or up to phase.

Source: A. W. Harrow, *Coherent Communication of Classical Messages*, Phys. Rev. Lett. 92 (2004),
097902, [DOI](https://doi.org/10.1103/PhysRevLett.92.097902), read in
[arXiv:quant-ph/0307091v3](https://arxiv.org/pdf/quant-ph/0307091v3#page=2),
“Uses of coherent communication”, teleportation paragraph through (4), p. 2.
Harrow cites teleportation [13] and coherent teleportation [14], as attributed (not read).
The arbitrary-dimension formulation is derived here. -/
theorem coherent_teleportation (d : ℕ) [NeZero d] :
    (teleportCircuit d).Isometry ∧ teleportCircuit d = twoPairsAndData d :=
  ⟨by rw [teleEq]; exact retIso _, teleEq d⟩

private lemma refApp {r α β : Type} [Fintype r] [DecidableEq r] [Fintype α]
    (A : Matrix β α ℂ) (v : r × α → ℂ) (i : r) (b : β) :
    (((1 : Matrix r r ℂ) ⊗ₖ A) *ᵥ v) (i, b) = ∑ a, A b a * v (i, a) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, ite_mul,
    Finset.sum_ite_irrel]

/-- **Dense coding with a reference.** Tensor the actual dense circuit with the identity
on any finite reference. For any joint input amplitudes, even if entangled, the output vanishes
unless Bob's labels equal Alice's; on the diagonal the original reference–label amplitude
is unchanged.

Source: A. W. Harrow, *Coherent Communication of Classical Messages*, Phys. Rev. Lett. 92 (2004),
097902, [DOI](https://doi.org/10.1103/PhysRevLett.92.097902), read in
[arXiv:quant-ph/0307091v3](https://arxiv.org/pdf/quant-ph/0307091v3#page=1),
“Sources of coherent communication”, dense-coding circuit and (1), p. 1.
Harrow cites superdense coding [7], as attributed (not read).
The arbitrary-dimension formulation is derived here. -/
lemma dense_with_reference {r : Type} [Fintype r] [DecidableEq r] (ψ : r × L d → ℂ)
    (i : r) (j k : L d) :
    (((1 : Matrix r r ℂ) ⊗ₖ denseCircuit d) *ᵥ ψ) (i, (j, k)) =
      if k = j then ψ (i, j) else 0 := by
  rw [denseEq, refApp]
  change (∑ l : L d, (if (j, k) = (l, l) then (1 : ℂ) else 0) * ψ (i, l)) = _
  simp only [Prod.mk.injEq, ite_mul, one_mul, zero_mul]
  by_cases e : k = j
  · subst k; simp
  · rw [ite_eq_right e]; apply Finset.sum_eq_zero; intro z _
    rw [ite_eq_right]; rintro ⟨h, f⟩; exact e (f.trans h.symm)

/-- **Teleportation with a reference.** For any finite reference and any joint
reference–input amplitudes, the output of the coherent circuit factors as the product of the
two shared-pair amplitudes times the original joint amplitude, now on reference and Bob's
data. This is preservation of the joint state, not just of the data marginal.

Source: A. W. Harrow, *Coherent Communication of Classical Messages*, Phys. Rev. Lett. 92 (2004),
097902, [DOI](https://doi.org/10.1103/PhysRevLett.92.097902), read in
[arXiv:quant-ph/0307091v3](https://arxiv.org/pdf/quant-ph/0307091v3#page=2),
“Uses of coherent communication”, teleportation paragraph through (4), p. 2.
Harrow cites teleportation [13] and coherent teleportation [14], as attributed (not read).
The arbitrary-dimension formulation is derived here. -/
lemma teleport_with_reference {r : Type} [Fintype r] [DecidableEq r] (ψ : r × Q d → ℂ) (i : r)
    (j k : L d) (y : Q d) :
    (((1 : Matrix r r ℂ) ⊗ₖ teleportCircuit d) *ᵥ ψ) (i, (j, (k, y))) =
      (Ket.MES (Q d)).vec (j.1, k.1) * (Ket.MES (Q d)).vec (j.2, k.2) * ψ (i, y) := by
  rw [teleEq, refApp]; simp [twoPairsAndData, Matrix.one_apply, mul_ite, ite_mul]

end CoherentQudit

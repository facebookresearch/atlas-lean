/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.QuantumIsingPhysicalSelection
public import PhyslibExt.CondensedMatter.QuantumIsingThermalTrace
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Trigonometric

/-!
# The finite hyperbolic product for the original-spin Ising thermal trace

## i. Overview

For N=n+1≥2 and real β,J,h, the original periodic spin partition function
trace(exp(−β H_spin)) is the sum of its two physical parity sectors. The
canonical vacuum sign is δ_q=(−1)^m_q, where m_q counts the negative fixed
partner modes in the prescribed Bogoliubov chart. The physical occupation
weight is (1/2)(1+η_q(−1)^|σ|), with η_q=(−1)^q δ_q.

For labels k in ZMod N, the phases are λ₀,k=exp((2k+1)πi/N) and
λ₁,k=exp(2πik/N), using the representatives 0≤k<N. Write
w_q,k=2(h−J Re λ_q,k)+2iJ Im λ_q,k and ε_q,k=|w_q,k|.
The partner maps are κ₀(k)=−k−1 and κ₁(k)=−k. Thus
m_q=card{k:κ_q(k)=k and Re w_q,k<0}; zero energy is not counted.

The finite Boolean occupation sum gives
Z=2^(N−1) Σ_q[Π_k cosh(βε_q,k/2)+η_q Π_k sinh(βε_q,k/2)].
Here ε_q,k is the production band energy, twice the source's BdG thermal
energy. Zero band energy, arbitrary signed real parameters and odd N are
included. This is derived from the actual spin matrix exponential and the
original-spin physical projections, rather than an unrestricted Fock trace.

## ii. Key results

* `physicalStateProjector_rank_parity_weight`: the actual physical dimension weight.
* `physicalPartitionSum_cosh_sinh`: the finite product in one physical sector.
* `spinPartitionFunction_cosh_sinh`: the actual original-spin thermal trace.

## iii. Structure

* A. The physical parity weight and finite Boolean products.
* B. Boltzmann weights and hyperbolic products.
* C. The original periodic spin partition function.

## iv. References

[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
((283), (287), (289)–(291), pp. 66–67)][mbeng2024quantumIsing].
The prescribed chart, original-spin finite occupation derivation, odd lengths,
arbitrary real parameters and zero-energy extension are derived here.
-/

@[expose] public section

open scoped BigOperators

namespace PhyslibExt.CondensedMatter.QuantumIsingThermalProduct

open QuantumIsingJordanWigner QuantumIsingBogoliubov QuantumIsingOccupations
open QuantumIsingPhysicalParity QuantumIsingVacuumParity QuantumIsingPhysicalSelection
open QuantumIsingThermalTrace

variable {N : ℕ} [NeZero N]

/-! ## A. The physical parity weight and finite Boolean products -/

/-- For N≥1, real J,h and q=1 when odd=true or q=0 when odd=false, the complex
sign is η_q=(−1)^qδ_q, with δ_q=(−1)^m_q. The count is
m_q=card{k in ZMod N:κ_q(k)=k and Re w_q,k<0}, where κ₀(k)=−k−1,
κ₁(k)=−k, w_q,k=2(h−J Re λ_q,k)+2iJ Im λ_q,k,
λ₀,k=exp((2k+1)πi/N) and λ₁,k=exp(2πik/N), using 0≤k<N.
Zero band energy is excluded from the negative fixed-mode count. -/
noncomputable def thermalParitySign (J h : ℝ) (odd : Bool) : ℂ :=
  (if odd then (-1 : ℂ) else 1) * vacuumSign (N := N) J h odd

/-- For N≥1, real J,h, q=0 for odd=false or q=1 for odd=true, and
σ:ZMod N→Bool, the original-spin projection is Q_q(σ)=P_q E_q(σ),
P_q=(I+(−1)^q P)/2 with P=∏_j Z_j, and
E_q(σ)=∏_k(γ_k†γ_k if σ_k=true, otherwise I−γ_k†γ_k),
where γ_k are the canonical Bogoliubov operators on the N-qubit space.
Its trace equals
(1/2)(1+η_q(−1)^|σ|), with η_q=(−1)^q δ_q and |σ| the occupied-label count.
Here δ_q=(−1)^m_q, with m_q counting partner-fixed labels having negative
real band vector in the prescribed chart; zero energy is not counted.
This finite physical-projection trace is derived here, including zero energy. -/
lemma physicalStateProjector_trace_parity_weight (J h : ℝ) (odd : Bool)
    (config : ZMod N → Bool) :
    Matrix.trace (physicalStateProjector J h odd config) =
      (1 / 2 : ℂ) * (1 + thermalParitySign (N := N) J h odd *
        (-1 : ℂ) ^ occupationCount config) := by
  simp only [physicalStateProjector, parityProjector, Matrix.smul_mul, add_mul, one_mul,
    QuantumIsingVacuumParity.parity_occupationProjector, Matrix.trace_smul,
    Matrix.trace_add, occupationProjector_full_trace, thermalParitySign, occupationCount]
  ring

/-- For N≥1, real J,h, q=0 for odd=false or q=1 for odd=true, and
σ:ZMod N→Bool, put Q_q(σ)=P_q E_q(σ), P_q=(I+(−1)^q∏_j Z_j)/2,
and E_q(σ)=∏_k(γ_k†γ_k if σ_k=true, otherwise I−γ_k†γ_k),
with γ_k the canonical Bogoliubov operators on the original N-qubit space.
The complex dimension of range(Q_q(σ)), cast to ℂ, is
(1/2)(1+η_q(−1)^|σ|). This equals 1 for the physical occupation parity
(m_q+|σ|) mod2=q and 0 otherwise. Here η_q=(−1)^q(−1)^m_q,
|σ|=Σ_k(if σ_k=true then1 else0), and m_q counts negative partner-fixed
band vectors in the prescribed chart. This finite dimension identity is derived here. -/
lemma physicalStateProjector_rank_parity_weight (J h : ℝ) (odd : Bool)
    (config : ZMod N → Bool) :
    (Module.finrank ℂ (LinearMap.range (physicalStateProjector J h odd config).toLin') : ℂ) =
      (1 / 2 : ℂ) * (1 + thermalParitySign (N := N) J h odd *
        (-1 : ℂ) ^ occupationCount config) := by
  rw [← physicalStateProjector_trace, physicalStateProjector_trace_parity_weight]

private lemma sum_bool_product (a b : ZMod N → ℂ) :
    (∑ config : ZMod N → Bool, ∏ k : ZMod N, if config k then b k else a k) =
      ∏ k : ZMod N, (a k + b k) := by
  classical
  simpa [add_comm] using
    (Fintype.prod_sum (fun (k : ZMod N) (v : Bool) => if v then b k else a k)).symm

private lemma signed_sum_bool_product (a b : ZMod N → ℂ) :
    (∑ config : ZMod N → Bool, (-1 : ℂ) ^ occupationCount config *
      ∏ k : ZMod N, if config k then b k else a k) =
      ∏ k : ZMod N, (a k - b k) := by
  classical
  have hsign (config : ZMod N → Bool) :
      (-1 : ℂ) ^ occupationCount config =
        ∏ k : ZMod N, (-1 : ℂ) ^ (if config k then 1 else 0 : ℕ) :=
    (Finset.prod_pow_eq_pow_sum Finset.univ
      (fun k : ZMod N => if config k then 1 else 0) (-1 : ℂ)).symm
  calc
    _ = ∑ config : ZMod N → Bool,
        ∏ k : ZMod N, if config k then -b k else a k := by
      apply Finset.sum_congr rfl
      intro config _
      rw [hsign, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro k _
      cases config k <;> simp
    _ = _ := by
      simpa only [sub_eq_add_neg] using sum_bool_product a (fun k => -b k)

/-! ## B. Boltzmann weights and hyperbolic products -/

/-- For N≥1, real β,J,h and q=0 for odd=false or q=1 for odd=true,
C_q=Π_{k in ZMod N} cosh(βε_q,k/2), with each real factor cast to ℂ.
The band is ε_q,k=|2(h−J Re λ_q,k)+2iJ Im λ_q,k|, where
λ₀,k=exp((2k+1)πi/N) and λ₁,k=exp(2πik/N), using 0≤k<N. -/
noncomputable def coshProduct (β J h : ℝ) (odd : Bool) : ℂ :=
  ∏ k : ZMod N, (Real.cosh (β * bandEnergy J h odd k / 2) : ℂ)

/-- For N≥1, real β,J,h and q=0 for odd=false or q=1 for odd=true,
S_q=Π_{k in ZMod N} sinh(βε_q,k/2), with each real factor cast to ℂ.
The band is ε_q,k=|2(h−J Re λ_q,k)+2iJ Im λ_q,k|, where
λ₀,k=exp((2k+1)πi/N) and λ₁,k=exp(2πik/N), using 0≤k<N.
A zero band energy makes the product zero. -/
noncomputable def sinhProduct (β J h : ℝ) (odd : Bool) : ℂ :=
  ∏ k : ZMod N, (Real.sinh (β * bandEnergy J h odd k / 2) : ℂ)

/-- For real β,J,h and a Boolean configuration σ, the canonical Boltzmann exponent
−βE_q(σ) is the sum of −βε_q,k/2 on occupied labels and +βε_q,k/2 on empty labels.
Here N≥1, q=0 for odd=false or q=1 for odd=true, ε_q,k is the nonnegative
production band energy, and E_q(σ)=Σ_{k:σ_k=true}ε_q,k−(1/2)Σ_kε_q,k.
This finite identity for the production occupation energy is derived here. -/
lemma boltzmannExponent_sum (β J h : ℝ) (odd : Bool) (config : ZMod N → Bool) :
    -β * occupationEnergy J h odd config =
      ∑ k : ZMod N, if config k then -β * bandEnergy J h odd k / 2
        else β * bandEnergy J h odd k / 2 := by
  have hterm (k : ZMod N) :
      (if config k then -β * bandEnergy J h odd k / 2
        else β * bandEnergy J h odd k / 2) =
      -β * (if config k then bandEnergy J h odd k else 0) +
        (β / 2) * bandEnergy J h odd k := by
    cases config k <;> simp <;> ring
  simp_rw [hterm]
  rw [occupationEnergy, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- The canonical Boltzmann weight exp(−βE_q(σ)) factors into exp(−βε_q,k/2)
for occupied labels and exp(+βε_q,k/2) for empty labels, cast to ℂ.
Here N≥1, q=0 for odd=false or q=1 for odd=true, σ:ZMod N→Bool,
ε_q,k is the nonnegative production band energy, and
E_q(σ)=Σ_{k:σ_k=true}ε_q,k−(1/2)Σ_kε_q,k.
This finite factorization includes arbitrary real β,J,h and zero energies. -/
lemma boltzmannWeight_product (β J h : ℝ) (odd : Bool) (config : ZMod N → Bool) :
    (Real.exp (-β * occupationEnergy J h odd config) : ℂ) =
      ∏ k : ZMod N, if config k then (Real.exp (-β * bandEnergy J h odd k / 2) : ℂ)
        else (Real.exp (β * bandEnergy J h odd k / 2) : ℂ) := by
  change Complex.ofRealHom (Real.exp (-β * occupationEnergy J h odd config)) = _
  rw [boltzmannExponent_sum, Real.exp_sum, map_prod]
  apply Finset.prod_congr rfl
  intro k _
  cases config k <;> rfl

/-- The unrestricted Boolean configuration sum in sector q is
Σ_σ exp(−βE_q(σ))=2^N C_q, with C_q=Π_k cosh(βε_q,k/2).
Here N≥1, β,J,h are real, q=0 for odd=false or q=1 for odd=true,
σ ranges over ZMod N→Bool, and E_q(σ)=Σ_{k:σ_k=true}ε_q,k−(1/2)Σ_kε_q,k,
with ε_q,k the nonnegative production band energy.
This finite algebraic identity is derived here; physical projection is imposed separately. -/
lemma boltzmannSum_cosh (β J h : ℝ) (odd : Bool) :
    (∑ config : ZMod N → Bool, (Real.exp (-β * occupationEnergy J h odd config) : ℂ)) =
      (2 : ℂ) ^ N * coshProduct (N := N) β J h odd := by
  classical
  simp_rw [boltzmannWeight_product]
  rw [sum_bool_product]
  calc
    _ = ∏ k : ZMod N, (2 : ℂ) * (Real.cosh (β * bandEnergy J h odd k / 2) : ℂ) := by
      apply Finset.prod_congr rfl
      intro k _
      rw [Real.cosh_eq]
      push_cast
      simp only [neg_mul, neg_div]
      ring
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      simp [coshProduct, ZMod.card]

/-- The signed Boolean configuration sum in sector q is
Σ_σ (−1)^|σ| exp(−βE_q(σ))=2^N S_q, with S_q=Π_k sinh(βε_q,k/2).
Here N≥1, β,J,h are real, q=0 for odd=false or q=1 for odd=true,
σ ranges over ZMod N→Bool, |σ|=Σ_k(if σ_k=true then1 else0), and
E_q(σ)=Σ_{k:σ_k=true}ε_q,k−(1/2)Σ_kε_q,k for the nonnegative production band energy.
This finite occupation-parity identity is derived here, including zero energies. -/
lemma signedBoltzmannSum_sinh (β J h : ℝ) (odd : Bool) :
    (∑ config : ZMod N → Bool, (-1 : ℂ) ^ occupationCount config *
      (Real.exp (-β * occupationEnergy J h odd config) : ℂ)) =
      (2 : ℂ) ^ N * sinhProduct (N := N) β J h odd := by
  classical
  simp_rw [boltzmannWeight_product]
  rw [signed_sum_bool_product]
  calc
    _ = ∏ k : ZMod N, (2 : ℂ) * (Real.sinh (β * bandEnergy J h odd k / 2) : ℂ) := by
      apply Finset.prod_congr rfl
      intro k _
      rw [Real.sinh_eq]
      push_cast
      simp only [neg_mul, neg_div]
      ring
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      simp [sinhProduct, ZMod.card]

/-! ## C. The original periodic spin partition function -/

/-- For N≥1, real β,J,h and sector q, the actual physical occupation sum is
Σ_σ exp(−βE_q(σ)) dimℂ range(Q_q(σ))=2^(N−1)(C_q+η_q S_q), cast to ℂ.
Here C_q=Π_k cosh(βε_q,k/2), S_q=Π_k sinh(βε_q,k/2), and η_q=(−1)^qδ_q.
The sector index is q=0 for odd=false or q=1 for odd=true, σ:ZMod N→Bool,
E_q(σ)=Σ_{k:σ_k=true}ε_q,k−(1/2)Σ_kε_q,k, and Q_q(σ)=P_q E_q^proj(σ),
where P_q=(I+(−1)^q∏_j Z_j)/2 and E_q^proj is the product of the occupied
or empty canonical Bogoliubov number projections. The vacuum sign δ_q=(−1)^m_q
counts negative partner-fixed band vectors in the prescribed chart.
The original-spin physical rank is used, including zero energy and odd lengths.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
((283), (287), (289)–(291), pp. 66–67)][mbeng2024quantumIsing].
The finite original-spin physical dimension derivation and the arbitrary-real,
odd-length, prescribed-chart and zero-energy extensions are derived here. -/
lemma physicalPartitionSum_cosh_sinh (β J h : ℝ) (odd : Bool) :
    (∑ config : ZMod N → Bool, (Real.exp (-β * occupationEnergy J h odd config) : ℂ) *
      (Module.finrank ℂ (LinearMap.range (physicalStateProjector J h odd config).toLin') : ℂ)) =
      (2 : ℂ) ^ (N - 1) * (coshProduct (N := N) β J h odd +
        thermalParitySign (N := N) J h odd * sinhProduct (N := N) β J h odd) := by
  classical
  simp_rw [physicalStateProjector_rank_parity_weight]
  calc
    _ = ∑ config : ZMod N → Bool,
        ((1 / 2 : ℂ) * (Real.exp (-β * occupationEnergy J h odd config) : ℂ) +
          ((1 / 2 : ℂ) * thermalParitySign (N := N) J h odd) *
            ((-1 : ℂ) ^ occupationCount config *
              (Real.exp (-β * occupationEnergy J h odd config) : ℂ))) := by
      apply Finset.sum_congr rfl
      intro config _
      ring
    _ = (1 / 2 : ℂ) *
        ((∑ config : ZMod N → Bool,
          (Real.exp (-β * occupationEnergy J h odd config) : ℂ)) +
          thermalParitySign (N := N) J h odd *
            ∑ config : ZMod N → Bool, (-1 : ℂ) ^ occupationCount config *
              (Real.exp (-β * occupationEnergy J h odd config) : ℂ)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    _ = _ := by
      rw [boltzmannSum_cosh, signedBoltzmannSum_sinh]
      have hN : N = N - 1 + 1 := by have hp := NeZero.pos N; omega
      have hpow : (2 : ℂ) ^ N = (2 : ℂ) ^ (N - 1) * 2 := by
        conv_lhs => rw [hN, pow_succ]
      rw [hpow]
      ring

/-- **The finite periodic Ising thermal product.** For N=n+1≥2 and real β,J,h,
the original-spin trace Z=trace(exp(−β H_spin)) equals
2^n[(C₀+η₀S₀)+(C₁+η₁S₁)]. Here q=0 is the even antiperiodic sector and q=1
the odd periodic sector, C_q=Π_k cosh(βε_q,k/2), S_q=Π_k sinh(βε_q,k/2),
η_q=(−1)^qδ_q, and δ_q=(−1)^m_q counts negative fixed partner modes.
The production ε_q,k=|2(h−J Re λ_q,k)+2iJ Im λ_q,k| is twice the source's thermal BdG energy.
For k in ZMod N, λ₀,k=exp((2k+1)πi/N) and λ₁,k=exp(2πik/N), with 0≤k<N.
The partners are κ₀(k)=−k−1 and κ₁(k)=−k, and
m_q=card{k:κ_q(k)=k and Re(2(h−J Re λ_q,k)+2iJ Im λ_q,k)<0}.
H_spin=−J(Σ_{j=0}^{N−2}X_jX_(j+1)+X_(N−1)X_0)−hΣ_jZ_j acts on the
original N-qubit space. Arbitrary signed real parameters, odd N and zero energies are included.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
((283), (287), (289)–(291), pp. 66–67)][mbeng2024quantumIsing].
The original-spin matrix-exponential derivation, prescribed-chart vacuum sign,
odd-length, arbitrary-real and zero-energy extensions are derived here. -/
theorem spinPartitionFunction_cosh_sinh (n : ℕ) (hn : 1 ≤ n) (β J h : ℝ) :
    spinPartitionFunction n β J h = (2 : ℂ) ^ n *
      ((coshProduct (N := n + 1) β J h false +
          thermalParitySign (N := n + 1) J h false * sinhProduct (N := n + 1) β J h false) +
        (coshProduct (N := n + 1) β J h true +
          thermalParitySign (N := n + 1) J h true * sinhProduct (N := n + 1) β J h true)) := by
  rw [spinPartitionFunction_configurations n hn, physicalPartitionSum_cosh_sinh,
    physicalPartitionSum_cosh_sinh]
  simp only [Nat.add_sub_cancel]
  ring

end PhyslibExt.CondensedMatter.QuantumIsingThermalProduct

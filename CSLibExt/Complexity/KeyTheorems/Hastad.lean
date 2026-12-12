/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Hastad: optimal inapproximability of MAX-3SAT

Source:
J. Håstad, "Some optimal inapproximability results", Journal of the ACM 48 (2001), 798-859
(STOC 1997).
-/
module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Logics.Propositional.CNF.Semantics
public import CSLibExt.Complexity.Hastad.Max3SATValue
import CSLibExt.Complexity.Hastad.Gap
import CSLibExt.Complexity.Hastad.Polytime
import CSLibExt.Computability.Complexity.Consequences

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.Hastad

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolyTimeCore Cslib.Complexity.PolyTimeLib
  MetaMathlibExt.Complexity.KeyTheorems.ThreeXorToExactThreeCNF in
/-- **A MAX-3SAT gap reduction and a good approximation algorithm decide 3-colorability.** Let `I`
be a polynomial-time map to MAX-3SAT instances whose MAX-3SAT value is the number of satisfied
clauses, whose optimum is at least `c_Y` times the number of clauses on 3-colorable graphs and at
most `c_N` times it otherwise, with `c_N < (7/8 + ε) c_Y`. Then a polynomial-time algorithm
achieving a `7/8 + ε` fraction of the optimum gives a polynomial-time decider for
3-colorability. -/
private theorem col3Dec_mem_P_of_gap (ε : ℚ) (hε : 0 < ε)
    (I : List Bool → List Bool × Cslib.Logic.LegacyPL.CNF) (hI : IsPolyTime I)
    (A : List Bool → List Bool) (hA : IsPolyTime A)
    (hAx : ∀ x, (A x).length = x.length ∧ hastadVal x (A x) ≥ (7 / 8 + ε) * hastadOpt x)
    (cY cN : ℚ) (hcN0 : 0 ≤ cN) (hgap : cN < (7 / 8 + ε) * cY)
    (hinst : ∀ x : List Bool,
      0 < (I x).2.length ∧
      (∀ a : List Bool, hastadVal (bitEncode (I x)) a = satisfiedCount (I x).2 a) ∧
      (Cslib.Complexity.Karp.col3Dec x = true → cY * (I x).2.length ≤ hastadOpt (bitEncode (I x))) ∧
      (Cslib.Complexity.Karp.col3Dec x = false →
        hastadOpt (bitEncode (I x)) ≤ cN * (I x).2.length)) :
    Cslib.Complexity.Karp.col3Dec ∈ MetaMathlibExt.ComplexityTheory.P := by
  have hD : (fun x => decide (cN.num.toNat * (I x).2.length <
      cN.den * satisfiedCount (I x).2 (A (bitEncode (I x))))) = Cslib.Complexity.Karp.col3Dec := by
    funext x
    obtain ⟨hpos, hval, hyes, hno⟩ := hinst x
    generalize hy : bitEncode (I x) = y at hval hyes hno ⊢
    generalize hφ : (I x).2 = φ at hpos hval hyes hno ⊢
    obtain ⟨hlen, hge⟩ := hAx y
    have hle : hastadVal y (A y) ≤ hastadOpt y := by
      have hofFn : List.ofFn (fun i : Fin y.length => (A y).get (Fin.cast hlen.symm i)) = A y := by
        apply List.ext_get <;> simp [hlen]
      have hmem : hastadVal y (List.ofFn (fun i : Fin y.length => (A y).get (Fin.cast hlen.symm i)))
          ∈ Finset.univ.image (fun a : Fin y.length → Bool => hastadVal y (List.ofFn a)) :=
        Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      exact (congrArg (hastadVal y) hofFn.symm).trans_le (Finset.le_max' _ _ hmem)
    have hnum : ((cN.num.toNat : ℕ) : ℚ) = cN * cN.den := by
      rw [Rat.mul_den_eq_num]
      have : 0 ≤ cN.num := Rat.num_nonneg.mpr hcN0
      exact_mod_cast Int.toNat_of_nonneg this
    have hden : (0 : ℚ) < cN.den := by exact_mod_cast cN.den_pos
    have key : (cN.num.toNat * φ.length < cN.den * satisfiedCount φ (A y)) ↔
        cN * φ.length < satisfiedCount φ (A y) := by
      rw [← Nat.cast_lt (α := ℚ)]
      push_cast
      rw [hnum]
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
    have hsat := hval (A y)
    cases hc : Cslib.Complexity.Karp.col3Dec x
    · have := hno hc
      apply decide_eq_false
      intro h
      have h2 := key.mp h
      rw [← hsat] at h2
      linarith
    · have := hyes hc
      have hn : (0 : ℚ) < φ.length := by exact_mod_cast hpos
      apply decide_eq_true
      apply key.mpr
      rw [← hsat]
      have h78 : (0 : ℚ) < 7 / 8 + ε := by linarith
      calc cN * φ.length < (7 / 8 + ε) * cY * φ.length := mul_lt_mul_of_pos_right hgap hn
        _ = (7 / 8 + ε) * (cY * φ.length) := by ring
        _ ≤ (7 / 8 + ε) * hastadOpt y := mul_le_mul_of_nonneg_left this h78.le
        _ ≤ hastadVal y (A y) := hge
  have hlenφ : IsPolyTime (fun x => (I x).2.length) :=
    (hI.comp isPolyTime_snd).comp isPolyTime_length
  have hsatc : IsPolyTime (fun x => satisfiedCount (I x).2 (A (bitEncode (I x)))) :=
    (isPolyTime_pair (hI.comp isPolyTime_snd)
      ((hI.comp Cslib.Complexity.Hastad.isPolyTime_bitEncode_instance).comp hA)).comp
        Cslib.Complexity.Hastad.isPolyTime_satisfiedCount
  have hmul : ∀ c : ℕ, IsPolyTime (fun n : ℕ => c * n) := fun c =>
    (isPolyTime_pair (isPolyTime_const c) isPolyTime_id).comp isPolyTime_natMul
  have hDpoly := (isPolyTime_pair (hlenφ.comp (hmul cN.num.toNat))
    (hsatc.comp (hmul cN.den))).comp isPolyTime_natLt
  rw [← hD]
  exact hDpoly

/-- **Hastad: optimal inapproximability of MAX-3SAT.** If $\mathsf{P} \ne \mathsf{NP}$, then for
every rational $\varepsilon > 0$ there is no polynomial-time function $A$ from bitstrings to
bitstrings such that, for every bitstring $x$, the bitstring $A(x)$ has the same length as $x$
and the MAX-3SAT value of the assignment $A(x)$ on $x$ is at least $(7/8 + \varepsilon)$ times
the MAX-3SAT optimum of $x$.

Source: J. Håstad, "Some optimal
inapproximability results", Journal of the ACM 48 (2001), 798-859 (STOC 1997). -/
public theorem hastad_max3sat_inapproximability :
    MetaMathlibExt.ComplexityTheory.P ≠ MetaMathlibExt.ComplexityTheory.NP →
      ∀ ε : ℚ, 0 < ε → ¬ ∃ A : List Bool → List Bool,
        IsPolyTime A ∧ ∀ x, (A x).length = x.length ∧
          hastadVal x (A x) ≥ (7 / 8 + ε) * hastadOpt x := by
  rintro hPNP ε hε ⟨A, hA, hAx⟩
  obtain ⟨P, cY, cN, hcN0, hgap, hinst⟩ := Cslib.Complexity.Hastad.hastad_gap ε hε
  have hP := col3Dec_mem_P_of_gap ε hε _ (Cslib.Complexity.Hastad.isPolyTime_hastadInstance P)
    A hA hAx cY cN hcN0 hgap hinst
  exact hPNP (Cslib.Complexity.NPComplete.P_eq_NP
    ⟨Cslib.Complexity.Karp.col3Dec_mem_NP, Cslib.Complexity.Karp.col3Dec_npHard⟩ hP)

end MetaMathlibExt.Complexity.KeyTheorems.Hastad

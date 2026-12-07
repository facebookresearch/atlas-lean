/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.PauliGroup

/-!
# Conjugation of Pauli operators by the Clifford gates `H`, `S` and CNOT

Basis states of `n` qubits are indexed by `F₂ⁿ = Fin n → ZMod 2`, and the element `⟨k, x, z⟩` of
`Cslib.CodingTheory.PauliGroup n` is the operator `i^k X^x Z^z` (`PauliGroup.toMatrix`).

* `Clifford.hadamardAt j` and `Clifford.phaseAt j` are the Hadamard gate
  `H = (1/√2) [[1, 1], [1, -1]]` and the phase gate `S = diag(1, i)` on qubit `j`, and
  `Clifford.cnotAt c t` is the controlled NOT with control `c` and target `t`, which adds bit
  `c` to bit `t`; each acts as the identity on the other qubits. They are unitary, CNOT when
  `c ≠ t`.
* Conjugation by each gate maps the Pauli group to itself and acts on binary coordinates with
  explicit phases: `H_j` swaps `x_j` and `z_j` and adds `2 x_j z_j` to `k`; `S_j` adds `x_j` to
  `z_j` and to `k`; `CNOT_{c,t}` adds `x_c` to `x_t` and `z_t` to `z_c` and keeps `k`
  (`PauliGroup.conjHadamard`, `PauliGroup.conjPhase`, `PauliGroup.conjCnot`). The theorems
  `PauliGroup.toMatrix_conjHadamard`, `PauliGroup.toMatrix_conjPhase` and
  `PauliGroup.toMatrix_conjCnot` state that these maps agree with matrix conjugation
  `P ↦ U P U*`. On one qubit, with `Y = i X Z`, they give `H X H* = Z`, `H Z H* = X`,
  `H Y H* = -Y`, `S X S* = Y`, `S Z S* = Z` and `S Y S* = -X`.
* `StabilizerTableau.map f T` applies `f` to every row of `T`. If a unitary `U` satisfies
  `U * toMatrix P = toMatrix (f P) * U` for every `P`, the joint `+1` eigenspace of the rows of
  `T.map f` is the image under `U` of that of `T` (`StabilizerTableau.stateSpace_map`): updating
  the rows of a tableau by the conjugation rules computes the state after the gate.

Phases are the fourth roots `i ^ k` of the Pauli group, not the sign bit of a Hermitian row as
in the tableau of Aaronson and Gottesman; with this convention CNOT changes no phase.

## Sources

* D. Gottesman, *Stabilizer codes and quantum error correction*, PhD thesis, California Institute
  of Technology (1997), arXiv:quant-ph/9705052, Section 5.3: equation (5.4) (`U M U†` fixes
  `U|ψ⟩` when `M` fixes `|ψ⟩`), equation (5.5) (the phase gate `P = diag(1, i)`), equations
  (5.6)-(5.8) (the Hadamard transform `R` swaps `σx` and `σz` and sends `σy` to `-σy`),
  equations (5.9)-(5.10) (`P σx P† = σy`, `P σz P† = σz`) and equation (5.11) (CNOT copies bit
  flips from control to target and phase flips from target to control).
* R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, Chapter 20, Section 20.2:
  Figure 20.1 (`HXH = Z`, `HYH = -Y`), Figure 20.2 (conjugation by CNOT), Exercise 3 (the
  `S` gate) and the paragraph after Figure 20.2 (if `|ψ⟩` is stabilized by `P_1, …, P_n`, then
  `U|ψ⟩` is stabilized by `U P_1 U*, …, U P_n U*`).
* S. Aaronson and D. Gottesman, *Improved simulation of stabilizer circuits*, Phys. Rev. A 70,
  052328 (2004), arXiv:quant-ph/0406196 (cited only for the sign-bit convention contrasted above).
-/

@[expose] public section

open scoped Matrix

namespace Cslib.CodingTheory

namespace Clifford

/-- **Hadamard gate on qubit `j`.** The matrix on `ℂ^(F₂ⁿ)` whose entry in row `u` and column `v`
is `(1/√2) (-1)^(u_j v_j)` when `u` and `v` agree off qubit `j`
(`Function.update u j 0 = Function.update v j 0`), and `0` otherwise: the gate
`H = (1/√2) [[1, 1], [1, -1]]` on qubit `j` and the identity on the other qubits. -/
noncomputable def hadamardAt {n : ℕ} (j : Fin n) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.of fun u v =>
    if Function.update u j 0 = Function.update v j 0 then
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * CSS.sign (u j * v j)
    else 0

/-- **Phase gate on qubit `j`.** The diagonal matrix with entry `i ^ v_j` at `v`: the gate
`S = diag(1, i)` on qubit `j` and the identity on the other qubits. -/
noncomputable def phaseAt {n : ℕ} (j : Fin n) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.diagonal fun v => Complex.I ^ (v j).val

/-- **Controlled NOT with control `c` and target `t`.** The matrix sending `|v⟩` to `|v'⟩`, where
`v'` is `v` with bit `t` replaced by `v_t + v_c`: its entry in row `u` and column `v` is `1` when
`u = Function.update v t (v t + v c)`, and `0` otherwise. For `c = t` it sends both basis
states of that qubit to `|0⟩`, so it is a gate only when `c ≠ t`. -/
noncomputable def cnotAt {n : ℕ} (c t : Fin n) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.of fun u v => if u = Function.update v t (v t + v c) then 1 else 0

private theorem hadamardAt_eq {n : ℕ} (j : Fin n) :
    hadamardAt j = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
      (PauliGroup.toMatrix ⟨0, Pi.single j 1, 0⟩ +
       PauliGroup.toMatrix ⟨0, 0, Pi.single j 1⟩) := by
  ext u v
  unfold hadamardAt PauliGroup.toMatrix CSS.pauli
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply,
    ZMod.val_zero, pow_zero, one_smul, zero_dotProduct, CSS.sign_zero,
    add_zero, single_one_dotProduct, smul_eq_mul]
  set e : Fin n → ZMod 2 := Pi.single j 1 with he_def
  by_cases hagree : Function.update u j 0 = Function.update v j 0
  · have hor : u = v ∨ u = v + e := by
      have hoff : ∀ i : Fin n, i ≠ j → u i = v i := by
        intro i hi
        have hfu := congrFun hagree i
        rw [Function.update_of_ne hi, Function.update_of_ne hi] at hfu
        exact hfu
      by_cases hj : u j = v j
      · left
        funext i
        by_cases hi : i = j
        · rw [hi, hj]
        · exact hoff i hi
      · right
        have hall : ∀ x y : ZMod 2, x ≠ y → x = y + 1 := by decide
        have huj : u j = v j + 1 := hall _ _ hj
        funext i
        by_cases hi : i = j
        · rw [hi]
          have hej : e j = 1 := by simp [he_def]
          have hadd : (v + e) j = v j + e j := Pi.add_apply v e j
          rw [hadd, hej, ← huj]
        · have hvi : u i = v i := hoff i hi
          have he0 : e i = 0 := by simp [he_def, Pi.single_eq_of_ne hi]
          have hadd : (v + e) i = v i + e i := Pi.add_apply v e i
          rw [hadd, he0, add_zero, ← hvi]
    rcases hor with huv | hue
    · have hne : v ≠ v + e := by
        have he : e ≠ 0 := by
          intro h
          have hj := congrFun h j
          simp [he_def] at hj
        intro hcon
        have h0 : e = 0 := by
          calc e = (v + e) - v := by simp
            _ = v - v := by rw [← hcon]
            _ = 0 := by simp
        exact he h0
      have hsq : ∀ x : ZMod 2, x * x = x := by decide
      simp [huv, hne, hsq]
    · have hneV : v ≠ v + e := by
        have he : e ≠ 0 := by
          intro h
          have hj := congrFun h j
          simp [he_def] at hj
        intro hcon
        have h0 : e = 0 := by
          calc e = (v + e) - v := by simp
            _ = v - v := by rw [← hcon]
            _ = 0 := by simp
        exact he h0
      have hneVE : v + e ≠ v := Ne.symm hneV
      have hej : e j = 1 := by simp [he_def]
      have hzero : ∀ x : ZMod 2, (x + 1) * x = 0 := by decide
      simp [hagree]
      simp [hue, hneVE, hej, hzero, CSS.sign_zero]
  · have hagreeUE : Function.update (v + e) j 0 =
        Function.update v j 0 := by
      funext i
      by_cases hi : i = j
      · rw [hi]
        rw [Function.update_self j 0 (v + e),
          Function.update_self j 0 v]
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]
        have he0 : e i = 0 := by simp [he_def, Pi.single_eq_of_ne hi]
        simp [he0]
    have hneUV : u ≠ v := fun h => hagree (by rw [h])
    have hneUE : u ≠ v + e := fun h => hagree (by rw [h]; exact hagreeUE)
    simp [hagree, hneUV, hneUE]

/-- **`H` is unitary.** For every qubit `j`, `hadamardAt j` lies in
`Matrix.unitaryGroup (Fin n → ZMod 2) ℂ`. -/
theorem hadamardAt_mem_unitaryGroup {n : ℕ} (j : Fin n) :
    hadamardAt j ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ := by
  set e : Fin n → ZMod 2 := Pi.single j 1 with he_def
  set s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ with hs_def
  set X : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
    PauliGroup.toMatrix ⟨0, e, 0⟩ with hX_def
  set Z : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
    PauliGroup.toMatrix ⟨0, 0, e⟩ with hZ_def
  have hH : hadamardAt j = s • (X + Z) := hadamardAt_eq j
  have hXX : (⟨0, e, 0⟩ : PauliGroup n) * ⟨0, e, 0⟩ = 1 := by
    apply PauliGroup.ext
    · change 0 + 0 + 2 * (((0 : Fin n → ZMod 2) ⬝ᵥ e).val : ZMod 4) = 0
      simp
    · funext i
      change (e + e) i = (0 : Fin n → ZMod 2) i
      have h : e + e = 0 := CSS.add_self_eq_zero e
      rw [h]
    · funext i
      change ((0 : Fin n → ZMod 2) + 0) i = (0 : Fin n → ZMod 2) i
      simp
  have hZZ : (⟨0, 0, e⟩ : PauliGroup n) * ⟨0, 0, e⟩ = 1 := by
    apply PauliGroup.ext
    · change 0 + 0 + 2 * ((e ⬝ᵥ (0 : Fin n → ZMod 2)).val : ZMod 4) = 0
      simp
    · funext i
      change ((0 : Fin n → ZMod 2) + 0) i = (0 : Fin n → ZMod 2) i
      simp
    · funext i
      change (e + e) i = (0 : Fin n → ZMod 2) i
      have h : e + e = 0 := CSS.add_self_eq_zero e
      rw [h]
  have hXZ : (⟨0, e, 0⟩ : PauliGroup n) * ⟨0, 0, e⟩ = ⟨0, e, e⟩ := by
    apply PauliGroup.ext
    · change 0 + 0 + 2 * (((0 : Fin n → ZMod 2) ⬝ᵥ 0).val : ZMod 4) = 0
      simp
    · funext i
      change (e + 0) i = e i
      simp
    · funext i
      change (0 + e) i = e i
      simp
  have hZX : (⟨0, 0, e⟩ : PauliGroup n) * ⟨0, e, 0⟩ = ⟨2, e, e⟩ := by
    apply PauliGroup.ext
    · change 0 + 0 + 2 * (((e ⬝ᵥ e).val : ℕ) : ZMod 4) = 2
      have he : e ⬝ᵥ e = 1 := by
        calc e ⬝ᵥ e = e j := single_one_dotProduct j e
          _ = 1 := Pi.single_eq_same j 1
      rw [he]
      rfl
    · funext i
      change ((0 : Fin n → ZMod 2) + e) i = e i
      simp
    · funext i
      change (e + (0 : Fin n → ZMod 2)) i = e i
      simp
  have hXXm : X * X = 1 := by
    rw [hX_def, ← PauliGroup.toMatrix_mul, hXX, PauliGroup.toMatrix_one]
  have hZZm : Z * Z = 1 := by
    rw [hZ_def, ← PauliGroup.toMatrix_mul, hZZ, PauliGroup.toMatrix_one]
  have hstarX : star X = X := by
    have hU : X ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ :=
      PauliGroup.toMatrix_mem_unitaryGroup _
    have h1 : X * star X = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    calc star X = 1 * star X := by rw [one_mul]
      _ = (X * X) * star X := by rw [← hXXm]
      _ = X * (X * star X) := by rw [mul_assoc]
      _ = X * 1 := by rw [h1]
      _ = X := by rw [mul_one]
  have hstarZ : star Z = Z := by
    have hU : Z ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ :=
      PauliGroup.toMatrix_mem_unitaryGroup _
    have h1 : Z * star Z = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    calc star Z = 1 * star Z := by rw [one_mul]
      _ = (Z * Z) * star Z := by rw [← hZZm]
      _ = Z * (Z * star Z) := by rw [mul_assoc]
      _ = Z * 1 := by rw [h1]
      _ = Z := by rw [mul_one]
  have hXZm : X * Z = PauliGroup.toMatrix ⟨0, e, e⟩ := by
    rw [hX_def, hZ_def, ← PauliGroup.toMatrix_mul, hXZ]
  have hZXm : Z * X = PauliGroup.toMatrix ⟨2, e, e⟩ := by
    rw [hZ_def, hX_def, ← PauliGroup.toMatrix_mul, hZX]
  have hsum0 : PauliGroup.toMatrix (⟨0, e, e⟩ : PauliGroup n) +
      PauliGroup.toMatrix (⟨2, e, e⟩ : PauliGroup n) = 0 := by
    unfold PauliGroup.toMatrix
    have h0 : (0 : ZMod 4).val = 0 := ZMod.val_zero
    have h2 : (2 : ZMod 4).val = 2 := rfl
    rw [h0, h2]
    simp only [pow_zero, one_smul]
    have hI : (Complex.I ^ 2 : ℂ) = -1 := Complex.I_sq
    have hsum : (1 : ℂ) + Complex.I ^ 2 = 0 := by rw [hI]; simp
    calc CSS.pauli e e + Complex.I ^ 2 • CSS.pauli e e
        = (1 + Complex.I ^ 2) • CSS.pauli e e := by
          rw [add_smul, one_smul]
      _ = (0 : ℂ) • CSS.pauli e e := by rw [hsum]
      _ = 0 := zero_smul _ _
  have hcross : X * Z + Z * X = 0 := by
    calc X * Z + Z * X
        = PauliGroup.toMatrix ⟨0, e, e⟩ + PauliGroup.toMatrix ⟨2, e, e⟩ := by
          rw [hXZm, hZXm]
      _ = PauliGroup.toMatrix (⟨0, e, e⟩ : PauliGroup n) +
          PauliGroup.toMatrix (⟨2, e, e⟩ : PauliGroup n) := rfl
      _ = 0 := hsum0
  have hstars : star s = s := by
    rw [hs_def, star_inv₀]
    have h : star ((Real.sqrt 2 : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
      rw [Complex.star_def]
      exact Complex.conj_ofReal _
    rw [h]
  have hs : s * s + s * s = 1 := by
    rw [hs_def]
    have hrne : (Real.sqrt 2 : ℝ) ≠ 0 := by
      have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      exact ne_of_gt hpos
    have hcne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hrne
    field_simp
    have hrsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hcsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast hrsq
    rw [hcsq]
    norm_num
  have hstarH : star (hadamardAt j) = s • (X + Z) := by
    calc star (hadamardAt j) = star (s • (X + Z)) := by rw [hH]
      _ = s • (X + Z) := by rw [star_smul, star_add, hstars, hstarX, hstarZ]
  have hsmul : (s • (X + Z)) * (s • (X + Z)) = (s * s) • ((X + Z) * (X + Z)) := by
    calc (s • (X + Z)) * (s • (X + Z)) = s • ((X + Z) * (s • (X + Z))) := by
          rw [Matrix.smul_mul]
      _ = s • (s • ((X + Z) * (X + Z))) := by rw [Matrix.mul_smul]
      _ = (s * s) • ((X + Z) * (X + Z)) := by rw [smul_smul]
  have hAA : (X + Z) * (X + Z) = 1 + 1 := by
    calc (X + Z) * (X + Z) = (X * X + X * Z) + (Z * X + Z * Z) := by
          rw [add_mul, mul_add, mul_add]
      _ = (1 + X * Z) + (Z * X + 1) := by rw [hXXm, hZZm]
      _ = 1 + 1 + (X * Z + Z * X) := by abel
      _ = 1 + 1 + 0 := by rw [hcross]
      _ = 1 + 1 := by rw [add_zero]
  have hfinal : (s * s) • ((1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) + 1) = 1 := by
    calc (s * s) • ((1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) + 1)
        = (s * s) • (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) +
          (s * s) • (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) := by
          rw [smul_add]
      _ = (s * s + s * s) • (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) := by
          rw [← add_smul]
      _ = (1 : ℂ) • (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) := by rw [hs]
      _ = 1 := one_smul _ _
  rw [Matrix.mem_unitaryGroup_iff]
  calc hadamardAt j * star (hadamardAt j)
      = (s • (X + Z)) * (s • (X + Z)) := by rw [hstarH, hH]
    _ = (s * s) • ((X + Z) * (X + Z)) := hsmul
    _ = (s * s) • (1 + 1) := by rw [hAA]
    _ = 1 := hfinal

/-- **`S` is unitary.** For every qubit `j`, `phaseAt j` lies in
`Matrix.unitaryGroup (Fin n → ZMod 2) ℂ`. -/
theorem phaseAt_mem_unitaryGroup {n : ℕ} (j : Fin n) :
    phaseAt j ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  unfold phaseAt
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  have h : ∀ v : Fin n → ZMod 2,
      (Complex.I ^ (v j).val) * star (Complex.I ^ (v j).val) = 1 := by
    intro v
    have hlt : (v j).val < 2 := ZMod.val_lt _
    have h01 : (v j).val = 0 ∨ (v j).val = 1 := by omega
    rcases h01 with h0 | h1
    · simp [h0]
    · simp [h1, Complex.conj_I, Complex.I_mul_I]
  simp only [Pi.star_apply, h, Matrix.diagonal_one]

/-- **CNOT is unitary.** For a control `c` and a target `t` with `c ≠ t` (`hct`), `cnotAt c t`
lies in `Matrix.unitaryGroup (Fin n → ZMod 2) ℂ`. -/
theorem cnotAt_mem_unitaryGroup {n : ℕ} {c t : Fin n} (hct : c ≠ t) :
    cnotAt c t ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hinv : ∀ v : Fin n → ZMod 2,
      Function.update (Function.update v t (v t + v c)) t
        ((Function.update v t (v t + v c)) t +
         (Function.update v t (v t + v c)) c) = v := by
    intro v
    have ht : (Function.update v t (v t + v c)) t = v t + v c :=
      Function.update_self t (v t + v c) v
    have hc : (Function.update v t (v t + v c)) c = v c :=
      Function.update_of_ne hct (v t + v c) v
    have hall : ∀ a b : ZMod 2, (a + b) + b = a := by decide
    have hadd : (v t + v c) + v c = v t := hall _ _
    have hsum : (Function.update v t (v t + v c)) t +
        (Function.update v t (v t + v c)) c = v t := by
      rw [ht, hc, hadd]
    rw [hsum]
    funext i
    by_cases hi : i = t
    · rw [hi]
      exact Function.update_self t (v t)
        (Function.update v t (v t + v c))
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]
  have hinj : ∀ a b : Fin n → ZMod 2,
      Function.update a t (a t + a c) =
      Function.update b t (b t + b c) → a = b := by
    intro a b hab
    have ha := hinv a
    have hb := hinv b
    have hcongr : Function.update (Function.update a t (a t + a c)) t
        ((Function.update a t (a t + a c)) t +
         (Function.update a t (a t + a c)) c) =
        Function.update (Function.update b t (b t + b c)) t
        ((Function.update b t (b t + b c)) t +
         (Function.update b t (b t + b c)) c) := by rw [hab]
    calc a = Function.update (Function.update a t (a t + a c)) t
          ((Function.update a t (a t + a c)) t +
           (Function.update a t (a t + a c)) c) := ha.symm
      _ = Function.update (Function.update b t (b t + b c)) t
          ((Function.update b t (b t + b c)) t +
           (Function.update b t (b t + b c)) c) := hcongr
      _ = b := hb
  have hstar : ∀ (P : Prop) [Decidable P],
      star (if P then (1:ℂ) else 0) = (if P then 1 else 0) := by
    intro P _
    by_cases h : P <;> simp [h]
  ext u v
  unfold cnotAt
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply, hstar]
  by_cases huv : u = v
  · subst huv
    have h : ∀ w : Fin n → ZMod 2,
        (if w = Function.update u t (u t + u c) then (1:ℂ) else 0) *
        (if w = Function.update u t (u t + u c) then 1 else 0) =
        (if w = Function.update u t (u t + u c) then 1 else 0) := by
      intro w
      by_cases hw : w = Function.update u t (u t + u c) <;> simp [hw]
    simp [h]
  · have hne : Function.update u t (u t + u c) ≠
        Function.update v t (v t + v c) :=
        fun h => huv (hinj u v h)
    have h0 : ∀ w : Fin n → ZMod 2,
        (if w = Function.update u t (u t + u c) then (1:ℂ) else 0) *
        (if w = Function.update v t (v t + v c) then 1 else 0) = 0 := by
      intro w
      by_cases hwa : w = Function.update u t (u t + u c)
      · simp [hwa, hne]
      · simp [hwa]
    simp [h0, huv]

end Clifford

namespace PauliGroup

/-- **Conjugation by `H_j` in binary coordinates.** `⟨k, x, z⟩ ↦ ⟨k + 2 x_j z_j, x', z'⟩`, where
`x'` and `z'` are `x` and `z` with the bits `x_j` and `z_j` exchanged: `H` swaps `X` and `Z` on
qubit `j`, and `H Y H* = -Y` costs the phase `2 x_j z_j`. -/
def conjHadamard {n : ℕ} (j : Fin n) (P : PauliGroup n) : PauliGroup n :=
  ⟨P.phase + 2 * ((P.x j * P.z j).val : ZMod 4), Function.update P.x j (P.z j),
    Function.update P.z j (P.x j)⟩

/-- **Conjugation by `S_j` in binary coordinates.** `⟨k, x, z⟩ ↦ ⟨k + x_j, x, z'⟩`, where `z'` is
`z` with `z_j` replaced by `z_j + x_j`: `S X S* = Y = i X Z` on qubit `j`, so a bit flip on qubit
`j` gains a phase flip and the phase `i`. -/
def conjPhase {n : ℕ} (j : Fin n) (P : PauliGroup n) : PauliGroup n :=
  ⟨P.phase + ((P.x j).val : ZMod 4), P.x, Function.update P.z j (P.z j + P.x j)⟩

/-- **Conjugation by `CNOT_{c,t}` in binary coordinates.** `⟨k, x, z⟩ ↦ ⟨k, x', z'⟩`, where `x'`
is `x` with `x_t` replaced by `x_t + x_c` and `z'` is `z` with `z_c` replaced by `z_c + z_t`: bit
flips spread from control to target, phase flips from target to control, and the phase is
unchanged. This is conjugation by CNOT only for `c ≠ t` (`toMatrix_conjCnot`); for `c = t` it
clears `x_t` and `z_c`. -/
def conjCnot {n : ℕ} (c t : Fin n) (P : PauliGroup n) : PauliGroup n :=
  ⟨P.phase, Function.update P.x t (P.x t + P.x c), Function.update P.z c (P.z c + P.z t)⟩

private def conjH_Xhat {n : ℕ} (j : Fin n) : PauliGroup n :=
  ⟨0, Pi.single j 1, 0⟩

private def conjH_Zhat {n : ℕ} (j : Fin n) : PauliGroup n :=
  ⟨0, 0, Pi.single j 1⟩

private theorem conjH_toMatrix_Xhat {n : ℕ} (j : Fin n) :
    (conjH_Xhat j).toMatrix = CSS.pauli (Pi.single j 1) 0 := by
  have hph : (conjH_Xhat j).phase = 0 := rfl
  have hxx : (conjH_Xhat j).x = Pi.single j 1 := rfl
  have hzz : (conjH_Xhat j).z = 0 := rfl
  unfold PauliGroup.toMatrix
  rw [hph, hxx, hzz, ZMod.val_zero, pow_zero, one_smul]

private theorem conjH_toMatrix_Zhat {n : ℕ} (j : Fin n) :
    (conjH_Zhat j).toMatrix = CSS.pauli 0 (Pi.single j 1) := by
  have hph : (conjH_Zhat j).phase = 0 := rfl
  have hxx : (conjH_Zhat j).x = 0 := rfl
  have hzz : (conjH_Zhat j).z = Pi.single j 1 := rfl
  unfold PauliGroup.toMatrix
  rw [hph, hxx, hzz, ZMod.val_zero, pow_zero, one_smul]

private theorem conjH_dot_update_single {n : ℕ} (j : Fin n)
    (z : Fin n → ZMod 2) (a : ZMod 2) :
    Function.update z j a ⬝ᵥ Pi.single j 1 = a := by
  unfold dotProduct
  rw [Fintype.sum_eq_single j
    (fun x hx => by rw [Pi.single_eq_of_ne hx, mul_zero])]
  rw [Function.update_self, Pi.single_eq_same, mul_one]

private theorem conjH_dot_single {n : ℕ} (j : Fin n) (x : Fin n → ZMod 2) :
    Pi.single j 1 ⬝ᵥ x = x j := by
  unfold dotProduct
  rw [Fintype.sum_eq_single j
    (fun x hx => by rw [Pi.single_eq_of_ne hx, zero_mul])]
  rw [Pi.single_eq_same, one_mul]

private theorem conjH_hadamard_eq {n : ℕ} (j : Fin n) :
    Clifford.hadamardAt j = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
      (CSS.pauli (Pi.single j 1) 0 + CSS.pauli 0 (Pi.single j 1)) := by
  rw [← conjH_toMatrix_Xhat, ← conjH_toMatrix_Zhat]
  exact Clifford.hadamardAt_eq j

private theorem conjH_X_eq {n : ℕ} (j : Fin n) (P : PauliGroup n)
    (h : P.x j = P.z j) :
    conjH_Xhat j * P = P.conjHadamard j * conjH_Xhat j := by
  refine PauliGroup.ext ?_ ?_ ?_
  · have hmp1 : (conjH_Xhat j * P).phase
        = 0 + P.phase + 2 * (((0 : Fin n → ZMod 2) ⬝ᵥ P.x).val : ZMod 4) :=
      rfl
    have hmp2 : (P.conjHadamard j * conjH_Xhat j).phase
        = (P.phase + 2 * (((P.x j * P.z j).val : ZMod 4))) + 0
          + 2 * (((Function.update P.z j (P.x j) ⬝ᵥ Pi.single j 1).val :
            ZMod 4)) := rfl
    have hbit : ∀ k : ZMod 4, ∀ a b : ZMod 2, a = b →
        k = k + 2 * (((a * b).val : ZMod 4)) + 2 * ((a.val : ZMod 4)) := by
      decide
    rw [hmp1, hmp2, zero_dotProduct, conjH_dot_update_single]
    simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero, zero_add]
    exact hbit _ _ _ h
  · have hmx1 : (conjH_Xhat j * P).x = Pi.single j 1 + P.x := rfl
    have hmx2 : (P.conjHadamard j * conjH_Xhat j).x
        = Function.update P.x j (P.z j) + Pi.single j 1 := rfl
    rw [hmx1, hmx2]
    funext i
    by_cases hit : i = j
    · subst hit
      simp only [Pi.add_apply, Pi.single_eq_same, Function.update_self]
      rw [h]
      exact add_comm _ _
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hit,
        Function.update_of_ne hit, zero_add, add_zero]
  · have hmz1 : (conjH_Xhat j * P).z = 0 + P.z := rfl
    have hmz2 : (P.conjHadamard j * conjH_Xhat j).z
        = Function.update P.z j (P.x j) + 0 := rfl
    rw [hmz1, hmz2]
    funext i
    by_cases hit : i = j
    · subst hit
      simp only [Pi.add_apply, Pi.zero_apply, zero_add, add_zero,
        Function.update_self]
      exact h.symm
    · simp only [Pi.add_apply, Pi.zero_apply, zero_add, add_zero,
        Function.update_of_ne hit]

private theorem conjH_Z_eq {n : ℕ} (j : Fin n) (P : PauliGroup n)
    (h : P.x j = P.z j) :
    conjH_Zhat j * P = P.conjHadamard j * conjH_Zhat j := by
  refine PauliGroup.ext ?_ ?_ ?_
  · have hmp1 : (conjH_Zhat j * P).phase
        = 0 + P.phase + 2 * (((Pi.single j 1 ⬝ᵥ P.x).val : ZMod 4)) := rfl
    have hmp2 : (P.conjHadamard j * conjH_Zhat j).phase
        = (P.phase + 2 * (((P.x j * P.z j).val : ZMod 4))) + 0
          + 2 * (((Function.update P.z j (P.x j) ⬝ᵥ 0).val : ZMod 4)) := rfl
    have hbit : ∀ k : ZMod 4, ∀ a b : ZMod 2, a = b →
        k + 2 * ((a.val : ZMod 4)) = k + 2 * (((a * b).val : ZMod 4)) := by
      decide
    rw [hmp1, hmp2, conjH_dot_single, dotProduct_zero]
    simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero, zero_add]
    exact hbit _ _ _ h
  · have hmx1 : (conjH_Zhat j * P).x = 0 + P.x := rfl
    have hmx2 : (P.conjHadamard j * conjH_Zhat j).x
        = Function.update P.x j (P.z j) + 0 := rfl
    rw [hmx1, hmx2]
    funext i
    by_cases hit : i = j
    · subst hit
      simp only [Pi.add_apply, Pi.zero_apply, zero_add, add_zero,
        Function.update_self]
      exact h
    · simp only [Pi.add_apply, Pi.zero_apply, zero_add, add_zero,
        Function.update_of_ne hit]
  · have hmz1 : (conjH_Zhat j * P).z = Pi.single j 1 + P.z := rfl
    have hmz2 : (P.conjHadamard j * conjH_Zhat j).z
        = Function.update P.z j (P.x j) + Pi.single j 1 := rfl
    rw [hmz1, hmz2]
    funext i
    by_cases hit : i = j
    · subst hit
      simp only [Pi.add_apply, Pi.single_eq_same, Function.update_self]
      rw [← h]
      exact add_comm _ _
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hit,
        Function.update_of_ne hit, zero_add, add_zero]

private theorem conjH_X_ne {n : ℕ} (j : Fin n) (P : PauliGroup n)
    (h : P.x j ≠ P.z j) :
    conjH_Xhat j * P = P.conjHadamard j * conjH_Zhat j := by
  refine PauliGroup.ext ?_ ?_ ?_
  · have hmp1 : (conjH_Xhat j * P).phase
        = 0 + P.phase + 2 * (((0 : Fin n → ZMod 2) ⬝ᵥ P.x).val : ZMod 4) :=
      rfl
    have hmp2 : (P.conjHadamard j * conjH_Zhat j).phase
        = (P.phase + 2 * (((P.x j * P.z j).val : ZMod 4))) + 0
          + 2 * (((Function.update P.z j (P.x j) ⬝ᵥ 0).val : ZMod 4)) := rfl
    have hbit : ∀ k : ZMod 4, ∀ a b : ZMod 2, a ≠ b →
        k = k + 2 * (((a * b).val : ZMod 4)) := by
      decide
    rw [hmp1, hmp2, zero_dotProduct, dotProduct_zero]
    simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero, zero_add]
    exact hbit _ _ _ h
  · have hmx1 : (conjH_Xhat j * P).x = Pi.single j 1 + P.x := rfl
    have hmx2 : (P.conjHadamard j * conjH_Zhat j).x
        = Function.update P.x j (P.z j) + 0 := rfl
    have hbit : ∀ a b : ZMod 2, a ≠ b → 1 + a = b := by decide
    rw [hmx1, hmx2]
    funext i
    by_cases hit : i = j
    · subst hit
      simp only [Pi.add_apply, Pi.single_eq_same, Function.update_self,
        Pi.zero_apply, add_zero]
      exact hbit _ _ h
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hit,
        Function.update_of_ne hit, Pi.zero_apply, zero_add, add_zero]
  · have hmz1 : (conjH_Xhat j * P).z = 0 + P.z := rfl
    have hmz2 : (P.conjHadamard j * conjH_Zhat j).z
        = Function.update P.z j (P.x j) + Pi.single j 1 := rfl
    have hbit : ∀ a b : ZMod 2, a ≠ b → b = a + 1 := by decide
    rw [hmz1, hmz2]
    funext i
    by_cases hit : i = j
    · subst hit
      simp only [Pi.add_apply, Pi.zero_apply, zero_add, Function.update_self,
        Pi.single_eq_same]
      exact hbit _ _ h
    · simp only [Pi.add_apply, Pi.zero_apply, zero_add,
        Function.update_of_ne hit, Pi.single_eq_of_ne hit, add_zero]

private theorem conjH_Z_ne {n : ℕ} (j : Fin n) (P : PauliGroup n)
    (h : P.x j ≠ P.z j) :
    conjH_Zhat j * P = P.conjHadamard j * conjH_Xhat j := by
  refine PauliGroup.ext ?_ ?_ ?_
  · have hmp1 : (conjH_Zhat j * P).phase
        = 0 + P.phase + 2 * (((Pi.single j 1 ⬝ᵥ P.x).val : ZMod 4)) := rfl
    have hmp2 : (P.conjHadamard j * conjH_Xhat j).phase
        = (P.phase + 2 * (((P.x j * P.z j).val : ZMod 4))) + 0
          + 2 * (((Function.update P.z j (P.x j) ⬝ᵥ Pi.single j 1).val :
            ZMod 4)) := rfl
    have hbit : ∀ k : ZMod 4, ∀ a b : ZMod 2, a ≠ b →
        k + 2 * ((a.val : ZMod 4))
          = k + 2 * (((a * b).val : ZMod 4)) + 2 * ((a.val : ZMod 4)) := by
      decide
    rw [hmp1, hmp2, conjH_dot_single, conjH_dot_update_single]
    simp only [add_zero, zero_add]
    exact hbit _ _ _ h
  · have hmx1 : (conjH_Zhat j * P).x = 0 + P.x := rfl
    have hmx2 : (P.conjHadamard j * conjH_Xhat j).x
        = Function.update P.x j (P.z j) + Pi.single j 1 := rfl
    have hbit : ∀ a b : ZMod 2, a ≠ b → a = b + 1 := by decide
    rw [hmx1, hmx2]
    funext i
    by_cases hit : i = j
    · subst hit
      simp only [Pi.add_apply, Pi.zero_apply, zero_add, Function.update_self,
        Pi.single_eq_same]
      exact hbit _ _ h
    · simp only [Pi.add_apply, Pi.zero_apply, zero_add,
        Function.update_of_ne hit, Pi.single_eq_of_ne hit, add_zero]
  · have hmz1 : (conjH_Zhat j * P).z = Pi.single j 1 + P.z := rfl
    have hmz2 : (P.conjHadamard j * conjH_Xhat j).z
        = Function.update P.z j (P.x j) + 0 := rfl
    have hbit : ∀ a b : ZMod 2, a ≠ b → 1 + b = a := by decide
    rw [hmz1, hmz2]
    funext i
    by_cases hit : i = j
    · subst hit
      simp only [Pi.add_apply, Pi.single_eq_same, Function.update_self,
        Pi.zero_apply, add_zero]
      exact hbit _ _ h
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hit,
        Function.update_of_ne hit, Pi.zero_apply, zero_add, add_zero]

/-- **Conjugation rule for `H`.** For every qubit `j` and `P : PauliGroup n`,
`toMatrix (conjHadamard j P) = H_j (toMatrix P) H_j*` with `H_j = Clifford.hadamardAt j`. -/
theorem toMatrix_conjHadamard {n : ℕ} (j : Fin n) (P : PauliGroup n) :
    (P.conjHadamard j).toMatrix =
      Clifford.hadamardAt j * P.toMatrix * (Clifford.hadamardAt j)ᴴ := by
  have hX : (conjH_Xhat j).toMatrix = CSS.pauli (Pi.single j 1) 0 :=
    conjH_toMatrix_Xhat j
  have hZ : (conjH_Zhat j).toMatrix = CSS.pauli 0 (Pi.single j 1) :=
    conjH_toMatrix_Zhat j
  have hinter : Clifford.hadamardAt j * P.toMatrix
      = (P.conjHadamard j).toMatrix * Clifford.hadamardAt j := by
    rw [conjH_hadamard_eq j, smul_mul_assoc, add_mul, mul_smul_comm, mul_add]
    have hadd : CSS.pauli (Pi.single j 1) 0 * P.toMatrix +
          CSS.pauli 0 (Pi.single j 1) * P.toMatrix
        = (P.conjHadamard j).toMatrix * CSS.pauli (Pi.single j 1) 0 +
          (P.conjHadamard j).toMatrix * CSS.pauli 0 (Pi.single j 1) := by
      rw [← hX, ← hZ, ← toMatrix_mul, ← toMatrix_mul, ← toMatrix_mul,
        ← toMatrix_mul]
      by_cases heq : P.x j = P.z j
      · rw [conjH_X_eq j P heq, conjH_Z_eq j P heq]
      · rw [conjH_X_ne j P heq, conjH_Z_ne j P heq]
        exact add_comm _ _
    rw [hadd]
  have hU : Clifford.hadamardAt j * (Clifford.hadamardAt j)ᴴ = 1 := by
    have hmem := Clifford.hadamardAt_mem_unitaryGroup j
    rw [Matrix.mem_unitaryGroup_iff] at hmem
    rwa [Matrix.star_eq_conjTranspose] at hmem
  calc (P.conjHadamard j).toMatrix
      = (P.conjHadamard j).toMatrix * 1 := by rw [mul_one]
    _ = (P.conjHadamard j).toMatrix *
        (Clifford.hadamardAt j * (Clifford.hadamardAt j)ᴴ) := by rw [hU]
    _ = ((P.conjHadamard j).toMatrix * Clifford.hadamardAt j) *
        (Clifford.hadamardAt j)ᴴ := by rw [mul_assoc]
    _ = Clifford.hadamardAt j * P.toMatrix * (Clifford.hadamardAt j)ᴴ := by
        rw [hinter]

private theorem conjRules_I_pow_mod (m : ℕ) :
    Complex.I ^ (m % 4) = Complex.I ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m 4]
  rw [pow_add]
  have h4 : (Complex.I : ℂ) ^ (4 * (m / 4)) = 1 := by
    rw [pow_mul]
    have hI : (Complex.I : ℂ) ^ 4 = 1 := by
      have h2 : (Complex.I : ℂ) ^ 2 = -1 := by
        rw [pow_two]
        exact Complex.I_mul_I
      calc Complex.I ^ 4 = Complex.I ^ 2 * Complex.I ^ 2 := by ring
        _ = (-1) * (-1) := by rw [h2]
        _ = 1 := by norm_num
    rw [hI, one_pow]
  rw [h4, one_mul]

private theorem conjRules_I_pow_val_add (a b : ZMod 4) :
    Complex.I ^ (a + b).val = Complex.I ^ a.val * Complex.I ^ b.val := by
  rw [ZMod.val_add, conjRules_I_pow_mod, pow_add]

private theorem conjRules_toMatrix_entry {n : ℕ} (P : PauliGroup n)
    (u v : Fin n → ZMod 2) :
    P.toMatrix u v
      = Complex.I ^ P.phase.val *
        (if u = v + P.x then CSS.sign (P.z ⬝ᵥ v) else 0) := by
  simp only [PauliGroup.toMatrix, CSS.pauli, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul]

private theorem conjS_dot_update {n : ℕ} (j : Fin n) (z : Fin n → ZMod 2)
    (a : ZMod 2) (v : Fin n → ZMod 2) :
    Function.update z j (z j + a) ⬝ᵥ v = z ⬝ᵥ v + a * v j := by
  have hup : Function.update z j (z j + a) = z + Pi.single j a := by
    funext i
    by_cases hi : i = j
    · subst hi
      rw [Function.update_self, Pi.add_apply, Pi.single_eq_same]
    · rw [Function.update_of_ne hi, Pi.add_apply, Pi.single_eq_of_ne hi,
        add_zero]
  have hsingle : (Pi.single j a) ⬝ᵥ v = a * v j := by
    unfold dotProduct
    rw [Fintype.sum_eq_single j
      (fun x hx => by rw [Pi.single_eq_of_ne hx, zero_mul])]
    rw [Pi.single_eq_same]
  rw [hup, add_dotProduct, hsingle]

/-- **Conjugation rule for `S`.** For every qubit `j` and `P : PauliGroup n`,
`toMatrix (conjPhase j P) = S_j (toMatrix P) S_j*` with `S_j = Clifford.phaseAt j`. -/
theorem toMatrix_conjPhase {n : ℕ} (j : Fin n) (P : PauliGroup n) :
    (P.conjPhase j).toMatrix = Clifford.phaseAt j * P.toMatrix * (Clifford.phaseAt j)ᴴ := by
  have hSH : (Clifford.phaseAt j)ᴴ
      = Matrix.diagonal (star fun w => Complex.I ^ (w j).val) := by
    unfold Clifford.phaseAt
    rw [Matrix.diagonal_conjTranspose]
  have hph : (P.conjPhase j).phase = P.phase + ((P.x j).val : ZMod 4) := rfl
  have hxx : (P.conjPhase j).x = P.x := rfl
  have hzz : (P.conjPhase j).z = Function.update P.z j (P.z j + P.x j) := rfl
  ext u v
  rw [hSH]
  simp only [Clifford.phaseAt, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Pi.star_apply, conjRules_toMatrix_entry, hph, hxx, hzz]
  by_cases huv : u = v + P.x
  · subst huv
    simp only [ite_true]
    rw [Pi.add_apply, conjS_dot_update, CSS.sign_add, conjRules_I_pow_val_add]
    have hx4 : (P.x j).val < 4 :=
      lt_of_lt_of_le (ZMod.val_lt _) (by norm_num)
    rw [ZMod.val_natCast_of_lt hx4]
    have h1 : (1 : ZMod 2).val = 1 := by decide
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    have hstarI : star (Complex.I) = -Complex.I := Complex.conj_I
    have h2 : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
    rcases h2 (P.x j) with hx0 | hx0 <;> rcases h2 (v j) with hv0 | hv0
    · rw [hx0, hv0]
      simp only [ZMod.val_zero, mul_zero, CSS.sign_zero, add_zero, pow_zero,
        star_one]
      ring
    · rw [hx0, hv0]
      simp only [ZMod.val_zero, h1, zero_mul, CSS.sign_zero, add_zero, pow_zero,
        pow_one, hstarI]
      have hI : Complex.I * (-Complex.I) = 1 := by
        rw [mul_neg, Complex.I_mul_I, neg_neg]
      linear_combination -(Complex.I ^ P.phase.val * CSS.sign (P.z ⬝ᵥ v)) * hI
    · rw [hx0, hv0]
      simp only [h1, mul_zero, CSS.sign_zero, zero_add, pow_one, ZMod.val_zero,
        pow_zero, star_one]
      ring
    · rw [hx0, hv0]
      simp only [h1, h11, mul_one, CSS.sign_one, ZMod.val_zero, pow_zero,
        pow_one, hstarI]
      ring
  · simp [huv]

private theorem conjCNOT_involutive {n : ℕ} {c t : Fin n} (hct : c ≠ t)
    (w s : Fin n → ZMod 2) (hs : s = Function.update w t (w t + w c)) :
    Function.update s t (s t + s c) = w := by
  subst hs
  funext i
  by_cases hit : i = t
  · subst hit
    have hbit : ∀ a b : ZMod 2, (a + b) + b = a := by decide
    simp only [Function.update_self, Function.update_of_ne hct]
    exact hbit _ _
  · simp only [Function.update_of_ne hit]

private theorem conjCNOT_cnotT_entry {n : ℕ} (c t : Fin n)
    (a b : Fin n → ZMod 2) :
    (Clifford.cnotAt c t)ᴴ a b =
      (if b = Function.update a t (a t + a c) then (1 : ℂ) else 0) := by
  simp only [Matrix.conjTranspose_apply, Clifford.cnotAt, Matrix.of_apply]
  by_cases h : b = Function.update a t (a t + a c)
  · simp only [h, ite_true, star_one]
  · simp only [h, ite_false, star_zero]

private theorem conjCNOT_cnot_mul {n : ℕ} {c t : Fin n} (hct : c ≠ t)
    (M : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
    (u y : Fin n → ZMod 2) :
    (Clifford.cnotAt c t * M) u y =
      M (Function.update u t (u t + u c)) y := by
  rw [Matrix.mul_apply]
  simp only [Clifford.cnotAt, Matrix.of_apply]
  have hinv : ∀ w : Fin n → ZMod 2,
      Function.update (Function.update w t (w t + w c)) t
        (Function.update w t (w t + w c) t +
          Function.update w t (w t + w c) c) = w :=
    fun w => conjCNOT_involutive hct w _ rfl
  have hside : ∀ w : Fin n → ZMod 2,
      w ≠ Function.update u t (u t + u c) →
      (if u = Function.update w t (w t + w c) then (1 : ℂ) else 0) * M w y =
        0 := by
    intro w hw
    have hne : u ≠ Function.update w t (w t + w c) := by
      intro h
      apply hw
      rw [h]
      exact (hinv w).symm
    simp [hne]
  rw [Fintype.sum_eq_single _ hside]
  simp only [hinv u, ite_true, one_mul]

private theorem conjCNOT_mul_cnotT {n : ℕ} {c t : Fin n} (hct : c ≠ t)
    (M : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
    (y v : Fin n → ZMod 2) :
    (M * (Clifford.cnotAt c t)ᴴ) y v =
      M y (Function.update v t (v t + v c)) := by
  rw [Matrix.mul_apply]
  simp only [conjCNOT_cnotT_entry]
  have hinv : ∀ w : Fin n → ZMod 2,
      Function.update (Function.update w t (w t + w c)) t
        (Function.update w t (w t + w c) t +
          Function.update w t (w t + w c) c) = w :=
    fun w => conjCNOT_involutive hct w _ rfl
  have hside : ∀ w : Fin n → ZMod 2,
      w ≠ Function.update v t (v t + v c) →
      M y w * (if v = Function.update w t (w t + w c) then (1 : ℂ) else 0) =
        0 := by
    intro w hw
    have hne : v ≠ Function.update w t (w t + w c) := by
      intro h
      apply hw
      rw [h]
      exact (hinv w).symm
    simp [hne]
  rw [Fintype.sum_eq_single _ hside]
  simp only [hinv v, ite_true, mul_one]

private theorem conjCNOT_cond {n : ℕ} {c t : Fin n} (hct : c ≠ t)
    (x u v : Fin n → ZMod 2) :
    (Function.update u t (u t + u c) =
        Function.update v t (v t + v c) + x)
      ↔ (u = v + Function.update x t (x t + x c)) := by
  constructor
  · intro h
    have h_t : u t + u c = v t + v c + x t := by
      have hh := congrFun h t
      simp only [Function.update_self, Pi.add_apply] at hh
      exact hh
    have h_c : u c = v c + x c := by
      have hh := congrFun h c
      simp only [Function.update_of_ne hct, Pi.add_apply] at hh
      exact hh
    have hbit : ∀ ut uc vt vc xt xc : ZMod 2,
        ut + uc = vt + vc + xt → uc = vc + xc → ut = vt + (xt + xc) := by
      decide
    funext i
    by_cases hit : i = t
    · rw [hit]
      have hx_t : Function.update x t (x t + x c) t = x t + x c := by
        rw [Function.update_self]
      rw [Pi.add_apply, hx_t]
      exact hbit _ _ _ _ _ _ h_t h_c
    · have hh := congrFun h i
      simp only [Function.update_of_ne hit, Pi.add_apply] at hh
      have hx_i : Function.update x t (x t + x c) i = x i := by
        rw [Function.update_of_ne hit]
      rw [Pi.add_apply, hx_i]
      exact hh
  · intro h
    have h_t : u t = v t + (x t + x c) := by
      have hh := congrFun h t
      simp only [Pi.add_apply, Function.update_self] at hh
      exact hh
    have h_c : u c = v c + x c := by
      have hh := congrFun h c
      simp only [Pi.add_apply, Function.update_of_ne hct] at hh
      exact hh
    have hbit : ∀ ut uc vt vc xt xc : ZMod 2,
        ut = vt + (xt + xc) → uc = vc + xc → ut + uc = vt + vc + xt := by
      decide
    funext i
    by_cases hit : i = t
    · rw [hit]
      simp only [Function.update_self, Pi.add_apply]
      exact hbit _ _ _ _ _ _ h_t h_c
    · have hh := congrFun h i
      simp only [Pi.add_apply, Function.update_of_ne hit] at hh
      simp only [Function.update_of_ne hit, Pi.add_apply]
      exact hh

private theorem conjCNOT_dot {n : ℕ} {c t : Fin n}
    (z v : Fin n → ZMod 2) :
    z ⬝ᵥ Function.update v t (v t + v c) =
      Function.update z c (z c + z t) ⬝ᵥ v := by
  have hσ : Function.update v t (v t + v c) = v + Pi.single t (v c) := by
    funext i
    by_cases hit : i = t
    · subst hit
      rw [Function.update_self, Pi.add_apply, Pi.single_eq_same]
    · rw [Function.update_of_ne hit, Pi.add_apply, Pi.single_eq_of_ne hit,
        add_zero]
  have hz' : Function.update z c (z c + z t) = z + Pi.single c (z t) := by
    funext i
    by_cases hic : i = c
    · subst hic
      rw [Function.update_self, Pi.add_apply, Pi.single_eq_same]
    · rw [Function.update_of_ne hic, Pi.add_apply, Pi.single_eq_of_ne hic,
        add_zero]
  have hdot1 : z ⬝ᵥ Pi.single t (v c) = z t * v c := by
    unfold dotProduct
    rw [Fintype.sum_eq_single t
      (fun x hx => by rw [Pi.single_eq_of_ne hx, mul_zero])]
    rw [Pi.single_eq_same]
  have hdot2 : Pi.single c (z t) ⬝ᵥ v = z t * v c := by
    unfold dotProduct
    rw [Fintype.sum_eq_single c
      (fun x hx => by rw [Pi.single_eq_of_ne hx, zero_mul])]
    rw [Pi.single_eq_same]
  calc z ⬝ᵥ Function.update v t (v t + v c)
      = z ⬝ᵥ v + z t * v c := by rw [hσ, dotProduct_add, hdot1]
    _ = (z + Pi.single c (z t)) ⬝ᵥ v := by rw [add_dotProduct, hdot2]
    _ = Function.update z c (z c + z t) ⬝ᵥ v := by rw [hz']

/-- **Conjugation rule for CNOT.** For a control `c` and a target `t` with `c ≠ t` (`hct`) and
every `P : PauliGroup n`, `toMatrix (conjCnot c t P) = C (toMatrix P) C*` with
`C = Clifford.cnotAt c t`. -/
theorem toMatrix_conjCnot {n : ℕ} {c t : Fin n} (hct : c ≠ t) (P : PauliGroup n) :
    (P.conjCnot c t).toMatrix =
      Clifford.cnotAt c t * P.toMatrix * (Clifford.cnotAt c t)ᴴ := by
  have hph : (P.conjCnot c t).phase = P.phase := rfl
  have hxx : (P.conjCnot c t).x = Function.update P.x t (P.x t + P.x c) := rfl
  have hzz : (P.conjCnot c t).z = Function.update P.z c (P.z c + P.z t) := rfl
  ext u v
  rw [mul_assoc, conjCNOT_cnot_mul hct, conjCNOT_mul_cnotT hct,
    conjRules_toMatrix_entry, conjRules_toMatrix_entry, hph, hxx, hzz]
  by_cases hc : u = v + Function.update P.x t (P.x t + P.x c)
  · have hc' := (conjCNOT_cond hct _ _ _).mpr hc
    simp only [eq_true hc, eq_true hc', ite_true]
    rw [conjCNOT_dot]
  · have hc' : ¬ Function.update u t (u t + u c) =
        Function.update v t (v t + v c) + P.x :=
      fun h => hc ((conjCNOT_cond hct _ _ _).mp h)
    simp only [hc, hc', ite_false, mul_zero]

end PauliGroup

namespace StabilizerTableau

/-- **Updating a tableau.** The tableau whose row `j` is `f` applied to row `j` of `T`. -/
def map {n : ℕ} (f : PauliGroup n → PauliGroup n) (T : StabilizerTableau n) :
    StabilizerTableau n :=
  ⟨fun j => f (T.row j)⟩

/-- **Gates act on stabilizer states through their tableaux.** Let `U` be unitary (`hU`) and let
`f : PauliGroup n → PauliGroup n` satisfy `U * toMatrix P = toMatrix (f P) * U` for every `P`
(`hf`). Then for every tableau `T`, the joint `+1` eigenspace of the rows of `T.map f` is the
image under `U` of the joint `+1` eigenspace of the rows of `T`: if `v` is fixed by every row of
`T`, then `U v` is fixed by every row of `T.map f`, and every vector fixed by the rows of
`T.map f` arises this way. -/
theorem stateSpace_map {n : ℕ} {U : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) {f : PauliGroup n → PauliGroup n}
    (hf : ∀ P, U * P.toMatrix = (f P).toMatrix * U) (T : StabilizerTableau n) :
    (T.map f).stateSpace = T.stateSpace.map (Matrix.toLin' U) := by
  have hUU : U * Uᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hU
    rwa [Matrix.star_eq_conjTranspose] at h
  have hUU' : Uᴴ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hU
    rwa [Matrix.star_eq_conjTranspose] at h
  have hfm : ∀ P, P.toMatrix * Uᴴ = Uᴴ * (f P).toMatrix := by
    intro P
    have hB : (f P).toMatrix = U * P.toMatrix * Uᴴ := by
      have h2 := congrArg (fun M => M * Uᴴ) (hf P)
      have hR : (f P).toMatrix * U * Uᴴ = (f P).toMatrix := by
        rw [mul_assoc, hUU, mul_one]
      rw [hR] at h2
      exact h2.symm
    rw [hB, ← mul_assoc Uᴴ _ Uᴴ, ← mul_assoc Uᴴ U _, hUU', one_mul]
  ext w
  simp only [mem_stateSpace_iff, Submodule.mem_map, Matrix.toLin'_apply]
  have hmap : ∀ j, (T.map f).row j = f (T.row j) := fun j => rfl
  simp only [hmap]
  constructor
  · intro hLHS
    refine ⟨Uᴴ *ᵥ w, ?_, ?_⟩
    · intro j
      have h1 := hfm (T.row j)
      have h2 := congrArg (fun M => M *ᵥ w) h1
      simp only [← Matrix.mulVec_mulVec] at h2
      rw [hLHS j] at h2
      exact h2
    · rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  · rintro ⟨v, hv, huv⟩
    intro j
    have h := hf (T.row j)
    have h2 := congrArg (fun M => M *ᵥ v) h
    simp only [← Matrix.mulVec_mulVec] at h2
    rw [hv j, huv] at h2
    exact h2.symm

/-- **Tableau update for `H`.** For every qubit `j` and tableau `T`, the state space of
`T.map (PauliGroup.conjHadamard j)` is the image of `T.stateSpace` under
`Clifford.hadamardAt j`. -/
theorem stateSpace_map_conjHadamard {n : ℕ} (j : Fin n) (T : StabilizerTableau n) :
    (T.map (PauliGroup.conjHadamard j)).stateSpace =
      T.stateSpace.map (Matrix.toLin' (Clifford.hadamardAt j)) := by
  refine stateSpace_map (Clifford.hadamardAt_mem_unitaryGroup j) ?_ T
  intro P
  have hU' : (Clifford.hadamardAt j)ᴴ * Clifford.hadamardAt j = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp (Clifford.hadamardAt_mem_unitaryGroup j)
    rwa [Matrix.star_eq_conjTranspose] at h
  have hC : ((PauliGroup.conjHadamard j) P).toMatrix =
      Clifford.hadamardAt j * P.toMatrix * (Clifford.hadamardAt j)ᴴ :=
    PauliGroup.toMatrix_conjHadamard j P
  simp only [hC, mul_assoc, hU', mul_one]

/-- **Tableau update for `S`.** For every qubit `j` and tableau `T`, the state space of
`T.map (PauliGroup.conjPhase j)` is the image of `T.stateSpace` under `Clifford.phaseAt j`. -/
theorem stateSpace_map_conjPhase {n : ℕ} (j : Fin n) (T : StabilizerTableau n) :
    (T.map (PauliGroup.conjPhase j)).stateSpace =
      T.stateSpace.map (Matrix.toLin' (Clifford.phaseAt j)) := by
  refine stateSpace_map (Clifford.phaseAt_mem_unitaryGroup j) ?_ T
  intro P
  have hU' : (Clifford.phaseAt j)ᴴ * Clifford.phaseAt j = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp (Clifford.phaseAt_mem_unitaryGroup j)
    rwa [Matrix.star_eq_conjTranspose] at h
  have hC : ((PauliGroup.conjPhase j) P).toMatrix =
      Clifford.phaseAt j * P.toMatrix * (Clifford.phaseAt j)ᴴ :=
    PauliGroup.toMatrix_conjPhase j P
  simp only [hC, mul_assoc, hU', mul_one]

/-- **Tableau update for CNOT.** For a control `c` and a target `t` with `c ≠ t` (`hct`) and every
tableau `T`, the state space of `T.map (PauliGroup.conjCnot c t)` is the image of
`T.stateSpace` under `Clifford.cnotAt c t`. -/
theorem stateSpace_map_conjCnot {n : ℕ} {c t : Fin n} (hct : c ≠ t) (T : StabilizerTableau n) :
    (T.map (PauliGroup.conjCnot c t)).stateSpace =
      T.stateSpace.map (Matrix.toLin' (Clifford.cnotAt c t)) := by
  refine stateSpace_map (Clifford.cnotAt_mem_unitaryGroup hct) ?_ T
  intro P
  have hU' : (Clifford.cnotAt c t)ᴴ * Clifford.cnotAt c t = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp (Clifford.cnotAt_mem_unitaryGroup hct)
    rwa [Matrix.star_eq_conjTranspose] at h
  have hC : ((PauliGroup.conjCnot c t) P).toMatrix =
      Clifford.cnotAt c t * P.toMatrix * (Clifford.cnotAt c t)ᴴ :=
    PauliGroup.toMatrix_conjCnot hct P
  simp only [hC, mul_assoc, hU', mul_one]

end StabilizerTableau

end Cslib.CodingTheory

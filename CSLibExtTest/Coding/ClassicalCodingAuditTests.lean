/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ClassicalCodingAudit
public import CSLibExtTest.Coding.LinearCodeTests

/-!
# Tests for the index of classical codes and bounds

Each `example` restates a declaration listed in `CSLibExt/Coding/ClassicalCodingAudit.lean` with
the provider's own hypotheses, passed by name, so that a provider change that adds or renames a
hypothesis or instance, or changes a conclusion or definition, breaks this file; dropping an
instance does not. The last two examples apply both Plotkin bounds to concrete codes.
-/

namespace Cslib.CodingTheory.ClassicalCodingAuditTests

open Matrix

/-! ### Linear codes -/

example (F ι : Type*) [Field F] : LinearCode F ι = Submodule F (ι → F) := rfl

example {F ι κ : Type*} [Field F] [Fintype κ] (G : Matrix κ ι F) (c : ι → F) :
    c ∈ LinearCode.ofGenerator G ↔ ∃ m, LinearCode.encode G m = c :=
  LinearCode.mem_ofGenerator

example {F ι κ : Type*} [Field F] [Fintype κ] (G : Matrix κ ι F) (c : ι → F) :
    c ∈ LinearCode.ofGenerator G ↔ c ∈ Submodule.span F (Set.range G.row) :=
  LinearCode.mem_ofGenerator_iff_mem_span_rows

example {F ι ρ : Type*} [Field F] [Fintype ι] (H : Matrix ρ ι F) (y : ι → F) :
    LinearCode.syndrome H y = H *ᵥ y :=
  rfl

example {F ι ρ : Type*} [Field F] [Fintype ι] (H : Matrix ρ ι F) (c : ι → F) :
    c ∈ LinearCode.ofParityCheck H ↔ LinearCode.syndrome H c = 0 :=
  LinearCode.mem_ofParityCheck

example {F ι : Type*} [Field F] [Fintype ι] (C : LinearCode F ι) (x : ι → F) :
    x ∈ LinearCode.dual C ↔ ∀ c ∈ C, x ⬝ᵥ c = 0 :=
  LinearCode.mem_dual

example {F ι : Type*} [Field F] [Fintype ι] (C : LinearCode F ι) :
    LinearCode.dual (LinearCode.dual C) = C :=
  LinearCode.dual_dual (C := C)

example {F ι : Type*} [Field F] [Fintype ι] (C : LinearCode F ι) :
    Module.finrank F C + Module.finrank F (LinearCode.dual C) = Fintype.card ι :=
  LinearCode.finrank_add_finrank_dual (C := C)

example {F ι ρ : Type*} [Field F] [Fintype ι] [Fintype ρ] (H : Matrix ρ ι F) :
    LinearCode.dual (LinearCode.ofParityCheck H) = LinearCode.ofGenerator H :=
  LinearCode.dual_ofParityCheck (H := H)

example {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F] (C : LinearCode F ι) (d : ℕ∞) :
    d ≤ C.minDist ↔ ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → d ≤ hammingDist c₁ c₂ :=
  LinearCode.le_minDist_iff

example {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F] (C : LinearCode F ι) :
    C.minDist = C.minWeight :=
  LinearCode.minDist_eq_minWeight (C := C)

example {F ι ρ : Type*} [Field F] [Fintype ι] (H : Matrix ρ ι F)
    (table : (ρ → F) → ι → F) (y : ι → F) :
    LinearCode.syndromeDecode H table y = y - table (LinearCode.syndrome H y) :=
  rfl

example {F ι ρ : Type*} [Field F] [Fintype ι] [DecidableEq F] {H : Matrix ρ ι F} {t : ℕ}
    {table : (ρ → F) → ι → F} (hT : LinearCode.IsSyndromeTable H t table)
    (ht : (2 * t : ℕ∞) < (LinearCode.ofParityCheck H).minDist) {c e : ι → F}
    (hc : c ∈ LinearCode.ofParityCheck H) (he : hammingNorm e ≤ t) :
    LinearCode.syndromeDecode H table (c + e) = c :=
  LinearCode.syndromeDecode_add_of_hammingNorm_le (hT := hT) (ht := ht) (hc := hc) (he := he)

example {F : Type*} [Field F] [Finite F] [DecidableEq F] {n d : ℕ} {C : LinearCode F (Fin n)}
    (hdn : d ≤ n) (hd : (d : ℕ∞) ≤ C.minDist) : Module.finrank F C + d ≤ n + 1 :=
  LinearCode.finrank_add_le_of_le_minDist (hdn := hdn) (hd := hd)

example {F : Type*} [Field F] [Finite F] [DecidableEq F] {n : ℕ} {C : LinearCode F (Fin n)}
    (hC : C ≠ ⊥) : C.minDist ≤ (n - Module.finrank F C + 1 : ℕ) :=
  LinearCode.minDist_le_of_ne_bot (hC := hC)

example {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n t : ℕ} {C : LinearCode F (Fin n)}
    (ht : (2 * t : ℕ∞) < C.minDist) :
    Fintype.card F ^ Module.finrank F C *
        ∑ i ∈ Finset.range (t + 1), n.choose i * (Fintype.card F - 1) ^ i ≤
      Fintype.card F ^ n :=
  LinearCode.pow_finrank_mul_sum_le_of_lt_minDist (ht := ht)

/-! ### Bounds on the size of a code -/

example {α : Type*} [Fintype α] [DecidableEq α] {n t : ℕ} (C : Finset (Fin n → α))
    (hα : 2 ≤ Fintype.card α)
    (hDist : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → 2 * t + 1 ≤ hammingDist c₁ c₂) :
    C.card * (∑ i ∈ Finset.range (t + 1), n.choose i * (Fintype.card α - 1) ^ i) ≤
      Fintype.card α ^ n :=
  MathlibExt.Combinatorics.Coding.HammingSpherePacking.hamming_sphere_packing_bound (C := C)
    (hα := hα) (hDist := hDist)

example {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {n d : ℕ}
    (C : Finset (Fin n → α)) (hd1 : 1 ≤ d) (hd2 : d ≤ n)
    (hDist : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → d ≤ hammingDist c₁ c₂) :
    C.card ≤ Fintype.card α ^ (n - d + 1) :=
  MathlibExt.Combinatorics.Coding.SingletonBound.singleton_bound (C := C) (hd1 := hd1)
    (hd2 := hd2) (hDist := hDist)

example {n d : ℕ} (hd : n < 2 * d) (C : Finset (Fin n → Fin 2))
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) :
    (C.card : ℝ) ≤ 2 * d / (2 * d - n) :=
  MathlibExt.Combinatorics.Coding.Plotkin.plotkin_bound (hd := hd) (C := C) (hC := hC)

example {α : Type*} [Fintype α] [DecidableEq α] {n d : ℕ} (C : Finset (Fin n → α))
    (hdist : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → d ≤ hammingDist c₁ c₂)
    (hd : (Fintype.card α - 1) * n < Fintype.card α * d) :
    C.card * (Fintype.card α * d - (Fintype.card α - 1) * n) ≤ Fintype.card α * d :=
  MathlibExt.Combinatorics.Coding.PlotkinBound.card_mul_le (C := C) (hdist := hdist) (hd := hd)

/-! ### Reed-Solomon codes -/

open Polynomial in
example {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (p : F[X]) (i : Fin n) :
    ReedSolomon.encode α p i = p.eval (α i) :=
  rfl

open Polynomial in
example {F : Type*} [Field F] {n k : ℕ} (α : Fin n → F) (c : Fin n → F) :
    c ∈ ReedSolomon.code α k ↔ ∃ p : F[X], p.degree < k ∧ ReedSolomon.encode α p = c :=
  ReedSolomon.mem_code

example {F : Type*} [Field F] {n k : ℕ} {α : Fin n → F} (hα : Function.Injective α)
    (hkn : k ≤ n) : Module.finrank F (ReedSolomon.code α k) = k :=
  ReedSolomon.finrank_code (hα := hα) (hkn := hkn)

example {F : Type*} [Field F] [DecidableEq F] {n k : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (ReedSolomon.code α k).minDist = (n - k + 1 : ℕ) :=
  ReedSolomon.minDist_code (hα := hα) (hk := hk) (hkn := hkn)

example {F : Type*} [Field F] [DecidableEq F] [Finite F] {n k : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (ReedSolomon.code α k).minDist = (n - Module.finrank F (ReedSolomon.code α k) + 1 : ℕ) :=
  ReedSolomon.minDist_code_eq_singleton (hα := hα) (hk := hk) (hkn := hkn)

open Polynomial in
example {F : Type*} [Field F] [DecidableEq F] {n k : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) (hkn : k ≤ n) (S : ReedSolomon.KeySolver α k ((n - k) / 2))
    {p : F[X]} (hp : p.degree < k) {err : Fin n → F} (herr : hammingNorm err ≤ (n - k) / 2) :
    ReedSolomon.decode S (ReedSolomon.encode α p + err) = some p :=
  ReedSolomon.decode_encode_add (hα := hα) (hkn := hkn) (S := S) (hp := hp) (herr := herr)

/-! ### Hadamard and Hamming (7,4) codes -/

example (m : ℕ) (i : Fin m) (r : Fin m → ZMod 2) :
    Hadamard.generator m i r = r i :=
  rfl

example (m : ℕ) : Hadamard.code m = LinearCode.ofGenerator (Hadamard.generator m) := rfl

example (m : ℕ) : Module.finrank (ZMod 2) (Hadamard.code m) = m := Hadamard.finrank_code m

example {m : ℕ} (hm : 1 ≤ m) : (Hadamard.code m).minDist = (2 ^ (m - 1) : ℕ) :=
  Hadamard.minDist_code (hm := hm)

example : (Hadamard.code 0).minDist = ⊤ := Hadamard.minDist_code_zero

example (i : Fin 3) (j : Fin 7) :
    Hamming74.H i j = if (j.val + 1).testBit i then 1 else 0 :=
  Hamming74.H_apply i j

example : Hamming74.code = LinearCode.ofParityCheck Hamming74.H := rfl

example : Module.finrank (ZMod 2) Hamming74.code = 4 := Hamming74.finrank_code

example : (Hamming74.code).minDist = 3 := Hamming74.minDist_code

example {c e : Fin 7 → ZMod 2} (hc : c ∈ Hamming74.code) (he : hammingNorm e ≤ 1) :
    Hamming74.decode (c + e) = c :=
  Hamming74.decode_add (hc := hc) (he := he)

example (m : Fin 4 → ZMod 2) (i : Fin 7) :
    Hamming74.decode (Hamming74.encode m + Pi.single i 1) = Hamming74.encode m :=
  Hamming74.decode_encode_add_single (m := m) (i := i)

example :
    Fintype.card (ZMod 2) ^ Module.finrank (ZMod 2) Hamming74.code *
        ∑ i ∈ Finset.range (1 + 1), (7 : ℕ).choose i * (Fintype.card (ZMod 2) - 1) ^ i =
      Fintype.card (ZMod 2) ^ 7 :=
  Hamming74.pow_finrank_mul_sum_eq

/-! ### Cyclic redundancy checks -/

open Polynomial in
example {F : Type*} [Field F] (e : F[X]) (L : ℕ) :
    CRC.IsBurstLE e L ↔ ∃ i : ℕ, ∃ b : F[X], e = X ^ i * b ∧ b.coeff 0 ≠ 0 ∧ b.natDegree < L :=
  Iff.rfl

open Polynomial in
example {F : Type*} [Field F] (g m : F[X]) :
    CRC.encode g m = m * X ^ g.natDegree - m * X ^ g.natDegree % g :=
  rfl

open Polynomial in
example {F : Type*} [Field F] (g m : F[X]) : g ∣ CRC.encode g m := CRC.dvd_encode g m

open Polynomial in
example {F : Type*} [Field F] {g e : F[X]} (hX : ¬X ∣ g) {L : ℕ} (he : CRC.IsBurstLE e L)
    (hL : L ≤ g.natDegree) : ¬g ∣ e :=
  CRC.not_dvd_of_isBurstLE (hX := hX) (he := he) (hL := hL)

open Polynomial in
example {F : Type*} [Field F] {g : F[X]} (hg : 2 ≤ g.support.card) (hX : ¬X ∣ g) (m : F[X]) :
    (∀ a : F, a ≠ 0 → ∀ i, ¬g ∣ CRC.encode g m + C a * X ^ i) ∧
      ∀ e, CRC.IsBurstLE e g.natDegree → ¬g ∣ CRC.encode g m + e :=
  CRC.detects (hg := hg) (hX := hX) (m := m)

/-! ### Both Plotkin bounds on concrete codes -/

open LinearCode in
/-- The `q`-ary Plotkin bound applies to a linear code through its codewords: the binary
repetition code of length 3 (`LinearCodeTests.H`, minimum distance 3) has `(q - 1) n = 3 < 6 =
q d`, so `2 ^ dim * 3 ≤ 6`: its dimension is at most 1. -/
example :
    Fintype.card (ZMod 2) ^ Module.finrank (ZMod 2) (ofParityCheck LinearCodeTests.H) *
        (Fintype.card (ZMod 2) * 3 - (Fintype.card (ZMod 2) - 1) * 3) ≤
      Fintype.card (ZMod 2) * 3 := by
  classical
  have h := MathlibExt.Combinatorics.Coding.PlotkinBound.card_mul_le
    (Finset.univ.filter (· ∈ ofParityCheck LinearCodeTests.H)) (d := 3)
    (fun c₁ h₁ c₂ h₂ hne ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      have h3 := minDist_le h₁ h₂ hne
      rw [LinearCodeTests.minDist_H] at h3
      exact_mod_cast h3)
    (by decide)
  rwa [card_filter_mem] at h

/-- The binary Plotkin bound is attained by the binary repetition code of length 3: `n = d = 3`,
two codewords, and `2 d / (2 d - n) = 2`. -/
example : (({fun _ ↦ 0, fun _ ↦ 1} : Finset (Fin 3 → Fin 2)).card : ℝ) ≤
    2 * ((3 : ℕ) : ℝ) / (2 * ((3 : ℕ) : ℝ) - ((3 : ℕ) : ℝ)) :=
  MathlibExt.Combinatorics.Coding.Plotkin.plotkin_bound (n := 3) (d := 3) (by norm_num) _
    (by decide)

end Cslib.CodingTheory.ClassicalCodingAuditTests

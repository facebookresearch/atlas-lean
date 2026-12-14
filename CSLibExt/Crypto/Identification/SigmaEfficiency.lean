/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.MultiTape.RandomTape
public import CSLibExt.Crypto.Framework.Asymptotic
public import CSLibExt.Crypto.Framework.Averaging
public import CSLibExt.Crypto.Framework.TwoStageAdvantage
public import CSLibExt.Crypto.Identification.Sigma
public import CSLibExt.Crypto.SymmetricKey.PRG
public import MathlibExt.Computability.Complexity

/-!
# Efficient and computational notions for Sigma protocols

`UniqueResponses` and `StrongSpecialSound` strengthen the acceptance and extraction conditions of
a single `SigmaProtocol`. The efficiency notions concern a family `P n` of Sigma protocols indexed
by the security parameter `n`, whose statements, witnesses, commitments, challenges and responses
have bit-string encodings (`MetaMathlibExt.BitstringEncoding`); a single protocol is a constant
family. Every machine reads the security parameter in unary (`unary`).

* `EfficientSpecialSound P`: one polynomial-time function on encodings (`IsPolyTime`) extracts a
  witness from any two accepting conversations with the same commitment and different
  challenges.
* `EfficientSpecialHVZK P δ`: one probabilistic polynomial-time random-tape machine
  (`Cslib.Turing.RandomTapeTM.IsPPT`), given the statement and a challenge, outputs a word whose
  distribution is within statistical distance `δ n` of the encoded honest conversation with that
  challenge; `δ = 0` is the exact case.
* `ComputationalSpecialHVZK P R Admissible`: such a machine whose output is indistinguishable from
  the honest conversation by every admissible family of distinguishers, for every sequence of
  statements, witnesses and challenges, a pair outside the relation contributing no advantage. As
  in `Cslib.Crypto.Framework.AsymptoticallySecure`, the class `Admissible` of distinguisher
  families is a parameter.
* `EfficientSpecialHVZK.computationalSpecialHVZK`: a negligible statistical error gives
  computational special HVZK for every class of distinguishers, since no distinguisher's
  advantage exceeds the statistical distance (`advantage_sampleGame_le`).
* `EfficientSpecialSound.specialSound` and `EfficientSpecialHVZK.specialHVZK`: the efficient
  notions give `SpecialSound` and, with error `0`, `SpecialHVZK` for each protocol of the family.

## References

* [R. Cramer, I. Damgård and B. Schoenmakers, *Proofs of Partial Knowledge and Simplified Design
  of Witness Hiding Protocols* (§2)][cramer1994proofs]
* [M. Fischlin, *Communication-Efficient Non-Interactive Proofs of Knowledge with Online
  Extractors* (Definition 1)][fischlin2005communication]
* [Y. Kondi and a. shelat, *Improved Straight-Line Extraction in the Random Oracle Model With
  Applications to Signature Aggregation* (§6.2 and Definition 3)][kondi2022improved]
-/

@[expose] public section

namespace Cslib.Crypto.Identification.SigmaProtocol

open Cslib.Crypto.Framework Cslib.Turing MetaMathlibExt MetaMathlibExt.BitstringEncoding
  MetaMathlibExt.ComplexityTheory

section Single

variable {X W K Cm Ch Z : Type*} (P : SigmaProtocol X W K Cm Ch Z)

/-- **Unique responses.** Two accepting conversations `(t, c, z)` and `(t, c, z')` for the same
statement, commitment and challenge have the same response, `z = z'`.

Source: [M. Fischlin, *Communication-Efficient Non-Interactive Proofs of Knowledge with Online
Extractors* (§2 and Definition 1, p. 6)][fischlin2005communication]. Definition 1 asks only that
no probabilistic polynomial-time algorithm find two different accepting responses except with
negligible probability (quasi-unique responses); §2 notes that this holds when the response is
uniquely determined by the statement, the commitment and the challenge, which is the condition
here. -/
def UniqueResponses : Prop :=
  ∀ x a e z z', P.verify x a e z = true → P.verify x a e z' = true → z = z'

/-- **Strong special soundness** with extractor `ext`: from two accepting conversations
`(t, c, z)` and `(t, c', z')` for `x` with the same commitment and `(c, z) ≠ (c', z')`,
`ext x t c z c' z'` is a witness for `x`. Equal challenges are allowed, unlike in `SpecialSound`.

Source: [Y. Kondi and a. shelat, *Improved Straight-Line Extraction in the Random Oracle Model
With Applications to Signature Aggregation* (§6.2, p. 27, and Appendix A, Definition 3,
p. 31)][kondi2022improved], whose condition `T ≠ T'` on the two conversations is
`(c, z) ≠ (c', z')` for a shared commitment. -/
def StrongSpecialSound (ext : X → Cm → Ch → Z → Ch → Z → W) : Prop :=
  ∀ x a e z e' z', (e, z) ≠ (e', z') → P.verify x a e z = true → P.verify x a e' z' = true →
    P.Rel x (ext x a e z e' z')

end Single

-- The security parameter `n` in unary.
@[nolint docBlame]
def unary (n : ℕ) : List Bool := List.replicate n true

-- The game in which a distinguisher reads one sample of `μ` with its own coins.
@[nolint docBlame]
noncomputable def sampleGame {Y R : Type*} (D : PRG.Distinguisher Y R) (μ : PMF Y) : PMF Bool :=
  μ.bind fun y => D.coins.map (D.guess y)

theorem advantage_sampleGame_le {Y R : Type*} (D : PRG.Distinguisher Y R) (μ ν : PMF Y) {δ : ℝ}
    (h : ∀ f : Y → Bool, advantage (μ.map f) (ν.map f) ≤ δ) :
    advantage (sampleGame D μ) (sampleGame D ν) ≤ δ := by
  have hswap : ∀ ρ : PMF Y, sampleGame D ρ = D.coins.bind fun r => ρ.map fun y => D.guess y r := by
    intro ρ
    simp only [sampleGame, PMF.map, PMF.bind_comm ρ D.coins]
    simp [Function.comp_def]
  have hsum : Summable fun r => (D.coins r).toReal :=
    ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
  rw [hswap μ, hswap ν]
  refine (advantage_bind_le D.coins _ _).1.trans ?_
  calc ∑' r, (D.coins r).toReal *
        advantage (μ.map fun y => D.guess y r) (ν.map fun y => D.guess y r)
      ≤ ∑' r, (D.coins r).toReal * δ :=
        Summable.tsum_le_tsum (fun r => mul_le_mul_of_nonneg_left (h _) ENNReal.toReal_nonneg)
          (hsum.of_nonneg_of_le (fun r => mul_nonneg ENNReal.toReal_nonneg (advantage_nonneg _ _))
            fun r => mul_le_of_le_one_right ENNReal.toReal_nonneg (advantage_le_one _ _))
          (hsum.mul_right δ)
    _ = δ := by
        rw [tsum_mul_right, ← ENNReal.tsum_toReal_eq (PMF.apply_ne_top D.coins), PMF.tsum_coe,
          ENNReal.toReal_one, one_mul]

theorem negligibleAdv_max_zero {δ : ℕ → ℝ} (hδ : NegligibleAdv δ) :
    NegligibleAdv fun n => max (δ n) 0 := by
  obtain ⟨e, he, hle⟩ := hδ
  refine ⟨fun n => max (e n) 0, fun c => ?_, fun n => ?_⟩
  · obtain ⟨N, hN⟩ := he c
    refine ⟨max N 1, fun n hn => max_le (hN n (le_trans (le_max_left _ _) hn)) ?_⟩
    have : (0 : ℚ) < n := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hn)
    positivity
  · push_cast
    exact max_le_max (hle n) le_rfl

section Family

variable {X W K Cm Ch Z : ℕ → Type} [∀ n, BitstringEncoding (X n)]
  [∀ n, BitstringEncoding (Cm n)] [∀ n, BitstringEncoding (Ch n)]
  [∀ n, BitstringEncoding (Z n)]
  (P : (n : ℕ) → SigmaProtocol (X n) (W n) (K n) (Cm n) (Ch n) (Z n))

/-- **Efficient special soundness** of a family `P n` of Sigma protocols with bit-string
encodings: there is one deterministic polynomial-time function `f` on words (`IsPolyTime`) such
that for every security parameter `n` and any two accepting conversations `(t, c, z)` and
`(t, c', z')` for a statement `x` of `P n` with the same commitment and `c ≠ c'`, `f` applied to
the encoding of `n` in unary followed by `x`, `t`, `c`, `z`, `c'` and `z'` decodes to a witness
for `x`.

Source: [R. Cramer, I. Damgård and B. Schoenmakers, *Proofs of Partial Knowledge and Simplified
Design of Witness Hiding Protocols* (§2)][cramer1994proofs], where a witness "can be computed in
polynomial time" from the two conversations, the length of the statement being the parameter;
[M. Fischlin, *Communication-Efficient Non-Interactive Proofs of Knowledge with Online
Extractors* (Definition 1, p. 7, special soundness)][fischlin2005communication] allows a
probabilistic polynomial-time extractor, but it must succeed on every outcome of its coins, so
fixing them gives a deterministic one; he requires extraction only for statements with a witness.
The encoding of the input and the unary security parameter are derived here. -/
def EfficientSpecialSound [∀ n, BitstringEncoding (W n)] : Prop :=
  ∃ f : List Bool → List Bool, IsPolyTime f ∧
    ∀ n x a e z e' z', e ≠ e' → (P n).verify x a e z = true → (P n).verify x a e' z' = true →
      ∃ w, bitDecode (f (bitEncode (unary n, x, a, e, z, e', z'))) = some w ∧ (P n).Rel x w

/-- **Efficient special soundness gives special soundness.** If a family of Sigma protocols with
bit-string encodings has efficient special soundness and its witness types are inhabited, then
each protocol of the family is specially sound (`SpecialSound`), with the extractor that decodes
the output of the polynomial-time function and returns a fixed witness when decoding fails.

Source: derived here. -/
theorem EfficientSpecialSound.specialSound [∀ n, BitstringEncoding (W n)]
    [∀ n, Inhabited (W n)] (h : EfficientSpecialSound P) (n : ℕ) :
    ∃ ext, (P n).SpecialSound ext := by
  obtain ⟨f, -, hf⟩ := h
  refine ⟨fun x a e z e' z' => (bitDecode (f (bitEncode (unary n, x, a, e, z, e', z')))).getD
    default, fun x a e z e' z' he h₁ h₂ => ?_⟩
  obtain ⟨w, hw, hR⟩ := hf n x a e z e' z' he h₁ h₂
  simpa [hw] using hR

variable [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]

/-- **Efficient special honest-verifier zero knowledge with statistical error `δ`** of a family
`P n` of Sigma protocols with bit-string encodings: there is one probabilistic polynomial-time
random-tape machine `M` (`Cslib.Turing.RandomTapeTM.IsPPT`) such that for every security parameter
`n`, every statement–witness pair `(x, w)` of `P n` in the relation and every challenge `c`, the
output of `M` on the encoding of `n` in unary, `x` and `c` is within statistical distance `δ n` of
the encoded honest conversation with challenge `c` (`challengeTranscript`): no test `D` on words
distinguishes the two with advantage more than `δ n`. With `δ = 0` the two distributions are
equal.

Source: [R. Cramer, I. Damgård and B. Schoenmakers, *Proofs of Partial Knowledge and Simplified
Design of Witness Hiding Protocols* (§2)][cramer1994proofs], where a procedure takes any challenge
`c` and produces a conversation indistinguishable from the honest conversations with challenge
`c`, perfect indistinguishability being assumed "for simplicity";
[M. Fischlin, *Communication-Efficient Non-Interactive Proofs of Knowledge with Online
Extractors* (Definition 1, p. 7, special zero-knowledge)][fischlin2005communication] has a
probabilistic polynomial-time simulator. The statistical error `δ` and the encodings are derived
here. -/
def EfficientSpecialHVZK (δ : ℕ → ℝ) : Prop :=
  ∃ (k s : ℕ) (M : RandomTapeTM k s) (h : M.IsPPT), ∀ n x w, (P n).Rel x w →
    ∀ e (D : List Bool → Bool),
      advantage ((((P n).challengeTranscript x w e).map bitEncode).map D)
        ((M.outputLaw h (bitEncode (unary n, x, e))).map D) ≤ δ n

open scoped Classical in
/-- **Computational special honest-verifier zero knowledge relative to `Admissible`** of a family
`P n` of Sigma protocols with bit-string encodings: there is one probabilistic polynomial-time
random-tape machine `M` such that for all sequences of statements `x n`, witnesses `w n` and
challenges `c n`, every admissible family of distinguishers `D n` on words has negligible
advantage, where the advantage at `n` is that between the encoded honest conversation of `P n`
with challenge `c n` and the output of `M` on the encoding of `n` in unary, `x n` and `c n` when
`(x n, w n)` is in the relation of `P n`, and `0` when it is not. The class `Admissible` of
distinguisher families is a parameter, as in `AsymptoticallySecure`; the source's notion is the
instance in which it is the class of probabilistic polynomial-time distinguishers.

Source: [M. Fischlin, *Communication-Efficient Non-Interactive Proofs of Knowledge with Online
Extractors* (Definition 1, p. 7, special zero-knowledge)][fischlin2005communication], whose
probabilistic polynomial-time distinguisher `D = (D₀, D₁)` itself chooses the statement, the
witness and the challenge, the honest side being `⊥` when the pair is not in the relation;
here they are fixed sequences, a pair outside the relation contributes no advantage, and a
distinguisher family depends on `n`. -/
def ComputationalSpecialHVZK (R : ℕ → Type*)
    (Admissible : ((n : ℕ) → PRG.Distinguisher (List Bool) (R n)) → Prop) : Prop :=
  ∃ (k s : ℕ) (M : RandomTapeTM k s) (h : M.IsPPT),
    ∀ (x : (n : ℕ) → X n) (w : (n : ℕ) → W n) (e : (n : ℕ) → Ch n),
      AsymptoticallySecure (fun n D => if (P n).Rel (x n) (w n) then
        advantage (sampleGame D (((P n).challengeTranscript (x n) (w n) (e n)).map bitEncode))
          (sampleGame D (M.outputLaw h (bitEncode (unary n, x n, e n)))) else 0) Admissible

/-- **Negligible statistical error gives computational special HVZK.** If a family of Sigma
protocols has efficient special honest-verifier zero knowledge with a negligible statistical
error `δ`, then it has computational special honest-verifier zero knowledge, with the same
simulating machine, relative to every class of distinguisher families: a distinguisher's
advantage is at most the statistical distance, for each value of its coins.

Source: derived here. -/
theorem EfficientSpecialHVZK.computationalSpecialHVZK {δ : ℕ → ℝ} (hδ : NegligibleAdv δ)
    (h : EfficientSpecialHVZK P δ) (R : ℕ → Type*)
    (Admissible : ((n : ℕ) → PRG.Distinguisher (List Bool) (R n)) → Prop) :
    ComputationalSpecialHVZK P R Admissible := by
  obtain ⟨k, s, M, hM, hsim⟩ := h
  refine ⟨k, s, M, hM, fun x w e D _ => (negligibleAdv_max_zero hδ).mono fun n => ?_⟩
  beta_reduce
  split_ifs with hR
  · exact (advantage_sampleGame_le (D n) _ _ fun f => hsim n (x n) (w n) hR (e n) f).trans
      (le_max_left _ _)
  · exact le_max_right _ _

/-- **Exact efficient special HVZK gives special HVZK.** If a family of Sigma protocols with
bit-string encodings has efficient special honest-verifier zero knowledge with error `0`, and its
commitment and response types are inhabited, then for every security parameter `n`, decoding the
output of the simulating machine, with a fixed value when decoding fails, is a perfect special
honest-verifier zero-knowledge simulator for `P n` (`SpecialHVZK`).

Source: derived here. -/
theorem EfficientSpecialHVZK.specialHVZK [∀ n, Inhabited (Cm n)] [∀ n, Inhabited (Z n)]
    (h : EfficientSpecialHVZK P 0) :
    ∃ (k s : ℕ) (M : RandomTapeTM k s) (hM : M.IsPPT), ∀ n, (P n).SpecialHVZK fun x e =>
      (M.outputLaw hM (bitEncode (unary n, x, e))).map fun l => (bitDecode l).getD default := by
  obtain ⟨k, s, M, hM, H⟩ := h
  refine ⟨k, s, M, hM, fun n x w hR e => ?_⟩
  have heq : ((P n).challengeTranscript x w e).map bitEncode =
      M.outputLaw hM (bitEncode (unary n, x, e)) := by
    refine PMF.ext fun l => ?_
    have hl := H n x w hR e fun y => decide (y = l)
    generalize ((P n).challengeTranscript x w e).map bitEncode = μ at hl ⊢
    generalize M.outputLaw hM (bitEncode (unary n, x, e)) = ν at hl ⊢
    rw [Pi.zero_apply, advantage, abs_nonpos_iff, sub_eq_zero, winProb, winProb] at hl
    simp only [PMF.map_apply] at hl
    simp only [true_eq_decide_iff, tsum_ite_eq] at hl
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp hl
  dsimp only
  rw [← heq, PMF.map_comp]
  conv_lhs => rw [← PMF.map_id ((P n).challengeTranscript x w e)]
  congr 1
  funext t
  simp [bitDecode_bitEncode]

end Family

end Cslib.Crypto.Identification.SigmaProtocol

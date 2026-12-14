/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.Assumptions.SXDH
import CSLibExt.Logics.Propositional.CookReckhowProperties
import MathlibExt.Computability.BinaryNatEncoding

/-!
# Tests for the symmetric external Diffie–Hellman assumption

The constant family of the bilinear-group toy model at `q = 7`, which has prime order, with the
bitstring encoding that reads a toy group element as the natural number of its exponent.

* The class of polynomial-time distinguisher families is nonempty: the constant-`false` family
  is one (`isPPT₁_constFalse`, `isPPT₂_constFalse`), so the assumption is not vacuous for want
  of distinguishers.
* The DDH-relation distinguisher refutes hardness in each source group for every class that
  admits it, since its advantage is one positive constant at every security parameter and a
  positive constant is not negligible.
* Monotonicity in the admissible class, and an axiom audit of the definitions and witnesses.

The toy model and the DDH-relation distinguishers are rebuilt here rather than taken from
`CSLibExtTest.Crypto.Framework.BilinearGroupTests`, whose versions are private to that module.
-/

namespace Cslib.Crypto.SXDH

open Cslib.Crypto.Framework MetaMathlibExt MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory

/-! ### The toy family -/

/-- The toy bilinear group at `q = 7`. -/
def toy7 : BilinearGroupData := BilinearGroupData.toyModel 7 (by decide)

/-- The constant family of that group. -/
def toy7Family : ℕ → BilinearGroupData := fun _ => toy7

/-- The toy family has prime order at every security parameter. -/
theorem toy7Family_prime (n : ℕ) : ((toy7Family n).q).Prime := by
  show Nat.Prime 7
  decide

/-- The bitstring encoding of a toy group element: the encoding of the natural number of its
exponent, decoded back through `ZMod 7`. -/
instance toy7Encoding : BitstringEncoding (Multiplicative (ZMod 7)) where
  toEncoding :=
    { encode := fun x => bitEncode (x.toAdd.val)
      decode := fun l =>
        (Computability.encodingNatBool.decode l).map fun n =>
          Multiplicative.ofAdd (n : ZMod 7)
      decode_encode := fun x => by
        have hdec : Computability.encodingNatBool.decode (bitEncode x.toAdd.val) =
            some x.toAdd.val := Computability.encodingNatBool.decode_encode _
        rw [hdec]
        simp [ZMod.natCast_val, ZMod.cast_id] }

instance : ∀ n, BitstringEncoding (toy7Family n).G1 := fun _ => toy7Encoding
instance : ∀ n, BitstringEncoding (toy7Family n).G2 := fun _ => toy7Encoding
instance : ∀ n, BitstringEncoding (toy7Family n).GT := fun _ => toy7Encoding

/-! ### The polynomial-time class is nonempty -/

/-- The constant family of `G₁` distinguishers that always answer `false`. -/
noncomputable def constFalse₁ : (n : ℕ) → Distinguisher₁ toy7Family n :=
  fun _ _ _ _ => PMF.pure false

/-- The constant family of `G₂` distinguishers that always answer `false`. -/
noncomputable def constFalse₂ : (n : ℕ) → Distinguisher₂ toy7Family n :=
  fun _ _ _ _ => PMF.pure false

/-- The constant-`false` family is polynomial-time, so the `G₁` class is nonempty. -/
theorem isPPT₁_constFalse : IsPPT₁ toy7Family constFalse₁ := by
  refine ⟨fun _ => false, 0, Cslib.Complexity.isPolyTime_const false, fun n x y z => ?_⟩
  exact (PMF.map_const _ _).symm

/-- The constant-`false` family is polynomial-time, so the `G₂` class is nonempty. -/
theorem isPPT₂_constFalse : IsPPT₂ toy7Family constFalse₂ := by
  refine ⟨fun _ => false, 0, Cslib.Complexity.isPolyTime_const false, fun n x y z => ?_⟩
  exact (PMF.map_const _ _).symm

/-! ### A distinguisher that beats the toy family -/

/-- A DDH-relation distinguisher in `G₁`: it answers `true` exactly when the exponents of its
three inputs satisfy `a * b = c`. -/
noncomputable def ddh1Test : toy7.G1 → toy7.G1 → toy7.G1 → PMF Bool :=
  fun (x y z : Multiplicative (ZMod toy7.q)) =>
    if x.toAdd * y.toAdd = z.toAdd then PMF.pure true else PMF.pure false

/-- A DDH-relation distinguisher in `G₂`. -/
noncomputable def ddh2Test : toy7.G2 → toy7.G2 → toy7.G2 → PMF Bool :=
  fun (x y z : Multiplicative (ZMod toy7.q)) =>
    if x.toAdd * y.toAdd = z.toAdd then PMF.pure true else PMF.pure false

/-- Every real `G₁` triple satisfies the DDH relation. -/
theorem ddh1Test_real (a b : ZMod toy7.q) :
    ddh1Test (toy7.exp1 (Multiplicative.ofAdd a)) (toy7.exp1 (Multiplicative.ofAdd b))
      (toy7.exp1 (Multiplicative.ofAdd (a * b))) = PMF.pure true := by
  have h : ddh1Test (Multiplicative.ofAdd a : Multiplicative (ZMod toy7.q))
      (Multiplicative.ofAdd b : Multiplicative (ZMod toy7.q))
      (Multiplicative.ofAdd (a * b) : Multiplicative (ZMod toy7.q)) = PMF.pure true := by
    simp [ddh1Test]
  exact h

/-- Every real `G₂` triple satisfies the DDH relation. -/
theorem ddh2Test_real (a b : ZMod toy7.q) :
    ddh2Test (toy7.exp2 (Multiplicative.ofAdd a)) (toy7.exp2 (Multiplicative.ofAdd b))
      (toy7.exp2 (Multiplicative.ofAdd (a * b))) = PMF.pure true := by
  have h : ddh2Test (Multiplicative.ofAdd a : Multiplicative (ZMod toy7.q))
      (Multiplicative.ofAdd b : Multiplicative (ZMod toy7.q))
      (Multiplicative.ofAdd (a * b) : Multiplicative (ZMod toy7.q)) = PMF.pure true := by
    simp [ddh2Test]
  exact h

/-- The real `G₁` game always outputs `true`. -/
theorem ddh1RealGame_toy7 : toy7.ddh1RealGame ddh1Test = PMF.pure true := by
  unfold BilinearGroupData.ddh1RealGame
  simp only [ddh1Test_real, PMF.bind_const]

/-- The real `G₂` game always outputs `true`. -/
theorem ddh2RealGame_toy7 : toy7.ddh2RealGame ddh2Test = PMF.pure true := by
  unfold BilinearGroupData.ddh2RealGame
  simp only [ddh2Test_real, PMF.bind_const]

/-- The concrete triple `(2, 3, 4)` at `q = 7` violates the DDH relation, in `G₁`. -/
theorem ddh1Test_concrete :
    ddh1Test (toy7.exp1 (Multiplicative.ofAdd (2 : ZMod toy7.q)))
      (toy7.exp1 (Multiplicative.ofAdd (3 : ZMod toy7.q)))
      (toy7.exp1 (Multiplicative.ofAdd (4 : ZMod toy7.q))) = PMF.pure false := by
  have h23 : (Multiplicative.ofAdd (2 : ZMod toy7.q)).toAdd *
      (Multiplicative.ofAdd (3 : ZMod toy7.q)).toAdd ≠
      (Multiplicative.ofAdd (4 : ZMod toy7.q)).toAdd := by decide
  have h : ddh1Test
      (Multiplicative.ofAdd (2 : ZMod toy7.q) : Multiplicative (ZMod toy7.q))
      (Multiplicative.ofAdd (3 : ZMod toy7.q) : Multiplicative (ZMod toy7.q))
      (Multiplicative.ofAdd (4 : ZMod toy7.q) : Multiplicative (ZMod toy7.q)) =
      PMF.pure false := by
    unfold ddh1Test
    rw [ite_eq_right h23]
  exact h

/-- The concrete triple `(2, 3, 4)` at `q = 7` violates the DDH relation, in `G₂`. -/
theorem ddh2Test_concrete :
    ddh2Test (toy7.exp2 (Multiplicative.ofAdd (2 : ZMod toy7.q)))
      (toy7.exp2 (Multiplicative.ofAdd (3 : ZMod toy7.q)))
      (toy7.exp2 (Multiplicative.ofAdd (4 : ZMod toy7.q))) = PMF.pure false := by
  have h23 : (Multiplicative.ofAdd (2 : ZMod toy7.q)).toAdd *
      (Multiplicative.ofAdd (3 : ZMod toy7.q)).toAdd ≠
      (Multiplicative.ofAdd (4 : ZMod toy7.q)).toAdd := by decide
  have h : ddh2Test
      (Multiplicative.ofAdd (2 : ZMod toy7.q) : Multiplicative (ZMod toy7.q))
      (Multiplicative.ofAdd (3 : ZMod toy7.q) : Multiplicative (ZMod toy7.q))
      (Multiplicative.ofAdd (4 : ZMod toy7.q) : Multiplicative (ZMod toy7.q)) =
      PMF.pure false := by
    unfold ddh2Test
    rw [ite_eq_right h23]
  exact h

/-- Every exponent lies in the support of the uniform sampler. -/
theorem mem_support_uniform_zmod7 (a : ZMod toy7.q) :
    a ∈ (Cslib.Probability.PMF.uniformOfFintype (ZMod toy7.q)).support := by
  show a ∈ (Cslib.Probability.PMF.uniformOfFinset Finset.univ _).support
  rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff]
  exact Finset.mem_univ a

/-- The random `G₁` game can output `false`, witnessed by the triple `(2, 3, 4)`. -/
theorem ddh1RandomGame_false_mem : false ∈ (toy7.ddh1RandomGame ddh1Test).support := by
  unfold BilinearGroupData.ddh1RandomGame
  simp only [PMF.mem_support_bind_iff]
  refine ⟨2, mem_support_uniform_zmod7 2, 3, mem_support_uniform_zmod7 3, 4,
    mem_support_uniform_zmod7 4, ?_⟩
  rw [ddh1Test_concrete]
  simp

/-- The random `G₂` game can output `false`, witnessed by the triple `(2, 3, 4)`. -/
theorem ddh2RandomGame_false_mem : false ∈ (toy7.ddh2RandomGame ddh2Test).support := by
  unfold BilinearGroupData.ddh2RandomGame
  simp only [PMF.mem_support_bind_iff]
  refine ⟨2, mem_support_uniform_zmod7 2, 3, mem_support_uniform_zmod7 3, 4,
    mem_support_uniform_zmod7 4, ?_⟩
  rw [ddh2Test_concrete]
  simp

/-- The `G₁` DDH advantage of the relation distinguisher at `q = 7` is positive. -/
theorem ddh1Advantage_pos : 0 < toy7.ddh1Advantage ddh1Test := by
  have hne : (toy7.ddh1RandomGame ddh1Test) false ≠ 0 :=
    (PMF.mem_support_iff _ _).mp ddh1RandomGame_false_mem
  have hpos : 0 < ((toy7.ddh1RandomGame ddh1Test) false).toReal :=
    ENNReal.toReal_pos hne (PMF.apply_ne_top _ _)
  have hfalse := toReal_apply_false (toy7.ddh1RandomGame ddh1Test)
  have hrw : winProb (toy7.ddh1RealGame ddh1Test) = 1 := by simp [ddh1RealGame_toy7]
  have hlt : winProb (toy7.ddh1RandomGame ddh1Test) < 1 := by linarith
  rw [BilinearGroupData.ddh1Advantage, advantage, hrw,
    abs_of_pos (by linarith : (0 : ℝ) < 1 - winProb (toy7.ddh1RandomGame ddh1Test))]
  linarith

/-- The `G₂` DDH advantage of the relation distinguisher at `q = 7` is positive. -/
theorem ddh2Advantage_pos : 0 < toy7.ddh2Advantage ddh2Test := by
  have hne : (toy7.ddh2RandomGame ddh2Test) false ≠ 0 :=
    (PMF.mem_support_iff _ _).mp ddh2RandomGame_false_mem
  have hpos : 0 < ((toy7.ddh2RandomGame ddh2Test) false).toReal :=
    ENNReal.toReal_pos hne (PMF.apply_ne_top _ _)
  have hfalse := toReal_apply_false (toy7.ddh2RandomGame ddh2Test)
  have hrw : winProb (toy7.ddh2RealGame ddh2Test) = 1 := by simp [ddh2RealGame_toy7]
  have hlt : winProb (toy7.ddh2RandomGame ddh2Test) < 1 := by linarith
  rw [BilinearGroupData.ddh2Advantage, advantage, hrw,
    abs_of_pos (by linarith : (0 : ℝ) < 1 - winProb (toy7.ddh2RandomGame ddh2Test))]
  linarith

/-! ### Refutation of hardness for the toy family -/

/-- The constant family of `G₁` DDH-relation distinguishers. -/
noncomputable def ddh1TestFamily : (n : ℕ) → Distinguisher₁ toy7Family n := fun _ => ddh1Test

/-- The constant family of `G₂` DDH-relation distinguishers. -/
noncomputable def ddh2TestFamily : (n : ℕ) → Distinguisher₂ toy7Family n := fun _ => ddh2Test

/-- The `G₁` advantage of the constant DDH-relation family is one positive constant. -/
theorem ddh1TestFamily_advantage (n : ℕ) :
    (toy7Family n).ddh1Advantage (ddh1TestFamily n) = toy7.ddh1Advantage ddh1Test := rfl

/-- That constant advantage is not negligible. -/
theorem not_negligibleAdv_ddh1TestFamily :
    ¬ NegligibleAdv fun n => (toy7Family n).ddh1Advantage (ddh1TestFamily n) := by
  simpa only [ddh1TestFamily_advantage] using not_negligibleAdv_const ddh1Advantage_pos

/-- The `G₂` advantage of the constant DDH-relation family is one positive constant. -/
theorem ddh2TestFamily_advantage (n : ℕ) :
    (toy7Family n).ddh2Advantage (ddh2TestFamily n) = toy7.ddh2Advantage ddh2Test := rfl

/-- That constant advantage is not negligible. -/
theorem not_negligibleAdv_ddh2TestFamily :
    ¬ NegligibleAdv fun n => (toy7Family n).ddh2Advantage (ddh2TestFamily n) := by
  simpa only [ddh2TestFamily_advantage] using not_negligibleAdv_const ddh2Advantage_pos

/-- A class admitting the DDH-relation family refutes `G₁` hardness for the toy family. -/
example : ¬ DDH₁Hard toy7Family fun D => D = ddh1TestFamily :=
  DDH₁Hard.not_of_not_negligible rfl not_negligibleAdv_ddh1TestFamily

/-- A class admitting the DDH-relation family refutes `G₂` hardness for the toy family. -/
example : ¬ DDH₂Hard toy7Family fun D => D = ddh2TestFamily :=
  DDH₂Hard.not_of_not_negligible rfl not_negligibleAdv_ddh2TestFamily

/-- Monotonicity: hardness against a class carries to every smaller class. -/
example (Adm Adm' : ((n : ℕ) → Distinguisher₁ toy7Family n) → Prop)
    (h : DDH₁Hard toy7Family Adm) (hsub : ∀ D, Adm' D → Adm D) : DDH₁Hard toy7Family Adm' :=
  h.mono hsub

/-- Monotonicity in the second source group. -/
example (Adm Adm' : ((n : ℕ) → Distinguisher₂ toy7Family n) → Prop)
    (h : DDH₂Hard toy7Family Adm) (hsub : ∀ D, Adm' D → Adm D) : DDH₂Hard toy7Family Adm' :=
  h.mono hsub

/-- An SXDH family has admissible pairings. -/
example (h : IsSXDH toy7Family) :
    Cslib.Crypto.Framework.IsAdmissiblePairing (fun n => (toy7Family n).q)
      (fun n => (toy7Family n).pairingHom) :=
  h.isAdmissiblePairing

/-! ### Axiom audit -/

#print axioms IsSXDH
#print axioms IsPPT₁
#print axioms IsPPT₂
#print axioms DDH₁Hard
#print axioms DDH₂Hard
#print axioms IsSXDH.isAdmissiblePairing
#print axioms isPPT₁_constFalse
#print axioms isPPT₂_constFalse
#print axioms not_negligibleAdv_ddh1TestFamily
#print axioms not_negligibleAdv_ddh2TestFamily

end Cslib.Crypto.SXDH

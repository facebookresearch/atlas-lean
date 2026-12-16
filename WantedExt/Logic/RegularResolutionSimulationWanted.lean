/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Logics.Propositional.CNF.RegularResolution
public import MathlibExt.Computability.BinaryNatEncoding

/-! # Effective simulation of resolution by regular resolution -/

namespace Cslib.Logic.LegacyPL

open MetaMathlibExt.BitstringEncoding (bitEncode)

/-- **Regular resolution effectively simulates resolution.** With the source's explicit
adjacent-copy padding, a CNF with `n` distinct variables and a set-presentation resolution
refutation of size `s` and positive height `h` has a regular refutation of the padded CNF of
size at most `6 * h * n * s` and height at most `h * n`. For an arbitrary size budget `s`, the
same padding is computable in polynomial time with the budget in unary, preserves satisfiability,
and has a regular refutation of size polynomial in the input CNF's encoded length plus `s`
whenever the original CNF has a resolution refutation of size at most `s`.

Source: [S. Buss and E. Yolcu, *Regular Resolution Effectively Simulates Resolution*
(Definition 1.1, Theorem 3.1 and its proof, arXiv version pp. 1–6)][buss2024regular]. -/
public theorem_wanted regularResolution_effectivelySimulates_resolution :
    (∀ (F : CNF) (h : Nat) (p : CNF.ResolutionProof),
      1 ≤ h → p.IsSetRefutation F → p.HasHeight h →
      ∃ q : CNF.ResolutionProof, q.IsSetRefutation (F.regularResolutionPadding h) ∧ q.IsRegular ∧
        q.size ≤ 6 * h * F.resolutionVariables.length * p.size ∧
        (∀ path, q.IsPath path → path.length - 1 ≤ h * F.resolutionVariables.length)) ∧
    Cslib.Complexity.IsPolyTime (fun input : CNF × List Bool ↦
      input.1.regularResolutionPadding input.2.length) ∧
    (∀ (F : CNF) (s : Nat), CNFSat (F.regularResolutionPadding s) ↔ CNFSat F) ∧
    ∃ C d : Nat, ∀ (F : CNF) (s : Nat),
      (∃ p : CNF.ResolutionProof, p.IsSetRefutation F ∧ p.size ≤ s) →
      ∃ q : CNF.ResolutionProof, q.IsSetRefutation (F.regularResolutionPadding s) ∧ q.IsRegular ∧
        q.size ≤ C * ((bitEncode F).length + s + 1) ^ d

end Cslib.Logic.LegacyPL

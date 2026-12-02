/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Protocols.PrivateInformationRetrieval
import Mathlib.Tactic.FinCases

/-!
# One-round PIR checks

The two-bit instance of the basic XOR scheme of Benny Chor, Oded Goldreich, Eyal Kushilevitz
and Madhu Sudan, *Private Information Retrieval*, J. ACM 45(6), 1998, §3.1, is correct for all
four databases and masks. Each marginal is uniform, but the two joint query laws have disjoint
supports. There are two query bits and one answer bit per server. We also check communication
for unequal alphabet sizes, including a non-power of two and a zero-width message.
-/

namespace CSLibExtTest.Crypto.Protocols.PIR

open Cslib.Crypto.Protocols.PIR
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv StatisticallyClose
  dist_eq_one_of_disjoint_support dist_le_one)
open scoped Cslib.Probability.PMF

private abbrev Mask := Bool × Bool

-- The mask is encoded by its two membership bits. The second server sees one bit flipped.
private def maskFor (i : Fin 2) (s : Bool) (r : Mask) : Mask :=
  if s then if i = 0 then (!r.1, r.2) else (r.1, !r.2) else r

private def dot (x : Fin 2 → Bool) (q : Mask) : Bool :=
  (x 0 && q.1) ^^ (x 1 && q.2)

private def xorScheme : Scheme 2 Bool Bool Mask Unit (fun _ => Mask) (fun _ => Bool) where
  query i r := (fun s => maskFor i s r, ())
  answer _ := dot
  reconstruct _ a := a false ^^ a true

-- Exhaust the two indices, four database values and four masks without using the PIR predicate.
private theorem xor_reconstruct (x : Fin 2 → Bool) (i : Fin 2) (r : Mask) :
    (dot x r ^^ dot x (maskFor i true r)) = x i := by
  rcases r with ⟨r₀, r₁⟩
  fin_cases i <;> cases h₀ : x 0 <;> cases h₁ : x 1 <;> cases r₀ <;> cases r₁ <;>
    simp [dot, maskFor, h₀, h₁]

example : xorScheme.PerfectlyCorrect := by
  apply xorScheme.perfectlyCorrect_iff.mpr
  exact xor_reconstruct

-- The identity and each single-bit flip permute the four masks, so the marginal gives each
-- mask probability 1/4, independently of the requested index.
private theorem marginal_uniform (s : Bool) (i : Fin 2) :
    (uniformOfFintype Mask).map (maskFor i s) = uniformOfFintype Mask := by
  have hinv : Function.Involutive (maskFor i s) := by
    rintro ⟨r₀, r₁⟩
    fin_cases i <;> cases s <;> cases r₀ <;> cases r₁ <;> rfl
  exact uniformOfFintype_map_equiv (hinv.toPerm _)

private theorem xor_one_private : xorScheme.TPrivate 1 := by
  apply xorScheme.tPrivate_one_iff.mpr
  intro s i j
  exact (marginal_uniform s i).trans (marginal_uniform s j).symm

example : xorScheme.StatisticallyPrivate 1 0 :=
  (xorScheme.statisticallyPrivate_zero_iff 1).mpr xor_one_private

-- The first coordinate determines the mask. The second differs from it in different bits for
-- indices 0 and 1, so no full query tuple can occur at both indices.
private theorem full_supports_disjoint :
    Disjoint (xorScheme.queryLaw Finset.univ 0).support
      (xorScheme.queryLaw Finset.univ 1).support := by
  rw [xorScheme.queryLaw_eq_map, xorScheme.queryLaw_eq_map, Set.disjoint_left]
  intro q h₀ h₁
  obtain ⟨r, -, hr⟩ := (PMF.mem_support_map_iff _ _ _).mp h₀
  obtain ⟨r', -, hr'⟩ := (PMF.mem_support_map_iff _ _ _).mp h₁
  have h := hr.trans hr'.symm
  have hcoins : r = r' := congrFun h ⟨false, Finset.mem_univ _⟩
  subst r'
  have hflip := congrFun h ⟨true, Finset.mem_univ _⟩
  rcases r with ⟨r₀, r₁⟩
  cases r₀ <;> cases r₁ <;> contradiction

-- The empty coalition observes the unique empty tuple with probability one.
private theorem empty_law (i : Fin 2) :
    xorScheme.queryLaw ∅ i = PMF.pure (fun s => (Finset.notMem_empty s.val s.property).elim) := by
  rw [xorScheme.queryLaw_eq_map, ← PMF.map_const (uniformOfFintype Mask)]
  congr 1
  funext r s
  exact (Finset.notMem_empty s.val s.property).elim

example : xorScheme.TPrivate 0 := by
  apply (xorScheme.tPrivate_iff 0).mpr
  intro T hT i j
  obtain rfl : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hT)
  exact (empty_law i).trans (empty_law j).symm

-- Taking a threshold larger than the number of servers still includes the full coalition.
example : ¬ xorScheme.TPrivate 3 := by
  intro h
  have he := (xorScheme.tPrivate_iff_card_eq_min 3).mp h Finset.univ (by decide) 0 1
  have hd := dist_eq_one_of_disjoint_support full_supports_disjoint
  rw [he, dist_self] at hd
  exact zero_ne_one hd

example : ¬ xorScheme.StatisticallyPrivate 2 (1 / 2) := by
  intro h
  have hbound := (xorScheme.statisticallyPrivate_iff 2 (1 / 2)).mp h Finset.univ (by decide) 0 1
  change dist _ _ ≤ _ at hbound
  rw [dist_eq_one_of_disjoint_support full_supports_disjoint] at hbound
  norm_num at hbound

example : xorScheme.StatisticallyPrivate 2 1 := by
  apply (xorScheme.statisticallyPrivate_iff 2 1).mpr
  intro T _ i j
  simpa [StatisticallyClose] using dist_le_one (xorScheme.queryLaw T i) (xorScheme.queryLaw T j)

-- Two four-symbol query alphabets and two binary answer alphabets cost 2 × (2 + 1) bits.
example : communicationBits Bool (fun _ => Mask) (fun _ => Bool) = 6 := by
  rw [communicationBits_const]
  decide

private def queryAlphabet (s : Bool) : Type := if s then Fin 9 else Unit
private def answerAlphabet (s : Bool) : Type := if s then Bool else Fin 3

private instance (s : Bool) : Fintype (queryAlphabet s) := by
  cases s <;> dsimp [queryAlphabet] <;> infer_instance

private instance (s : Bool) : Fintype (answerAlphabet s) := by
  cases s <;> dsimp [answerAlphabet] <;> infer_instance

-- Independent per-server widths: 0 + 2 for `false` and 4 + 1 for `true`.
example : communicationBits Bool queryAlphabet answerAlphabet = 7 := by
  rw [communicationBits_eq_sum]
  decide

example : communicationBits (Fin 0) (fun _ => Bool) (fun _ => Bool) = 0 := by
  rw [communicationBits_eq_sum]
  decide

-- An empty query alphabet and a singleton answer alphabet both contribute zero bits.
example : communicationBits Unit (fun _ => Fin 0) (fun _ => Unit) = 0 := by
  rw [communicationBits_eq_sum]
  decide

end CSLibExtTest.Crypto.Protocols.PIR

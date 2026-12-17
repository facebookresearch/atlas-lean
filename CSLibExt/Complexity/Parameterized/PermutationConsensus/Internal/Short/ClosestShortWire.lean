/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortWorklist
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestSwapCorrect
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Frame

@[expose] public section

/-! # Exact payload sizes for the short-move worklists -/

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch.ShortLocalTrace

open Equiv Equiv.Perm
open MetaMathlibExt.BitstringEncoding

private lemma encode_cons (a : ℕ) (x : List ℕ) :
    bitEncode (a :: x) = delimit (bitEncode a) ++ bitEncode x := rfl

lemma bitLength_of_perm {x y : List ℕ} (h : x.Perm y) :
    (bitEncode x).length = (bitEncode y).length := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [encode_cons, List.length_append, ih]
  | swap a b xs => simp only [encode_cons, List.length_append]; omega
  | trans _ _ ha hb => exact ha.trans hb

lemma permWord_bitLength_eq {n : ℕ} (x y : Perm (Fin n)) :
    (bitEncode (permWord x)).length = (bitEncode (permWord y)).length :=
  bitLength_of_perm ((permWord_perm x).trans (permWord_perm y).symm)

/- One framed row followed by the unary remaining distance. The prefix holds
unchanged input (inner target and neighborhood, or outer rows and radius). -/
def wireNode {n : ℕ} (ctx : List Bool) (node : SearchNode n) : List Bool :=
  ctx ++ delimit (bitEncode (permWord node.2)) ++ List.replicate node.1 true

/- Fixed information on every node of the inner radius search. -/
def innerContext {n : ℕ} (target : Perm (Fin n)) (mask : List Bool) : List Bool :=
  delimit (bitEncode (permWord target)) ++ delimit mask

/- Fixed information on every node of the outer center search. -/
def outerContext (rows : List (List ℕ)) (d : ℕ) : List Bool :=
  delimit (bitEncode rows) ++ delimit (List.replicate d true)

lemma wireNode_length {n : ℕ} (ctx : List Bool) (node : SearchNode n) (x : Perm (Fin n)) :
    (wireNode ctx node).length = ctx.length + 2 * (bitEncode (permWord x)).length + 1 + node.1 := by
  simp only [wireNode,List.length_append,length_delimit,List.length_replicate,
    permWord_bitLength_eq node.2 x]
  omega

lemma innerContext_length {n : ℕ} (target : Perm (Fin n)) (mask : List Bool) :
    (innerContext target mask).length = 2 * (bitEncode (permWord target)).length + 2 * mask.length
      + 2 := by
  simp only [innerContext,List.length_append,length_delimit]
  omega

lemma outerContext_length (rows : List (List ℕ)) (d : ℕ) :
    (outerContext rows d).length = 2 * (bitEncode rows).length + 2 * d + 2 := by
  simp only [outerContext,List.length_append,length_delimit,List.length_replicate]
  omega

end Cslib.Complexity.PermutationConsensus.ClosestSearch.ShortLocalTrace

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

-- Turn a polynomial in input size and numeric threshold into a polynomial
-- in input size alone, paying only a fixed extra exponent in the parameter.
lemma absorb_parameter_poly (N d k c : ℕ) :
    (N+d+1)^k * (d+2)^(c*(d+1)) ≤ (N+1)^k * (d+2)^((c+k)*(d+1)) := by
  have hs : N+d+1 ≤ (N+1)*(d+2) := by
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_add]
    omega
  calc
    _ ≤ ((N+1)*(d+2))^k * (d+2)^(c*(d+1)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs k)
    _ = (N+1)^k * (d+2)^(k+c*(d+1)) := by rw [mul_pow,mul_assoc,← pow_add]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by
      rw [Nat.add_mul]
      have h := Nat.mul_le_mul_left k (show 1 ≤ d+1 by omega)
      rw [Nat.mul_one] at h
      omega))

end Cslib.Complexity.PermutationConsensus.ClosestSearch

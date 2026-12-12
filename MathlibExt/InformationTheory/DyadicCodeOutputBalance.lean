/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Tree.Basic
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace InformationTheory

/-- **The dyadic source of a complete code tree has balanced output bits.**
For a finite full binary tree, its codewords are the left/right paths from the root to the
leaves. Give each leaf of depth $d$ mass $2^{-d}$. These masses sum to one. For a nontrivial
tree, the expected number of ones per source symbol divided by expected codeword length is
one half. It is this ratio, not the unweighted average of within-word bit fractions, that
counts emitted bits according to their frequency.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003). Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to
Learning*, author edition of August 16, 2024, Theorem 10.9, (10.11), and its prefix-code
proof, p. 208, uses independent fair bits to assign mass $2^{-d}$ to a prefix word of depth
$d$. Normalization on a full finite tree and the ratio of expected ones to expected length are
proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> The statement
and proof here are this formalization’s own. -/
public theorem dyadic_code_output_balance (tree : BinaryTree Unit) :
    let words := BinaryTree.rec (motive := fun _ : BinaryTree Unit => List (List Bool)) [[]]
      (fun _ _ _ l r => l.map (false :: ·) ++ r.map (true :: ·)) tree
    let w := fun b : List Bool => (1 / 2 : ℝ) ^ b.length
    let E := fun f : List Bool → ℝ => (words.map (fun b => w b * f b)).sum
    E (fun _ => 1) = 1 ∧
      (tree ≠ .nil → E (fun b => b.count true) / E (fun b => b.length) = 1 / 2) := by
  let paths := fun t : BinaryTree Unit => BinaryTree.rec (motive := fun _ => List (List Bool)) [[]]
    (fun _ _ _ l r => l.map (false :: ·) ++ r.map (true :: ·)) t
  let w := fun b : List Bool => (1/2 : ℝ)^b.length
  let L := fun t (f : List Bool → ℝ) => ((paths t).map (fun b => w b*f b)).sum
  have node (t u : BinaryTree Unit) f : L (.node () t u) f =
      (L t (fun b => f (false::b))+L u (fun b => f (true::b)))/2 := by
    change (((paths t).map (false :: ·) ++ (paths u).map (true :: ·)).map (fun b => w b*f b)).sum =
      _
    rw [List.map_append,List.sum_append,List.map_map,List.map_map]
    have shift b bs : w (b::bs)*f (b::bs) = (1/2)*(w bs*f (b::bs)) := by simp [w,pow_succ]; ring
    simp only [Function.comp_def,shift,List.sum_map_mul_left]; dsimp only [L]; ring
  have one (f : List Bool → ℝ) (t : BinaryTree Unit) :
      L t (fun b => f b+1) = L t f+L t (fun _ => 1) := by
    simp only [L,mul_add,List.sum_map_add]
  have data (t : BinaryTree Unit) : L t (fun _ => 1)=1 ∧ 0 ≤ L t (fun b => b.length) ∧
      2*L t (fun b => b.count true)=L t (fun b => b.length) ∧
      (t ≠ .nil → 0 < L t (fun b => b.length)) := by
    induction t with
    | nil => simp [L,w,paths]
    | node v t u il ir =>
      cases v
      have len b (l : List Bool) : ((b::l).length:ℝ)=(l.length:ℝ)+1 := by simp
      have c0 (l : List Bool) : ((false::l).count true:ℝ)=(l.count true:ℝ) := by simp
      have c1 (l : List Bool) : ((true::l).count true:ℝ)=(l.count true:ℝ)+1 := by simp
      simp only [node,len,c0,c1,one,il.1,ir.1]
      refine ⟨by norm_num,by linarith [il.2.1,ir.2.1],
        by linarith [il.2.2.1,ir.2.2.1],fun _ => by linarith [il.2.1,ir.2.1]⟩
  exact ⟨(data tree).1,fun h => (div_eq_iff ((data tree).2.2.2 h).ne').mpr
    (by linarith [(data tree).2.2.1])⟩

end InformationTheory

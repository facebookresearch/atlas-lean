/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Deterministic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

open MathlibExt.Computability.CommunicationComplexity Protocol

private def paths : Protocol Unit Unit → List (List Bool)
  | .output _ => [[]]
  | .alice _ l r | .bob _ l r => (paths l).map (false :: ·) ++ (paths r).map (true :: ·)
private def prob (p : ℝ) (w : List Bool) := (w.map (fun b => if b then p else 1-p)).prod
private def agg (t : Protocol Unit Unit) (F : List Bool → ℝ) := ((paths t).map F).sum
private lemma branch (l r : Protocol Unit Unit) (t : Protocol Unit Unit)
    (eq : paths t = (paths l).map (false :: ·) ++ (paths r).map (true :: ·)) (F : List Bool → ℝ) :
    agg t F = agg l (fun w => F (false::w)) + agg r (fun w => F (true::w)) := by
  simp [agg,eq,List.map_map,Function.comp_def]
private lemma linear (l : List (List Bool)) (a b : ℝ) (f g : List Bool → ℝ) :
    (l.map (fun w => a*f w + b*g w)).sum = a*(l.map f).sum + b*(l.map g).sum := by
  induction l with | nil => simp | cons w l ih => simp only [List.map_cons,List.sum_cons,ih]; ring
private lemma mass (p : ℝ) (t : Protocol Unit Unit) : agg t (prob p) = 1 := by
  induction t with
  | output _ => simp [agg,paths,prob]
  | alice _ l r hl hr | bob _ l r hl hr =>
    rw [branch l r _ rfl]; change ((paths l).map (fun w => (1-p)*prob p w)).sum +
      ((paths r).map (fun w => p*prob p w)).sum = 1
    simp_rw [List.sum_map_mul_left]; change (1-p)*agg l (prob p)+p*agg r (prob p)=1
    rw [hl,hr]; ring

/-- **Relative entropy of a stopped binary query transcript.**
Take any finite binary stopping tree. At each internal node, read a fresh independent bit,
moving right on true and left on false; the node's speaker and test labels are ignored.
Give true probability $p$ in one experiment and $q$ in the other, with $0<p,q<1$. At a
leaf word $w$, let $P(w)$ and $Q(w)$ be the products of the respective bit probabilities.
Using natural logarithms, the relative entropy of these two leaf laws equals the mean
leaf depth under $P$ times $p\log(p/q)+(1-p)\log((1-p)/(1-q))$. A tree that stops at once
has depth and divergence zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §8.6, Definition 8.70, pp. 234–235; §8.4, the biased bit law, pp.
220–221.
This computes the likelihood cost for fresh biased observations in the decision-tree
process; a repeated read of a stored bit is not a fresh independent observation. -/
theorem stopped_coin_transcripts (t : Protocol Unit Unit) (p q : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (hq : q ∈ Set.Ioo 0 1) :
    let ws := t.rec (motive := fun _ => List (List Bool)) (fun _ => [[]])
      (fun _ _ _ L R => L.map (false :: ·) ++ R.map (true :: ·))
      (fun _ _ _ L R => L.map (false :: ·) ++ R.map (true :: ·))
    let Pr := fun (v : ℝ) (w : List Bool) => (w.map (fun b => if b then v else 1-v)).prod
    (ws.map (fun w => Pr p w * Real.log (Pr p w/Pr q w))).sum =
      (ws.map (fun w => Pr p w*w.length)).sum *
        (p*Real.log (p/q) + (1-p)*Real.log ((1-p)/(1-q))) := by
  intro ws Pr
  have same : ws = paths t := by induction t <;> simp_all [ws,paths]
  rw [same]; let D := p*Real.log (p/q)+(1-p)*Real.log ((1-p)/(1-q))
  let cost w := prob p w * w.length
  let kl w := prob p w * Real.log (prob p w/prob q w)
  change agg t kl = agg t cost * D
  have positive (v : ℝ) (h : v ∈ Set.Ioo 0 1) (w : List Bool) : 0 < prob v w := by
    induction w with
    | nil => simp [prob]
    | cons b w ih =>
      change 0 < (if b then v else 1-v)*prob v w
      exact mul_pos (by cases b <;> simp [h.1,sub_pos.mpr h.2]) ih
  have updK (T : Protocol Unit Unit) b : agg T (fun w => kl (b::w)) =
      (if b then p else 1-p) * agg T kl + (if b then p else 1-p)*
      Real.log ((if b then p else 1-p)/(if b then q else 1-q)) := by
    let a := if b then p else 1-p; let c := if b then q else 1-q
    have ap : 0 < a := by cases b <;> simp [a,hp.1,sub_pos.mpr hp.2]
    have cp : 0 < c := by cases b <;> simp [c,hq.1,sub_pos.mpr hq.2]
    have pt w : kl (b::w) = a*kl w + (a*Real.log (a/c))*prob p w := by
      change a*prob p w * Real.log ((a*prob p w)/(c*prob q w)) = _
      rw [← div_mul_div_comm,Real.log_mul (div_pos ap cp).ne'
        (div_pos (positive p hp w) (positive q hq w)).ne']; dsimp [kl]; ring
    dsimp only [agg]; simp_rw [pt]; rw [linear]; change _ = _
    rw [show ((paths T).map (prob p)).sum = 1 from mass p T]; ring
  have updC (T : Protocol Unit Unit) b : agg T (fun w => cost (b::w)) =
      (if b then p else 1-p)*agg T cost + (if b then p else 1-p) := by
    let a := if b then p else 1-p
    have pt w : cost (b::w) = a*cost w + a*prob p w := by
      change (a*prob p w)*((w.length+1:ℕ):ℝ) = _; push_cast; dsimp [cost]; ring
    dsimp only [agg]; simp_rw [pt]; rw [linear]
    rw [show ((paths T).map (prob p)).sum = 1 from mass p T]; ring
  clear same ws Pr
  induction t with
  | output _ => simp [agg,paths,kl,cost,prob]
  | alice _ l r hl hr | bob _ l r hl hr =>
    rw [branch l r _ rfl kl,branch l r _ rfl cost,updK,updK,updC,updC,hl,hr]; simp [D]; ring

end MathlibExt.Complexity

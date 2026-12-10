/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RotationMapExpansion
import MathlibExt.GraphTheory.RotationMapExpansion
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Spectral expansion of graph powers

A label of the power is a tuple of successive labels; it need not give a simple path.
The return tuple records the reverse labels in the opposite order. Averaging over all such
tuples iterates the one-step walk. A mean-zero eigenvector attaining the absolute spectral
parameter supplies the lower bound for the power, even if its eigenvalue is negative.
-/

namespace MathlibExt.Combinatorics.RotationMap

open scoped BigOperators
open Finset Fintype

variable {V L : Type*}

private abbrev takeStep (G : RotationMap V L) (acc : V × List L) (i : L) : V × List L :=
  let q := G.rot (acc.1, i)
  (q.1, q.2 :: acc.2)

private def follow (G : RotationMap V L) (v : V) (a : List L) : V × List L :=
  a.foldl (takeStep G) (v, [])

private lemma fold_extra (G : RotationMap V L) (a : List L) (v : V) (s b : List L) :
    a.foldl (takeStep G) (v, s ++ b) =
      let w := a.foldl (takeStep G) (v, s)
      (w.1, w.2 ++ b) := by
  induction a generalizing v s with
  | nil => rfl
  | cons i a ih => exact ih (G.rot (v, i)).1 ((G.rot (v, i)).2 :: s)

private lemma follow_cons (G : RotationMap V L) (v : V) (i : L) (rest : List L) :
    follow G v (i :: rest) =
      let q := G.rot (v, i)
      let w := follow G q.1 rest
      (w.1, w.2 ++ [q.2]) := fold_extra G rest _ [] _

private lemma follow_nil (G : RotationMap V L) (v : V) : follow G v [] = (v, []) := rfl

private lemma follow_length (G : RotationMap V L) (v : V) (a : List L) :
    (follow G v a).2.length = a.length := by
  induction a generalizing v with
  | nil => rfl
  | cons i a ih => simp [follow_cons, ih]

private lemma follow_append (G : RotationMap V L) (v : V) (a b : List L) :
    follow G v (a ++ b) =
      let u := follow G v a
      let w := follow G u.1 b
      (w.1, w.2 ++ u.2) := by
  induction a generalizing v with
  | nil => simp [follow_nil]
  | cons i a ih => simp [follow_cons, ih, List.append_assoc]

private lemma follow_back (G : RotationMap V L) (v : V) (a : List L) :
    follow G (follow G v a).1 (follow G v a).2 = (v, a) := by
  induction a generalizing v with
  | nil => rfl
  | cons i a ih => simp [follow_cons, follow_nil, follow_append, ih, G.rot_rot]

private def tuple {t : ℕ} (a : List L) (h : a.length = t) (i : Fin t) : L :=
  a.get (i.cast h.symm)

private lemma ofFn_tuple {t : ℕ} (a : List L) (h : a.length = t) :
    List.ofFn (tuple a h) = a := by
  subst t
  exact List.ofFn_get a

/-- **Power of a regular multigraph.** For any rotation map $G$ and any nonnegative integer $t$,
a label at $v$ in $G^t$ is an ordered tuple of $t$ labels of $G$. Its edge leads to the vertex
reached by following those labels in order. At that vertex the label for the reverse edge consists
of the return labels in reverse order. Distinct tuples count separately, even when they have the
same endpoint. At $t=0$ the empty label gives one loop at every vertex.

Source: O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product,
and new constant-degree expanders*, Ann. of Math. 155 (2002),
[§2.3, p. 168, definition preceding Proposition 2.3](https://arxiv.org/pdf/math/0406038#page=12).
The source uses finite vertex and label sets; this definition does not require either set to be
finite. -/
@[expose] public def power (G : RotationMap V L) (t : ℕ) : RotationMap V (Fin t → L) where
  rot p :=
    let w := (List.ofFn p.2).foldl (fun (acc : V × List L) i =>
      let q := G.rot (acc.1, i)
      (q.1, q.2 :: acc.2)) (p.1, [])
    have h : w.2.length = t := by exact (follow_length G p.1 _).trans List.length_ofFn
    (w.1, fun j => w.2.get (j.cast h.symm))
  rot_rot := by
    rintro ⟨v, a⟩
    let run (v : V) (a : Fin t → L) : V × (Fin t → L) :=
      let w := follow G v (List.ofFn a)
      (w.1, tuple w.2 ((follow_length G v _).trans List.length_ofFn))
    change run (run v a).1 (run v a).2 = _
    dsimp only [run]
    simp only [ofFn_tuple, follow_back]
    apply Prod.ext
    · rfl
    · apply List.ofFn_injective
      simp only [ofFn_tuple, follow_back]

private lemma average_follow [Fintype L] (G : RotationMap V L) (f : V → ℝ) (t : ℕ) (v : V) :
    (𝔼 a : Fin t → L, f (follow G v (List.ofFn a)).1) = G.normalizedWalk^[t] f v := by
  induction t generalizing v with
  | zero => simp [follow_nil]
  | succ t ih =>
    rw [Function.iterate_succ_apply', normalizedWalk]
    simp_rw [← ih]
    rw [Fintype.expect_eq_sum_div_card, ← (Fin.consEquiv fun _ : Fin (t + 1) => L).sum_comp,
      Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, List.ofFn_cons, follow_cons, Fintype.expect_eq_sum_div_card,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_eq_inv_mul, ← Finset.mul_sum]
    rw [pow_succ, mul_inv_rev, mul_assoc]

private lemma walk_power [Fintype L] (G : RotationMap V L) (t : ℕ) :
    (G.power t).normalizedWalk = G.normalizedWalk^[t] := by
  funext f v
  simpa only [power, follow, takeStep, normalizedWalk, Fintype.expect_eq_sum_div_card,
    div_eq_inv_mul] using
    average_follow G f t v

private lemma iterate_bound [Fintype V] [Fintype L] [Nonempty L] (G : RotationMap V L)
    {c : ℝ} (hc : G.IsWalkBound c) (t : ℕ) (f : V → ℝ) (hm : (𝔼 v, f v) = 0) :
    (𝔼 v, (G.normalizedWalk^[t] f v) ^ 2) ≤ (c ^ t) ^ 2 * (𝔼 v, f v ^ 2) := by
  induction t generalizing f with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    calc
      _ ≤ (c ^ t) ^ 2 * (𝔼 v, (G.normalizedWalk f v) ^ 2) :=
        ih _ ((G.expect_normalizedWalk f).trans hm)
      _ ≤ (c ^ t) ^ 2 * (c ^ 2 * (𝔼 v, f v ^ 2)) :=
        mul_le_mul_of_nonneg_left (hc.2 f hm) (sq_nonneg _)
      _ = _ := by rw [pow_succ c t]; ring

private lemma iterate_eigenvector [Fintype L] (G : RotationMap V L) (f : V → ℝ)
    {a : ℝ} (hf : G.normalizedWalk f = a • f) (t : ℕ) :
    G.normalizedWalk^[t] f = a ^ t • f := by
  induction t with
  | zero => simp
  | succ t ih =>
    have smul_walk (c : ℝ) : G.normalizedWalk (c • f) = c • G.normalizedWalk f := by
      funext v
      simp only [normalizedWalk, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      ring
    rw [Function.iterate_succ_apply', ih, smul_walk, hf, smul_smul, pow_succ]

private lemma lambda_zero_of_zero_bound [Fintype V] [Fintype L] (G : RotationMap V L)
    (h : G.IsWalkBound 0) : G.walkLambda = 0 :=
  le_antisymm (G.walkLambda_le_of_bound h) (le_csInf ⟨0, h⟩ fun _ hc => hc.1)

private lemma lambda_empty_labels [Fintype V] [Fintype L] [IsEmpty L] (G : RotationMap V L) :
    G.walkLambda = 0 := by
  apply lambda_zero_of_zero_bound
  exact ⟨le_rfl, fun f _ => by simp [normalizedWalk]⟩

private lemma lambda_subsingleton_vertices [Fintype V] [Fintype L] [Subsingleton V]
    (G : RotationMap V L) : G.walkLambda = 0 := by
  apply lambda_zero_of_zero_bound
  refine ⟨le_rfl, fun f hm => ?_⟩
  have hz : f = 0 := by
    funext v
    have : Nonempty V := ⟨v⟩
    have h : f = fun _ => f v := funext fun u => congrArg f (Subsingleton.elim u v)
    have hm' := congrArg (fun g : V → ℝ => 𝔼 u, g u) h
    change f v = 0
    simpa only [Fintype.expect_const, hm] using hm'.symm
  simp [hz, normalizedWalk]

/-- **Spectral expansion of a graph power.** Let $G$ be a $D$-regular multigraph on a finite
vertex set, and let $t\ge1$ be an integer. The power $G^t$ has degree $D^t$. Its normalized
walk operator is the $t$-fold iterate of the walk operator of $G$, and its absolute spectral
expansion on mean-zero functions satisfies $\lambda(G^t)=\lambda(G)^t$.

Source: O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product,
and new constant-degree expanders*, Ann. of Math. 155 (2002),
[§2.3, Proposition 2.3 and its proof, p. 168](https://arxiv.org/pdf/math/0406038#page=12).
The proposition gives an eigenvalue bound, and its proof identifies the powered spectrum.
The cases of degree zero or at most one vertex are proved here. -/
public theorem spectral_expansion_power [Fintype V] [Fintype L] (G : RotationMap V L)
    (t : ℕ) (ht : 1 ≤ t) :
    Fintype.card (Fin t → L) = Fintype.card L ^ t ∧
    (G.power t).normalizedWalk = G.normalizedWalk^[t] ∧
    (G.power t).walkLambda = G.walkLambda ^ t := by
  classical
  refine ⟨by simp, walk_power G t, ?_⟩
  have ht0 : t ≠ 0 := by omega
  rcases isEmpty_or_nonempty L with h | h
  · have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
    simp [lambda_empty_labels, ht0]
  by_cases hV : 1 < Fintype.card V
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hV
    have hbound := G.walkLambda_isLeast.1
    refine le_antisymm ((G.power t).walkLambda_le_of_bound ⟨pow_nonneg hbound.1 _, ?_⟩) ?_
    · intro f hm
      rw [walk_power]
      exact iterate_bound G hbound t f hm
    · obtain ⟨a, f, hf, hm, ha, hmod⟩ := (G.walkLambda_isGreatest_abs_eigenvalue hV).1
      have he : (G.power t).normalizedWalk f = a ^ t • f := by
        rw [walk_power, iterate_eigenvector G f ha]
      rw [hmod, ← abs_pow]
      exact ((G.power t).walkLambda_isGreatest_abs_eigenvalue hV).2 ⟨a ^ t, f, hf, hm, he, rfl⟩
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    simp [lambda_subsingleton_vertices, ht0]

end MathlibExt.Combinatorics.RotationMap

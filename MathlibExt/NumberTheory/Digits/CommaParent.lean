/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Nat.Defs
public import MathlibExt.NumberTheory.CommaSequence
import Mathlib.Basic.Finite.Prod
import Mathlib.Order.KonigLemma

/-!
# Parents and infinite paths in the comma-child graph

`MetaMathlibExt.exists_commaParent_of_sq_le` shows that in every base `b ≥ 2`,
each natural number `n ≥ b ^ 2` is a comma-child of a positive integer.
In the same bases, `MetaMathlibExt.exists_infinite_commaChild_path` gives an infinite path
of positive integers in the comma-child graph by applying Kőnig's lemma to finite prefixes.

## References

* Éric Angelini, Michael S. Branicky, Giovanni Resta, N. J. A. Sloane, and David W. Wilson,
  *The Comma Sequence: A Simple Sequence with Bizarre Properties*, The Fibonacci Quarterly
  62 (2024), no. 3, pp. 215–232, Theorems 5.5 and 5.6 (p. 223).
  https://www.mathstat.dal.ca/FQ/Papers/62-3/sloane05302024.pdf
* Lorenz J. Halbeisen, *Combinatorial Set Theory: With a Gentle Introduction to Forcing*,
  Springer, 2012, p. 2, and Gregory H. Moore, *Zermelo’s Axiom of Choice: Its Origins,
  Development, and Influence*, Dover, 2013, p. 233, for Kőnig's infinity lemma as cited in
  Theorem 5.6. The proof uses Mathlib's inverse-system formulation.
-/

namespace MetaMathlibExt

/-- **Every number at least the square of the base is a comma-child.** Let $b \ge 2$ and
$n \ge b^2$. Then there are a positive integer $k$ and a comma candidate digit $y$ of $k$ in
base $b$ with $n = k + b\,(k \bmod b) + y$, that is, $n$ is a comma-child of $k$.

Source: Éric Angelini, Michael S. Branicky, Giovanni Resta, N. J. A. Sloane, and
David W. Wilson, *The Comma Sequence: A Simple Sequence with Bizarre Properties*, The Fibonacci
Quarterly 62 (2024), no. 3, Theorem 5.5 (`fq-2024-sloane05302024-thm-5.5`). -/
public theorem exists_commaParent_of_sq_le (b n : ℕ) (hb : 2 ≤ b) (hn : b ^ 2 ≤ n) :
    ∃ k : ℕ, 0 < k ∧ ∃ y : Fin b, IsCommaCandidate b k y ∧ n = k + b * (k % b) + y.val := by
  let f := commaMsd b n
  have hf : f < b := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega : 0 < b))).2
    simpa only [Nat.pow_succ'] using Nat.lt_pow_succ_log_self hb n
  let x := (n - f) % b
  have hx : x < b := Nat.mod_lt _ (by omega)
  have hstep : b * x + f < n := calc
    b * x + f < b * x + b := Nat.add_lt_add_left hf _
    _ = b * (x + 1) := (Nat.mul_succ b x).symm
    _ ≤ b * b := Nat.mul_le_mul_left b hx
    _ ≤ n := by simpa only [Nat.pow_two] using hn
  let k := n - f - b * x
  have hsum : k + b * x = n - f := Nat.sub_add_cancel (by omega)
  have hmod : k % b = x := calc
    k % b = (k + b * x) % b := by simp
    _ = x := by rw [hsum]
  have hchild : k + b * (k % b) + f = n := by
    rw [hmod, hsum]
    omega
  refine ⟨k, Nat.sub_pos_of_lt (by omega), ⟨f, hf⟩, ?_, hchild.symm⟩
  change 0 < k + b * (k % b) + f ∧ commaMsd b (k + b * (k % b) + f) = f
  rw [hchild]
  exact ⟨by omega, rfl⟩

/-- **The comma-child graph has an infinite path.** For every base $b \ge 2$ there is a sequence
$a_0, a_1, \dots$ of positive integers such that for every $i$ there is a comma candidate digit
$y$ of $a_i$ in base $b$ with $a_{i+1} = a_i + b\,(a_i \bmod b) + y$, that is, each $a_{i+1}$ is
a comma-child of $a_i$.

Source: Éric Angelini, Michael S. Branicky, Giovanni Resta, N. J. A. Sloane, and
David W. Wilson, *The Comma Sequence: A Simple Sequence with Bizarre Properties*, The Fibonacci
Quarterly 62 (2024), no. 3, Theorem 5.6 (`fq-2024-sloane05302024-thm-5.6`). -/
public theorem exists_infinite_commaChild_path (b : ℕ) (hb : 2 ≤ b) :
    ∃ a : ℕ → ℕ, (∀ i, 0 < a i) ∧
      ∀ i, ∃ y : Fin b, IsCommaCandidate b (a i) y ∧ a (i + 1) = a i + b * (a i % b) + y.val := by
  classical
  let edge (m n : ℕ) : Prop := ∃ y : Fin b, IsCommaCandidate b m y ∧ n = m + b * (m % b) + y.val
  by_cases hloop : ∃ n : ℕ, 0 < n ∧ edge n n
  · obtain ⟨n, hn, he⟩ := hloop
    exact ⟨fun _ => n, fun _ => hn, fun _ => he⟩
  have hstep {m n : ℕ} (h : edge m n) : n < m + b ^ 2 := by
    obtain ⟨y, -, rfl⟩ := h
    calc
      _ < (m + b * (m % b)) + b := Nat.add_lt_add_left y.isLt _
      _ = m + b * (m % b + 1) := by rw [Nat.mul_succ, Nat.add_assoc]
      _ ≤ m + b ^ 2 := by
        rw [pow_two]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left b (Nat.mod_lt m (by omega))) m
  -- A path starts below b² and increases by less than b² per edge.
  let bound (i : ℕ) := b ^ 2 * (i + 1)
  have hpath (n : ℕ) (hn : 0 < n) :
      ∃ l, ∃ a : ℕ → ℕ, a l = n ∧ (∀ i ≤ l, 0 < a i ∧ a i < bound i) ∧
        ∀ i < l, edge (a i) (a (i + 1)) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hnb : n < b ^ 2
      · refine ⟨0, fun _ => n, rfl, ?_, by omega⟩
        intro i hi
        have : i = 0 := Nat.eq_zero_of_le_zero hi
        subst i
        exact ⟨hn, by simpa [bound] using hnb⟩
      · obtain ⟨k, hk, y, hy, hkn⟩ := exists_commaParent_of_sq_le b n hb (Nat.le_of_not_gt hnb)
        have he : edge k n := ⟨y, hy, hkn⟩
        have hlt : k < n := by
          refine lt_of_le_of_ne (by omega) ?_
          rintro rfl
          exact hloop ⟨k, hk, he⟩
        obtain ⟨l, a, hal, hab, hae⟩ := ih k hlt hk
        let a' (i : ℕ) := if i = l + 1 then n else a i
        have hlast : a' (l + 1) = n := by simp [a']
        have hprev (i : ℕ) (hi : i ≤ l) : a' i = a i := by
          simp [a', show i ≠ l + 1 by omega]
        refine ⟨l + 1, a', hlast, ?_, ?_⟩
        · intro i hi
          by_cases hi' : i = l + 1
          · subst i
            rw [hlast]
            refine ⟨hn, ?_⟩
            have hkl : k < bound l := hal ▸ (hab l le_rfl).2
            calc
              n < k + b ^ 2 := hstep he
              _ ≤ bound l + b ^ 2 := Nat.add_le_add_right hkl.le _
              _ = bound (l + 1) := by simp only [bound, Nat.mul_succ]
          · rw [hprev i (by omega)]
            exact hab i (by omega)
        · intro i hi
          by_cases hil : i = l
          · subst i
            rwa [hprev l le_rfl, hlast, hal]
          · rw [hprev i (by omega), hprev (i + 1) (by omega)]
            exact hae i (by omega)
  -- The levels of the inverse system are bounded tuples of l + 1 successive vertices.
  let level (l : ℕ) :=
    {a : (i : Fin (l + 1)) → Fin (bound i.val) //
      (∀ i, 0 < (a i).val) ∧ ∀ i : Fin l, edge (a i.castSucc).val (a i.succ).val}
  have hFinite (l : ℕ) : Finite (level l) := by
    dsimp [level]
    infer_instance
  have hNonempty (l : ℕ) : Nonempty (level l) := by
    have hpos : 0 < bound l := Nat.mul_pos (Nat.pow_pos (by omega : 0 < b)) (by omega)
    obtain ⟨m, a, hm, hab, hae⟩ := hpath (bound l) hpos
    have hlm : l ≤ m := by
      by_contra! hlm
      have hle : bound m ≤ bound l := Nat.mul_le_mul_left _ (by omega)
      exact (not_lt_of_ge hle) (hm ▸ (hab m le_rfl).2)
    have hidx (i : Fin (l + 1)) : i.val ≤ m := (Nat.le_of_lt_succ i.isLt).trans hlm
    exact ⟨⟨fun i => ⟨a i.val, (hab i.val (hidx i)).2⟩, fun i => (hab i.val (hidx i)).1,
      fun i => hae i.val (i.isLt.trans_le hlm)⟩⟩
  let restrict {i j : ℕ} (hij : i ≤ j) (a : level j) : level i :=
    ⟨fun k => a.val (Fin.castLE (Nat.succ_le_succ hij) k), fun k => a.property.1 _,
      fun k => a.property.2 (Fin.castLE hij k)⟩
  obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite restrict
    (by intro i a; rfl) (by intro i j k hij hjk a; rfl) (fun _ _ => Set.toFinite _)
  let a (i : ℕ) : ℕ := ((f i).val (Fin.last i)).val
  refine ⟨a, fun i => (f i).property.1 (Fin.last i), fun i => ?_⟩
  have ha : ((f (i + 1)).val (Fin.last i).castSucc).val = a i :=
    congrArg (fun g : level i => (g.val (Fin.last i)).val) (hf (Nat.le_succ i))
  have he := (f (i + 1)).property.2 (Fin.last i)
  change edge ((f (i + 1)).val (Fin.last i).castSucc).val (a (i + 1)) at he
  rwa [ha] at he

end MetaMathlibExt

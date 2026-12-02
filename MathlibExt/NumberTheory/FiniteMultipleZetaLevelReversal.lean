/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FiniteMultipleZetaLevelColoredFiniteMZVOneEqPowMulSumProd
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Lean.Elab.Tactic.Omega

/-!
# Reversal for finite multiple zeta values of level `N`

For a positive level `N`, an index of natural-number exponents, and a color map from `ZMod N`
to optional tuples of residues, reflecting an increasing summation tuple by `mᵢ ↦ p - mᵣ₊₁₋ᵢ`
reverses the exponents and complements the reversed colors in the residue of `p`. In `ZMod p`
the reflection contributes the sign `(-1)` to the power of the weight. The identity holds for
every prime `p`, including primes dividing `N`, since the formalized color map is defined on all
residues rather than only units. The same substitution allows zero exponents and the empty index.

## References

* Shin-ichiro Seki, *Regular Primes, Non-Wieferich Primes, and Finite Multiple Zeta Values of
  Level N*, INTEGERS 24 (2024), Article A22, pp. 1–14, Proposition 1(i), p. 5.
* For the uncolored reversal formula, cited by Seki: Michael E. Hoffman,
  *Quasi-symmetric functions and mod p multiple harmonic sums*, Kyushu J. Math. 69 (2015),
  345–366, Theorem 4.5; Jianqiang Zhao, *Wolstenholme type theorem for multiple harmonic sums*,
  Int. J. Number Theory 4 (2008), 73–106, Lemma 3.3.
-/

namespace MetaMathlibExt

open Filter

private def reverseTuple {p r : ℕ} (m : Fin r → Fin p) : Fin r → Fin p :=
  fun i => -(m (Fin.rev i))

private lemma reverseTuple_involutive {p r : ℕ} :
    Function.Involutive (reverseTuple (p := p) (r := r)) := by
  intro m
  funext i
  simp [reverseTuple]

private lemma reverseTuple_val {p r : ℕ} (m : Fin r → Fin p) (i : Fin r)
    (h : 0 < (m (Fin.rev i)).val) : (reverseTuple m i).val = p - (m (Fin.rev i)).val := by
  have hi := (m (Fin.rev i)).isLt
  rw [reverseTuple, Fin.val_neg', Nat.mod_eq_of_lt (by omega)]

/-- **Reversal for finite multiple zeta values of level $N$.** Let $N \ge 1$, let
$k = (k_1, \dots, k_r)$ be a tuple of natural numbers of weight $w = k_1 + \dots + k_r$, and let
$c$ be a color map, which sends each $a \in \mathbb{Z}/N\mathbb{Z}$ either to $\emptyset$ or to a
tuple in $(\mathbb{Z}/N\mathbb{Z})^r$. Write $k^{\leftarrow} = (k_r, \dots, k_1)$, and let
$c^{\leftarrow}$ be the color map with $c^{\leftarrow}(a) = (a - \alpha_r, \dots, a - \alpha_1)$
when $c(a) = (\alpha_1, \dots, \alpha_r)$ and $c^{\leftarrow}(a) = \emptyset$ when
$c(a) = \emptyset$. Then for all but finitely many primes $p$, the $p$-components of the finite
multiple zeta values of level $N$ with these color maps satisfy
$\zeta^{c}_{\mathcal{A},N}(k)_p = (-1)^w \zeta^{c^{\leftarrow}}_{\mathcal{A},N}(k^{\leftarrow})_p$
in $\mathbb{Z}/p\mathbb{Z}$.

Source: Seki, *Regular Primes, Non-Wieferich Primes, and Finite Multiple Zeta Values of
Level N*, INTEGERS 24 (2024), Article A22, Proposition 1 (`integers-2024-A22-prop-1`). -/
public theorem finiteMZVColored_eq_neg_one_pow_mul_reverse {N r : ℕ} (hN : 0 < N)
    (k : Fin r → ℕ) (c : ZMod N → Option (Fin r → ZMod N)) :
    ∀ᶠ p in atTop, p.Prime →
      finiteMZVColored p N k c = (-1) ^ (∑ i, k i) *
        finiteMZVColored p N (k ∘ Fin.rev) (fun a => (c a).map fun β i => a - β (Fin.rev i)) := by
  classical
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  refine Eventually.of_forall fun p hp => ?_
  let : Fact p.Prime := ⟨hp⟩
  let revColor : (Fin r → ZMod (N + 1)) → (Fin r → ZMod (N + 1)) :=
    fun β i => (p : ZMod (N + 1)) - β i.rev
  have hColor (d : Option (Fin r → ZMod (N + 1))) : (d.map revColor).map revColor = d := by
    cases d with
    | none => rfl
    | some β =>
      apply congrArg some
      funext i
      simp [revColor]
  let selected (d : Option (Fin r → ZMod (N + 1))) (m : Fin r → Fin p) : Prop :=
    (∀ i j, i < j → m i < m j) ∧ (∀ i, 0 < (m i).val) ∧
      some (fun i => ((m i).val : ZMod (N + 1))) = d
  have reflect_selected {d m} (hm : selected d m) :
      selected (d.map revColor) (reverseTuple m) := by
    obtain ⟨hmono, hpos, hres⟩ := hm
    have hval i := reverseTuple_val m i (hpos i.rev)
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      have h : (m j.rev).val < (m i.rev).val := hmono _ _ (Fin.rev_lt_rev.mpr hij)
      have hi := (m i.rev).isLt
      rw [Fin.lt_def, hval i, hval j]
      omega
    · intro i
      rw [hval i]
      exact Nat.sub_pos_of_lt (m i.rev).isLt
    · rw [← hres]
      apply congrArg some
      funext i
      change ((reverseTuple m i).val : ZMod (N + 1)) =
        (p : ZMod (N + 1)) - ((m i.rev).val : ZMod (N + 1))
      rw [hval i, Nat.cast_sub (m i.rev).isLt.le]
  simp only [finiteMZVColored_eq_sum_ite, ← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_nbij' reverseTuple reverseTuple
    ?_ ?_ (fun m _ => reverseTuple_involutive m) (fun m _ => reverseTuple_involutive m) ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    exact reflect_selected hm
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    have hm' : selected ((c (p : ZMod (N + 1))).map revColor) m := hm
    simpa only [hColor] using reflect_selected hm'
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    have hfactor (i : Fin r) :
        (((m i).val : ZMod p)⁻¹) ^ k i = (-1 : ZMod p) ^ k i *
          (((reverseTuple m i.rev).val : ZMod p)⁻¹) ^ k i := by
      rw [reverseTuple_val m i.rev (by simpa only [Fin.rev_rev] using hm.2.1 i), Fin.rev_rev,
        Nat.cast_sub (m i).isLt.le, ZMod.natCast_self, zero_sub, inv_neg, ← mul_pow,
        neg_one_mul, neg_neg]
    simp_rw [hfactor]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Fintype.prod_equiv Fin.revPerm _ _ (fun i => by simp)

end MetaMathlibExt

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.InvariantTheory.ConstrainedMonomial.Residues
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic

/-!
# Elementary generators and algebraic independence
-/

@[expose] public noncomputable section
open MvPolynomial
namespace ConstrainedMonomial
variable {F I : Type*} [Field F] [Fintype I]

def productPower (I F : Type*) [Fintype I] [Field F] (q : ℕ) : MvPolynomial I F :=
  monomial (uniform I q) 1
lemma product_formula (q : ℕ) : productPower I F q = ∏ i : I, (X i) ^ q := by
  rw [productPower, monomial_eq, Finsupp.prod_fintype _ _ (by simp)]; simp [uniform_apply]
lemma product_pow (q k : ℕ) : productPower I F q ^ k = productPower I F (q * k) := by
  simp only [product_formula, ← Finset.prod_pow, ← pow_mul]
lemma full_top (d : ℕ) : expand d (esymm I F (Fintype.card I)) = productPower I F d := by
  rw [esymm, ← Finset.card_univ, Finset.powersetCard_self, Finset.sum_singleton, map_prod,
    product_formula]; simp

variable (F) (n d q : ℕ)
def elementary (i : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) F :=
  expand d (esymm _ _ (i.val + 1))
def family (j : Option (Fin n)) : MvPolynomial (Fin (n + 1)) F :=
  j.elim (productPower _ F q) (fun i => elementary F n d i.castSucc)

lemma elementary_last : elementary F n d (Fin.last n) = productPower _ F d := by
  unfold elementary; simpa using full_top (I := Fin (n + 1)) (F := F) d

private lemma independent_old (hd : 0 < d) : AlgebraicIndependent F (elementary F n d) := by
  let n' := n + 1
  let E := esymmAlgHom (Fin n') F n'
  have e : aeval (elementary F n d) = (expand d).comp ((symmetricSubalgebra _ _).val.comp E) := by
    ext1 i; rw [aeval_X]; change _ = expand d ((esymmAlgHom (Fin n') F n' (X i)).val)
    rw [esymmAlgHom_apply, aeval_X]; rfl
  rw [algebraicIndependent_iff_injective_aeval, e]
  exact (expand_injective hd).comp (Subtype.val_injective.comp (esymmAlgHom_fin_injective F le_rfl))

/-- **The constrained elementary generators are algebraically independent.** For $n+1$
variables the first $n$ elementary symmetric polynomials in their $d$th powers, together
with the $q$th power of the product of all variables, satisfy no polynomial relation, when
$d=qk$ and $q,k>0$. The statement does not require the phases to exist in the field.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.7, printed pp. 325–326, for the polynomial
presentation in the prime-field case. The independence statement over any field is derived here. -/
lemma independent (k : ℕ) (hq : 0 < q) (hk : 0 < k) :
    AlgebraicIndependent F (family F n (q * k) q) := by
  let t := productPower (Fin (n + 1)) F q
  let low (i : Fin n) := elementary F n (q * k) i.castSucc
  have full := (independent_old F n (q * k) (Nat.mul_pos hq hk)).comp finSuccEquivLast.symm
    finSuccEquivLast.symm.injective
  have he : elementary F n (q * k) ∘ finSuccEquivLast.symm = fun j : Option (Fin n) =>
      j.elim (t ^ k) low := by
    funext j; cases j with
    | none => simp [t, elementary_last, product_pow]
    | some i => simp [low, finSuccEquivLast_symm_some]
  rw [he] at full
  obtain ⟨a, b⟩ := AlgebraicIndependent.option_iff.mp full
  exact AlgebraicIndependent.option_iff.mpr ⟨a, fun h => b (h.pow k)⟩

lemma lower_mem (j : Fin n) :
    elementary F n d j.castSucc ∈ (aeval (R := F) (family F n d q)).range :=
  ⟨X (some j), aeval_X ..⟩
lemma product_mem : productPower (Fin (n + 1)) F q ∈ (aeval (R := F) (family F n d q)).range :=
  ⟨X none, aeval_X ..⟩

lemma old_mem (k : ℕ) (i : Fin (n + 1)) : elementary F n (q * k) i ∈
    (aeval (R := F) (family F n (q * k) q)).range := by
  induction i using Fin.lastCases with
  | last => rw [elementary_last, ← product_pow]; exact Subalgebra.pow_mem _ (product_mem ..) _
  | cast i => exact lower_mem ..

lemma symmetric_mem (k : ℕ) (v : symmetricSubalgebra (Fin (n + 1)) F) : expand (q * k) v.val ∈
    (aeval (R := F) (family F n (q * k) q)).range := by
  obtain ⟨p, rfl⟩ := (esymmAlgHom_fin_bijective F (n + 1)).2 v
  rw [esymmAlgHom_apply]
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C c, by simp⟩
  | add f g hf hg => simpa using Subalgebra.add_mem _ hf hg
  | mul_X f i hf => simp only [map_mul, aeval_X]; exact Subalgebra.mul_mem _ hf (old_mem F n q k i)

end ConstrainedMonomial

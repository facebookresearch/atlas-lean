/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.PruferBounded.Coordinates
import Mathlib.Tactic

/-!
# The standard generator for prime coefficients
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Abelian AddCommGroup
universe w
namespace AddCommGrpCat.PruferBounded
variable (p : ℕ) [Fact p.Prime] [HasExt.{w} AddCommGrpCat.{0}]

/-- **First Ext from the Prüfer group to the cyclic group of prime order.**
For a prime $p$, the abelian group of extension classes of the Prüfer $p$-group by
$\mathbb Z/p$ is isomorphic to $\mathbb Z/p$. The Prüfer group is the subgroup of the
rationals modulo the integers consisting of residues killed by a power of $p$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 6, printed p. 320. -/
def primeEquiv : Ext.{w} (of (primaryComponent (AddCircle (1 : ℚ)) p)) (of (ZMod p)) 1 ≃+ ZMod p :=
  boundedEquiv p 1 _ (fun x => by simpa only [pow_one] using ZModModule.char_nsmul_eq_zero p x)

/-- **Multiplication by the prime represents the class of one.**
Consider the extension of the Prüfer $p$-group by $\mathbb Z/p$ whose middle group is
again the Prüfer group and whose quotient map is multiplication by $p$. Identify the
kernel by sending the residue of $1$ to $1/p$ modulo the integers. With this marking, its
extension class corresponds to $1\in\mathbb Z/p$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 6, printed p. 320, for the Ext computation. The marked class is derived here. -/
lemma primeClass_read : primeEquiv.{w} p (push p 1 _
    (ofHom (ZMod.ringEquivCongr (pow_one p)).toAddEquiv.toAddMonoidHom)) = 1 := by
  unfold primeEquiv
  rw [read_push]; exact (ZMod.ringEquivCongr (pow_one p)).map_one

lemma primeClass_order : addOrderOf (push.{w} p 1 _
    (ofHom (ZMod.ringEquivCongr (pow_one p)).toAddEquiv.toAddMonoidHom)) = p := by
  rw [← (primeEquiv p).addOrderOf_eq, primeClass_read, ZMod.addOrderOf_one]

lemma nonzero_primeClass : push.{w} p 1 _
    (ofHom (ZMod.ringEquivCongr (pow_one p)).toAddEquiv.toAddMonoidHom) ≠ 0 := by
  intro h; have e := primeClass_read.{w} p; rw [h, map_zero] at e
  exact zero_ne_one e

omit [HasExt.{w} AddCommGrpCat.{0}] in
/-- **The multiplication sequence with nontrivial cyclic kernel does not split.**
For $p$ prime and $r>0$, the short exact sequence given by multiplication by $p^r$ on
the Prüfer group, with its cyclic kernel, has no splitting in the category of abelian groups.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 6, printed p. 320, for the prime-coefficient Ext calculation. The absence of
a splitting for these marked sequences is derived here. -/
lemma nonsplit (r : ℕ) (hr : 0 < r) : IsEmpty (sequenceRow p r).Splitting := by
  let _ : Fact (1 < p ^ r) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
  refine ⟨fun s => ?_⟩
  have h := s.f_r
  rw [hom_eq_zero p r _ (ZModModule.char_nsmul_eq_zero (p ^ r)) s.r, Limits.comp_zero] at h
  exact (zero_ne_one : (0 : ZMod (p ^ r)) ≠ 1) (ConcreteCategory.congr_hom h 1)

end AddCommGrpCat.PruferBounded

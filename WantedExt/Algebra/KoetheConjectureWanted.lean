/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Köthe's conjecture

G. Köthe (1930); stated in arXiv:1912.12159 (Self-injective von Neumann regular rings and Köthe's
Conjecture), Introduction.
-/
module

public import Mathlib.RingTheory.TwoSidedIdeal.Lattice
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Algebra.KoetheConjectureWanted

/-- Köthe's conjecture: a ring with no nonzero nil two-sided ideal has no nonzero nil one-sided
(left or right) ideal. One-sided ideals are additive subgroups closed under multiplication on one
side. Stated for unital associative rings, which is equivalent to the original non-unital
formulation (Dorroh extension; Lam, First Course, 10.28). -/
def conjecture : Prop :=
  ∀ (R : Type) [Ring R],
    (∀ I : TwoSidedIdeal R, (∀ x ∈ I, IsNilpotent x) → I = ⊥) →
    ∀ L : AddSubgroup R, ((∀ r x : R, x ∈ L → r * x ∈ L) ∨ (∀ r x : R, x ∈ L → x * r ∈ L)) →
      (∀ x ∈ L, IsNilpotent x) → L = ⊥

/--
**Negation of Köthe's conjecture, as a statement.** There exist a ring $R$ (associative, with
identity) in which every two-sided ideal consisting of nilpotent elements is zero, and a nonzero
additive subgroup $L$ of $R$ consisting of nilpotent elements such that $rx \in L$ for all $r \in R$
and $x \in L$, or $xr \in L$ for all $r \in R$ and $x \in L$.

Smoktunowicz (2006, §2) writes that "Köthe conjectured that a ring R with no nonzero nil (two-sided)
ideals would also have no nonzero nil one-sided ideals" and that "This conjecture is still open
despite the attention of many noncommutative algebraists". The unrefereed preprint T. Adamczewski,
B. Böhmler and R. Marczinzik, "A counterexample to Köthe's conjecture and a question of Rowen",
arXiv:2609.07996 (2026), claims a counterexample to Köthe's conjecture in the form "In a ring R, the
sum of two nil left ideals is nil" (Conjecture 1.1 and Theorem 1.1). The unrefereed preprint B.
Greenfeld, G. King and L. Vendramin, "The Köthe conjecture via point modules", arXiv:2609.15080
(2026), claims "a finitely generated, graded, nil algebra, admitting a point module, and therefore
refuting the Köthe Conjecture" (Theorem 1.1).

Source: G. Köthe, Die Struktur der Ringe, deren Restklassenring nach dem Radikal vollständig
reduzibel ist, Math. Z. 32 (1930), 161–186, https://doi.org/10.1007/BF01194626; A. Smoktunowicz,
Some results in noncommutative ring theory, in Proceedings of the International Congress of
Mathematicians (Madrid, 2006), Vol. II, European Mathematical Society, 2006, 259–269, §2,
https://doi.org/10.4171/022-2/12; T. Adamczewski, B. Böhmler and R. Marczinzik, A counterexample to
Köthe's conjecture and a question of Rowen, arXiv:2609.07996 (2026),
https://arxiv.org/abs/2609.07996; B. Greenfeld, G. King and L. Vendramin, The Köthe conjecture via
point modules, arXiv:2609.15080 (2026), https://arxiv.org/abs/2609.15080.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Algebra.KoetheConjectureWanted

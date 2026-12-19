/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Basic.Complex.Basic

@[expose] public noncomputable section

universe w

namespace WantedExt.RepresentationTheory.SL2ThreeOperatorsWanted

open LieAlgebra.SpecialLinear

/-- **Commutator Lie bracket on complex linear endomorphisms.** The Lie ring structure on
$\mathrm{End}_{\mathbb{C}}(V)$ with bracket $[a,b]=ab-ba$.

Source: B. Conrad, *Representations of $\mathfrak{sl}_2$*, Math 210C handout, Stanford
University, §1, p. 1, https://math.stanford.edu/~conrad/210CPage/handouts/sl2rep.pdf. -/
instance moduleEndLieRing (V : Type w) [AddCommGroup V] [Module ℂ V] :
    LieRing (Module.End ℂ V) :=
  LieRing.ofAssociativeRing

/-- **The indices $0$ and $1$ of $\mathrm{Fin}\,2$ are distinct.** Used to form the matrix unit
in position $(1,2)$. -/
theorem fin2_zero_ne_one : (0 : Fin 2) ≠ (1 : Fin 2) := by decide

/-- **The indices $1$ and $0$ of $\mathrm{Fin}\,2$ are distinct.** Used to form the matrix unit
in position $(2,1)$. -/
theorem fin2_one_ne_zero : (1 : Fin 2) ≠ (0 : Fin 2) := by decide

/-- **The raising generator $e$ of $\mathfrak{sl}_2(\mathbb{C})$.** The matrix unit in position
$(1,2)$, as an element of the traceless $2\times 2$ complex matrices.

Source: J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013),
Chapter I, §8.28, p. 86, https://www.jmilne.org/math/CourseNotes/LAG.pdf. -/
def e : ↥(sl (Fin 2) ℂ) := single (0 : Fin 2) (1 : Fin 2) fin2_zero_ne_one (1 : ℂ)

/-- **The lowering generator $f$ of $\mathfrak{sl}_2(\mathbb{C})$.** The matrix unit in position
$(2,1)$, as an element of the traceless $2\times 2$ complex matrices.

Source: J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013),
Chapter I, §8.28, p. 86, https://www.jmilne.org/math/CourseNotes/LAG.pdf. -/
def f : ↥(sl (Fin 2) ℂ) := single (1 : Fin 2) (0 : Fin 2) fin2_one_ne_zero (1 : ℂ)

/-- **The diagonal generator $h$ of $\mathfrak{sl}_2(\mathbb{C})$.** The diagonal matrix
$\operatorname{diag}(1,-1)$, as an element of the traceless $2\times 2$ complex matrices.

Source: J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013),
Chapter I, §8.28, p. 86, https://www.jmilne.org/math/CourseNotes/LAG.pdf. -/
def h : ↥(sl (Fin 2) ℂ) := singleSubSingle (0 : Fin 2) (1 : Fin 2) (1 : ℂ)

/-- **A representation of $\mathfrak{sl}_2$ in three operators.** Fix a complex vector space $V$.
There is a bijection between complex Lie algebra representations of
$\mathfrak{sl}_2(\mathbb{C})$, the traceless $2\times 2$ complex matrices with the commutator
bracket, on $V$ and triples $(E,F,H)$ of complex linear endomorphisms of $V$ satisfying
$[H,E]=2E$, $[H,F]=-2F$ and $[E,F]=H$. The forward map sends a representation $\rho$ to
$(\rho e, \rho f, \rho h)$, where $e$, $f$ and $h$ are the matrix units in positions $(1,2)$
and $(2,1)$ and $\operatorname{diag}(1,-1)$; conversely, every such triple comes from a unique
representation sending $e,f,h$ to $E,F,H$.

Sources: B. Conrad, *Representations of $\mathfrak{sl}_2$*, Math 210C handout, Stanford
University, §1, p. 1, https://math.stanford.edu/~conrad/210CPage/handouts/sl2rep.pdf;
A. Kirillov, Jr., *Introduction to Lie Groups and Lie Algebras*, author-hosted book draft,
§4.8, (4.5), p. 62 (bracket relations) and §5.1, Example 5.3, Theorem 5.4 and Corollary 5.5,
p. 72 (the identification of Lie representations with enveloping-algebra modules; Example 5.3
has a misprint in its first relation, so the brackets are as in (4.5)),
https://www.math.stonybrook.edu/~kirillov/liegroups/liegroups.pdf;
J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013),
Chapter I, §8.28, p. 86, https://www.jmilne.org/math/CourseNotes/LAG.pdf. -/
public def_wanted sl2ThreeOperators (V : Type w) [AddCommGroup V] [Module ℂ V] :
    { F : (↥(sl (Fin 2) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ V) ≃
      { p : Module.End ℂ V × Module.End ℂ V × Module.End ℂ V //
        ⁅p.2.2, p.1⁆ = (2 : ℂ) • p.1 ∧
        ⁅p.2.2, p.2.1⁆ = (-2 : ℂ) • p.2.1 ∧
        ⁅p.1, p.2.1⁆ = p.2.2 } //
      ∀ ρ, (F ρ).val = (ρ e, ρ f, ρ h) }

end WantedExt.RepresentationTheory.SL2ThreeOperatorsWanted

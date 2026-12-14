/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.Algebra.Group.Even
public import MathlibExt.GroupTheory.BurnsidePaqbReduction
public import MathlibExt.LinearAlgebra.Matrix.JordanBlock

@[expose] public section

namespace WantedExt.RepresentationTheory.GL2ConjugacyClassesFiniteFieldOddWanted

open BurnsidePaqb (conjClass)
open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted (jordanBlock)

/-- **Hyperbolic representative.** For $x, y \in F$, the hyperbolic representative is
$\mathrm{hyperbolicMatrix}\,x\,y = \mathrm{diag}(x, y)$, the $2 \times 2$ diagonal matrix with
diagonal entries $x$ and $y$.

Sources: P. Etingof et al., _Introduction to representation theory_, §5.25.1; A. Prasad,
_Representations of $\mathrm{GL}_2(\mathbb{F}_q)$ and $\mathrm{SL}_2(\mathbb{F}_q)$_, §2.1, Table 1.
-/
def hyperbolicMatrix {F : Type*} [Zero F] (x y : F) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.diagonal ![x, y]

/-- **Elliptic representative.** For $e, u, v \in F$, the elliptic representative is
$\mathrm{ellipticMatrix}\,e\,u\,v =
\left(\begin{smallmatrix}u & e v \\ v & u\end{smallmatrix}\right)$.

Sources: P. Etingof et al., _Introduction to representation theory_, §5.25.1; A. Prasad,
_Representations of $\mathrm{GL}_2(\mathbb{F}_q)$ and $\mathrm{SL}_2(\mathbb{F}_q)$_, §2.1, Table 1;
E. Kowalski, _Representation theory_, §4.6.4, (4.44). -/
def ellipticMatrix {F : Type*} [Mul F] (e u v : F) : Matrix (Fin 2) (Fin 2) F :=
  !![u, e * v; v, u]

/-- **Conjugacy classes of $\mathrm{GL}_2$ over a finite field of odd order.** Let
$F = \mathbb{F}_q$ be a finite field of odd order $q$ and $G = \mathrm{GL}_2(F)$. Fix a nonsquare
$\varepsilon \in F^\times$. Every element of $G$ is conjugate to exactly one of: a scalar $xI$
($x \in F^\times$); a single Jordan block of size two with eigenvalue $x \in F^\times$; a diagonal
matrix $\mathrm{diag}(x, y)$ with $x, y \in F^\times$ distinct, up to interchange; or
$\left(\begin{smallmatrix}u & \varepsilon v \\ v & u\end{smallmatrix}\right)$ with $u \in F$,
$v \in F^\times$, up to sign of $v$. The class sizes are $1$, $q^2 - 1$, $q^2 + q$, $q^2 - q$,
and the numbers of classes are $q - 1$, $q - 1$, $(q-1)(q-2)/2$, $q(q-1)/2$.

Sources: P. Etingof et al., _Introduction to representation theory_, §5.25.1, pp. 136–137;
A. Prasad, _Representations of $\mathrm{GL}_2(\mathbb{F}_q)$ and $\mathrm{SL}_2(\mathbb{F}_q)$_,
§2.1, pp. 7–8, Table 1; E. Kowalski, _Representation theory_, §4.6.4, (4.44) and Remark 4.6.8(1),
p. 174; Remark 4.6.12(2), p. 181. -/
public theorem_wanted gl2_conjugacy_classes_finite_field_odd
  (F : Type*) [Field F] [Fintype F] [DecidableEq F] [Fintype (GL (Fin 2) F)]
  (q : ℕ) (hq : Fintype.card F = q) (hodd : Odd q)
  (ε : Fˣ) (hε : ¬ IsSquare (ε : F)) :
  (∀ g : GL (Fin 2) F,
    (∃ x : Fˣ, IsConj g (Matrix.GeneralLinearGroup.scalar (Fin 2) x)) ∨
    (∃ x : Fˣ, ∃ h : GL (Fin 2) F,
      (h : Matrix (Fin 2) (Fin 2) F) = jordanBlock 2 (x : F) ∧ IsConj g h) ∨
    (∃ x y : Fˣ, x ≠ y ∧ ∃ h : GL (Fin 2) F,
      (h : Matrix (Fin 2) (Fin 2) F) = hyperbolicMatrix (x : F) (y : F) ∧ IsConj g h) ∨
    (∃ u : F, ∃ v : Fˣ, ∃ h : GL (Fin 2) F,
      (h : Matrix (Fin 2) (Fin 2) F) = ellipticMatrix (ε : F) u (v : F) ∧ IsConj g h)) ∧
  (∀ x : Fˣ, (conjClass (Matrix.GeneralLinearGroup.scalar (Fin 2) x)).card = 1) ∧
  (∀ x : Fˣ, ∀ h : GL (Fin 2) F,
    (h : Matrix (Fin 2) (Fin 2) F) = jordanBlock 2 (x : F) →
    (conjClass h).card = q ^ 2 - 1) ∧
  (∀ x y : Fˣ, x ≠ y → ∀ h : GL (Fin 2) F,
    (h : Matrix (Fin 2) (Fin 2) F) = hyperbolicMatrix (x : F) (y : F) →
    (conjClass h).card = q ^ 2 + q) ∧
  (∀ u : F, ∀ v : Fˣ, ∀ h : GL (Fin 2) F,
    (h : Matrix (Fin 2) (Fin 2) F) = ellipticMatrix (ε : F) u (v : F) →
    (conjClass h).card = q ^ 2 - q) ∧
  (∀ x y : Fˣ, IsConj (Matrix.GeneralLinearGroup.scalar (Fin 2) x)
    (Matrix.GeneralLinearGroup.scalar (Fin 2) y) → x = y) ∧
  (∀ x y : Fˣ, ∀ h1 h2 : GL (Fin 2) F,
    (h1 : Matrix (Fin 2) (Fin 2) F) = jordanBlock 2 (x : F) →
    (h2 : Matrix (Fin 2) (Fin 2) F) = jordanBlock 2 (y : F) →
    IsConj h1 h2 → x = y) ∧
  (∀ x1 y1 x2 y2 : Fˣ, x1 ≠ y1 → x2 ≠ y2 → ∀ h1 h2 : GL (Fin 2) F,
    (h1 : Matrix (Fin 2) (Fin 2) F) = hyperbolicMatrix (x1 : F) (y1 : F) →
    (h2 : Matrix (Fin 2) (Fin 2) F) = hyperbolicMatrix (x2 : F) (y2 : F) →
    IsConj h1 h2 → (x1 = x2 ∧ y1 = y2) ∨ (x1 = y2 ∧ y1 = x2)) ∧
  (∀ u1 u2 : F, ∀ v1 v2 : Fˣ, ∀ h1 h2 : GL (Fin 2) F,
    (h1 : Matrix (Fin 2) (Fin 2) F) = ellipticMatrix (ε : F) u1 (v1 : F) →
    (h2 : Matrix (Fin 2) (Fin 2) F) = ellipticMatrix (ε : F) u2 (v2 : F) →
    IsConj h1 h2 → u1 = u2 ∧ ((v1 : F) = (v2 : F) ∨ (v1 : F) = -(v2 : F))) ∧
  (∀ x : Fˣ, ∀ y : Fˣ, ∀ h : GL (Fin 2) F,
    (h : Matrix (Fin 2) (Fin 2) F) = jordanBlock 2 (y : F) →
    ¬ IsConj (Matrix.GeneralLinearGroup.scalar (Fin 2) x) h) ∧
  (∀ x : Fˣ, ∀ y1 y2 : Fˣ, y1 ≠ y2 → ∀ h : GL (Fin 2) F,
    (h : Matrix (Fin 2) (Fin 2) F) = hyperbolicMatrix (y1 : F) (y2 : F) →
    ¬ IsConj (Matrix.GeneralLinearGroup.scalar (Fin 2) x) h) ∧
  (∀ x : Fˣ, ∀ u : F, ∀ v : Fˣ, ∀ h : GL (Fin 2) F,
    (h : Matrix (Fin 2) (Fin 2) F) = ellipticMatrix (ε : F) u (v : F) →
    ¬ IsConj (Matrix.GeneralLinearGroup.scalar (Fin 2) x) h) ∧
  (∀ x : Fˣ, ∀ y1 y2 : Fˣ, y1 ≠ y2 → ∀ h1 h2 : GL (Fin 2) F,
    (h1 : Matrix (Fin 2) (Fin 2) F) = jordanBlock 2 (x : F) →
    (h2 : Matrix (Fin 2) (Fin 2) F) = hyperbolicMatrix (y1 : F) (y2 : F) →
    ¬ IsConj h1 h2) ∧
  (∀ x : Fˣ, ∀ u : F, ∀ v : Fˣ, ∀ h1 h2 : GL (Fin 2) F,
    (h1 : Matrix (Fin 2) (Fin 2) F) = jordanBlock 2 (x : F) →
    (h2 : Matrix (Fin 2) (Fin 2) F) = ellipticMatrix (ε : F) u (v : F) →
    ¬ IsConj h1 h2) ∧
  (∀ x1 x2 : Fˣ, ∀ u : F, ∀ v : Fˣ, x1 ≠ x2 → ∀ h1 h2 : GL (Fin 2) F,
    (h1 : Matrix (Fin 2) (Fin 2) F) = hyperbolicMatrix (x1 : F) (x2 : F) →
    (h2 : Matrix (Fin 2) (Fin 2) F) = ellipticMatrix (ε : F) u (v : F) →
    ¬ IsConj h1 h2) ∧
  (∃ S : Finset (GL (Fin 2) F), S.card = q - 1 ∧
    (∀ h ∈ S, ∃ x : Fˣ, h = Matrix.GeneralLinearGroup.scalar (Fin 2) x) ∧
    (∀ h1 ∈ S, ∀ h2 ∈ S, IsConj h1 h2 → h1 = h2) ∧
    (∀ g : GL (Fin 2) F, (∃ x : Fˣ, IsConj g (Matrix.GeneralLinearGroup.scalar (Fin 2) x)) →
      ∃ h ∈ S, IsConj g h)) ∧
  (∃ S : Finset (GL (Fin 2) F), S.card = q - 1 ∧
    (∀ h ∈ S, ∃ x : Fˣ, (h : Matrix (Fin 2) (Fin 2) F) = jordanBlock 2 (x : F)) ∧
    (∀ h1 ∈ S, ∀ h2 ∈ S, IsConj h1 h2 → h1 = h2) ∧
    (∀ g : GL (Fin 2) F,
      (∃ x : Fˣ, ∃ h : GL (Fin 2) F,
        (h : Matrix (Fin 2) (Fin 2) F) = jordanBlock 2 (x : F) ∧ IsConj g h) →
      ∃ h ∈ S, IsConj g h)) ∧
  (∃ S : Finset (GL (Fin 2) F), S.card = ((q - 1) * (q - 2)) / 2 ∧
    (∀ h ∈ S, ∃ x y : Fˣ, x ≠ y ∧
      (h : Matrix (Fin 2) (Fin 2) F) = hyperbolicMatrix (x : F) (y : F)) ∧
    (∀ h1 ∈ S, ∀ h2 ∈ S, IsConj h1 h2 → h1 = h2) ∧
    (∀ g : GL (Fin 2) F,
      (∃ x y : Fˣ, x ≠ y ∧ ∃ h : GL (Fin 2) F,
        (h : Matrix (Fin 2) (Fin 2) F) = hyperbolicMatrix (x : F) (y : F) ∧ IsConj g h) →
      ∃ h ∈ S, IsConj g h)) ∧
  (∃ S : Finset (GL (Fin 2) F), S.card = (q * (q - 1)) / 2 ∧
    (∀ h ∈ S, ∃ u : F, ∃ v : Fˣ,
      (h : Matrix (Fin 2) (Fin 2) F) = ellipticMatrix (ε : F) u (v : F)) ∧
    (∀ h1 ∈ S, ∀ h2 ∈ S, IsConj h1 h2 → h1 = h2) ∧
    (∀ g : GL (Fin 2) F,
      (∃ u : F, ∃ v : Fˣ, ∃ h : GL (Fin 2) F,
        (h : Matrix (Fin 2) (Fin 2) F) = ellipticMatrix (ε : F) u (v : F) ∧ IsConj g h) →
      ∃ h ∈ S, IsConj g h))

end WantedExt.RepresentationTheory.GL2ConjugacyClassesFiniteFieldOddWanted

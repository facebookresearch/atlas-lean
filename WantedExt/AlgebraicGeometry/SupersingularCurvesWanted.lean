/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.Algebraic.StraightLineProgram
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import MathlibExt.AlgebraicGeometry.EllipticCurve.IsogenyPointMap
public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointTransport
public import MathlibExt.NumberTheory.ModularForms.SupersingularJSet

set_option autoImplicit false

/-!
# Supersingular elliptic curves and isogenies

Let `p` be a prime and `F̄ₚ = AlgebraicClosure (ZMod p)`. This file states, without proof, results
on supersingular elliptic curves over `F̄ₚ` (`WeierstrassCurve.Affine.IsSupersingular`) and on
isogenies between elliptic curves over `F̄ₚ`: nonzero `WeierstrassCurve.Isogeny`s, with the point
map, kernel, separability and dual of `MathlibExt.AlgebraicGeometry.EllipticCurve.IsogenyPointMap`.

* There are `⌊p / 12⌋ + ε` supersingular `j`-invariants (`ModularCurve.ssJSet p`), `ε ∈ {0, 1, 2}`.
* A nonzero isogeny is a group homomorphism on points; a separable one has degree equal to the
  order of its kernel; a nonzero isogeny has a dual (`WeierstrassCurve.Isogeny.IsDual`).
* Every finite subgroup `G` is the kernel of a separable isogeny, unique up to an isomorphism of
  the codomain (a Weierstrass variable change), and given by Vélu's formulas.
* Straight-line programs over `F̄ₚ` (`Cslib.Complexity.Algebraic.StraightLineProgram`) whose
  number of steps, that is of field additions, subtractions and multiplications, is polynomial in
  `|G|` compute that isogeny and its codomain.

That every supersingular curve is isomorphic over `F̄ₚ` to a curve defined over `GaloisField p 2`
is proved: `WeierstrassCurve.Affine.IsSupersingular.exists_variableChange_eq_map`.

## References

* David Jao, Luca De Feo, "Towards Quantum-Resistant Cryptosystems from Supersingular Elliptic
  Curve Isogenies", PQCrypto (2011); section numbers of the authors' report CACR 2011-32.
* Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press
  (2012); extended and corrected version 2.0 of Chapters 9 and 25, author's copy (numbering of the
  extended version).
* Luca De Feo, "Mathematics of Isogeny Based Cryptography", lecture notes, arXiv:1711.04062v1
  (2017).
* Andrew V. Sutherland, *18.783 Elliptic Curves*, MIT lecture notes, Spring 2021, Lecture 5:
  Isogeny kernels and division polynomials.
-/

attribute [local instance] Classical.decEq

@[expose] public section

namespace WantedExt.AlgebraicGeometry.SupersingularCurves

open WeierstrassCurve

/-- **The number of supersingular $j$-invariants.** Let $p$ be a prime. There is
$\epsilon \in \{0, 1, 2\}$ such that the set of supersingular $j$-invariants in
$\overline{\mathbb{F}}_p$, an algebraic closure of $\mathbb{Z}/p\mathbb{Z}$
(`ModularCurve.ssJSet p`: the $j$ such that every elliptic curve over $\overline{\mathbb{F}}_p$
with $j$-invariant $j$ is supersingular), has exactly $\lfloor p/12 \rfloor + \epsilon$ elements
(`Set.encard`, so the set is finite).

Source: Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press
(2012); extended and corrected version 2.0 of Chapter 9, author's copy (numbering of the extended
version), Theorem 9.11.12, item 1; Luca De Feo, "Mathematics of Isogeny Based Cryptography",
lecture notes, arXiv:1711.04062v1 (2017), Theorem 47, item 2, for $p \ge 5$. -/
public theorem_wanted exists_encard_ssJSet_eq (p : ℕ) [Fact p.Prime] :
    ∃ ε ∈ ({0, 1, 2} : Set ℕ), (ModularCurve.ssJSet p).encard = ((p / 12 + ε : ℕ) : ℕ∞)

/-- **Isogenies are group homomorphisms.** Let $p$ be a prime and let $\varphi : E \to E'$ be an
isogeny of elliptic curves over $\overline{\mathbb{F}}_p$, an algebraic closure of
$\mathbb{Z}/p\mathbb{Z}$, that is, a nonzero (non-constant) `WeierstrassCurve.Isogeny`. Then its
map on points (`WeierstrassCurve.Isogeny.pointMap`) is a group homomorphism:
$$\varphi(P + Q) = \varphi(P) + \varphi(Q) \quad \text{for all }
P, Q \in E(\overline{\mathbb{F}}_p).$$
The hypothesis $\varphi \ne 0$ restricts the statement to isogenies in the sense of a non-constant
map; the zero isogeny, which sends every point to $O$, satisfies the conclusion as well.

Source: David Jao, Luca De Feo, "Towards Quantum-Resistant Cryptosystems from Supersingular
Elliptic Curve Isogenies", PQCrypto (2011), Section 2 (numbering of the authors' report
CACR 2011-32); Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University
Press (2012); extended and corrected version 2.0 of Chapter 9, author's copy (numbering of the
extended version), Theorem 9.2.1. -/
public theorem_wanted pointMap_add {p : ℕ} [Fact p.Prime]
    {E E' : WeierstrassCurve (AlgebraicClosure (ZMod p))} [E.IsElliptic] [E'.IsElliptic]
    (φ : Isogeny E E') (_hφ : φ ≠ 0) (P Q : E.toAffine.Point) :
    φ.pointMap (P + Q) = φ.pointMap P + φ.pointMap Q

/-- **The degree of a separable isogeny is the order of its kernel.** Let $p$ be a prime and let
$\varphi : E \to E'$ be a separable isogeny of elliptic curves over $\overline{\mathbb{F}}_p$, an
algebraic closure of $\mathbb{Z}/p\mathbb{Z}$ (`WeierstrassCurve.Isogeny.IsSeparable`, which
includes $\varphi \ne 0$). Then
$$\deg \varphi = |\ker \varphi|,$$
with the degree `WeierstrassCurve.Isogeny.degree` and the kernel
`WeierstrassCurve.Isogeny.kernel`, counted by `Set.encard` (so the kernel is finite).

Source: David Jao, Luca De Feo, "Towards Quantum-Resistant Cryptosystems from Supersingular
Elliptic Curve Isogenies", PQCrypto (2011), Section 2 (numbering of the authors' report
CACR 2011-32); Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University
Press (2012); extended and corrected version 2.0 of Chapter 9, author's copy (numbering of the
extended version), Lemma 9.6.4; Luca De Feo, "Mathematics of Isogeny Based Cryptography", lecture
notes, arXiv:1711.04062v1 (2017), Definition 24, item 3. -/
public theorem_wanted encard_kernel_eq_degree {p : ℕ} [Fact p.Prime]
    {E E' : WeierstrassCurve (AlgebraicClosure (ZMod p))} [E.IsElliptic] [E'.IsElliptic]
    (φ : Isogeny E E') (hφ : φ.IsSeparable) :
    φ.kernel.encard = φ.degree

/-- **Existence of the dual isogeny.** Let $p$ be a prime and let $\varphi : E \to E'$ be an
isogeny of elliptic curves over $\overline{\mathbb{F}}_p$, an algebraic closure of
$\mathbb{Z}/p\mathbb{Z}$, that is, a nonzero (non-constant) `WeierstrassCurve.Isogeny`. Then
$\varphi$ has a dual: a `WeierstrassCurve.Isogeny` $\hat\varphi : E' \to E$ with
$$\hat\varphi \circ \varphi = [\deg \varphi]$$
as rational maps (`WeierstrassCurve.Isogeny.IsDual`): the composite
`WeierstrassCurve.Isogeny.comp` is the point $(\deg \varphi) \cdot (x, y)$ of $E$ over its function
field, where $(x, y)$ is the generic point. The hypothesis $\varphi \ne 0$ restricts the statement
to isogenies in the sense of a non-constant map; for $\varphi = 0$ both sides are $0$ for every
$\hat\varphi$.

Source: David Jao, Luca De Feo, "Towards Quantum-Resistant Cryptosystems from Supersingular
Elliptic Curve Isogenies", PQCrypto (2011), Section 2 (numbering of the authors' report
CACR 2011-32); Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University
Press (2012); extended and corrected version 2.0 of Chapter 9, author's copy (numbering of the
extended version), Theorem 9.6.21; Luca De Feo, "Mathematics of Isogeny Based Cryptography",
lecture notes, arXiv:1711.04062v1 (2017), Theorem 26. -/
public theorem_wanted exists_isDual {p : ℕ} [Fact p.Prime]
    {E E' : WeierstrassCurve (AlgebraicClosure (ZMod p))} [E.IsElliptic] [E'.IsElliptic]
    (φ : Isogeny E E') (_hφ : φ ≠ 0) :
    ∃ φ' : Isogeny E' E, φ.IsDual φ'

/-- **Every finite subgroup is the kernel of a separable isogeny.** Let $p$ be a prime, let $E$ be
an elliptic curve over $\overline{\mathbb{F}}_p$, an algebraic closure of $\mathbb{Z}/p\mathbb{Z}$,
and let $G \subseteq E(\overline{\mathbb{F}}_p)$ be a finite subgroup. Then there are an elliptic
curve $E'$ over $\overline{\mathbb{F}}_p$ and a separable isogeny $\varphi : E \to E'$
(`WeierstrassCurve.Isogeny.IsSeparable`, which includes $\varphi \ne 0$) with kernel
$\ker \varphi = G$ (`WeierstrassCurve.Isogeny.kernel`).

Source: David Jao, Luca De Feo, "Towards Quantum-Resistant Cryptosystems from Supersingular
Elliptic Curve Isogenies", PQCrypto (2011), Section 2 (numbering of the authors' report
CACR 2011-32); Andrew V. Sutherland, *18.783 Elliptic Curves*, MIT lecture notes, Spring 2021,
Lecture 5: Isogeny kernels and division polynomials, Theorem 5.11. -/
public theorem_wanted exists_isSeparable_kernel_eq {p : ℕ} [Fact p.Prime]
    (E : WeierstrassCurve (AlgebraicClosure (ZMod p))) [E.IsElliptic]
    (G : AddSubgroup E.toAffine.Point) (hG : (G : Set E.toAffine.Point).Finite) :
    ∃ (E' : WeierstrassCurve (AlgebraicClosure (ZMod p))) (_ : E'.IsElliptic) (φ : Isogeny E E'),
      φ.IsSeparable ∧ φ.kernel = G

/-- **The separable isogeny with a given kernel is unique up to isomorphism of the codomain.** Let
$p$ be a prime, let $E$, $E_1$ and $E_2$ be elliptic curves over $\overline{\mathbb{F}}_p$, an
algebraic closure of $\mathbb{Z}/p\mathbb{Z}$, and let $\varphi_1 : E \to E_1$ and
$\varphi_2 : E \to E_2$ be separable isogenies (`WeierstrassCurve.Isogeny.IsSeparable`) with the
same kernel, $\ker \varphi_1 = \ker \varphi_2$, such as two separable isogenies with kernel a given
finite subgroup $G$. Then $\varphi_2 = \lambda \circ \varphi_1$ for an isomorphism
$\lambda : E_1 \to E_2$: there is a variable change $C = (u, r, s, t)$ over
$\overline{\mathbb{F}}_p$ with $C \cdot E_2 = E_1$ such that $\varphi_2(P) = \lambda(\varphi_1(P))$
for every $P \in E(\overline{\mathbb{F}}_p)$, where $\lambda$ is the bijection
$E_1(\overline{\mathbb{F}}_p) \to E_2(\overline{\mathbb{F}}_p)$ of $C$
(`WeierstrassCurve.Affine.Point.equivOfVariableChangeEq`), which fixes $O$ and sends $(x, y)$ to
$(u^2 x + r, u^3 y + u^2 s x + t)$.

Source: David Jao, Luca De Feo, "Towards Quantum-Resistant Cryptosystems from Supersingular
Elliptic Curve Isogenies", PQCrypto (2011), Section 2 (numbering of the authors' report
CACR 2011-32); Andrew V. Sutherland, *18.783 Elliptic Curves*, MIT lecture notes, Spring 2021,
Lecture 5: Isogeny kernels and division polynomials, Theorem 5.11 and its proof sketch. -/
public theorem_wanted exists_variableChange_of_kernel_eq {p : ℕ} [Fact p.Prime]
    {E E₁ E₂ : WeierstrassCurve (AlgebraicClosure (ZMod p))} [E.IsElliptic] [E₁.IsElliptic]
    [E₂.IsElliptic] (φ₁ : Isogeny E E₁) (φ₂ : Isogeny E E₂) (hφ₁ : φ₁.IsSeparable)
    (hφ₂ : φ₂.IsSeparable) (hker : φ₁.kernel = φ₂.kernel) :
    ∃ (C : VariableChange (AlgebraicClosure (ZMod p))) (h : C • E₂ = E₁),
      ∀ P : E.toAffine.Point,
        φ₂.pointMap P = Affine.Point.equivOfVariableChangeEq h (φ₁.pointMap P)

/-- **Vélu's formulas.** Let $p$ be a prime, let $E$ be an elliptic curve over
$\overline{\mathbb{F}}_p$, an algebraic closure of $\mathbb{Z}/p\mathbb{Z}$, with Weierstrass
equation $y^2 + a_1 x y + a_3 y = x^3 + a_2 x^2 + a_4 x + a_6$, and let
$G \subseteq E(\overline{\mathbb{F}}_p)$ be a finite subgroup. Let $G_2$ be the set of points of
$G$ of order $2$, and let $G_1 \subseteq G$ be such that $G$ is the disjoint union of $\{O\}$,
$G_2$, $G_1$ and $\{-Q : Q \in G_1\}$: in Lean, $G_1$ and $-G_1$ are disjoint, and the points of
$G$ are exactly $O$, the points of $G_2$ and of $G_1$, and the negatives of the points of $G_1$.
For a point $Q = (x_Q, y_Q)$ of $G_1 \cup G_2$ put
$$F_x(Q) = 3x_Q^2 + 2a_2x_Q + a_4 - a_1y_Q, \qquad F_y(Q) = -2y_Q - a_1x_Q - a_3, \qquad
u(Q) = F_y(Q)^2,$$
let $t(Q) = F_x(Q)$ if $Q \in G_2$ and $t(Q) = 2F_x(Q) - a_1F_y(Q)$ if $Q \in G_1$, and put
$t(G) = \sum_{Q \in G_1 \cup G_2} t(Q)$ and $w(G) = \sum_{Q \in G_1 \cup G_2} (u(Q) + x_Qt(Q))$.
Then the curve
$$\tilde E : Y^2 + a_1XY + a_3Y = X^3 + a_2X^2 + (a_4 - 5t(G))X
+ a_6 - (a_1^2 + 4a_2)t(G) - 7w(G)$$
is an elliptic curve, and there is a separable isogeny $\varphi : E \to \tilde E$
(`WeierstrassCurve.Isogeny.IsSeparable`) with kernel $\ker \varphi = G$
(`WeierstrassCurve.Isogeny.kernel`) that sends every point $P = (x, y)$ of
$E(\overline{\mathbb{F}}_p)$ with $P \notin G$ to $(X, Y)$, where
$$X = x + \sum_{Q \in G_1 \cup G_2} \left(\frac{t(Q)}{x - x_Q} + \frac{u(Q)}{(x - x_Q)^2}\right),$$
$$Y = y - \sum_{Q \in G_1 \cup G_2} \left(u(Q)\frac{2y + a_1x + a_3}{(x - x_Q)^3}
+ t(Q)\frac{a_1(x - x_Q) + y - y_Q}{(x - x_Q)^2}
+ \frac{a_1u(Q) - F_x(Q)F_y(Q)}{(x - x_Q)^2}\right).$$

Source: Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press
(2012); extended and corrected version 2.0 of Chapter 25, author's copy (numbering of the extended
version), Theorem 25.1.6. -/
public theorem_wanted exists_isSeparable_kernel_eq_velu {p : ℕ} [Fact p.Prime]
    (E : WeierstrassCurve (AlgebraicClosure (ZMod p))) [E.IsElliptic]
    (G : AddSubgroup E.toAffine.Point) (G₁ G₂ : Finset E.toAffine.Point)
    (hG₂ : ∀ Q, Q ∈ G₂ ↔ Q ∈ G ∧ Q ≠ 0 ∧ 2 • Q = 0) (hG₁ : ∀ Q ∈ G₁, -Q ∉ G₁)
    (hG : ∀ Q, Q ∈ G ↔ Q = 0 ∨ Q ∈ G₂ ∨ Q ∈ G₁ ∨ -Q ∈ G₁) :
    let Fx : E.toAffine.Point → AlgebraicClosure (ZMod p) :=
      fun Q ↦ 3 * Q.xc ^ 2 + 2 * E.a₂ * Q.xc + E.a₄ - E.a₁ * Q.yc
    let Fy : E.toAffine.Point → AlgebraicClosure (ZMod p) :=
      fun Q ↦ -2 * Q.yc - E.a₁ * Q.xc - E.a₃
    let u : E.toAffine.Point → AlgebraicClosure (ZMod p) := fun Q ↦ Fy Q ^ 2
    let t : E.toAffine.Point → AlgebraicClosure (ZMod p) :=
      fun Q ↦ if Q ∈ G₂ then Fx Q else 2 * Fx Q - E.a₁ * Fy Q
    let tG := ∑ Q ∈ G₁ ∪ G₂, t Q
    let wG := ∑ Q ∈ G₁ ∪ G₂, (u Q + Q.xc * t Q)
    let E' : WeierstrassCurve (AlgebraicClosure (ZMod p)) :=
      ⟨E.a₁, E.a₂, E.a₃, E.a₄ - 5 * tG, E.a₆ - (E.a₁ ^ 2 + 4 * E.a₂) * tG - 7 * wG⟩
    ∃ (_ : E'.IsElliptic) (φ : Isogeny E E'), φ.IsSeparable ∧ φ.kernel = G ∧
      ∀ P ∉ G,
        (φ.pointMap P).xc =
            P.xc + ∑ Q ∈ G₁ ∪ G₂, (t Q / (P.xc - Q.xc) + u Q / (P.xc - Q.xc) ^ 2) ∧
        (φ.pointMap P).yc = P.yc - ∑ Q ∈ G₁ ∪ G₂,
            (u Q * (2 * P.yc + E.a₁ * P.xc + E.a₃) / (P.xc - Q.xc) ^ 3 +
              t Q * (E.a₁ * (P.xc - Q.xc) + P.yc - Q.yc) / (P.xc - Q.xc) ^ 2 +
              (E.a₁ * u Q - Fx Q * Fy Q) / (P.xc - Q.xc) ^ 2)

/-- **Straight-line programs of polynomial length compute the isogeny with a given kernel.** Let
$p$ be a prime and $\overline{\mathbb{F}}_p$ an algebraic closure of $\mathbb{Z}/p\mathbb{Z}$.
Time is counted in field operations: a straight-line program over $\overline{\mathbb{F}}_p$
(`Cslib.Complexity.Algebraic.StraightLineProgram`) performs one addition, subtraction or
multiplication of $\overline{\mathbb{F}}_p$ per step, each charged one tick by its run, while
constants and reading inputs are free; it has no division, so it returns a quotient as a numerator
and a denominator. There are, for each $m \in \mathbb{N}$, straight-line programs $C_m$ and $I_m$
over $\overline{\mathbb{F}}_p$ whose total number of steps is polynomial in $m$
(`Cslib.PolynomiallyBounded`) with the following property. Let $E$ be an elliptic curve over
$\overline{\mathbb{F}}_p$ with coefficients $a_1, a_2, a_3, a_4, a_6$, let
$G \subseteq E(\overline{\mathbb{F}}_p)$ be a subgroup of order $m + 1$, and let
$Q_0, \dots, Q_{m-1}$ be the points of $G \setminus \{O\}$, in any order. The input of $C_m$ is
$a_1, a_2, a_3, a_4, a_6$ and the coordinates $x(Q_i), y(Q_i)$; let $c_0, \dots, c_4$ be its
output. Then $E' : y^2 + c_0 x y + c_2 y = x^3 + c_1 x^2 + c_3 x + c_4$ is an elliptic curve, and
there is a separable isogeny $\varphi : E \to E'$ (`WeierstrassCurve.Isogeny.IsSeparable`) with
kernel $\ker \varphi = G$ such that, for every $P \in E(\overline{\mathbb{F}}_p)$ with
$P \notin G$, the program $I_m$, given the input of $C_m$ and the coordinates $x(P), y(P)$,
returns $n_x, d_x, n_y, d_y$ with
$$d_x \ne 0, \qquad d_y \ne 0, \qquad x(\varphi(P)) = n_x / d_x, \qquad
y(\varphi(P)) = n_y / d_y.$$
The programs depend only on $m$, and in any way: the family $m \mapsto (C_m, I_m)$ need not be
computable and its constants are arbitrary elements of $\overline{\mathbb{F}}_p$, so this is a
non-uniform bound, weaker than a polynomial-time algorithm; bit complexity is not stated.

Source: Luca De Feo, "Mathematics of Isogeny Based Cryptography", lecture notes,
arXiv:1711.04062v1 (2017), Section 12, Problem 1 and the paragraph after it, for curves
$y^2 = x^3 + ax + b$; Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge
University Press (2012); extended and corrected version 2.0 of Chapter 25, author's copy
(numbering of the extended version), Theorem 25.1.6; David Jao, Luca De Feo, "Towards
Quantum-Resistant Cryptosystems from Supersingular Elliptic Curve Isogenies", PQCrypto (2011),
Sections 4.2 and 4.3 (numbering of the authors' report CACR 2011-32). The sources do not prove
this statement: they count the field operations of an algorithm, divisions included, and state no
bound on straight-line programs. -/
public theorem_wanted exists_straightLineProgram_isogeny {p : ℕ} [Fact p.Prime] :
    ∃ (codomain : (m : ℕ) → Cslib.Complexity.Algebraic.StraightLineProgram
        (AlgebraicClosure (ZMod p)) (Fin 5 ⊕ Fin m × Fin 2) (Fin 5) 0)
      (image : (m : ℕ) → Cslib.Complexity.Algebraic.StraightLineProgram
        (AlgebraicClosure (ZMod p)) ((Fin 5 ⊕ Fin m × Fin 2) ⊕ Fin 2) (Fin 4) 0),
      Cslib.PolynomiallyBounded (fun m ↦ (codomain m).length + (image m).length) ∧
      ∀ (E : WeierstrassCurve (AlgebraicClosure (ZMod p))) [E.IsElliptic]
        (G : AddSubgroup E.toAffine.Point) (m : ℕ)
        (e : Fin m ≃ {Q : E.toAffine.Point // Q ∈ G ∧ Q ≠ 0}),
        let x : Fin 5 ⊕ Fin m × Fin 2 → AlgebraicClosure (ZMod p) :=
          Sum.elim ![E.a₁, E.a₂, E.a₃, E.a₄, E.a₆] fun iq ↦ ![(e iq.1).1.xc, (e iq.1).1.yc] iq.2
        ∃ (E' : WeierstrassCurve (AlgebraicClosure (ZMod p))) (_ : E'.IsElliptic)
          (φ : Isogeny E E'),
          ![E'.a₁, E'.a₂, E'.a₃, E'.a₄, E'.a₆] = ((codomain m).run x Fin.elim0).ret ∧
          φ.IsSeparable ∧ φ.kernel = G ∧
          ∀ P ∉ G,
            let y := ((image m).run (Sum.elim x ![P.xc, P.yc]) Fin.elim0).ret
            y 1 ≠ 0 ∧ y 3 ≠ 0 ∧ (φ.pointMap P).xc = y 0 / y 1 ∧ (φ.pointMap P).yc = y 2 / y 3

end WantedExt.AlgebraicGeometry.SupersingularCurves

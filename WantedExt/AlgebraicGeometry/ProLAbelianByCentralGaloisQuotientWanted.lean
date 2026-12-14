/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.LocallyConstant.Basic

/-! # The maximal pro-ℓ abelian-by-central Galois quotient

For a field $F$ and a natural number $\ell$, the maximal pro-$\ell$ quotient $\mathcal G_F$ of
the absolute Galois group, its topological abelianization $\mathcal G_F^a$, the quotient
$\mathcal G_F^c$ by the closure of $[\mathcal G_F, \overline{[\mathcal G_F, \mathcal G_F]}]$, and
the image $\Delta_F$ of the closed commutator subgroup in $\mathcal G_F^c$. The wanted statement
is Kummer duality for $\mathcal G_F^a$.

## References

* [F. Bogomolov and Y. Tschinkel, *Introduction to birational anabelian
  geometry*][bogomolov2012introduction]
* [J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*][neukirch2020cohomology]
-/

@[expose] public section

open scoped commutatorElement

namespace WantedExt.AlgebraicGeometry.ProLAbelianByCentralGaloisQuotientWanted

section Groups

variable (G : Type*) [Group G] [TopologicalSpace G]

/-- **Kernel of the maximal pro-$\ell$ quotient.** For a topological group $G$ and a natural
number $\ell$, the intersection of the open normal subgroups of $G$ whose index is a power of
$\ell$.

Source: [J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*
(§III.5, Definition 3.5.3 and Proposition 3.5.4, p. 190)][neukirch2020cohomology], for the full
class of finite $\ell$-groups. -/
def proKernel (ℓ : ℕ) : Subgroup G :=
  ⨅ N : {N : OpenNormalSubgroup G // ∃ k : ℕ, N.toSubgroup.index = ℓ ^ k}, N.1.toSubgroup

instance (ℓ : ℕ) : (proKernel G ℓ).Normal :=
  Subgroup.normal_iInf_normal fun N => N.1.isNormal'

/-- **Maximal pro-$\ell$ quotient.** For a topological group $G$ and a natural number $\ell$,
the quotient of $G$ by the intersection of its open normal subgroups of index a power of $\ell$
(`proKernel`), with the quotient topology. Neukirch, Schmidt and Wingberg define the maximal
pro-$\ell$ factor group of a profinite group as the projective limit of the quotients $G/U$ over
these subgroups $U$; the definition here takes the quotient of $G$ by their intersection.

Source: [J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*
(§III.5, Definition 3.5.3, p. 190)][neukirch2020cohomology], for the full class of finite
$\ell$-groups. -/
abbrev MaxProQuotient (ℓ : ℕ) : Type _ := G ⧸ proKernel G ℓ

end Groups

section LowerCentral

variable (H : Type*) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- **Third closed lower central term.** For a topological group $H$, the closure of the
commutator subgroup $[H, \overline{[H, H]}]$ of $H$ with the closure of its own commutator
subgroup.

Source: [F. Bogomolov and Y. Tschinkel, *Introduction to birational anabelian geometry*
(Introduction, $G^c = G/[[G, G], G]$, pp. 21–22)][bogomolov2012introduction]. -/
def closedLowerCentralThree : Subgroup H :=
  (⁅(⊤ : Subgroup H), (commutator H).topologicalClosure⁆).topologicalClosure

instance : (closedLowerCentralThree H).Normal :=
  Subgroup.is_normal_topologicalClosure _

/-- **Abelian-by-central quotient.** For a topological group $H$, the quotient of $H$ by the
closure of $[H, \overline{[H, H]}]$ (`closedLowerCentralThree`), with the quotient topology.

Source: [F. Bogomolov and Y. Tschinkel, *Introduction to birational anabelian geometry*
(Introduction, $G^c = G/[[G, G], G]$, pp. 21–22)][bogomolov2012introduction]. -/
abbrev AbelianByCentral : Type _ := H ⧸ closedLowerCentralThree H

/-- **Kernel of the abelian-by-central quotient onto the abelianization.** For a topological
group $H$, the image in `AbelianByCentral H` of the closure of the commutator subgroup of $H$,
that is, $\overline{[H, H]} / \overline{[H, \overline{[H, H]}]}$.

Source: [F. Bogomolov and Y. Tschinkel, *Introduction to birational anabelian geometry*
(Introduction, the exact sequence $1 \to Z \to G^c \to G^a \to 1$,
p. 21)][bogomolov2012introduction]. -/
def centralKernel : Subgroup (AbelianByCentral H) :=
  (commutator H).topologicalClosure.map (QuotientGroup.mk' (closedLowerCentralThree H))

end LowerCentral

section Fields

variable (F : Type*) [Field F] (ℓ : ℕ)

/-- **Maximal pro-$\ell$ Galois quotient $\mathcal G_F$.** For a field $F$ and a natural number
$\ell$, the maximal pro-$\ell$ quotient (`MaxProQuotient`) of the absolute Galois group of $F$
with the Krull topology.

Source: [F. Bogomolov and Y. Tschinkel, *Introduction to birational anabelian geometry*
(Introduction, the maximal pro-$\ell$ quotient $\mathcal G_K$ of $G_K$,
p. 19)][bogomolov2012introduction]. -/
abbrev galoisProL : Type _ := MaxProQuotient (Field.absoluteGaloisGroup F) ℓ

/-- **Maximal pro-$\ell$ abelian Galois quotient $\mathcal G_F^a$.** For a field $F$ and a
natural number $\ell$, the topological abelianization of `galoisProL F ℓ`: its quotient by the
closure of its commutator subgroup.

Source: [F. Bogomolov and Y. Tschinkel, *Introduction to birational anabelian geometry*
(Introduction, $G^a = G/[G, G]$, p. 21; §3, $\mathcal G^a_K$,
p. 32)][bogomolov2012introduction]. -/
abbrev galoisAbelian : Type _ := TopologicalAbelianization (galoisProL F ℓ)

/-- **Maximal pro-$\ell$ abelian-by-central Galois quotient $\mathcal G_F^c$.** For a field $F$
and a natural number $\ell$, the quotient of `galoisProL F ℓ` by the closure of
$[\mathcal G_F, \overline{[\mathcal G_F, \mathcal G_F]}]$ (`AbelianByCentral`).

Source: [F. Bogomolov and Y. Tschinkel, *Introduction to birational anabelian geometry*
(Introduction, $\mathcal G^c_K = \mathcal G_K/[[\mathcal G_K, \mathcal G_K], \mathcal G_K]$,
pp. 21–22)][bogomolov2012introduction]. -/
abbrev galoisAbelianByCentral : Type _ := AbelianByCentral (galoisProL F ℓ)

/-- **The subgroup $\Delta_F$.** For a field $F$ and a natural number $\ell$, the image in
`galoisAbelianByCentral F ℓ` of the closed commutator subgroup of `galoisProL F ℓ`
(`centralKernel`).

Source: [F. Bogomolov and Y. Tschinkel, *Introduction to birational anabelian geometry*
(Introduction, the exact sequence $1 \to Z \to G^c \to G^a \to 1$,
p. 21)][bogomolov2012introduction]. -/
abbrev galoisCentralKernel : Subgroup (galoisAbelianByCentral F ℓ) :=
  centralKernel (galoisProL F ℓ)

end Fields

/-- **Kummer duality for $\mathcal G_F^a$.** Let $F$ be a field and $\ell$ a prime with
$\ell \ne 0$ in $F$, and suppose that $F$ contains a primitive $\ell^n$-th root of unity for
every $n$ (`HasEnoughRootsOfUnity`). Then for every $n$ there is a pairing $P$ of $F^\times$ and
$\mathcal G_F^a$ with values in the $\ell^n$-th roots of unity of $F$ such that:

* for every $f \in F^\times$, every $\sigma$ in the absolute Galois group and every $\alpha$ in
  the algebraic closure with $\alpha^{\ell^n} = f$, $\sigma(\alpha) = P(f, \bar\sigma)\,\alpha$,
  where $\bar\sigma$ is the class of $\sigma$ in $\mathcal G_F^a$;
* each $P(f, \cdot)$ is locally constant, and $P$ is multiplicative in each argument;
* $P(f, \cdot)$ is trivial exactly when $f$ is an $\ell^n$-th power in $F^\times$, and
  $P(\cdot, a)$ is trivial exactly when $a$ is an $\ell^n$-th power in $\mathcal G_F^a$;
* every locally constant homomorphism from $\mathcal G_F^a$ to the $\ell^n$-th roots of unity is
  $P(f, \cdot)$ for some $f$, and every homomorphism from $F^\times$ to them is $P(\cdot, a)$ for
  some $a$.

Source: [F. Bogomolov and Y. Tschinkel, *Introduction to birational anabelian geometry*
(§3, Theorem 10 and the explicit pairing after it, p. 32)][bogomolov2012introduction]. The
source states Kummer duality in this mod $\ell^n$ form; the page's form
$\mathcal G^a \cong \operatorname{Hom}(F^\times, \mathbb Z_\ell(1))$ is not stated here. -/
public theorem_wanted kummer_duality (F : Type*) [Field F] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hchar : (ℓ : F) ≠ 0) (hμ : ∀ n : ℕ, HasEnoughRootsOfUnity F (ℓ ^ n)) (n : ℕ) :
    ∃ P : Fˣ → galoisAbelian F ℓ → rootsOfUnity (ℓ ^ n) F,
      (∀ (f : Fˣ) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (α : AlgebraicClosure F),
        α ^ (ℓ ^ n) = algebraMap F (AlgebraicClosure F) (f : F) →
          σ α = algebraMap F (AlgebraicClosure F)
              ((P f (QuotientGroup.mk (QuotientGroup.mk (σ : Field.absoluteGaloisGroup F) :
                galoisProL F ℓ)) : Fˣ) : F) * α) ∧
      (∀ f, IsLocallyConstant (P f)) ∧
      (∀ f g a, P (f * g) a = P f a * P g a) ∧
      (∀ f a c, P f (a * c) = P f a * P f c) ∧
      (∀ f : Fˣ, (∀ a, P f a = 1) ↔ ∃ g : Fˣ, f = g ^ (ℓ ^ n)) ∧
      (∀ a : galoisAbelian F ℓ, (∀ f, P f a = 1) ↔ ∃ c : galoisAbelian F ℓ, a = c ^ (ℓ ^ n)) ∧
      (∀ χ : galoisAbelian F ℓ →* rootsOfUnity (ℓ ^ n) F, IsLocallyConstant ⇑χ →
        ∃ f : Fˣ, ∀ a, P f a = χ a) ∧
      ∀ ψ : Fˣ →* rootsOfUnity (ℓ ^ n) F, ∃ a : galoisAbelian F ℓ, ∀ f, P f a = ψ f

end WantedExt.AlgebraicGeometry.ProLAbelianByCentralGaloisQuotientWanted

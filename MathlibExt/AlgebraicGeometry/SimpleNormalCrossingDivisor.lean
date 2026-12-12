/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import MathlibExt.AlgebraicGeometry.CartierIdealModels
public import MathlibExt.AlgebraicGeometry.NormalCrossingsModels
public import MathlibExt.AlgebraicGeometry.Variety

@[expose] public noncomputable section

/-!
# Simple normal crossing divisors, after Kollár

The definitions of §3 of J. Kollár, "Resolution of singularities – Seattle lecture",
arXiv:math/0508332v3, around simple normal crossing (snc) divisors: snc divisors and subvarieties
having simple normal crossings with them (Definition 24), locally monomial ideal sheaves (16),
blow-ups and trivial and empty blow-ups (Notation 19, Warning 20), exceptional sets, total
exceptional sets, centres having simple normal crossings with a divisor and total transforms
(Definition 25), blow-up sequences (Definition 29) and their pull-backs (30.1), and blow-up
sequence functors and their commuting with smooth morphisms and with change of fields
(Definition 31, 34.1 and 34.2); together with the $\mathbb{Q}$-divisors, their round-downs and
divisors with snc support of R. Lazarsfeld, "A short course on multiplier ideals",
arXiv:0901.0651v1, pp. 2–3, and H. Esnault and E. Viehweg, *Lectures on Vanishing Theorems*, the
opening of Lecture 2 and Notation 3.1 a), b) and d).

## Conventions

* A closed subscheme of a scheme $X$ is an ideal sheaf `X.IdealSheafData`. Its inverse image under
  a morphism $h \colon Y \to X$, Kollár's inverse image ideal sheaf $h^{*} I = h^{-1} I \cdot
  \mathcal{O}_Y$ (Notation 15), is `IdealSheafData.comap`, the ideal sheaf of the fibre product
  $Z \times_X Y$.
* The components of a reduced divisor $E$ are the irreducible components of its subscheme, each
  with its reduced closed subscheme structure (`NormalCrossingsModels.componentIdeal`).
* The condition of Definition 24 is imposed at the closed points of $X$, where the local ring has
  the dimension of $X$ there; the number of local coordinates is the Krull dimension of the local
  ring, so the definition is applied to each connected component of a smooth variety whose
  components have different dimensions.
* The blow-up $\pi_{Z,X} \colon B_Z X \to X$ is characterized by its universal property: the
  inverse image of $Z$ is an effective Cartier divisor, and every morphism to $X$ along which the
  inverse image of $Z$ is an effective Cartier divisor factors uniquely through it (The Stacks
  Project, Lemma 31.33.5, Tag 0806). It is determined up to unique isomorphism over $X$.
* Blow-up sequences are data, and an equality $B(Y, h^{*} I, h^{-1}(E)) = h^{*} B(X, I, E)$ of
  blow-up sequences is read as the existence of the identifying isomorphisms: a chain of
  cartesian squares, which Kollár notes is unique (34).
-/

namespace MathlibExt.AlgebraicGeometry.SimpleNormalCrossingDivisor

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace
open MathlibExt.AlgebraicGeometry.CartierIdealModels
open MathlibExt.AlgebraicGeometry.NormalCrossingsModels

universe u

/-! ### Local coordinates -/

/-- **Regular system of parameters.** Let $R$ be a local ring with maximal ideal $\mathfrak{m}$.
Elements $z_1, \dots, z_n$ of $R$ form a *regular system of parameters*, or *local coordinates*
(Kollár, Definition 24), if they generate $\mathfrak{m}$ and their number $n$ is the Krull
dimension of $R$. -/
def IsRegularSystemOfParameters {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ}
    (z : Fin n → R) : Prop :=
  Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R ∧ ringKrullDim R = n

/-- **A closed subscheme cut out by germs near a point.** Let $X$ be a scheme, $x \in X$ a point,
$Z \subset X$ the closed subscheme with ideal sheaf $\mathcal{I}$, and $g_1, \dots, g_s$ elements of
the local ring $\mathcal{O}_{x,X}$. Then $Z = (g_1 = \dots = g_s = 0)$ *near* $x$ if there are an
affine open neighbourhood $U$ of $x$ and sections $f_1, \dots, f_s \in \mathcal{O}_X(U)$ whose germs
at $x$ are $g_1, \dots, g_s$ and which generate $\mathcal{I}(U)$, that is, $Z \cap U$ is the closed
subscheme $V(f_1, \dots, f_s)$ of $U$. For $s = 0$ the condition is $\mathcal{I}(U) = 0$. -/
def IsCutOutNear {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) {s : ℕ}
    (g : Fin s → X.presheaf.stalk x) : Prop :=
  ∃ (U : X.affineOpens) (hx : x ∈ U.1) (f : Fin s → Γ(X, U.1)),
    (∀ t, (X.presheaf.germ U.1 x hx).hom (f t) = g t) ∧ I.ideal U = Ideal.span (Set.range f)

/-- **Simple normal crossing coordinates at a point.** Let $X$ be a scheme, $E \subset X$ a closed
subscheme with irreducible components $E_i$, each taken with its reduced closed subscheme
structure, and $x \in X$ a point. Elements $z_1, \dots, z_n$ of $\mathcal{O}_{x,X}$ are *snc
coordinates for $E$ at $x$* (Kollár, Definition 24, conditions (1)–(3)) if they form a regular
system of parameters of $\mathcal{O}_{x,X}$ and there is an assignment $i \mapsto c(i)$ of an index
$c(i) \in \{1, \dots, n\}$ to each component $E_i$ that contains $x$, such that $E_i = (z_{c(i)} =
0)$ near $x$ (`IsCutOutNear`) for each such $E_i$, and $c(i) \ne c(i')$ for distinct components
$E_i \ne E_{i'}$ that both contain $x$. Components not containing $x$ are not constrained. -/
def IsSNCCoordinatesAt {X : Scheme.{u}} (E : X.IdealSheafData) (x : X) {n : ℕ}
    (z : Fin n → X.presheaf.stalk x) : Prop :=
  IsRegularSystemOfParameters z ∧
    ∃ c : {C : irreducibleComponents E.subscheme // x ∈ (componentIdeal E C).support} → Fin n,
      Function.Injective c ∧ ∀ C, IsCutOutNear (componentIdeal E C.1) x ![z (c C)]

/-! ### Simple normal crossing divisors -/

/-- **Simple normal crossing divisor** (Kollár, Definition 24). Let $k$ be a field, $X$ a scheme
over $k$, and $E \subset X$ a closed subscheme with irreducible components $E_i$, each taken with
its reduced closed subscheme structure. Then $E = \sum_i E_i$ is a *simple normal crossing (snc)
divisor* on $X$ if $X$ is a smooth variety over $k$ (`AlgebraicGeometry.IsVariety`: separated, of
finite type and geometrically reduced over $k$; and smooth over $k$), $E$ is reduced, each $E_i$
is smooth over $k$, and for every closed point $x \in X$ one can choose local coordinates $z_1,
\dots, z_n$, a regular system of parameters of $\mathcal{O}_{x,X}$ with $n = \dim
\mathcal{O}_{x,X}$, such that, for each $i$, either $x \notin E_i$, or $E_i = (z_{c(i)} = 0)$ in a
neighbourhood of $x$ for some index $c(i)$, with $c(i) \ne c(i')$ for distinct components through
$x$ (`IsSNCCoordinatesAt`).

The condition is imposed at the closed points of $X$ only. This definition is meant for a perfect
field $k$; over an arbitrary field `IsGeometricSNCDivisor` is used. -/
def IsSNCDivisor (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (E : X.IdealSheafData) : Prop :=
  IsVariety k X ∧ Smooth (X ↘ Spec (.of k)) ∧ IsReduced E.subscheme ∧
    (∀ C : irreducibleComponents E.subscheme,
      Smooth ((componentIdeal E C).subschemeι ≫ (X ↘ Spec (.of k)))) ∧
    ∀ x : X, IsClosed ({x} : Set X) →
      ∃ (n : ℕ) (z : Fin n → X.presheaf.stalk x), IsSNCCoordinatesAt E x z

/-- **Subvariety having simple normal crossings with an snc divisor** (Kollár, Definition 24,
condition (4)). Let $k$ be a field, $X$ a scheme over $k$, and $E$, $Z$ closed subschemes of
$X$. Then $Z$ *has simple normal crossings with* $E$ if $E$ is an
snc divisor on $X$ (`IsSNCDivisor`) and at every closed point $x \in Z$ there are snc coordinates
$z_1, \dots, z_n$ for $E$ at $x$ (`IsSNCCoordinatesAt`) such that in addition $Z = (z_{j_1} =
\dots = z_{j_s} = 0)$ near $x$ for some indices $j_1, \dots, j_s$, with $s \ge 0$. Some of the
components of $E$ may contain $Z$. -/
def HasSNCWith (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (E Z : X.IdealSheafData) : Prop :=
  IsSNCDivisor k X E ∧ ∀ x : X, IsClosed ({x} : Set X) → x ∈ Z.support →
    ∃ (n : ℕ) (z : Fin n → X.presheaf.stalk x), IsSNCCoordinatesAt E x z ∧
      ∃ (s : ℕ) (j : Fin s → Fin n), IsCutOutNear Z x (z ∘ j)

/-- **Locally monomial ideal sheaf** (Kollár, 16 (1)). An ideal sheaf $\mathcal{I}$ on a scheme
$X$ (Kollár takes $X$ smooth) is *(locally) monomial* if for every point $x \in X$ there are
local coordinates $z_1, \dots, z_n$, a regular system of parameters of $\mathcal{O}_{x,X}$, and
natural numbers $c_1, \dots, c_n$ such that $\mathcal{I} \cdot \mathcal{O}_{x,X} = \prod_i
z_i^{c_i} \cdot \mathcal{O}_{x,X}$; here $\mathcal{I} \cdot \mathcal{O}_{x,X}$ is the ideal of
$\mathcal{O}_{x,X}$ generated by the germs at $x$ of the sections of $\mathcal{I}$ over some affine
open neighbourhood of $x$. -/
def IsLocallyMonomial {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (n : ℕ) (z : Fin n → X.presheaf.stalk x) (c : Fin n → ℕ),
    IsRegularSystemOfParameters z ∧ ∃ (U : X.affineOpens) (hx : x ∈ U.1),
      (I.ideal U).map (X.presheaf.germ U.1 x hx).hom = Ideal.span {∏ i, z i ^ c i}

/-- The base change $X_{\bar k} = X \times_{\operatorname{Spec} k} \operatorname{Spec} \bar k$ of a
scheme $X$ over a field $k$ to the algebraic closure $\bar k$ of $k$ (`AlgebraicClosure k`). -/
def geometricBaseChange (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] :
    Scheme.{u} :=
  pullback (X ↘ Spec (.of k)) (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))

/-- The base change $X_{\bar k}$ is a scheme over $\bar k$ through its second projection. -/
instance instOverGeometricBaseChange (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] : (geometricBaseChange k X).Over (Spec (.of (AlgebraicClosure k))) :=
  OverClass.ofHom (pullback.snd _ _)

/-- The projection $X_{\bar k} \to X$ from the base change of $X$ to the algebraic closure of
$k$. -/
def geometricBaseChange.proj (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] :
    geometricBaseChange k X ⟶ X :=
  pullback.fst _ _

/-- **Simple normal crossing divisor over an arbitrary field.** Let $k$ be a field with algebraic
closure $\bar k$, $X$ a scheme over $k$ and $E \subset X$ a closed subscheme with irreducible
components $E_i$, each taken with its reduced closed subscheme structure. Then $E$ is a *geometric
snc divisor* if $X$ is a smooth variety over $k$, each $E_i$ is smooth over $k$, and the base
change $E_{\bar k} = E \times_X X_{\bar k}$ is an snc divisor on $X_{\bar k}$ over $\bar k$
(`IsSNCDivisor`). This is the definition used over a field that need not be perfect. -/
def IsGeometricSNCDivisor (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (E : X.IdealSheafData) : Prop :=
  IsVariety k X ∧ Smooth (X ↘ Spec (.of k)) ∧
    (∀ C : irreducibleComponents E.subscheme,
      Smooth ((componentIdeal E C).subschemeι ≫ (X ↘ Spec (.of k)))) ∧
    IsSNCDivisor (AlgebraicClosure k) (geometricBaseChange k X)
      (E.comap (geometricBaseChange.proj k X))

/-- **Simple normal crossings with a divisor over an arbitrary field.** Let $k$ be a field with
algebraic closure $\bar k$, $X$ a scheme over $k$, and $E$, $Z$ closed subschemes of $X$.
Then $Z$ *has geometric simple normal crossings with* $E$ if $E$ is a geometric snc divisor
(`IsGeometricSNCDivisor`) and the base change $Z_{\bar k}$ has simple normal crossings with
$E_{\bar k}$ on $X_{\bar k}$ (`HasSNCWith`). -/
def HasGeometricSNCWith (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (E Z : X.IdealSheafData) : Prop :=
  IsGeometricSNCDivisor k X E ∧
    HasSNCWith (AlgebraicClosure k) (geometricBaseChange k X)
      (E.comap (geometricBaseChange.proj k X)) (Z.comap (geometricBaseChange.proj k X))

/-! ### Divisors with snc support and $\mathbb{Q}$-divisors -/

/-- **Prime divisors.** The prime divisors of a scheme $X$, recorded by their generic points: the
points $x \in X$ whose local ring $\mathcal{O}_{x,X}$ has Krull dimension $1$. Such a point stands
for the prime divisor $\overline{\{x\}}$, an irreducible closed subset of codimension
$\dim \mathcal{O}_{x,X} = 1$ (The Stacks Project, Lemma 28.10.3, Tag 02IZ). -/
abbrev PrimeDivisor (X : Scheme.{u}) : Type u :=
  {x : X // ringKrullDim (X.presheaf.stalk x) = 1}

/-- **Reduced divisor of a divisor.** For a finite formal sum $D = \sum_i a_i D_i$ of distinct
prime divisors $D_i$ of a scheme $X$, with coefficients $a_i$ in a type $R$ with a zero, the
*reduced divisor* $\sum_{a_i \ne 0} D_i$: the closed subscheme of $X$ with its reduced structure
whose underlying set is the union of the prime divisors $D_i$ with $a_i \ne 0$. -/
def reducedDivisor {R : Type*} [Zero R] {X : Scheme.{u}} (D : PrimeDivisor X →₀ R) :
    X.IdealSheafData :=
  IdealSheafData.vanishingIdeal
    ⟨⋃ P ∈ D.support, closure {P.1}, isClosed_biUnion_finset fun _ _ => isClosed_closure⟩

/-- **Divisor with snc support** (Kollár, Definition 24; Lazarsfeld, Exercise 1.2). Let $k$ be a
field, $X$ a scheme over $k$, and $D = \sum_i a_i D_i$ a finite formal sum of distinct
prime divisors $D_i$ with coefficients $a_i$ in a type $R$ with a zero, such as an effective
divisor $\sum_i c_i E_i$ with integers $c_i \ge 1$ or a $\mathbb{Q}$-divisor. Then $D$ has *snc
support* if its reduced divisor $\sum_{a_i \ne 0} D_i$ is an snc divisor (`IsSNCDivisor`). Kollár
(16 (2)) also calls an effective divisor with snc support a simple normal crossing divisor;
Esnault and Viehweg (the opening of Lecture 2, Notation 3.1 d)) call a reduced divisor with
non-singular components intersecting each other transversally a normal crossing divisor, and $D$
a normal crossing divisor when its reduced divisor is one. -/
def HasSNCSupport (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] {R : Type*}
    [Zero R] (D : PrimeDivisor X →₀ R) : Prop :=
  IsSNCDivisor k X (reducedDivisor D)

/-- **$\mathbb{Q}$-divisor** (Lazarsfeld, p. 2; Esnault–Viehweg, Notation 3.1 a)). A
$\mathbb{Q}$-divisor on a scheme $X$ is a finite formal sum $D = \sum_i a_i D_i$ of distinct prime
divisors $D_i$ with coefficients $a_i \in \mathbb{Q}$. -/
abbrev QDivisor (X : Scheme.{u}) : Type u :=
  PrimeDivisor X →₀ ℚ

/-- **Effective $\mathbb{Q}$-divisor** (Lazarsfeld, p. 2). A $\mathbb{Q}$-divisor $D = \sum_i a_i
D_i$ is *effective* if every coefficient $a_i$ is nonnegative. -/
def QDivisor.IsEffective {X : Scheme.{u}} (D : QDivisor X) : Prop :=
  ∀ P, 0 ≤ D P

/-- **Round-down of a $\mathbb{Q}$-divisor** (Lazarsfeld, Exercise 1.2 and Definition 1.3;
Esnault–Viehweg, Notation 3.1 b)). The *round-down*, or *integral part*, of a $\mathbb{Q}$-divisor
$D = \sum_i a_i D_i$ is the divisor $\lfloor D \rfloor = \sum_i \lfloor a_i \rfloor D_i$ with
integer coefficients, where $\lfloor a \rfloor$ is the integer with $\lfloor a \rfloor \le a <
\lfloor a \rfloor + 1$. -/
def QDivisor.roundDown {X : Scheme.{u}} (D : QDivisor X) : PrimeDivisor X →₀ ℤ :=
  D.mapRange Int.floor Int.floor_zero

/-! ### Blow-ups -/

/-- **Blow-up** (Kollár, Notation 19). Let $X$ be a scheme and $Z \subset X$ a closed subscheme. A
morphism $\pi \colon B \to X$ is *the blow-up* $\pi_{Z,X} \colon B_Z X \to X$ of $Z$ in $X$ if the
inverse image $\pi^{-1}(Z) = Z \times_X B$ is an effective Cartier divisor on $B$, and every
morphism $f \colon T \to X$ for which the inverse image $f^{-1}(Z)$ is an effective Cartier
divisor on $T$ factors as $f = \pi \circ g$ for a unique morphism $g \colon T \to B$. This
universal property characterizes the blow-up up to unique isomorphism over $X$ (The Stacks
Project, Lemma 31.33.5, Tag 0806). The exceptional divisor of the blow-up is $F = \pi^{-1}(Z)$,
the closed subscheme `Z.comap π`. -/
def IsBlowUp {X B : Scheme.{u}} (Z : X.IdealSheafData) (π : B ⟶ X) : Prop :=
  IsEffectiveCartier (Z.comap π) ∧
    ∀ ⦃T : Scheme.{u}⦄ (f : T ⟶ X), IsEffectiveCartier (Z.comap f) → ∃! g : T ⟶ B, g ≫ π = f

/-- **Smooth blow-up** (Kollár, Notation 19). Let $k$ be a field and $X$ a scheme over $k$ with
structure morphism $p \colon X \to \operatorname{Spec} k$. The blow-up $\pi \colon B \to X$ of a
closed subscheme $Z \subset X$ (`IsBlowUp`) is a *smooth blow-up* if $X$ and $Z$ are smooth over
$k$. -/
def IsSmoothBlowUp {k : Type u} [Field k] {X B : Scheme.{u}} (p : X ⟶ Spec (.of k))
    (Z : X.IdealSheafData) (π : B ⟶ X) : Prop :=
  IsBlowUp Z π ∧ Smooth p ∧ Smooth (Z.subschemeι ≫ p)

/-- **Trivial blow-up** (Kollár, Warning 20). The blow-up $\pi \colon B \to X$ of a closed
subscheme $Z \subset X$ (`IsBlowUp`) is *trivial* if $Z$ is an effective Cartier divisor on $X$. -/
def IsTrivialBlowUp {X B : Scheme.{u}} (Z : X.IdealSheafData) (π : B ⟶ X) : Prop :=
  IsBlowUp Z π ∧ IsEffectiveCartier Z

/-- **Empty blow-up** (Kollár, Warning 20). The blow-up $\pi \colon B \to X$ of a closed subscheme
$Z \subset X$ (`IsBlowUp`) is *empty* if $Z = \emptyset$, that is, the ideal sheaf of $Z$ is the
unit ideal $\mathcal{O}_X$. -/
def IsEmptyBlowUp {X B : Scheme.{u}} (Z : X.IdealSheafData) (π : B ⟶ X) : Prop :=
  IsBlowUp Z π ∧ Z = ⊤

/-! ### Blow-up sequences -/

/-- **Blow-up sequence** (Kollár, Definition 29). A blow-up sequence starting with a scheme $X$ is
a chain of blow-ups

$$X_r \xrightarrow{\pi_{r-1}} X_{r-1} \to \dots \to X_1 \xrightarrow{\pi_0} X_0 = X,$$

where each $\pi_i \colon X_{i+1} \to X_i$ is the blow-up (`IsBlowUp`) of a specified closed
subscheme $Z_i \subset X_i$, its centre. Trivial and empty blow-ups are allowed. It is either the
empty sequence `nil X` of length $0$, or `cons Z₀ π₀ h rest`: the blow-up $\pi_0 \colon X_1 \to X$
of the centre $Z_0 \subset X$, followed by a blow-up sequence `rest` starting with $X_1$. -/
inductive BlowUpSequence : Scheme.{u} → Type (u + 1)
  /-- The blow-up sequence of length $0$ starting with $X$. -/
  | nil (X : Scheme.{u}) : BlowUpSequence X
  /-- The blow-up `π` of `X` with centre `Z`, followed by a blow-up sequence starting with its
  source. -/
  | cons {X X₁ : Scheme.{u}} (Z : X.IdealSheafData) (π : X₁ ⟶ X) (isBlowUp : IsBlowUp Z π)
      (rest : BlowUpSequence X₁) : BlowUpSequence X

namespace BlowUpSequence

/-- The length $r$ of a blow-up sequence, its number of blow-ups. -/
def length : {X : Scheme.{u}} → BlowUpSequence X → ℕ
  | _, nil _ => 0
  | _, cons _ _ _ rest => rest.length + 1

/-- The final scheme $X_r$ of a blow-up sequence of length $r$ starting with $X$. -/
def top : {X : Scheme.{u}} → BlowUpSequence X → Scheme.{u}
  | X, nil _ => X
  | _, cons _ _ _ rest => rest.top

/-- The composite $\Pi = \pi_0 \circ \dots \circ \pi_{r-1} \colon X_r \to X$ of all the blow-ups of
a blow-up sequence; the identity of $X$ for the sequence of length $0$. -/
def proj : {X : Scheme.{u}} → (s : BlowUpSequence X) → s.top ⟶ X
  | X, nil _ => 𝟙 X
  | _, cons _ π _ rest => rest.proj ≫ π

/-- **Smooth blow-up sequence** (Kollár, Definition 29). Let $k$ be a field and $p \colon X \to
\operatorname{Spec} k$ a structure morphism. A blow-up sequence starting with $X$ is *smooth* if
each $\pi_i \colon X_{i+1} \to X_i$ is a smooth blow-up (`IsSmoothBlowUp`): $X_i$ and the centre
$Z_i$ are smooth over $k$, where $X_i$ is a scheme over $k$ through $X_i \to X \to
\operatorname{Spec} k$. -/
def IsSmooth {k : Type u} [Field k] : {X : Scheme.{u}} → BlowUpSequence X →
    (X ⟶ Spec (.of k)) → Prop
  | _, nil _, _ => True
  | _, cons Z π _ rest, p => IsSmoothBlowUp p Z π ∧ rest.IsSmooth (π ≫ p)

/-- **Total exceptional set** (Kollár, Definition 25). The total exceptional set of a blow-up
sequence $\Pi$ of length $r$ with centres $Z_i \subset X_i$ is the subset

$$\mathrm{Ex}_{\mathrm{tot}}(\Pi) = \bigcup_{i=0}^{r-1} (\pi_i \circ \dots \circ
\pi_{r-1})^{-1}(Z_i)$$

of $X_r$; it is empty for the sequence of length $0$. -/
def totalExceptional : {X : Scheme.{u}} → (s : BlowUpSequence X) → Set s.top
  | _, nil _ => ∅
  | X, cons Z π _ rest => ⇑rest.proj ⁻¹' (⇑π ⁻¹' (Z.support : Set X)) ∪ rest.totalExceptional

/-- The total exceptional set of a blow-up sequence is closed. -/
theorem isClosed_totalExceptional : {X : Scheme.{u}} → (s : BlowUpSequence X) →
    IsClosed s.totalExceptional
  | _, nil _ => isClosed_empty
  | _, cons Z π _ rest =>
    ((Z.support.isClosed.preimage π.continuous).preimage rest.proj.continuous).union
      rest.isClosed_totalExceptional

end BlowUpSequence

/-! ### Exceptional sets and birational transforms -/

/-- **Exceptional set** (Kollár, Definition 25). The exceptional set $\mathrm{Ex}(g)$ of a morphism
of schemes $g \colon X' \to X$ (Kollár takes $g$ birational) is the set of points $x' \in X'$ at
which $g$ is not a local isomorphism: no open neighbourhood $U$ of $x'$ is mapped by $g$
isomorphically onto an open subscheme of $X$, that is, the restriction of $g$ to $U$ is an open
immersion for no open $U \ni x'$. -/
def exceptionalSet {X' X : Scheme.{u}} (g : X' ⟶ X) : Set X' :=
  {x' | ¬ ∃ U : X'.Opens, x' ∈ U ∧ IsOpenImmersion (U.ι ≫ g)}

/-- The isomorphism locus of a morphism of schemes $g \colon X' \to X$: the union of the open
subsets $U \subset X$ over which $g$ is an isomorphism, that is, for which the restriction
$g^{-1}(U) \to U$ of $g$ is an isomorphism. -/
def isoLocus {X' X : Scheme.{u}} (g : X' ⟶ X) : X.Opens :=
  sSup {U : X.Opens | IsIso (g ∣_ U)}

/-- **Birational transform** (Kollár, Definition 25). The birational transform $g^{-1}_{*}(T)$ of a
subset $T$ of $X$, such as the support of a reduced divisor, under a morphism of schemes $g \colon
X' \to X$ (Kollár takes $g$ birational) is the closure in $X'$ of $g^{-1}(T \cap U)$, where $U$ is
the isomorphism locus of $g$ (`isoLocus`): the union of the open subsets of $X$ over which $g$ is
an isomorphism. -/
def birationalTransform {X' X : Scheme.{u}} (g : X' ⟶ X) (T : Set X) : Set X' :=
  closure (⇑g ⁻¹' (T ∩ (isoLocus g : Set X)))

/-- **Total transform** (Kollár, Definition 25). Let $\Pi \colon X_r \to X$ be the composite of a
blow-up sequence starting with $X$ and $E$ a closed subscheme of $X$, such as a reduced divisor.
The total transform of $E$ is the reduced closed subscheme

$$\Pi^{-1}_{\mathrm{tot}}(E) = \Pi^{-1}_{*}(E) + \mathrm{Ex}_{\mathrm{tot}}(\Pi)$$

of $X_r$, whose underlying set is the union of the birational transform $\Pi^{-1}_{*}(E)$ of the
support of $E$ (`birationalTransform`) and the total exceptional set (`totalExceptional`); it is
not the pull-back of $E$ with multiplicities. -/
def totalTransform {X : Scheme.{u}} (s : BlowUpSequence X) (E : X.IdealSheafData) :
    s.top.IdealSheafData :=
  IdealSheafData.vanishingIdeal
    ⟨birationalTransform s.proj (E.support : Set X) ∪ s.totalExceptional,
      isClosed_closure.union s.isClosed_totalExceptional⟩

/-- The recursive condition behind `CentresHaveSNCWith`. Let $k$ be a field, $p \colon X \to
\operatorname{Spec} k$ a structure morphism, $E \subset X$ a subset, $\Sigma$ a blow-up sequence
starting with a scheme $Y$, $g \colon Y \to X$ a morphism and $D \subset Y$ a closed subset. The
condition holds for the sequence of length $0$. For $\Sigma$ whose first blow-up is $\pi \colon
Y_1 \to Y$ with centre $Z$, it holds if $Z$ has simple normal crossings (`HasSNCWith`, with $Y$ a
scheme over $k$ through $p \circ g$) with the reduced closed subscheme of $Y$ whose support is
$g^{-1}_{*}(E) \cup D$ (`birationalTransform`), and the condition holds for the rest of $\Sigma$
with the morphism $g \circ \pi$ and the closed subset $\pi^{-1}(D \cup Z)$. Started with $g$ the
identity of $X$ and $D = \emptyset$, at the $i$-th blow-up $g$ is $\pi_0 \circ \dots \circ
\pi_{i-1}$ and $D$ is the total exceptional set of the first $i$ blow-ups, since
$\mathrm{Ex}_{\mathrm{tot}}(\pi_0 \circ \dots \circ \pi_i) = \pi_i^{-1}(\mathrm{Ex}_{\mathrm{tot}}
(\pi_0 \circ \dots \circ \pi_{i-1}) \cup Z_i)$. -/
def centresHaveSNCWithAux {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    (E : Set X) : {Y : Scheme.{u}} → BlowUpSequence Y → (Y ⟶ X) → Closeds Y → Prop
  | _, .nil _, _, _ => True
  | Y, .cons Z π _ rest, g, exc =>
    @HasSNCWith k _ Y (OverClass.ofHom (g ≫ p))
        (IdealSheafData.vanishingIdeal
          ⟨birationalTransform g E ∪ (exc : Set Y), isClosed_closure.union exc.isClosed⟩) Z ∧
    centresHaveSNCWithAux p E rest (π ≫ g)
      ⟨⇑π ⁻¹' ((exc : Set Y) ∪ (Z.support : Set Y)),
        (exc.isClosed.union Z.support.isClosed).preimage π.continuous⟩

/-- **Centres having simple normal crossings with a divisor** (Kollár, Definition 25). Let $k$ be
a field, $X$ a smooth variety over $k$, $E$ an snc divisor on $X$ and $\Pi$ a blow-up sequence
$X_r \to \dots \to X_1 \to X_0 = X$ with centres $Z_i \subset X_i$, where each $X_i$ is a scheme
over $k$ through $X_i \to X \to \operatorname{Spec} k$. The centres of $\Pi$ *have simple normal
crossings with* $E$ if each $Z_i$ has simple normal crossings (`HasSNCWith`) with the reduced
divisor

$$(\pi_0 \circ \dots \circ \pi_{i-1})^{-1}_{*}(E) + \mathrm{Ex}_{\mathrm{tot}}(\pi_0 \circ \dots
\circ \pi_{i-1})$$

on $X_i$: the reduced closed subscheme whose support is the union of the birational transform of
$E$ under $\pi_0 \circ \dots \circ \pi_{i-1}$ (`birationalTransform`) and the total exceptional set
of the first $i$ blow-ups (`BlowUpSequence.totalExceptional`); for $i = 0$ the composite is the
identity of $X$ and the total exceptional set is empty. The condition includes that $E$ is an snc
divisor on $X$, and `HasSNCWith` includes that each of these divisors is an snc divisor on $X_i$,
so that $X_i$ is a smooth variety over $k$. -/
def CentresHaveSNCWith (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (E : X.IdealSheafData) (s : BlowUpSequence X) : Prop :=
  IsSNCDivisor k X E ∧ centresHaveSNCWithAux (X ↘ Spec (.of k)) (E.support : Set X) s (𝟙 X) ⊥

/-- **Pull-back of a blow-up sequence** (Kollár, 30.1). Let $h \colon Y \to X$ be a morphism of
schemes (Kollár takes $h$ smooth), $\Pi$ a blow-up sequence $X_r \to \dots \to X_0 = X$ with
centres $Z_i$, and $\Sigma$ a blow-up sequence $Y_r \to \dots \to Y_0 = Y$ with centres $W_i$.
Then $\Sigma$ *is the pull-back* $h^{*} \Pi$ if they have the same length and there are morphisms
$h_i \colon Y_i \to X_i$, with $h_0 = h$, such that each square

$$\begin{array}{ccc} Y_{i+1} & \xrightarrow{h_{i+1}} & X_{i+1} \\ \downarrow & & \downarrow \\
Y_i & \xrightarrow{h_i} & X_i \end{array}$$

formed with the blow-ups is cartesian (so that, pasting the squares, $Y_i \cong X_i \times_X Y$),
and each centre $W_i = h_i^{-1}(Z_i) = Z_i \times_{X_i} Y_i$. The isomorphisms identifying $\Sigma$
with the sequence of the $X_i \times_X Y$ are part of the condition, not chosen data. -/
def IsPullbackAlong : {X Y : Scheme.{u}} → (Y ⟶ X) → BlowUpSequence X → BlowUpSequence Y → Prop
  | _, _, _, .nil _, .nil _ => True
  | _, _, h, .cons Z π _ rest, .cons W σ _ rest' =>
    W = Z.comap h ∧ ∃ h₁, IsPullback σ h₁ h π ∧ IsPullbackAlong h₁ rest rest'
  | _, _, _, .nil _, .cons _ _ _ _ => False
  | _, _, _, .cons _ _ _ _, .nil _ => False

/-- **Pull-back with the empty blow-ups deleted** (Kollár, 34.1). Let $h \colon Y \to X$ be a
morphism of schemes (Kollár takes $h$ smooth), $\Pi$ a blow-up sequence starting with $X$ with
centres $Z_i \subset X_i$, and $\Sigma$ a blow-up sequence starting with $Y$. Then $\Sigma$ *is
obtained from* $h^{*} \Pi$ *by deleting the blow-ups with empty centre and reindexing* if, along
the pull-back $h^{*} \Pi$ (`IsPullbackAlong`), each blow-up $h^{*} \pi_i$ whose centre $Z_i
\times_{X_i} (X_i \times_X Y)$ is empty is an isomorphism and is left out of $\Sigma$, and the
blow-ups with nonempty centre are those of $\Sigma$, in the same order and with cartesian squares
as in the pull-back. Formally, for the first blow-up $\pi_0 \colon X_1 \to X$ with centre $Z_0$:
either $h^{-1}(Z_0)$ is empty, there is a morphism $h_1 \colon Y \to X_1$ with $\pi_0 \circ h_1 =
h$ exhibiting $Y$ as $X_1 \times_X Y$, and $\Sigma$ is obtained in this way from the rest of $\Pi$
along $h_1$; or $h^{-1}(Z_0)$ is nonempty, the first blow-up of $\Sigma$ has centre
$h^{-1}(Z_0)$ and forms a cartesian square with $\pi_0$ through some $h_1$, and the rest of
$\Sigma$ is obtained in this way from the rest of $\Pi$ along $h_1$. -/
def IsPullbackDeletingEmpty : {X Y : Scheme.{u}} → (Y ⟶ X) → BlowUpSequence X →
    BlowUpSequence Y → Prop
  | _, _, _, .nil _, t => t.length = 0
  | _, Y, h, .cons Z π _ rest, t =>
    (Z.comap h = ⊤ ∧ ∃ h₁, IsPullback (𝟙 Y) h₁ h π ∧ IsPullbackDeletingEmpty h₁ rest t) ∨
      (Z.comap h ≠ ⊤ ∧
        match t with
        | .nil _ => False
        | .cons W σ _ rest' =>
          W = Z.comap h ∧ ∃ h₁, IsPullback σ h₁ h π ∧ IsPullbackDeletingEmpty h₁ rest rest')

/-! ### Blow-up sequence functors -/

/-- **Triples for blow-up sequence functors** (Kollár, Definition 31 (1)). A triple $(X, I, E)$
of a scheme $X$, an ideal sheaf $I \subset \mathcal{O}_X$, and a divisor $E$ on $X$ whose
components are taken with an ordered index set, recorded as the list $E = (E^1, \dots, E^m)$ of
its components in order. -/
structure BlowUpTriple where
  /-- The scheme $X$. -/
  X : Scheme.{u}
  /-- The ideal sheaf $I \subset \mathcal{O}_X$. -/
  I : X.IdealSheafData
  /-- The components $E^1, \dots, E^m$ of the divisor $E$, in the order of their index set. -/
  E : List X.IdealSheafData

/-- The pull-back $(Y, h^{*} I, h^{-1}(E))$ of a triple $(X, I, E)$ along a morphism $h \colon Y
\to X$ (Kollár, 34.1): $h^{*} I$ is the inverse image ideal sheaf, and $h^{-1}(E)$ has the
components $h^{-1}(E^1), \dots, h^{-1}(E^m)$, with the same index set. -/
def BlowUpTriple.pullback (t : BlowUpTriple.{u}) {Y : Scheme.{u}} (h : Y ⟶ t.X) :
    BlowUpTriple.{u} :=
  ⟨Y, t.I.comap h, t.E.map (·.comap h)⟩

/-- **Blow-up sequence functor** (Kollár, Definition 31). A blow-up sequence functor $B$ assigns to
every triple $(X, I, E)$ of its domain a blow-up sequence $B(X, I, E)$ starting with $X$, with
specified centres; its length, the schemes $X_i$ and the centres $Z_i$ depend on $(X, I, E)$. In
every triple of the domain, $I \subset \mathcal{O}_X$ is nonzero on every irreducible component
$C$ of $X$, that is, its restriction to $C$ with the reduced structure is nonzero, which says that
the closed subscheme cut out by $I$ does not contain $C$; and $E$ is a divisor, each of its
components $E^j$ being an effective Cartier divisor on $X$. -/
structure BlowUpSequenceFunctor where
  /-- The triples on which the functor is defined. -/
  Domain : BlowUpTriple.{u} → Prop
  /-- In each triple of the domain, `I` is nonzero on every irreducible component of `X`. -/
  ideal_nonzero : ∀ t, Domain t → ∀ C ∈ irreducibleComponents t.X, ¬ C ⊆ (t.I.support : Set t.X)
  /-- In each triple of the domain, every component of `E` is an effective Cartier divisor. -/
  isEffectiveCartier : ∀ t, Domain t → ∀ D ∈ t.E, IsEffectiveCartier D
  /-- The blow-up sequence $B(X, I, E)$ starting with $X$. -/
  seq : ∀ t, Domain t → BlowUpSequence t.X

namespace BlowUpSequenceFunctor

/-- **Commuting with smooth morphisms** (Kollár, 34.1). A blow-up sequence functor $B$ *commutes
with smooth morphisms* if, for every triple $(X, I, E)$ of its domain and every smooth morphism
$h \colon Y \to X$ such that $(Y, h^{*} I, h^{-1}(E))$ is in its domain, the sequence $B(Y, h^{*}
I, h^{-1}(E))$ is obtained from the pull-back $h^{*} B(X, I, E)$ by deleting the blow-ups with
empty centre and reindexing (`IsPullbackDeletingEmpty`), and, when $h$ is moreover surjective,
$B(Y, h^{*} I, h^{-1}(E)) = h^{*} B(X, I, E)$ (`IsPullbackAlong`). -/
def CommutesWithSmoothMorphisms (B : BlowUpSequenceFunctor.{u}) : Prop :=
  ∀ (t : BlowUpTriple.{u}) (ht : B.Domain t) (Y : Scheme.{u}) (h : Y ⟶ t.X), Smooth h →
    ∀ hY : B.Domain (t.pullback h),
      (Surjective h → IsPullbackAlong h (B.seq t ht) (B.seq _ hY)) ∧
        IsPullbackDeletingEmpty h (B.seq t ht) (B.seq _ hY)

/-- **Commuting with change of fields** (Kollár, 34.2). A blow-up sequence functor $B$ *commutes
with change of fields* if, for every triple $(X, I, E)$ of its domain, every field $K$ and
structure morphism $X \to \operatorname{Spec} K$ of finite type (locally of finite type and
quasi-compact), and every field extension $\sigma \colon K \hookrightarrow L$ such that the base
change $(X_{L,\sigma}, I_{L,\sigma}, E_{L,\sigma})$ is in its domain, where $X_{L,\sigma} = X
\times_{\operatorname{Spec} K} \operatorname{Spec} L$ and $I_{L,\sigma}$, $E_{L,\sigma}$ are the
inverse images of $I$ and of the components of $E$ under the projection $X_{L,\sigma} \to X$, the
sequence $B(X_{L,\sigma}, I_{L,\sigma}, E_{L,\sigma})$ is the base change of $B(X, I, E)$: the
sequence of the schemes $(X_i)_{L,\sigma}$ with centres $(Z_i)_{L,\sigma}$, that is, its
pull-back along the projection $X_{L,\sigma} \to X$ (`IsPullbackAlong`). -/
def CommutesWithChangeOfFields (B : BlowUpSequenceFunctor.{u}) : Prop :=
  ∀ (t : BlowUpTriple.{u}) (ht : B.Domain t) (K : Type u) [Field K] (f : t.X ⟶ Spec (.of K)),
    LocallyOfFiniteType f → QuasiCompact f → ∀ (L : Type u) [Field L] (σ : K →+* L)
      (hL : B.Domain (t.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom σ))))),
      IsPullbackAlong (pullback.fst f (Spec.map (CommRingCat.ofHom σ))) (B.seq t ht)
        (B.seq _ hL)

end BlowUpSequenceFunctor

end MathlibExt.AlgebraicGeometry.SimpleNormalCrossingDivisor

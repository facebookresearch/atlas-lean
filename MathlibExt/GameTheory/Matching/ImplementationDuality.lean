/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# Generating functions, implementation maps and the implementation duality

Nöldeke and Samuelson describe matching and principal-agent problems without quasilinear utility
by a generating function `φ(x, y, v)`: the utility of a buyer of type `x` matched with a seller of
type `y` who receives `v`, or of an agent of type `x` who takes decision `y` and pays `v`. Its
inverse `ψ(y, x, u)` solves `u = φ(x, y, ψ(y, x, u))`. The implementation maps send profiles on
one side to profiles on the other, `Φv(x) = sup_y φ(x, y, v(y))` and
`Ψu(y) = sup_x ψ(y, x, u(x))`, and form a Galois connection: `u ≥ Φv` if and only if `v ≥ Ψu`.

## Main definitions

* `GeneratingFunction X Y`: continuous functions `φ : X × Y × ℝ → ℝ`, strictly decreasing and
  onto in their third argument.
* `GeneratingFunction.quasilinear`: the quasilinear generating function `f(x, y) - v`.
* `GeneratingFunction.inv`: the inverse generating function `ψ`.
* `GeneratingFunction.implementationMapX`, `GeneratingFunction.implementationMapY`: the
  implementation maps `Φ` and `Ψ`, with values in the extended real line.
* `GeneratingFunction.ImplementsX`, `GeneratingFunction.ImplementsY`: implementation of a
  profile and an assignment.

## Main results

* `GeneratingFunction.implementationMapX_le_iff`: `u ≥ Φv` if and only if `v ≥ Ψu`.

## Implementation notes

The source takes `X` and `Y` to be compact subsets of metric spaces and the profiles to be
bounded; the definitions and the Galois connection need neither, so `X` and `Y` are any
topological spaces and the implementation maps act on all real functions, with values in the
extended real line.

Public helpers: `apply_inv`, `inv_apply`, `existsUnique_apply_eq`, `strictAnti_inv`,
`apply_le_iff_inv_le` and `quasilinear_inv`.

## References

* G. Nöldeke and L. Samuelson, *The implementation duality*, Econometrica 86 (2018), 1283–1324.
-/

@[expose] public section

open Set

namespace MathlibExt.GameTheory.Matching.ImplementationDuality

/-- **Generating function.** Let $X$ and $Y$ be topological spaces. A generating function is a
continuous function $\varphi : X \times Y \times \mathbb{R} \to \mathbb{R}$ that is strictly
decreasing in its third argument and satisfies $\varphi(x, y, \mathbb{R}) = \mathbb{R}$ for all
$(x, y) \in X \times Y$.

Source's version: $X$ and $Y$ are compact subsets of metric spaces.

Source: introduced here, for the generating functions of G. Nöldeke and L. Samuelson, *The
implementation duality*, Econometrica 86 (2018), 1283–1324, Section 2.1, Assumption 1 (numbering
of Cowles Foundation Discussion Paper 1993R2, March 2018, the version read), which are stated
there for compact subsets $X$ and $Y$ of metric spaces. -/
structure GeneratingFunction (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] where
  /-- The value `φ(x, y, v)`. -/
  toFun : X → Y → ℝ → ℝ
  continuous_toFun : Continuous fun p : X × Y × ℝ => toFun p.1 p.2.1 p.2.2
  strictAnti_toFun : ∀ x y, StrictAnti (toFun x y)
  surjective_toFun : ∀ x y, Function.Surjective (toFun x y)

namespace GeneratingFunction

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

instance : CoeFun (GeneratingFunction X Y) fun _ => X → Y → ℝ → ℝ := ⟨toFun⟩

/-- **Quasilinear generating functions.** Let $X$ and $Y$ be topological spaces and
$f : X \times Y \to \mathbb{R}$ a continuous function. The quasilinear generating function is
$\varphi(x, y, v) = f(x, y) - v$.

Source: introduced here, for the quasilinear generating functions of G. Nöldeke and
L. Samuelson, *The implementation duality*, Econometrica 86 (2018), 1283–1324, Section 2.1, after
Assumption 1 (numbering of Cowles Foundation Discussion Paper 1993R2, March 2018, the version
read), which are stated there for compact subsets $X$ and $Y$ of metric spaces. -/
def quasilinear (f : X → Y → ℝ) (hf : Continuous fun p : X × Y => f p.1 p.2) :
    GeneratingFunction X Y where
  toFun x y v := f x y - v
  continuous_toFun := by
    have h1 : Continuous fun p : X × Y × ℝ => f p.1 p.2.1 :=
      hf.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    exact h1.sub (continuous_snd.comp continuous_snd)
  strictAnti_toFun x y _ _ h := by
    change f x y - _ < f x y - _
    linarith
  surjective_toFun x y u := ⟨f x y - u, by ring⟩

variable (φ : GeneratingFunction X Y)

/-- **Inverse generating function.** Let $\varphi$ be a generating function on
$X \times Y \times \mathbb{R}$. For all $y \in Y$, $x \in X$ and $u \in \mathbb{R}$,
$\psi(y, x, u)$ is the real number $v$ with $u = \varphi(x, y, v)$.

Source: introduced here, for the inverse generating function of G. Nöldeke and L. Samuelson,
*The implementation duality*, Econometrica 86 (2018), 1283–1324, Section 2.2, (1) (numbering of
Cowles Foundation Discussion Paper 1993R2, March 2018, the version read), which is stated there
for compact subsets $X$ and $Y$ of metric spaces. -/
noncomputable def inv (y : Y) (x : X) (u : ℝ) : ℝ :=
  Classical.choose (φ.surjective_toFun x y u)

-- `u = φ(x, y, ψ(y, x, u))`.
theorem apply_inv (x : X) (y : Y) (u : ℝ) : φ x y (φ.inv y x u) = u :=
  Classical.choose_spec (φ.surjective_toFun x y u)

-- `v = ψ(y, x, φ(x, y, v))`.
theorem inv_apply (x : X) (y : Y) (v : ℝ) : φ.inv y x (φ x y v) = v :=
  (φ.strictAnti_toFun x y).injective (φ.apply_inv x y _)

-- For all `x`, `y` and `u` there is exactly one `v` with `u = φ(x, y, v)`.
theorem existsUnique_apply_eq (x : X) (y : Y) (u : ℝ) : ∃! v, φ x y v = u :=
  ⟨φ.inv y x u, φ.apply_inv x y u, fun v hv => by rw [← hv, φ.inv_apply]⟩

-- The inverse generating function is strictly decreasing in its third argument.
theorem strictAnti_inv (y : Y) (x : X) : StrictAnti (φ.inv y x) := by
  intro u u' h
  by_contra hle
  have h' := (φ.strictAnti_toFun x y).antitone (not_lt.1 hle)
  rw [φ.apply_inv, φ.apply_inv] at h'
  exact absurd h (not_lt.2 h')

-- `φ(x, y, v) ≤ u` if and only if `ψ(y, x, u) ≤ v`.
theorem apply_le_iff_inv_le (x : X) (y : Y) (u v : ℝ) :
    φ x y v ≤ u ↔ φ.inv y x u ≤ v := by
  conv_lhs => rw [← φ.apply_inv x y u]
  exact StrictAnti.le_iff_ge (φ.strictAnti_toFun x y)

/-- **The implementation map $\Phi$.** Let $\varphi$ be a generating function on
$X \times Y \times \mathbb{R}$. For a real function $v$ on $Y$,
$\Phi v(x) = \sup_{y \in Y} \varphi(x, y, v(y))$ for every $x \in X$, with values in the
extended real line.

Source: introduced here, for the implementation map $\Phi$ of G. Nöldeke and L. Samuelson, *The
implementation duality*, Econometrica 86 (2018), 1283–1324, Section 3.1, (8) (numbering of Cowles
Foundation Discussion Paper 1993R2, March 2018, the version read), which is stated there for
bounded real functions $v$ on compact subsets $X$ and $Y$ of metric spaces, with real values. -/
noncomputable def implementationMapX (v : Y → ℝ) (x : X) : EReal :=
  ⨆ y, ((φ x y (v y) : ℝ) : EReal)

/-- **The implementation map $\Psi$.** Let $\varphi$ be a generating function on
$X \times Y \times \mathbb{R}$ and $\psi$ its inverse generating function. For a real function
$u$ on $X$, $\Psi u(y) = \sup_{x \in X} \psi(y, x, u(x))$ for every $y \in Y$, with values in
the extended real line.

Source: introduced here, for the implementation map $\Psi$ of G. Nöldeke and L. Samuelson, *The
implementation duality*, Econometrica 86 (2018), 1283–1324, Section 3.1, (9) (numbering of Cowles
Foundation Discussion Paper 1993R2, March 2018, the version read), which is stated there for
bounded real functions $u$ on compact subsets $X$ and $Y$ of metric spaces, with real values. -/
noncomputable def implementationMapY (u : X → ℝ) (y : Y) : EReal :=
  ⨆ x, ((φ.inv y x (u x) : ℝ) : EReal)

/-- **Implementation by a profile on $Y$.** Let $\varphi$ be a generating function on
$X \times Y \times \mathbb{R}$. A real function $v$ on $Y$ implements a real function $u$ on $X$
and an assignment $\mathbf{y} : X \to Y$ if every $x \in X$ satisfies
$u(x) = \max_{y \in Y} \varphi(x, y, v(y)) = \varphi(x, \mathbf{y}(x), v(\mathbf{y}(x)))$.

Source: introduced here, for the implementation of G. Nöldeke and L. Samuelson, *The
implementation duality*, Econometrica 86 (2018), 1283–1324, Section 2.3, (3)–(4) (numbering of
Cowles Foundation Discussion Paper 1993R2, March 2018, the version read), which is stated there
for bounded real functions $u$ and $v$ on compact subsets $X$ and $Y$ of metric spaces. -/
def ImplementsX (v : Y → ℝ) (u : X → ℝ) (ys : X → Y) : Prop :=
  ∀ x, (∀ y, φ x y (v y) ≤ u x) ∧ φ x (ys x) (v (ys x)) = u x

/-- **Implementation by a profile on $X$.** Let $\varphi$ be a generating function on
$X \times Y \times \mathbb{R}$ and $\psi$ its inverse generating function. A real function $u$
on $X$ implements a real function $v$ on $Y$ and an assignment $\mathbf{x} : Y \to X$ if every
$y \in Y$ satisfies
$v(y) = \max_{x \in X} \psi(y, x, u(x)) = \psi(y, \mathbf{x}(y), u(\mathbf{x}(y)))$.

Source: introduced here, for the implementation of G. Nöldeke and L. Samuelson, *The
implementation duality*, Econometrica 86 (2018), 1283–1324, Section 2.3, (5)–(6) (numbering of
Cowles Foundation Discussion Paper 1993R2, March 2018, the version read), which is stated there
for bounded real functions $u$ and $v$ on compact subsets $X$ and $Y$ of metric spaces. -/
def ImplementsY (u : X → ℝ) (v : Y → ℝ) (xs : Y → X) : Prop :=
  ∀ y, (∀ x, φ.inv y x (u x) ≤ v y) ∧ φ.inv y (xs y) (u (xs y)) = v y

/-- **The implementation maps form a Galois connection.** Let $\varphi$ be a generating function
on $X \times Y \times \mathbb{R}$, with inverse generating function $\psi$ and implementation
maps $\Phi$ and $\Psi$. Every real function $u$ on $X$ and $v$ on $Y$ satisfy
$u \ge \Phi v$ if and only if $v \ge \Psi u$, pointwise.

Source's version: $X$ and $Y$ are compact subsets of metric spaces, and $u$ and $v$ are
bounded.

Source: G. Nöldeke and L. Samuelson, *The implementation duality*, Econometrica 86 (2018),
1283–1324, Section 3.1, (10) and the first part of Proposition 1, with its proof (numbering of
Cowles Foundation Discussion Paper 1993R2, March 2018, the version read). -/
theorem implementationMapX_le_iff (u : X → ℝ) (v : Y → ℝ) :
    (∀ x, φ.implementationMapX v x ≤ u x) ↔ ∀ y, φ.implementationMapY u y ≤ v y := by
  simp only [implementationMapX, implementationMapY, iSup_le_iff, EReal.coe_le_coe_iff,
    φ.apply_le_iff_inv_le]
  exact forall_comm

-- The inverse of a quasilinear generating function: `ψ(y, x, u) = f(x, y) - u`.
theorem quasilinear_inv (f : X → Y → ℝ) (hf : Continuous fun p : X × Y => f p.1 p.2) (y : Y)
    (x : X) (u : ℝ) : (quasilinear f hf).inv y x u = f x y - u := by
  have h := (quasilinear f hf).apply_inv x y u
  change f x y - (quasilinear f hf).inv y x u = u at h
  linarith

end GeneratingFunction

end MathlibExt.GameTheory.Matching.ImplementationDuality

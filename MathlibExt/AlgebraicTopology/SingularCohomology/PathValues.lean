/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Hurewicz
public import MathlibExt.AlgebraicTopology.SingularCohomology.Basic
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Tactic

/-! # Path values of singular one-cocycles

Cochains below belong to the singular integral Hom cochain complex, not to a
quotient already identifying paths. A primitive is a function on points: unlike
a continuous real primitive of a differential form it need not be continuous.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open scoped Simplicial

namespace SingularPathValue

variable {X : TopCat.{0}} {G : AddCommGrpCat.{0}}

private abbrev T (X : TopCat.{0}) := TopCat.toSSet.obj X
private abbrev K (X : TopCat.{0}) := (T X).chainComplex singularIntegralCoefficients
/- Singular cochains of a space with values in an abelian group. -/
abbrev Cochains (X : TopCat.{0}) (G : AddCommGrpCat.{0}) :=
  (singularCochainComplexFunctor G).obj (op X)

private def generator {n : ℕ} (s : (T X) _⦋n⦌) : (K X).X n :=
  ((T X).ιChainComplex (R := singularIntegralCoefficients) s).hom (ULift.up 1)

private def simplexValue {n : ℕ} (c : (Cochains X G).X n) (s : (T X) _⦋n⦌) : G :=
  (show (K X).X n ⟶ G from c).hom (generator s)

private def assemble {n : ℕ} (f : (T X) _⦋n⦌ → G) : (Cochains X G).X n :=
  Sigma.desc (fun s ↦ AddCommGrpCat.ofHom (uliftZMultiplesHom G (f s)))

private lemma simplexValue_assemble {n : ℕ} (f : (T X) _⦋n⦌ → G) (s : (T X) _⦋n⦌) :
    simplexValue (assemble f) s = f s := by
  change (Sigma.ι (fun _ : (T X) _⦋n⦌ ↦ singularIntegralCoefficients) s ≫
    Sigma.desc (fun t ↦ AddCommGrpCat.ofHom
      (uliftZMultiplesHom G (f t)))).hom (ULift.up 1) = f s
  rw [Sigma.ι_comp_desc]; change (1 : ℤ) • f s = _; simp

private lemma cochain_ext {n : ℕ} {c d : (Cochains X G).X n}
    (h : ∀ s, simplexValue c s = simplexValue d s) : c = d := by
  apply SSet.chainComplex_hom_ext (X := T X) (R := singularIntegralCoefficients)
  intro s
  let e : (singularIntegralCoefficients ⟶ G) ≃ G :=
    ConcreteCategory.homEquiv.trans (uliftZMultiplesHom G).symm
  exact e.injective (h s)

private lemma differential_two (c : (Cochains X G).X 1) (s : (T X) _⦋2⦌) :
    simplexValue ((Cochains X G).d 1 2 c) s = simplexValue c ((T X).δ 0 s) -
      simplexValue c ((T X).δ 1 s) + simplexValue c ((T X).δ 2 s) := by
  let f : (K X).X 1 ⟶ G := c
  have h := congrArg (fun m ↦ m.hom (ULift.up 1))
    (SSet.ιChainComplex_d (X := T X) (R := singularIntegralCoefficients) (n := 1) s)
  change f.hom (((K X).d 2 1).hom (generator s)) = _
  change ((K X).d 2 1).hom (generator s) = _ at h
  rw [h]; simp [Fin.sum_univ_three, simplexValue, generator, sub_eq_add_neg]
  rfl

/- The value of an actual singular one-cochain on the edge traced by a path. -/
@[expose] def value (c : (Cochains X G).X 1) {x y : X} (p : Path x y) : G :=
  (show (singularIntegralChainFunctor.obj X).X 1 ⟶ G from c).hom
    (((TopCat.toSSet.obj X).ιChainComplex (R := singularIntegralCoefficients) p.singularEdge).hom
      (ULift.up 1))

private lemma triangle {c : (Cochains X G).X 1} (hc : (Cochains X G).d 1 2 c = 0) :
    ∀ s : (T X) _⦋2⦌, simplexValue c ((T X).δ 0 s) - simplexValue c ((T X).δ 1 s) +
      simplexValue c ((T X).δ 2 s) = 0 := by
  intro s; rw [← differential_two, hc]; rfl

/-- **A singular one-cocycle adds along concatenated paths.** Its value along a path
from $x$ to $y$ followed by one from $y$ to $z$ is the sum of their separate values.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §3.1, Exercise 5(a), p. 205. -/
theorem trans {c : (Cochains X G).X 1} (hc : (Cochains X G).d 1 2 c = 0)
    {x y z : X} (p : Path x y) (q : Path y z) : value c (p.trans q) = value c p + value c q :=
  (Path.singularEdge_relations (simplexValue c) (triangle hc)).1 p q

/-- **Endpoint-fixed homotopies preserve values of singular one-cocycles.**
Two paths with the same endpoints on a space have the same value under any singular
one-cocycle if they are homotopic relative to their endpoints.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §3.1, Exercise 5(c), p. 205. -/
theorem homotopic {c : (Cochains X G).X 1} (hc : (Cochains X G).d 1 2 c = 0)
    {x y : X} {p q : Path x y} (h : p.Homotopic q) : value c p = value c q :=
  (Path.singularEdge_relations (simplexValue c) (triangle hc)).2 h

/-- **A singular one-cocycle vanishes on constant paths.** This holds at every
point, with any abelian coefficient group and without a connectedness assumption.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §3.1, Exercise 5(b), p. 205. -/
theorem refl {c : (Cochains X G).X 1} (hc : (Cochains X G).d 1 2 c = 0) (x : X) :
    value c (.refl x) = 0 := by
  have e := (trans hc (.refl x) (.refl x)).symm.trans
    (homotopic hc (Path.Homotopic.trans_refl _))
  exact add_left_cancel (e.trans (add_zero _).symm)

theorem symm {c : (Cochains X G).X 1} (hc : (Cochains X G).d 1 2 c = 0)
    {x y : X} (p : Path x y) : value c p.symm = - value c p := by
  have e := (trans hc p p.symm).symm.trans
    ((homotopic hc (Path.Homotopic.trans_symm _)).trans (refl hc _))
  exact eq_neg_of_add_eq_zero_right e

/- A singular zero-cochain specified by its values on points. -/
private def fromPoints (u : X → G) : (Cochains X G).X 0 :=
  assemble (fun s ↦ u (TopCat.toSSetObj₀Equiv s))

private def atPoint (g : (Cochains X G).X 0) (x : X) : G :=
  simplexValue g (TopCat.toSSetObj₀Equiv.symm x)

private theorem atPoint_fromPoints (u : X → G) (x : X) : atPoint (fromPoints u) x = u x := by
  simp [atPoint, fromPoints, simplexValue_assemble]

private lemma atPoint_d (g : (Cochains X G).X 0) {x y : X} (p : Path x y) :
    value ((Cochains X G).d 0 1 g) p = atPoint g y - atPoint g x := by
  let f : (K X).X 0 ⟶ G := g
  obtain ⟨h₀, h₁⟩ := p.singularEdge_faces
  have h := congrArg (fun m ↦ m.hom (ULift.up 1))
    (SSet.ιChainComplex_d (X := T X) (R := singularIntegralCoefficients) (n := 0) p.singularEdge)
  change f.hom (((K X).d 1 0).hom (generator p.singularEdge)) = _
  change ((K X).d 1 0).hom (generator p.singularEdge) = _ at h
  rw [h]; simp [Fin.sum_univ_two, atPoint, simplexValue, generator, T, h₀, h₁, sub_eq_add_neg]
  rfl

/- Equality of singular one-cochains can be tested on actual paths. -/
theorem ext {c d : (Cochains X G).X 1} (h : ∀ {x y : X} (p : Path x y), value c p = value d p) :
    c = d := by
  apply cochain_ext; intro s; obtain ⟨_, _, p, rfl⟩ := Path.exists_singularEdge s; exact h p

/- A primitive of a singular one-cochain is a function on points whose terminal
minus initial values recover that cochain on every path. -/
@[expose] def IsPrimitive (c : (Cochains X G).X 1) (u : X → G) : Prop :=
  ∀ {a b : X} (p : Path a b), value c p = u b - u a

private theorem primitive_iff (c : (Cochains X G).X 1) (u : X → G) :
    IsPrimitive c u ↔ (Cochains X G).d 0 1 (fromPoints u) = c := by
  constructor
  · intro h; apply ext; intro a b p; rw [atPoint_d, atPoint_fromPoints, atPoint_fromPoints, h p]
  · rintro rfl a b p; rw [atPoint_d, atPoint_fromPoints, atPoint_fromPoints]

private noncomputable def anchor (x : X) : X := (ZerothHomotopy.mk x).out

private lemma joins_anchor (x : X) : Joined (anchor x) x :=
  Quotient.exact (Quotient.out_eq (ZerothHomotopy.mk x))

private noncomputable def initialPath (x : X) : Path (anchor x) x := (joins_anchor x).somePath

private lemma value_cast {a b a' b' : X} (p : Path a b) (ha : a' = a) (hb : b' = b)
    (c : (Cochains X G).X 1) : value c (p.cast ha hb) = value c p := by subst a' b'; rfl

private lemma exists_primitive {c : (Cochains X G).X 1} (hc : (Cochains X G).d 1 2 c = 0)
    (indep : ∀ {a b : X} (p q : Path a b), value c p = value c q) : ∃ u, IsPrimitive c u := by
  refine ⟨fun x ↦ value c (initialPath x), ?_⟩
  intro x y p
  have eq : anchor x = anchor y := congrArg Quotient.out (ZerothHomotopy.sound p)
  have e := indep ((initialPath x).trans p) ((initialPath y).cast eq rfl)
  rw [trans hc, value_cast] at e
  dsimp only
  rw [← e]; abel

/-- **Endpoint independence characterizes singular one-coboundaries.** A singular
one-cocycle with values in an abelian group is a coboundary if and only if any
two paths with the same starting and ending points give it the same value. The
space need not be path-connected.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §3.1, Exercise 5(d), p. 205. -/
theorem coboundary_iff {c : (Cochains X G).X 1} (hc : (Cochains X G).d 1 2 c = 0) :
    c ∈ ((Cochains X G).d 0 1).hom.range ↔
      ∀ {x y : X} (p q : Path x y), value c p = value c q := by
  constructor
  · rintro ⟨u, rfl⟩ x y p q; exact (atPoint_d u p).trans (atPoint_d u q).symm
  · intro h; obtain ⟨u, hu⟩ := exists_primitive hc h
    exact ⟨fromPoints u, (primitive_iff c u).mp hu⟩

/-- **Loop periods detect singular one-coboundaries on arbitrary spaces.** A singular
one-cocycle is a coboundary exactly when its value on every loop at every basepoint
vanishes. Testing loops at just one point need not detect the other path components.

Source: Derived here from the endpoint-independence criterion posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.1, Exercise 5, p. 205. -/
theorem coboundary_iff_periods {c : (Cochains X G).X 1} (hc : (Cochains X G).d 1 2 c = 0) :
    c ∈ ((Cochains X G).d 0 1).hom.range ↔ ∀ (x : X) (p : Path x x), value c p = 0 := by
  rw [coboundary_iff hc]
  constructor
  · intro h x p; exact (h p (.refl x)).trans (refl hc x)
  · intro h x y p q; have e := h x (p.trans q.symm)
    rw [trans hc, symm hc] at e; exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using e)

/-- **Primitives form a family parametrized by one constant per path component.**
Fix one primitive $u$ of a singular one-cochain. A function $v$ is also a primitive
if and only if it is obtained by adding to $u$ a function on path components. That
function on components is unique, including for the empty space.

Source: Derived here from the question posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §3.1, Exercise 5(d), p. 205. -/
theorem primitive_iff_component_constant {c : (Cochains X G).X 1} {u : X → G}
    (hu : IsPrimitive c u) (v : X → G) : IsPrimitive c v ↔
      ∃! a : ZerothHomotopy X → G, ∀ x, v x = u x + a (.mk x) := by
  constructor
  · intro hv
    let a := ZerothHomotopy.lift (fun x ↦ v x - u x) (fun {x y} p ↦ by
      have e := (hu p).symm.trans (hv p); abel_nf at e ⊢; grind)
    refine ⟨a, fun x ↦ ?_, fun b hb ↦ ?_⟩
    · change v x = u x + (v x - u x); abel
    · funext k; obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective k
      change b (.mk x) = v x - u x; rw [hb]; abel
  · rintro ⟨a, ha, _⟩ x y p
    rw [hu p, ha x, ha y, ZerothHomotopy.sound p]; abel

private lemma read_eq_of_edge {A : Type*} (F : ∀ {a b : X}, Path a b → A)
    {a b a' b' : X} {p : Path a b} {q : Path a' b'} (h : p.singularEdge = q.singularEdge) :
    F p = F q := by
  have e (i : Fin 2) := congrArg (fun s : (T X) _⦋1⦌ ↦ (T X).δ i s) h
  have ha : a = a' := TopCat.toSSetObj₀Equiv.symm.injective
    (p.singularEdge_faces.2.symm.trans ((e 1).trans q.singularEdge_faces.2))
  have hb : b = b' := TopCat.toSSetObj₀Equiv.symm.injective
    (p.singularEdge_faces.1.symm.trans ((e 0).trans q.singularEdge_faces.1))
  subst a'; subst b'; exact congrArg F (Path.singularEdge_injective h)

/-- **Additive homotopy-invariant path functions are exactly singular one-cocycles.**
Assign to each path in a space an element of an abelian group. Suppose concatenation
adds values and homotopies relative to the endpoints preserve them. There is exactly
one singular one-cocycle with these values on all paths. Uniqueness is as a cochain,
not merely up to a coboundary.

Source: The forward path laws are posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §3.1, Exercise 5(a–c), p. 205. The converse is derived here using the
singular coboundary on pp. 197–198. -/
theorem existsUnique_cocycle (F : ∀ {a b : X}, Path a b → G)
    (add : ∀ {a b c : X} (p : Path a b) (q : Path b c), F (p.trans q) = F p + F q)
    (inv : ∀ {a b : X} {p q : Path a b}, p.Homotopic q → F p = F q) :
    ∃! c : ((Cochains X G).d 1 2).hom.ker,
      ∀ {a b : X} (p : Path a b), value c.val p = F p := by
  choose a b paths rep using (Path.exists_singularEdge (Z := X))
  let f (s : (T X) _⦋1⦌) := F (paths s)
  have onPath {x y : X} (p : Path x y) : f p.singularEdge = F p := read_eq_of_edge F (rep _)
  have closed : (Cochains X G).d 1 2 (assemble f) = 0 := by
    apply cochain_ext; intro s
    rw [differential_two, simplexValue_assemble, simplexValue_assemble, simplexValue_assemble]
    obtain ⟨x, y, z, p, q, r, hp, hq, hr, rel⟩ := Path.singularTriangle s
    change f ((T X).δ 0 s) - f ((T X).δ 1 s) + f ((T X).δ 2 s) = 0
    rw [← hq, ← hr, ← hp, onPath, onPath, onPath, ← inv rel, add]; abel
  refine ⟨⟨assemble f, closed⟩, fun {x y} p ↦ (simplexValue_assemble f _).trans (onPath p), ?_⟩
  intro c hc; apply Subtype.ext; apply ext; intro x y p
  exact (hc p).trans ((simplexValue_assemble f _).trans (onPath p)).symm

@[expose] def period {c : (Cochains X G).X 1} (hc : (Cochains X G).d 1 2 c = 0) (x : X) :
    FundamentalGroup X x →* Multiplicative G where
  toFun g := Quotient.lift (fun p : Path x x ↦ Multiplicative.ofAdd (value c p))
    (fun _ _ h ↦ congrArg Multiplicative.ofAdd (homotopic hc h)) g.toPath
  map_one' := congrArg Multiplicative.ofAdd (refl hc x)
  map_mul' g h := by
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    obtain ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective h.toPath
    have ep : g = FundamentalGroup.fromPath (.mk p) := congrArg FundamentalGroup.fromPath hp.symm
    have eq : h = FundamentalGroup.fromPath (.mk q) := congrArg FundamentalGroup.fromPath hq.symm
    subst g; subst h
    exact congrArg Multiplicative.ofAdd ((trans hc q p).trans (add_comm ..))

/-- **Loop evaluation of a singular cocycle is a fundamental group character.** At
any basepoint, the value of a one-cocycle on a loop depends only on its based homotopy
class, and it takes a product of classes to the sum of their values.

Source: Derived on representatives from the question posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.1, Exercise 5, p. 205. -/
@[simp] theorem period_apply {c : (Cochains X G).X 1} (hc : (Cochains X G).d 1 2 c = 0)
    {x : X} (p : Path x x) : (period hc x (FundamentalGroup.fromPath (.mk p))).toAdd = value c p :=
  rfl

/-- **One basepoint in each path component suffices to detect a coboundary.** Choose
any set of marked points meeting every path component. A singular one-cocycle is a
coboundary exactly when all its loop periods at these marked points vanish.

Source: Derived here from the criterion posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §3.1, Exercise 5(d), p. 205. -/
theorem coboundary_iff_marked {c : (Cochains X G).X 1} (hc : (Cochains X G).d 1 2 c = 0)
    (S : Set X) (meets : ∀ x : X, ∃ y ∈ S, Joined y x) :
    c ∈ ((Cochains X G).d 0 1).hom.range ↔
      ∀ x ∈ S, ∀ g : FundamentalGroup X x, period hc x g = 1 := by
  rw [coboundary_iff_periods hc]
  constructor
  · intro h x _ g; obtain ⟨p, ep⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    have e : FundamentalGroup.fromPath (.mk p) = g := congrArg FundamentalGroup.fromPath ep
    rw [← e]; exact congrArg Multiplicative.ofAdd (h x p)
  · intro h x p
    obtain ⟨y, hy, ⟨q⟩⟩ := meets x
    have z := congrArg Multiplicative.toAdd (h y hy (.of (.mk ((q.trans p).trans q.symm))))
    change value c ((q.trans p).trans q.symm) = 0 at z
    rw [trans hc, trans hc, symm hc] at z; abel_nf at z; exact z

/-- **A singular primitive can be prescribed at one point of each path component.**
For a singular one-coboundary, choose one marked point and one group element in
each path component. There is a unique function on points with the prescribed
values whose endpoint differences realize the given one-cochain on every path.

Source: Derived here from the endpoint criterion posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §3.1, Exercise 5(d), p. 205. -/
theorem normalized_primitive {c : (Cochains X G).X 1} (h : c ∈ ((Cochains X G).d 0 1).hom.range)
    (rep : ZerothHomotopy X → X) (marks : ∀ k, ZerothHomotopy.mk (rep k) = k)
    (v : ZerothHomotopy X → G) : ∃! u : X → G, IsPrimitive c u ∧ ∀ k, u (rep k) = v k := by
  obtain ⟨g, rfl⟩ := h
  let u := atPoint g
  have hu : IsPrimitive ((Cochains X G).d 0 1 g) u := fun _ ↦ atPoint_d g _
  let w (x : X) := u x + (v (.mk x) - u (rep (.mk x)))
  have hw : IsPrimitive ((Cochains X G).d 0 1 g) w := by
    intro x y p; rw [hu p]; dsimp [w]; rw [ZerothHomotopy.sound p]; abel
  have hwv (k) : w (rep k) = v k := by dsimp [w]; rw [marks]; abel
  refine ⟨w, ⟨hw, hwv⟩, ?_⟩
  rintro w' ⟨hw', hv'⟩
  obtain ⟨a, ha, _⟩ := (primitive_iff_component_constant hw w').mp hw'
  have zero (k) : a k = 0 := by
    have eq := ha (rep k); rw [marks, hv', hwv] at eq
    exact (add_left_cancel ((add_zero (v k)).trans eq)).symm
  funext x; rw [ha, zero, add_zero]

end SingularPathValue

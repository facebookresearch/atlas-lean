/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.EndpointMapMultigraph.FiniteMultigraph
public import MathlibExt.Combinatorics.EndpointMapMultigraph.OrientedIncidence
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Ring

/-!
# Modular bicycles and the Jacobian

Each edge contributes a separate incidence column. The Jacobian here is the quotient
of integral degree-zero divisors by the integral Laplacian image. No reduced matrix,
sink, spanning tree or edge ordering is used to define the group.

`bicycleEquiv` sends an edge vector in both the modular cut and cycle spaces to the
class of the integral divisor `Lf/m` for a potential lift `f`. Lift independence uses
connectedness and reduction modulo `m`. Uniqueness in the other direction uses the
sum-of-squares identity over the integers, not a positivity argument in a finite field.
`harmonicEquiv` describes the same bicycles as harmonic functions modulo constants.
`circuit_iff` and `circuitJacobian` work out the cycle, retaining parallel edge labels.
-/
namespace EndpointMapMultigraph.FiniteMultigraph.ModularBicycles
open Finset Function Matrix
variable (G : FiniteMultigraph)

/-- **Incidence matrix with arbitrary coefficients.** Each column is the first
endpoint indicator minus the second. Parallel edges remain distinct; a loop has a
zero column.

Source: Andrew Berget, [*Critical groups of graphs with reflective symmetry*, §2, pp. 3–4](https://arxiv.org/pdf/1208.0632v3#page=3). -/
@[expose] public def incidence (R : Type*) [CommRing R] : Matrix G.Vertex G.Edge R :=
  Matrix.of fun v e => (if G.end₁ e = v then 1 else 0) - if G.end₂ e = v then 1 else 0

/-- **Agreement with the real incidence matrix.** Extending the coefficient choice
to the reals gives the library's oriented incidence, with its endpoint convention.

Source: Berget, [§2, p. 3](https://arxiv.org/pdf/1208.0632v3#page=3); the identification with the real matrix is definitional. -/
public theorem incidence_real : incidence G ℝ = orientedIncidence G.end₁ G.end₂ := rfl

/-- **Coboundary of a potential.** On the oriented edge from its second endpoint
to its first this is the potential at the first minus that at the second.

Source: Berget, [§2, p. 3](https://arxiv.org/pdf/1208.0632v3#page=3), the transpose of the boundary map. -/
@[expose] public def gradient (R : Type*) [CommRing R] : (G.Vertex → R) →ₗ[R] (G.Edge → R) where
  toFun f e := f (G.end₁ e) - f (G.end₂ e)
  map_add' f g := by ext e; simp; abel
  map_smul' k f := by ext e; simp [mul_sub]

/-- **Boundary of an edge flow.** Multiply the incidence matrix by an edge vector,
summing the signed incoming contributions at each vertex.

Source: Berget, [§2, p. 3](https://arxiv.org/pdf/1208.0632v3#page=3). -/
@[expose] public def boundary (R : Type*) [CommRing R] := (incidence G R).mulVecLin

/-- **Laplacian as boundary of the gradient.** This is `BBᵀ`, including the
multiplicity of each edge, over the chosen ring.

Source: Berget, [Appendix A, Proposition A.1, p. 13](https://arxiv.org/pdf/1208.0632v3#page=13), for the Laplacian as boundary times coboundary. -/
@[expose] public def lap (R : Type*) [CommRing R] := (boundary G R).comp (gradient G R)

private lemma grad_vec {R : Type*} [CommRing R] (f : G.Vertex → R) :
    f ᵥ* incidence G R = gradient G R f := by
  ext e; simp [vecMul, dotProduct, incidence, gradient, mul_sub, sum_sub_distrib]
private lemma div_sum {R : Type*} [CommRing R] (x : G.Edge → R) : ∑ v, boundary G R x v = 0 := by
  have h := dotProduct_mulVec (fun _ => (1 : R)) (incidence G R) x
  rw [grad_vec, show gradient G R (fun _ => 1) = 0 by ext; simp [gradient], zero_dotProduct] at h
  simpa [dotProduct, boundary] using h
private lemma integral_rigidity {f : G.Vertex → ℤ} (h : lap G ℤ f = 0) : gradient G ℤ f = 0 := by
  have e := dotProduct_mulVec f (incidence G ℤ) (gradient G ℤ f)
  change f ⬝ᵥ lap G ℤ f = _ at e
  rw [grad_vec, h, dotProduct_zero] at e
  have nonneg (i : G.Edge) (_ : i ∈ univ) := mul_self_nonneg ((gradient G ℤ f) i)
  have zero := (sum_eq_zero_iff_of_nonneg nonneg).mp e.symm
  funext i; exact mul_self_eq_zero.mp (zero i (mem_univ _))

private lemma grad_const {R : Type*} [CommRing R] {f : G.Vertex → R} (zero : gradient G R f = 0)
    (con : (underlyingGraph G.end₁ G.end₂).Preconnected) (u v : G.Vertex) : f u = f v := by
  obtain ⟨p⟩ := con u v; induction p with
  | nil => rfl
  | cons e p ih =>
    obtain ⟨_, a, ends⟩ := (underlyingGraph_adj G.end₁ G.end₂).mp e
    have h := sub_eq_zero.mp (show f (G.end₁ a) - f (G.end₂ a) = 0 from congrFun zero a)
    rcases ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.trans ih
    · exact h.symm.trans ih

/-- **Bicycle submodule.** Over `ZMod m`, a modular bicycle is an actual edge
vector that is both a circulation (zero boundary) and a cut (a gradient). For prime
`m` this is a vector space over the prime field.

Source: Berget, [§2, p. 3 and Appendix B, Proposition B.2, pp. 15–16](https://arxiv.org/pdf/1208.0632v3#page=16); here the maps are reduced modulo `m`. -/
public def bicycles (m : ℕ) : Submodule (ZMod m) (G.Edge → ZMod m) :=
  LinearMap.ker (boundary G (ZMod m)) ⊓ LinearMap.range (gradient G (ZMod m))

/-- **Integral degree-zero divisors.** The coefficients of a divisor sum to zero.

Source: Matthew Baker and Serguei Norine, [*Harmonic morphisms and hyperelliptic graphs*, §1.3, p. 4](https://arxiv.org/pdf/0707.1309v2#page=4), degree-zero divisors. -/
@[expose] public def degreeZero : Submodule ℤ (G.Vertex → ℤ) where
  carrier := {D | ∑ v, D v = 0}
  zero_mem' := by simp
  add_mem' := by intro D E h k; change ∑ v, (D v + E v) = 0; rw [sum_add_distrib, h, k, add_zero]
  smul_mem' := by intro k D h; change ∑ v, k * D v = 0; rw [← mul_sum, h, mul_zero]

/-- **Chip-firing map.** An integer potential gives its principal degree-zero divisor
by applying the integral graph Laplacian.

Source: Baker–Norine, [§1.3, pp. 4–5](https://arxiv.org/pdf/0707.1309v2#page=4), principal divisors and the Jacobian quotient. -/
public def firing : (G.Vertex → ℤ) →ₗ[ℤ] degreeZero G :=
  (lap G ℤ).codRestrict _ fun f => div_sum G (gradient G ℤ f)

/-- **The integral divisor-class group.** Two degree-zero divisors give the same
Jacobian class exactly when their difference is the Laplacian of an integral potential.

Source: Baker–Norine, [§1.3, pp. 4–5](https://arxiv.org/pdf/0707.1309v2#page=4), the divisor presentation; Berget, [Appendix A, Proposition A.1, p. 13](https://arxiv.org/pdf/1208.0632v3#page=13), the Laplacian and the critical group. -/
public abbrev Jacobian := (degreeZero G) ⧸ LinearMap.range (firing G)

/-- **Divisor class map.** The natural homomorphism onto the integral Jacobian.

Source: Baker–Norine, [§1.3, pp. 4–5](https://arxiv.org/pdf/0707.1309v2#page=4), principal divisors and the Jacobian quotient. -/
public def classMap : degreeZero G →ₗ[ℤ] Jacobian G := (LinearMap.range (firing G)).mkQ

/-- **Vanishing test for divisor classes.** A zero-degree divisor represents zero
exactly if it is principal, with an integer potential witness.

Source: Baker–Norine, [§1.3, pp. 4–5](https://arxiv.org/pdf/0707.1309v2#page=4), principal divisors and the Jacobian quotient. -/
public theorem class_zero (D : degreeZero G) : classMap G D = 0 ↔ ∃ f, lap G ℤ f = D.val := by
  change Submodule.Quotient.mk (p := LinearMap.range (firing G)) D = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]; exact ⟨fun ⟨f, h⟩ => ⟨f, congrArg Subtype.val h⟩,
    fun ⟨f, h⟩ => ⟨f, Subtype.ext h⟩⟩

private def red {A : Type*} (m : ℕ) : (A → ℤ) →+ (A → ZMod m) where
  toFun f v := f v
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp
private lemma red_grad (m : ℕ) (f : G.Vertex → ℤ) :
    red m (gradient G ℤ f) = gradient G (ZMod m) (red m f) := by ext; simp [red, gradient]
private lemma red_lap (m : ℕ) (f : G.Vertex → ℤ) :
    red m (lap G ℤ f) = lap G (ZMod m) (red m f) := by
  ext v; change (↑(∑ e, incidence G ℤ v e * (f (G.end₁ e) - f (G.end₂ e))) : ZMod m) = _
  simp [lap, boundary, gradient, mulVec, dotProduct, incidence, red, Int.cast_ite]
private lemma red_multiple (m : ℕ) {A : Type*} (f : A → ℤ) : red m ((m : ℤ) • f) = 0 := by
  ext x; change ((↑((m : ℤ) * f x) : ZMod m)) = 0; simp
private lemma divisible (m : ℕ) {A : Type*} {f : A → ℤ} (h : red m f = 0) :
    ∃ g, f = (m : ℤ) • g := by
  have each x := (ZMod.intCast_zmod_eq_zero_iff_dvd (f x) m).mp (congrFun h x)
  choose g eq using each; exact ⟨g, funext eq⟩

/-- **Certificate for the bicycle-to-Jacobian correspondence.** An integral potential
`f` reduces to a potential of the given edge vector, and `Lf = mD` for an integral
degree-zero representative `D` of the proposed class. For positive `m`, this records
exact integer division `D = Lf/m`, not just equality of group orders.

Source: Berget, [Appendix B, pp. 15–16](https://arxiv.org/pdf/1208.0632v3#page=16) for modular cut–cycle intersection; this lift-and-divide certificate is derived here. -/
@[expose] public def Represents (m : ℕ) (x : G.Edge → ZMod m) (q : Jacobian G) :=
  ∃ (f : G.Vertex → ℤ) (D : degreeZero G), (∀ e, ((gradient G ℤ f e : ℤ) : ZMod m) = x e) ∧
    lap G ℤ f = (m : ℤ) • D.val ∧ classMap G D = q

private lemma compatible_sub {m x y q z} (h : Represents G m x q) (k : Represents G m y z) :
    Represents G m (x - y) (q - z) := by
  obtain ⟨f, D, h, e, rfl⟩ := h; obtain ⟨g, E, k, t, rfl⟩ := k
  refine ⟨f - g, D - E, ?_, ?_, map_sub ..⟩
  · intro i; rw [map_sub, Pi.sub_apply, Int.cast_sub, h i, k i]; rfl
  · rw [map_sub, e, t, ← smul_sub]; rfl
private lemma compatible_add {m x y q z} (h : Represents G m x q) (k : Represents G m y z) :
    Represents G m (x + y) (q + z) := by
  obtain ⟨f, D, h, e, rfl⟩ := h; obtain ⟨g, E, k, t, rfl⟩ := k
  refine ⟨f + g, D + E, ?_, ?_, map_add ..⟩
  · intro i; rw [map_add, Pi.add_apply, Int.cast_add, h i, k i]; rfl
  · rw [map_add, e, t, ← smul_add]; rfl

private abbrev Killed (m : ℕ) := Submodule.torsionBy ℤ (Jacobian G) (m : ℤ)
private lemma killed_of_rep {m x q} (h : Represents G m x q) : q ∈ Killed G m := by
  obtain ⟨f, D, _, eq, rfl⟩ := h
  change (m : ℤ) • classMap G D = 0; rw [← map_smul, class_zero]; exact ⟨f, eq⟩
private lemma bicycle_of_rep {m x q} (h : Represents G m x q) : x ∈ bicycles G m := by
  obtain ⟨f, D, h, eq, _⟩ := h; have g : red m (gradient G ℤ f) = x := funext h
  rw [red_grad] at g; subst x; refine ⟨?_, ⟨_, rfl⟩⟩
  change lap G (ZMod m) (red m f) = 0; rw [← red_lap, eq, red_multiple]
private lemma exists_class {m : ℕ} (pos : 0 < m) (x : bicycles G m) :
    ∃ q, Represents G m x.val q := by
  obtain ⟨f, eq⟩ := x.prop.2
  choose g lift using fun v => ZMod.intCast_surjective (f v)
  have redg : red m g = f := funext lift
  have zero : red m (lap G ℤ g) = 0 := by
    rw [red_lap, redg]; change boundary G (ZMod m) (gradient G (ZMod m) f) = 0
    rw [eq]; exact x.prop.1
  obtain ⟨D, hD⟩ := divisible m zero
  have deg : D ∈ degreeZero G := by
    have sum := div_sum G (gradient G ℤ g); change ∑ v, lap G ℤ g v = 0 at sum
    rw [hD] at sum; change ∑ v, (m : ℤ) * D v = 0 at sum; rw [← mul_sum] at sum
    exact (mul_eq_zero.mp sum).resolve_left (by exact_mod_cast pos.ne')
  refine ⟨_, g, ⟨D, deg⟩, ?_, hD, rfl⟩; intro i
  exact congrFun ((red_grad G m g).trans ((congrArg _ redg).trans eq)) i
private lemma exists_bicycle {m : ℕ} (q : Killed G m) : ∃ x, Represents G m x q.val := by
  obtain ⟨D, eq⟩ := (LinearMap.range (firing G)).mkQ_surjective q.val
  change classMap G D = q.val at eq
  have h : classMap G ((m : ℤ) • D) = 0 := by rw [map_smul, eq]; exact q.prop
  obtain ⟨f, lf⟩ := (class_zero G _).mp h
  exact ⟨red m (gradient G ℤ f), f, D, fun _ => rfl, lf, eq⟩

private lemma vanishing_flow {m : ℕ} (pos : 0 < m) (con : (underlyingGraph G.end₁ G.end₂).Connected)
    {q : Jacobian G} (h : Represents G m 0 q) : q = 0 := by
  obtain ⟨f, D, h, lap_eq, rfl⟩ := h; apply (class_zero G _).mpr
  have zero := funext h; change red m (gradient G ℤ f) = 0 at zero; rw [red_grad] at zero
  obtain ⟨r⟩ := con.nonempty
  let c : G.Vertex → ℤ := fun _ => f r
  have lift : red m (f - c) = 0 := by
    ext v; change ((↑(f v - f r) : ZMod m)) = 0; rw [Int.cast_sub, sub_eq_zero]
    exact grad_const G zero con.preconnected v r
  obtain ⟨g, eq⟩ := divisible m lift; refine ⟨g, ?_⟩
  have constLap : lap G ℤ c = 0 := by
    change boundary G ℤ (gradient G ℤ c) = 0
    rw [show gradient G ℤ c = 0 by ext; simp [gradient, c], map_zero]
  have d := congrArg (lap G ℤ) eq; rw [map_sub, constLap, sub_zero, map_smul, lap_eq] at d
  funext v; exact (mul_left_cancel₀ (by exact_mod_cast pos.ne' : (m : ℤ) ≠ 0) (congrFun d v)).symm
private lemma vanishing_class {m : ℕ} {x : G.Edge → ZMod m} (h : Represents G m x 0) : x = 0 := by
  obtain ⟨f, D, flow, lf, cl⟩ := h; obtain ⟨g, lg⟩ := (class_zero G D).mp cl
  have h : lap G ℤ (f - (m : ℤ) • g) = 0 := by rw [map_sub, map_smul, lg, lf, sub_self]
  have rigid := integral_rigidity G h; rw [map_sub, map_smul, sub_eq_zero] at rigid
  have eq : red m (gradient G ℤ f) = x := funext flow; rw [rigid, red_multiple] at eq; exact eq.symm
private lemma unique_class {m x q z} (pos : 0 < m) (con : (underlyingGraph G.end₁ G.end₂).Connected)
    (a : Represents G m x q) (b : Represents G m x z) : q = z := by
  have h := compatible_sub G a b; rw [sub_self] at h
  exact sub_eq_zero.mp (vanishing_flow G pos con h)
private lemma unique_flow {m x y q} (a : Represents G m x q) (b : Represents G m y q) : x = y := by
  have h := compatible_sub G a b; rw [sub_self] at h; exact sub_eq_zero.mp (vanishing_class G h)

private noncomputable def toKilled {m : ℕ} (pos : 0 < m) (x : bicycles G m) : Killed G m :=
  ⟨(exists_class G pos x).choose, killed_of_rep G (exists_class G pos x).choose_spec⟩
private lemma canonical {m : ℕ} (pos : 0 < m) (x : bicycles G m) :
    Represents G m x.val (toKilled G pos x).val :=
  (exists_class G pos x).choose_spec

/-- **Modular bicycles and the killed subgroup of a connected multigraph.** For every
positive modulus `m`, this additive isomorphism sends a bicycle to the integral class
of `Lf/m`, independent of the chosen potential lift `f`. Conversely, from a class killed
by `m`, choose an integral representative `D` and solve `Lf = mD`; its gradient modulo
`m` is the unique corresponding bicycle. For prime `p`, the target is the subgroup
killed by `p`, not the full primary subgroup or the quotient by `p`.

Source: Berget, [Appendix B, Proposition B.2, pp. 15–16](https://arxiv.org/pdf/1208.0632v3#page=16) for the prime bicycle space; the explicit divisor-class identification and extension to positive moduli are derived here. -/
public noncomputable def bicycleEquiv {m : ℕ} (pos : 0 < m)
    (con : (underlyingGraph G.end₁ G.end₂).Connected) :
    bicycles G m ≃+ Submodule.torsionBy ℤ (Jacobian G) (m : ℤ) := by
  let F : bicycles G m →+ Killed G m := {
    toFun := toKilled G pos
    map_zero' := Subtype.ext (vanishing_flow G pos con (canonical G pos 0))
    map_add' := fun x y => Subtype.ext (unique_class G pos con (canonical G pos (x + y))
      (compatible_add G (canonical G pos x) (canonical G pos y))) }
  apply AddEquiv.ofBijective F; constructor
  · intro x y eq; apply Subtype.ext
    have same : (toKilled G pos x).val = (toKilled G pos y).val := congrArg Subtype.val eq
    apply unique_flow G (canonical G pos x); rw [same]; exact canonical G pos y
  · intro q; obtain ⟨x, h⟩ := exists_bicycle G q; refine ⟨⟨x, bicycle_of_rep G h⟩, ?_⟩
    exact Subtype.ext (unique_class G pos con (canonical G pos _) h)

/-- **Computing the equivalence on a representative.** On a connected graph with
positive modulus, a bicycle has the proposed class as its image exactly when there
is an integral potential and divisor satisfying the lift-and-divide certificate.
This specifies the map despite the noncomputable choices used to package a bijection.

Source: Berget, [Appendix B, Proposition B.2, p. 16](https://arxiv.org/pdf/1208.0632v3#page=16); the characterization of the integral class is derived here. -/
public theorem bicycleEquiv_eq_iff {m : ℕ} (pos : 0 < m)
    (con : (underlyingGraph G.end₁ G.end₂).Connected)
    (x : bicycles G m) (q : Jacobian G) :
    (bicycleEquiv G pos con x).val = q ↔ Represents G m x.val q := by
  change (toKilled G pos x).val = q ↔ _
  constructor
  · rintro rfl; exact canonical G pos x
  · exact unique_class G pos con (canonical G pos x)

/-- **Modular harmonic potentials.** These are vertex functions killed by the
Laplacian modulo `m`. Over a finite field they need not be constant, even though an
integral harmonic function on a connected graph is constant.

Source: Berget, [Appendix B, Proposition B.2, p. 16](https://arxiv.org/pdf/1208.0632v3#page=16), the map from the modular Laplacian kernel to edge vectors. -/
public abbrev Harmonic (m : ℕ) := LinearMap.ker (lap G (ZMod m))

/-- **Adding a constant does not change a potential's bicycle.** The submodule
consists of modular harmonic potentials having a single common vertex value.

Source: Berget, [§2, p. 3 and Appendix B, p. 16](https://arxiv.org/pdf/1208.0632v3#page=16); constants are the gradient kernel on a connected graph. -/
@[expose] public def constants (m : ℕ) : Submodule (ZMod m) (Harmonic G m) where
  carrier := {f | ∀ u v, f.val u = f.val v}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {_ _} hf hg u v => congrArg₂ (· + ·) (hf u v) (hg u v)
  smul_mem' := fun k _ hf u v => congrArg (k * ·) (hf u v)

private def edgeOf (m : ℕ) : Harmonic G m →ₗ[ZMod m] bicycles G m :=
  ((gradient G (ZMod m)).comp (Harmonic G m).subtype).codRestrict _
    fun x => ⟨x.prop, ⟨x.val, rfl⟩⟩
private lemma edge_surj (m : ℕ) : Surjective (edgeOf G m) := by
  intro y; obtain ⟨x, h⟩ := y.prop.2; have v : x ∈ Harmonic G m := by
    change boundary G (ZMod m) (gradient G (ZMod m) x) = 0; rw [h]; exact y.prop.1
  exact ⟨⟨x, v⟩, Subtype.ext h⟩
private lemma edge_ker (m : ℕ) (con : (underlyingGraph G.end₁ G.end₂).Preconnected) :
    LinearMap.ker (edgeOf G m) = constants G m := by
  ext x; constructor
  · intro h; exact grad_const G (congrArg Subtype.val (show edgeOf G m x = 0 from h)) con
  · intro h; apply Subtype.ext; funext e; exact sub_eq_zero.mpr (h (G.end₁ e) (G.end₂ e))

/-- **Harmonic potentials modulo constants on a preconnected graph.** If every pair
of vertices is connected by a path, taking the gradient induces a linear isomorphism
from modular harmonic potentials modulo global constants to bicycles. On a disconnected
graph the gradient kills every function constant on each component, not just global constants.

Source: Berget, [Appendix B, Proposition B.2, p. 16](https://arxiv.org/pdf/1208.0632v3#page=16), the modular gradient. -/
public noncomputable def harmonicEquiv (m : ℕ)
    (con : (underlyingGraph G.end₁ G.end₂).Preconnected) :
    (Harmonic G m ⧸ constants G m) ≃ₗ[ZMod m] bicycles G m :=
  (Submodule.quotEquivOfEq _ _ (edge_ker G m con).symm).trans
    ((edgeOf G m).quotKerEquivOfSurjective (edge_surj G m))

/-- **Gradient rule for the quotient equivalence.** On an explicit harmonic
representative the map just subtracts endpoint values, edge by edge.

Source: Berget, [Appendix B, Proposition B.2, p. 16](https://arxiv.org/pdf/1208.0632v3#page=16). -/
public theorem harmonicEquiv_apply (m : ℕ) (con : (underlyingGraph G.end₁ G.end₂).Preconnected)
    (f : Harmonic G m) :
    (harmonicEquiv G m con ((constants G m).mkQ f)).val = gradient G (ZMod m) f.val := by
  simp only [harmonicEquiv, LinearEquiv.trans_apply]; rfl

/-- **Finite test for a modular bicycle.** Check the boundary directly and look for
a vertex potential with the given edge differences. This is exhaustive, not intended
as a fast large-graph solver. The output concerns individual labeled edge vectors.

Source: Berget, [§2, p. 3 and Appendix B, Proposition B.2, p. 16](https://arxiv.org/pdf/1208.0632v3#page=16); the finite test is derived here. -/
@[expose] public def check (m : ℕ) [NeZero m] (x : G.Edge → ZMod m) :=
  decide ((∀ v, boundary G (ZMod m) x v = 0) ∧
    ∃ f : G.Vertex → ZMod m, ∀ e, gradient G (ZMod m) f e = x e)

/-- **Soundness and completeness of the edge-vector test.** Both modular conditions
are required. Being a circulation alone or being a cut alone is insufficient.

Source: Berget, [Appendix B, Proposition B.2, p. 16](https://arxiv.org/pdf/1208.0632v3#page=16); correctness of the finite test is derived here. -/
public theorem check_iff (m : ℕ) [NeZero m] (x : G.Edge → ZMod m) :
    check G m x = true ↔ x ∈ bicycles G m := by
  rw [check, decide_eq_true_eq]; constructor
  · rintro ⟨h, f, e⟩; exact ⟨funext h, ⟨f, funext e⟩⟩
  · rintro ⟨h, f, e⟩; exact ⟨congrFun h, ⟨f, congrFun e⟩⟩

/-- **Count the classes killed by a positive modulus on a connected graph.** Enumerate
modular edge vectors, retaining each bicycle once regardless of the number of lifts. The
result counts classes annihilated by the modulus, not potentials or the entire primary part.

Source: Berget, [Appendix B, pp. 15–16](https://arxiv.org/pdf/1208.0632v3#page=16); the exact counting procedure follows from the explicit class equivalence. -/
public theorem count_killed (m : ℕ) [NeZero m] (con : (underlyingGraph G.end₁ G.end₂).Connected) :
    Nat.card (Submodule.torsionBy ℤ (Jacobian G) (m : ℤ)) =
      (univ.filter (fun x => check G m x)).card := by
  rw [← Nat.card_congr (bicycleEquiv G (Nat.pos_of_ne_zero (NeZero.ne m)) con).toEquiv]
  let S := univ.filter (fun x => check G m x)
  let e : bicycles G m ≃ S := Equiv.subtypeEquivRight fun x => by
    simp only [S, mem_filter, mem_univ, true_and]; exact (check_iff G m x).symm
  exact (Nat.card_congr e).trans (Nat.card_eq_fintype_card.trans (Fintype.card_coe S))

/-- **Uniformly oriented cycle model.** Edge `i` has first endpoint `i` and second
endpoint `i+1` modulo `n`. For `n≥3` this is the ordinary cycle; `n=2` has two
parallel edges and `n=1` one loop. Edge labels are never collapsed.

Source: Berget, [§2, pp. 3–4](https://arxiv.org/pdf/1208.0632v3#page=3), oriented circuits; the cyclic indexing is used for the calculation here. -/
public abbrev circuit (n : ℕ) [NeZero n] : FiniteMultigraph where
  Vertex := ZMod n
  Edge := ZMod n
  vertexFintype := inferInstance
  edgeFintype := inferInstance
  vertexDecEq := inferInstance
  edgeDecEq := inferInstance
  end₁ i := i
  end₂ i := i + 1

private lemma circuit_div {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    (x : ZMod n → R) (v : ZMod n) :
    boundary (circuit n) R x v = x v - x (v - 1) := by
  change (∑ i : ZMod n, ((if i = v then 1 else 0) - (if i + 1 = v then 1 else 0) : R) * x i) = _
  simp_rw [sub_mul, ite_mul, one_mul, zero_mul, ← eq_sub_iff_add_eq]; rw [sum_sub_distrib]; simp
private lemma on_circuit {n : ℕ} [NeZero n] {A : Type*} (f : ZMod n → A)
    (h : ∀ i, f (i + 1) = f i) (v : ZMod n) : f v = f 0 := by
  have all (j : ℕ) : f (j : ZMod n) = f 0 := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.cast_succ, h, ih]
  simpa using all v.val
/-- **Connectivity of the endpoint cycle.** Successive additions of one visit every
residue, including in the one-vertex and parallel-edge cases.

Source: Berget, [§2, pp. 3–4](https://arxiv.org/pdf/1208.0632v3#page=4), oriented circuits; this is the connectivity proof for the indexing model. -/
public theorem circuit_connected (n : ℕ) [NeZero n] :
    (underlyingGraph (circuit n).end₁ (circuit n).end₂).Connected := by
  let H := underlyingGraph (circuit n).end₁ (circuit n).end₂
  have step (v : ZMod n) : H.Reachable v (v + 1) := by
    by_cases eq : v = v + 1
    · exact eq ▸ SimpleGraph.Reachable.refl _
    · exact ((underlyingGraph_adj _ _).mpr ⟨eq, v, Or.inl ⟨rfl, rfl⟩⟩).reachable
  have path (j : ℕ) : H.Reachable 0 (j : ZMod n) := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.cast_succ]; exact ih.trans (step _)
  have from_zero (v : ZMod n) : H.Reachable 0 v := by simpa using path v.val
  exact ⟨fun u v => (from_zero u).symm.trans (from_zero v)⟩
private lemma total_shift {n : ℕ} [NeZero n] {R : Type*} [CommRing R] (f : ZMod n → R) :
    ∑ i : ZMod n, f (i + 1) = ∑ i, f i :=
  Fintype.sum_equiv (Equiv.addRight (1 : ZMod n)) _ _ (fun _ => rfl)
private lemma gradient_sum {n : ℕ} [NeZero n] {R : Type*} [CommRing R] (f : ZMod n → R) :
    ∑ i, gradient (circuit n) R f i = 0 := by
  change (∑ i : ZMod n, (f i - f (i + 1))) = 0; rw [sum_sub_distrib, total_shift, sub_self]

-- Discrete integration: define an antiderivative along the first n−1 edges. Its last
-- difference agrees exactly when the full circuit sum vanishes.
private lemma cycle_integrate {n : ℕ} [NeZero n] {R : Type*} [CommRing R] (y : ZMod n → R)
    (h : ∑ i, y i = 0) : ∃ f, gradient (circuit n) R f = y := by
  let A (j : ℕ) := ∑ i ∈ range j, y (i : ZMod n)
  have full : A n = 0 := by
    rw [← h]; change (∑ i ∈ range n, y (i : ZMod n)) = _
    rw [← Fin.sum_univ_eq_sum_range]
    exact Fintype.sum_equiv (ZMod.finEquiv n) _ _ (fun i => by congr 1; cases n with
      | zero => exact i.elim0
      | succ n => apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt)
  refine ⟨fun v => - A v.val, ?_⟩; funext v
  have suc (j) : A (j + 1) = A j + y (j : ZMod n) := sum_range_succ ..
  change -A v.val - -A (v + 1).val = y v
  have lt := ZMod.val_lt v
  have eq : (v + 1).val = (v.val + 1) % n := by
    rw [← ZMod.val_natCast, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  have l := suc v.val; rw [ZMod.natCast_zmod_val] at l
  by_cases last : v.val + 1 = n
  · rw [eq, last, Nat.mod_self]; rw [last, full] at l
    change -(A v.val) - -(∑ i ∈ range 0, y (i : ZMod n)) = _; simp; linear_combination l
  · rw [eq, Nat.mod_eq_of_lt (by omega), l]; abel

/-- **Bicycles on the coherently oriented cycle.** For cycle length `n > 0`, an edge
vector modulo `m` is a bicycle exactly when it is constant with value `k` and `nk = 0`
in `ZMod m`. The boundary condition gives constancy; the cut condition gives `nk = 0`.

Source: Berget, [§2, pp. 3–4 and Appendix B, p. 16](https://arxiv.org/pdf/1208.0632v3#page=4); the cycle computation follows by summation and discrete integration. -/
public theorem circuit_iff (n m : ℕ) [NeZero n] (x : ZMod n → ZMod m) :
    x ∈ bicycles (circuit n) m ↔ (∀ i, x i = x 0) ∧ (n : ZMod m) * x 0 = 0 := by
  constructor
  · rintro ⟨flow, f, grad⟩
    have same := on_circuit x (fun i => by
      have h := congrFun (show boundary (circuit n) (ZMod m) x = 0 from flow) (i + 1)
      rw [circuit_div, add_sub_cancel_right, Pi.zero_apply, sub_eq_zero] at h; exact h)
    refine ⟨same, ?_⟩; have h := gradient_sum f; rw [grad] at h
    have sum : (∑ i, x i) = ∑ _ : ZMod n, x 0 := sum_congr rfl (fun i _ => same i)
    change (∑ i : ZMod n, x i) = 0 at h; rw [sum] at h
    simpa only [sum_const, card_univ, ZMod.card, nsmul_eq_mul] using h
  · rintro ⟨same, zero⟩; constructor
    · funext v; rw [circuit_div, same v, same (v - 1), sub_self]; rfl
    · apply cycle_integrate; rw [sum_congr rfl (fun i _ => same i)]
      simpa only [sum_const, card_univ, ZMod.card, nsmul_eq_mul] using zero

/-- **Prime torsion on a cycle.** If `p` divides the cycle length then every constant
edge vector is a bicycle, giving one dimension. Otherwise the only bicycle is zero.
The count is that of the actual Jacobian classes annihilated by `p`.

Source: Berget, [Appendix B, Proposition B.2, p. 16](https://arxiv.org/pdf/1208.0632v3#page=16); this prime-cycle specialization is derived here. -/
public theorem circuit_prime_card (n p : ℕ) [NeZero n] [Fact p.Prime] :
    Nat.card (Submodule.torsionBy ℤ (Jacobian (circuit n)) (p : ℤ)) = if p ∣ n then p else 1 := by
  have eq := bicycleEquiv (circuit n) (Fact.out : p.Prime).pos (circuit_connected n)
  rw [← Nat.card_congr eq.toEquiv]
  split_ifs with dvd
  · let e : bicycles (circuit n) p ≃ ZMod p := {
      toFun := fun x => x.val 0
      invFun := fun k => ⟨fun _ => k, (circuit_iff ..).mpr ⟨fun _ => rfl,
        by rw [(ZMod.natCast_eq_zero_iff n p).mpr dvd, zero_mul]⟩⟩
      left_inv := fun x => Subtype.ext (funext fun i => ((circuit_iff ..).mp x.prop).1 i |>.symm)
      right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans (Nat.card_eq_fintype_card.trans (ZMod.card p))
  · apply Nat.card_eq_one_iff_unique.mpr; refine ⟨?_, inferInstance⟩
    refine ⟨fun a b => ?_⟩; apply Subtype.ext; funext i
    have zero (x : bicycles (circuit n) p) : x.val i = 0 := by
      obtain ⟨c, z⟩ := (circuit_iff ..).mp x.prop
      exact (c i).trans ((mul_eq_zero.mp z).resolve_left
        (fun e => dvd ((ZMod.natCast_eq_zero_iff n p).mp e)))
    rw [zero a, zero b]

private lemma principal_multiple (n : ℕ) [NeZero n] (D : degreeZero (circuit n)) :
    ∃ g, lap (circuit n) ℤ g = (n : ℤ) • D.val := by
  obtain ⟨f, h⟩ := cycle_integrate D.val D.prop
  let x (i : ZMod n) := -f (i + 1)
  have bd : boundary (circuit n) ℤ x = D.val := by
    funext v; rw [circuit_div]; simp only [x, sub_add_cancel]; rw [← h]
    change -f (v + 1) - -f v = f v - f (v + 1); abel
  let c : ZMod n → ℤ := fun _ => ∑ i, x i
  have zero : ∑ i, (((n : ℤ) • x) - c) i = 0 := by
    change (∑ i : ZMod n, ((n : ℤ) * x i - ∑ j, x j)) = 0
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, ZMod.card, nsmul_eq_mul, sub_self]
  obtain ⟨g, hg⟩ := cycle_integrate _ zero; refine ⟨g, ?_⟩
  change boundary (circuit n) ℤ (gradient (circuit n) ℤ g) = _; rw [hg, map_sub, map_smul, bd]
  have cc : boundary (circuit n) ℤ c = 0 := by funext v; rw [circuit_div]; exact sub_self _
  rw [cc, sub_zero]

/-- **The cycle Jacobian is cyclic of order its length.** A constant edge coordinate
in `ZMod n` represents a bicycle. The class from that bicycle gives an additive
isomorphism onto the entire integral Jacobian: every zero-degree divisor on a cycle
becomes principal after multiplication by `n`.

Source: Berget, [§2, pp. 3–4 and Appendix A, Proposition A.1, p. 13](https://arxiv.org/pdf/1208.0632v3#page=13); the explicit cyclic calculation via discrete integration is derived here. -/
public noncomputable def circuitJacobian (n : ℕ) [NeZero n] : ZMod n ≃+ Jacobian (circuit n) := by
  let c : ZMod n ≃+ bicycles (circuit n) n := {
    toFun := fun k => ⟨fun _ => k, (circuit_iff ..).mpr ⟨fun _ => rfl,
      by rw [ZMod.natCast_self, zero_mul]⟩⟩
    invFun := fun x => x.val 0
    left_inv := fun _ => rfl
    right_inv := fun x => Subtype.ext (funext fun i => ((circuit_iff ..).mp x.prop).1 i |>.symm)
    map_add' := fun _ _ => rfl }
  have full : Submodule.torsionBy ℤ (Jacobian (circuit n)) (n : ℤ) = ⊤ := by
    apply top_unique; intro q _
    obtain ⟨D, rfl⟩ := (LinearMap.range (firing (circuit n))).mkQ_surjective q
    change (n : ℤ) • classMap (circuit n) D = 0; rw [← map_smul, class_zero]
    exact principal_multiple n D
  exact (c.trans (bicycleEquiv _ (Nat.pos_of_ne_zero (NeZero.ne n)) (circuit_connected n))).trans
    (LinearEquiv.ofTop _ full).toAddEquiv

/-- **The dimension jump for a prime on a cycle.** Over the prime field the
space of modular bicycles has dimension exactly one if `p` divides `n`, zero otherwise.
In particular the jump can occur already on two distinct parallel edges.

Source: Berget, [§2, pp. 3–4 and Appendix B, Proposition B.2, p. 16](https://arxiv.org/pdf/1208.0632v3#page=16); the dimension calculation is derived here. -/
public theorem circuit_finrank (n p : ℕ) [NeZero n] [Fact p.Prime] :
    Module.finrank (ZMod p) (bicycles (circuit n) p) = if p ∣ n then 1 else 0 := by
  classical
  have card := circuit_prime_card n p
  have eq := bicycleEquiv (circuit n) (Fact.out : p.Prime).pos (circuit_connected n)
  rw [← Nat.card_congr eq.toEquiv] at card
  let _ := Fintype.ofFinite (bicycles (circuit n) p)
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card] at card
  split_ifs at card ⊢ with dvd
  · apply Nat.pow_right_injective (Fact.out : p.Prime).one_lt; simpa using card
  · apply Nat.pow_right_injective (Fact.out : p.Prime).one_lt; simpa using card

/-- **Reverse a chosen set of edge orientations.** The two endpoint maps are swapped
exactly on `S`. Edge and vertex labels, including parallel edges, are retained.

Source: Berget, [§2, p. 3](https://arxiv.org/pdf/1208.0632v3#page=3), reversing an oriented edge negates its coordinate. -/
public abbrev reorient (S : Finset G.Edge) : FiniteMultigraph := { G with
  end₁ := fun e => if e ∈ S then G.end₂ e else G.end₁ e
  end₂ := fun e => if e ∈ S then G.end₁ e else G.end₂ e }

/-- **Sign change on reoriented edges.** This diagonal involution is the coordinate
change for modular circulations and cuts, also in characteristic two where negation
acts trivially.

Source: Berget, [§2, p. 3](https://arxiv.org/pdf/1208.0632v3#page=3). -/
@[expose] public def signs {R : Type*} [CommRing R] (S : Finset G.Edge)
    (x : G.Edge → R) (e : G.Edge) : R :=
  if e ∈ S then -x e else x e
private lemma signed_grad {R : Type*} [CommRing R] (S : Finset G.Edge) (f : G.Vertex → R) :
    gradient (reorient G S) R f = signs G S (gradient G R f) := by
  funext e; by_cases h : e ∈ S <;> simp [gradient, signs, reorient, h]
private lemma signed_boundary {R : Type*} [CommRing R] (S : Finset G.Edge) (x : G.Edge → R) :
    boundary (reorient G S) R (signs G S x) = boundary G R x := by
  funext v; apply sum_congr rfl; intro e _
  change incidence _ _ v e * signs G S x e = incidence G R v e * x e
  by_cases h : e ∈ S <;> simp [incidence, reorient, signs, h]; ring

/-- **The Laplacian ignores orientation.** The sign changes cancel between the
gradient and boundary maps. In particular the integral principal-divisor subgroup and
its Jacobian presentation are unchanged when orientation is chosen differently.

Source: Berget, [§2, p. 3 and Appendix A, Proposition A.1, p. 13](https://arxiv.org/pdf/1208.0632v3#page=13). -/
public theorem reorient_lap (S : Finset G.Edge) (R : Type*) [CommRing R] (f : G.Vertex → R) :
    lap (reorient G S) R f = lap G R f := by
  change boundary (reorient G S) R (gradient (reorient G S) R f) = _
  rw [signed_grad, signed_boundary]; rfl

/-- **Bicycles transform by edge signs alone.** A labeled edge vector satisfies the
cut and flow conditions in one orientation if and only if its sign transform satisfies
them in the reoriented graph. Thus the calculation is independent of arbitrary choices
of orientation, not of parallel-edge identities.

Source: Berget, [§2, p. 3 and Appendix B, p. 16](https://arxiv.org/pdf/1208.0632v3#page=16); the change-of-coordinates criterion is derived here. -/
public theorem reorient_iff (m : ℕ) (S : Finset G.Edge) (x : G.Edge → ZMod m) :
    signs G S x ∈ bicycles (reorient G S) m ↔ x ∈ bicycles G m := by
  change (boundary (reorient G S) _ (signs G S x) = 0 ∧
    ∃ f, gradient (reorient G S) _ f = signs G S x) ↔ _
  rw [signed_boundary]; constructor
  · rintro ⟨flow, f, g⟩; refine ⟨flow, f, ?_⟩; rw [signed_grad] at g
    funext e; have eq := congrFun g e; by_cases h : e ∈ S <;> simpa [signs, h] using eq
  · rintro ⟨flow, f, g⟩; exact ⟨flow, f, by rw [signed_grad, g]⟩

/-- **Integral divisor from a modular harmonic potential.** For a positive modulus
`m`, lift every potential value to its least nonnegative residue, apply the integral
Laplacian, and divide each coefficient by `m`. Harmonicity makes the division exact.
The definition is total at `m = 0`; it is not a lift-and-divide correspondence there.

Source: Berget, [Appendix B, pp. 15–16](https://arxiv.org/pdf/1208.0632v3#page=16) for the modular harmonic description; the normalized integral lift is derived here. -/
@[expose] public def liftDivisor {m : ℕ} (f : Harmonic G m) (v : G.Vertex) : ℤ :=
  lap G ℤ (fun u => ((f.val u).val : ℤ)) v / (m : ℤ)
private lemma lift_exact {m : ℕ} [NeZero m] (f : Harmonic G m) :
    lap G ℤ (fun u => ((f.val u).val : ℤ)) = (m : ℤ) • liftDivisor G f := by
  let g (u : G.Vertex) : ℤ := (f.val u).val
  have rg : red m g = f.val := by ext u; simp [red, g]
  have zero : red m (lap G ℤ g) = 0 := by rw [red_lap, rg]; exact f.prop
  funext v; have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp (congrFun zero v)
  exact (Int.mul_ediv_cancel' dvd).symm

/-- **The normalized lift has degree zero.** It is an admissible representative in
the integral divisor-class group, with no choice of a sink vertex.

Source: Berget, [Appendix A, Proposition A.1, p. 13](https://arxiv.org/pdf/1208.0632v3#page=13); the degree assertion follows by summing the integral Laplacian. -/
public def lifted {m : ℕ} [NeZero m] (f : Harmonic G m) : degreeZero G := ⟨liftDivisor G f, by
  have h := div_sum G (gradient G ℤ fun u => ((f.val u).val : ℤ))
  change (∑ v, lap G ℤ (fun u => ((f.val u).val : ℤ)) v) = 0 at h
  rw [lift_exact G f] at h; change (∑ v, (m : ℤ) * liftDivisor G f v) = 0 at h
  rw [← mul_sum] at h; exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast NeZero.ne m)⟩

/-- **The normalized representative computes the isomorphism.** Start with a modular
harmonic potential, pass to its gradient bicycle and then to the killed subgroup. The
result is exactly the integral class produced by normalized lift and division.

Source: Berget, [Appendix B, Proposition B.2, p. 16](https://arxiv.org/pdf/1208.0632v3#page=16); the representative calculation for the killed subgroup is derived here. -/
public theorem lift_class {m : ℕ} [NeZero m] (con : (underlyingGraph G.end₁ G.end₂).Connected)
    (f : Harmonic G m) :
    (bicycleEquiv G (Nat.pos_of_ne_zero (NeZero.ne m)) con
      (harmonicEquiv G m con.preconnected ((constants G m).mkQ f))).val =
        classMap G (lifted G f) := by
  apply (bicycleEquiv_eq_iff ..).mpr
  refine ⟨fun u => ((f.val u).val : ℤ), lifted G f, ?_, lift_exact G f, rfl⟩
  intro e; rw [harmonicEquiv_apply]; simp [gradient]

private def constantPotential (m : ℕ) (k : ZMod m) : Harmonic G m :=
  ⟨fun _ => k, by
    change boundary G (ZMod m) (gradient G (ZMod m) (fun _ => k)) = 0
    rw [show gradient G (ZMod m) (fun _ => k) = 0 by ext; simp [gradient], map_zero]⟩
private def constantEquiv (m : ℕ) (r : G.Vertex) : ZMod m ≃ₗ[ZMod m] constants G m where
  toFun k := ⟨constantPotential G m k, fun _ _ => rfl⟩
  invFun f := f.val.val r
  left_inv _ := rfl
  right_inv f := Subtype.ext (Subtype.ext (funext fun v => f.prop r v))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Prime bicycle dimension from the modular Laplacian.** On an inhabited
connected graph, the mod-`p` Laplacian nullity exceeds the bicycle dimension by one.
Thus the nullity counts harmonic potentials and the bicycle dimension removes exactly
one constant degree of freedom; it is not a real-valued incidence rank formula.

Source: Berget, [Appendix B, Proposition B.2, p. 16](https://arxiv.org/pdf/1208.0632v3#page=16); apply rank–nullity to the surjective harmonic gradient. -/
public theorem finrank_add_one (p : ℕ) [Fact p.Prime]
    (con : (underlyingGraph G.end₁ G.end₂).Connected) :
    Module.finrank (ZMod p) (bicycles G p) + 1 = Module.finrank (ZMod p) (Harmonic G p) := by
  obtain ⟨r⟩ := con.nonempty
  have eq := (edgeOf G p).finrank_range_add_finrank_ker
  rw [edge_ker G p con.preconnected, ← (constantEquiv G p r).finrank_eq, Module.finrank_self,
    LinearMap.range_eq_top.mpr (edge_surj G p), finrank_top] at eq
  exact eq

/-- **Order of the killed subgroup from the bicycle dimension.** On a connected
multigraph and prime `p`, this count is `p` to the bicycle dimension. Classes of order
`p²` or higher do not themselves belong to the subgroup counted here.

Source: Berget, [Appendix B, pp. 15–16](https://arxiv.org/pdf/1208.0632v3#page=16); this count follows from the integral isomorphism and finite-field cardinality. -/
public theorem prime_order (p : ℕ) [Fact p.Prime]
    (con : (underlyingGraph G.end₁ G.end₂).Connected) :
    Nat.card (Submodule.torsionBy ℤ (Jacobian G) (p : ℤ)) =
      p ^ Module.finrank (ZMod p) (bicycles G p) := by
  rw [← Nat.card_congr (bicycleEquiv G (Fact.out : p.Prime).pos con).toEquiv,
    Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_eq_fintype_card, ZMod.card]

end EndpointMapMultigraph.FiniteMultigraph.ModularBicycles

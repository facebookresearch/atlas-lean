/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.HomotopyGroupCovering
public import MathlibExt.Topology.Homotopy.RelativeHomotopyCompression
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic

/-! # Relative homotopy under a covering map

Use the full inverse image of the marked subspace. Once the lift at the marked point
is fixed, paths and relative disks lift uniquely, even in continuous families. In the
path model the change is a homeomorphism before taking any homotopy classes.
-/

public noncomputable section
open ContinuousMap Function Metric Set RelativeHomotopy
open scoped unitInterval Topology
namespace RelativeCovering

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : C(E, X)}
variable {V K : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [ContinuousAdd V] [ContinuousSMul ℝ V] [TopologicalSpace K]

/-- **For a covering, one marked lift per parameter determines a lift on a convex domain.**
Let $p:E\to X$ be a covering, $D$ a convex set in a real topological vector space, and
$s\in D$. For a continuous family $F:K\times D\to X$, prescribe continuously one
lift of $F(k, s)$ for each $k$. There is a unique jointly continuous lift with these
values. The parameter space need not be connected or locally compact.

Source: Derived here by contracting the convex domain in the covering homotopy property,
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, Proposition 1.30, p. 60, for the problem posed as an exercise in §4.1,
Exercise 6, p. 358. -/
theorem lift_family (hp : IsCoveringMap p) {D : Set V} (hc : Convex ℝ D) (s : D)
    (F : C(K × D, X)) (g : C(K, E)) (hg : ∀ k, F (k, s) = p (g k)) :
    ∃! G : C(K × D, E), (∀ k, G (k, s) = g k) ∧ ∀ z, p (G z) = F z := by
  let c (z : I × D) : D := ⟨AffineMap.lineMap s.val z.2.val (z.1 : ℝ),
    hc.lineMap_mem s.property z.2.property z.1.property⟩
  have cc : Continuous c := by
    apply Continuous.subtype_mk; simp only [AffineMap.lineMap_apply_module]; fun_prop
  have c0 (d : D) : c (0, d) = s := by apply Subtype.ext; simp [c]
  have c1 (d : D) : c (1, d) = d := by apply Subtype.ext; simp [c]
  have cs (t : I) : c (t, s) = s := by apply Subtype.ext; simp [c]
  let H : C(I × (K × D), X) := ⟨fun z ↦ F (z.2.1, c (z.1, z.2.2)),
    F.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
      (cc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))⟩
  let g₀ := g.comp (ContinuousMap.fst : C(K × D, K))
  have h₀ (z : K × D) : H (0, z) = p (g₀ z) := by change F (_, c _) = _; rw [c0]; exact hg _
  let L := hp.liftHomotopy H g₀ h₀
  have hL (t : I) (z : K × D) : p (L (t, z)) = F (z.1, c (t, z.2)) :=
    congrFun (hp.liftHomotopy_lifts H g₀ h₀) (t, z)
  let G := L.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))
  have hmark (k : K) : G (k, s) = g k := by
    have e : (fun t : I ↦ L (t, (k, s))) = fun _ ↦ g k := by
      apply hp.eq_of_comp_eq (L.continuous.comp (continuous_id.prodMk continuous_const))
        continuous_const _ 0 (hp.liftHomotopy_zero H g₀ h₀ (k, s))
      funext t; exact (hL t (k, s)).trans (by rw [cs]; exact hg k)
    exact congrFun e 1
  refine ⟨G, ⟨hmark, fun z ↦ (hL 1 z).trans (by rw [c1])⟩, ?_⟩
  rintro G' ⟨hmark', hG'⟩
  have : PreconnectedSpace D := Subtype.preconnectedSpace hc.isPreconnected
  ext ⟨k, d⟩
  apply congrFun (hp.eq_of_comp_eq (G'.continuous.comp (continuous_const.prodMk continuous_id))
    (G.continuous.comp (continuous_const.prodMk continuous_id)) _ s
    ((hmark' k).trans (hmark k).symm)) d
  funext y; exact (hG' (k, y)).trans ((hL 1 (k, y)).trans (by rw [c1])).symm

private def probe (hp : IsCoveringMap p) {D : Set V} [LocallyCompactSpace D]
    (hc : Convex ℝ D) (s : D) (e : E) (P : C(D, X) → Prop) :
    {f : C(D, E) // P (p.comp f) ∧ f s = e} ≃ₜ {f : C(D, X) // P f ∧ f s = p e} := by
  let U := {f : C(D, X) // P f ∧ f s = p e}
  let F : C(U × D, X) := ⟨fun z ↦ z.1.val z.2,
    continuous_eval.comp (continuous_subtype_val.prodMap continuous_id)⟩
  have h := lift_family hp hc s F (ContinuousMap.const U e) fun f ↦ f.property.2
  let G := h.choose
  have hG (f : U) (d : D) : p (G (f, d)) = f.val d := h.choose_spec.1.2 (f, d)
  have hg (f : U) : p.comp (G.curry f) = f.val := ContinuousMap.ext (hG f)
  refine {
    toFun := fun f ↦ ⟨p.comp f.val, f.property.1, congrArg p f.property.2⟩
    invFun := fun f ↦ ⟨G.curry f, (hg f) ▸ f.property.1, h.choose_spec.1.1 f⟩
    continuous_toFun :=
      ((ContinuousMap.continuous_postcomp p).comp continuous_subtype_val).subtype_mk _
    continuous_invFun := G.curry.continuous.subtype_mk _
    right_inv := fun f ↦ Subtype.ext (hg f)
    left_inv := ?_ }
  intro f; apply Subtype.ext; apply DFunLike.coe_injective
  have : PreconnectedSpace D := Subtype.preconnectedSpace hc.isPreconnected
  refine hp.eq_of_comp_eq (map_continuous _) f.val.continuous (funext (hG _)) s ?_
  exact (h.choose_spec.1.1 _).trans f.property.2.symm

local notation "RP(" Y ", " A ", " e ")" => {f : C(I, Y) // f 0 ∈ A ∧ f 1 = e}
local notation "CP(" Y ", " A ", " e ", " he ")" =>
  (Subtype.mk (ContinuousMap.const I e) (And.intro he rfl) : RP(Y, A, e))

/-- **Projection is a homeomorphism of relative path spaces for a covering.**
Paths upstairs start in $p^{-1}A$ and end at the chosen $e$; paths downstairs start
in $A$ and end at $p(e)$. Postcomposition by $p$ is a homeomorphism in the compact-open
topologies. Its inverse lifts with the *terminal* point fixed, without choosing a lift
of the varying initial point. No connectedness hypotheses are needed.

Source: Derived here for the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §4.1, Exercise 6, p. 358; see the cube and relative path conventions on p. 343. -/
def paths (hp : IsCoveringMap p) (A : Set X) (e : E) :
    RP(E, p ⁻¹' A, e) ≃ₜ RP(X, A, p e) :=
  probe hp (convex_Icc (0 : ℝ) 1) 1 e (fun f ↦ f 0 ∈ A)

@[simp] theorem paths_apply (hp : IsCoveringMap p) (A : Set X) (e : E)
    (f : RP(E, p ⁻¹' A, e)) (t : I) : (paths hp A e f).val t = p (f.val t) := by rfl

@[simp] theorem paths_const (hp : IsCoveringMap p) (A : Set X) (e : E) (he : p e ∈ A) :
    paths hp A e (CP(E, p ⁻¹' A, e, he)) = CP(X, A, p e, he) := by
  apply Subtype.ext; exact ContinuousMap.ext fun t ↦ paths_apply hp A e _ t

/-- **A covering induces an isomorphism on the relative homotopy groups of the full preimage.**
For $n\ge2$ and $p(e)\in A$ the projection induces a group isomorphism from
$\pi_n(E, p^{-1}A, e)$ to $\pi_n(X, A, p(e))$. Here a relative $n$-cube is an
$(n-1)$-cube of paths going from the subspace to the basepoint, constant on its outer
boundary. The isomorphism sends each representative to its literal projection.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §4.1, Exercise 6, p. 358. The cubical operation and induced maps are on pp. 343–344. -/
def groups (hp : IsCoveringMap p) (A : Set X) (e : E) (he : p e ∈ A) (k : ℕ) :
    HomotopyGroup (Fin (k + 1)) _ (CP(E, p ⁻¹' A, e, he)) ≃*
      HomotopyGroup (Fin (k + 1)) _ (CP(X, A, p e, he)) :=
  (paths hp A e).homotopyGroupMulEquiv _ _

@[simp] theorem groups_mk (hp : IsCoveringMap p) (A : Set X) (e : E) (he : p e ∈ A) (k : ℕ)
    (f : GenLoop (Fin (k + 1)) _ (CP(E, p ⁻¹' A, e, he))) :
    groups hp A e he k ⟦f⟧ =
      ⟦GenLoop.mapOfEq ⟨paths hp A e, (paths hp A e).continuous⟩ (paths_const hp A e he) f⟧ := by
  rfl

local notation "Disk" n => Subtype (Membership.mem (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
local notation "Rim" n => Set.ofPred (fun z : Disk n ↦ ‖Subtype.val z‖ = 1)

/-- **A covering identifies the compact-open spaces of marked relative disk maps.**
Let $p:E\to X$ be a covering. Fix a disk boundary point $s$ and a lift $e$ of the
marked value in $A$. Each relative disk downstairs has exactly one lift through $e$, its boundary
necessarily in $p^{-1}A$. This bijection of actual representatives is a homeomorphism,
not only a correspondence after taking classes. The whole boundary is not required to be constant.

Source: Derived here for the disk formulation (p. 343) of the problem posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, §4.1, Exercise 6, p. 358. -/
def disks (hp : IsCoveringMap p) {n : ℕ} (s : Rim n) {A : Set X} (e : p ⁻¹' A) :
    DiskMap s e ≃ₜ DiskMap s (⟨p e, e.property⟩ : A) :=
  probe hp (convex_closedBall _ _) s.val e.val (fun f ↦ MapsTo f (Rim n) A)

@[simp] theorem disks_apply (hp : IsCoveringMap p) {n : ℕ} (s : Rim n) {A : Set X}
    (e : p ⁻¹' A) (f : DiskMap s e) (d : Disk n) : (disks hp s e f).val d = p (f.val d) := by rfl

private lemma homotopic_iff_joined {D Y : Type*} [TopologicalSpace D] [LocallyCompactSpace D]
    [TopologicalSpace Y] (P : C(D, Y) → Prop) (f g : {a // P a}) :
    f.val.HomotopicWith g.val P ↔ Joined f g := by
  constructor
  · rintro ⟨H⟩
    exact ⟨{ toFun t := ⟨H.toHomotopy.curry t, H.prop t⟩
             continuous_toFun := H.toHomotopy.curry.continuous.subtype_mk _
             source' := Subtype.ext (ContinuousMap.ext H.apply_zero)
             target' := Subtype.ext (ContinuousMap.ext H.apply_one) }⟩
  · rintro ⟨q⟩
    exact ⟨{ toFun z := (q z.1).val z.2
             continuous_toFun := continuous_eval.comp
               ((continuous_subtype_val.comp q.continuous).prodMap continuous_id)
             map_zero_left := fun d ↦ congrArg (fun f ↦ (f : {a // P a}).val d) q.source
             map_one_left := fun d ↦ congrArg (fun f ↦ (f : {a // P a}).val d) q.target
             prop' := fun t ↦ (q t).property }⟩

/-- **A covering gives a pointed bijection of relative disk classes, including degree one.**
Postcomposition identifies the marked disk classes of $(E, p^{-1}A, e)$ with those of
$(X, A, p(e))$. A homotopy keeps the marked boundary point fixed while the rest of
the boundary may move in the subspace. In degree one this is a bijection of pointed
sets; no group law in that degree is asserted.

Source: The higher-degree question is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §4.1, Exercise 6, p. 358. The degree-one extension is derived here using the
pointed relative classes described on p. 343. -/
def classes (hp : IsCoveringMap p) {n : ℕ} (s : Rim n) {A : Set X} (e : p ⁻¹' A) :
    DiskClass s e ≃ DiskClass s (⟨p e, e.property⟩ : A) := by
  apply Quotient.congr (disks hp s e); intro f g
  change f.val.HomotopicWith g.val _ ↔ (disks hp s e f).val.HomotopicWith (disks hp s e g).val _
  rw [homotopic_iff_joined _ f g, homotopic_iff_joined _ (disks hp s e f) (disks hp s e g)]
  exact ⟨fun h ↦ h.map (disks hp s e).continuous, fun h ↦ by
    simpa using h.map (disks hp s e).symm.continuous⟩

@[simp] theorem classes_mk (hp : IsCoveringMap p) {n : ℕ} (s : Rim n) {A : Set X}
    (e : p ⁻¹' A) (f : DiskMap s e) : classes hp s e f.toClass = (disks hp s e f).toClass := by rfl

@[simp] theorem classes_zero (hp : IsCoveringMap p) {n : ℕ} (s : Rim n) {A : Set X}
    (e : p ⁻¹' A) : classes hp s e 0 = 0 := by rfl

/- Evaluate the free end of the path in the actual marked subspace. -/
private def start {Y : Type*} [TopologicalSpace Y] (A : Set Y) (e : Y) : C(RP(Y, A, e), A) :=
  ⟨fun f ↦ ⟨f.val 0, f.property.1⟩,
    ((continuous_eval_const 0).comp continuous_subtype_val).subtype_mk _⟩

/- The boundary in the path model is evaluation at zero, on cubical representatives. -/
def boundary {Y : Type*} [TopologicalSpace Y] (A : Set Y) (e : A) (k : ℕ) :
    HomotopyGroup (Fin (k + 1)) _ (CP(Y, A, e.val, e.property)) →*
      HomotopyGroup (Fin (k + 1)) A e :=
  HomotopyGroup.mapOfEqMonoidHom (start A e.val) rfl

/-- **Covering projection commutes with the boundary of a relative cube.**
Evaluate the free face of a projected cube, or evaluate upstairs and project that
face by the covering restricted to $p^{-1}A$: the same based homotopy class in $A$
results. In relative degree two this is an equality in the fundamental group of $A$.

Source: Derived here using the boundary on p. 344 and its naturality on p. 345 in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, for the problem posed as an exercise in §4.1, Exercise 6, p. 358. -/
theorem boundary_project (hp : IsCoveringMap p) (A : Set X) (e : p ⁻¹' A) (k : ℕ)
    (a : HomotopyGroup (Fin (k + 1)) _ (CP(E, p ⁻¹' A, e.val, e.property))) :
    boundary A ⟨p e, e.property⟩ k (groups hp A e.val e.property k a) =
      HomotopyGroup.mapOfEq (p.restrictPreimage A) rfl (boundary (p ⁻¹' A) e k a) := by
  induction a using Quotient.inductionOn with | h f => rfl

/-- **Higher boundary classes lift uniquely through a covering at a fixed lifted basepoint.**
Let $p:E\to X$ be a covering, $A\subseteq X$, and fix $e\in p^{-1}A$. For $n\ge3$,
any $b\in\pi_{n-1}(A,p(e))$ has a unique lift $u\in\pi_{n-1}(p^{-1}A,e)$. Projection
bijects relative classes with boundary $u$ upstairs and those with boundary $b$ downstairs.
Both sets may be empty; the statement does not require $b$ to be attained.

Source: Derived from the relative comparison posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §4.1, Exercise 6, p. 358, and the absolute covering comparison, Prop. 4.1,
p. 342, applied to the restricted covering of the subspace. -/
theorem boundary_fiber (hp : IsCoveringMap p) (A : Set X) (e : p ⁻¹' A) (k : ℕ)
    (b : HomotopyGroup (Fin (k + 2)) A (⟨p e, e.property⟩ : A)) :
    ∃! u : HomotopyGroup (Fin (k + 2)) (p ⁻¹' A) e,
      HomotopyGroup.mapOfEq (p.restrictPreimage A) rfl u = b ∧
        BijOn (groups hp A e.val e.property (k + 1))
          {a | boundary (p ⁻¹' A) e (k + 1) a = u}
          {a | boundary A ⟨p e, e.property⟩ (k + 1) a = b} := by
  have hc : IsCoveringMap (p.restrictPreimage A) := hp.restrictPreimage A
  have h := hc.mapOfEqMonoidHom_pi_bijective k e
  obtain ⟨u, hu⟩ := h.surjective b
  let r := groups hp A e.val e.property (k + 1)
  have eq (a) : boundary A ⟨p e, e.property⟩ (k + 1) (r a) = b ↔
      boundary (p ⁻¹' A) e (k + 1) a = u := by
    rw [boundary_project hp A e (k + 1) a, ← hu]; exact h.injective.eq_iff
  refine ⟨u, ⟨hu, fun a ha ↦ (eq a).mpr ha, r.injective.injOn, ?_⟩, fun v hv ↦ ?_⟩
  · intro a ha; refine ⟨r.symm a, (eq _).mp ?_, r.apply_symm_apply _⟩
    rwa [r.apply_symm_apply]
  · exact h.injective (hv.1.trans hu.symm)

end RelativeCovering

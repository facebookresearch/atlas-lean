/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.RelativeHomotopyCompression
public import MathlibExt.Topology.Homotopy.NConnectedPair

/-!
# Detecting quasifibrations on compactly cofinal stages

Relative disks and the homotopies comparing them have compact parameter spaces. The stage
which contains their images in the base need not be open, closed, or itself compact.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §4.K, definition on p. 479 and Lemma 4K.3(b), p. 480, and
  §4.1, pp. 343–344 for relative disk classes.
-/

public section
open Set ContinuousMap Topology Metric Function
open scoped unitInterval
namespace ContinuousMap
namespace Quasifibration
variable {D E B : Type*} [TopologicalSpace D] [TopologicalSpace E] [TopologicalSpace B]
local notation "Disk" n => Subtype (Membership.mem (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
local notation "Rim" n => (Set.ofPred fun z : Disk n ↦ ‖Subtype.val z‖ = 1)

-- A prescribed value of the projection on the boundary and of the map at the mark.
private abbrev admissible (p : C(E, B)) (T : Set D) (s : T) (x : E) (f : C(D, E)) :=
  (∀ z ∈ T, p (f z) = p x) ∧ f s = x

/-- **Relative-to-absolute homotopy comparison on a marked test space.** Fix $p:E\to B$,
$x\in E$, a space $D$, a subset $T\subseteq D$, and $s\in T$. Project maps carrying
$T$ into the fiber over $p(x)$ and $s$ to $x$. Every map $D\to B$ equal to $p(x)$ on
$T$ must be homotopic relative to $T$ to such a projection. If two projections are
homotopic relative to $T$, the original maps must be homotopic keeping $s$ at $x$ and
$T$ in the fiber, not necessarily fixing $T$ pointwise upstairs.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.K, p. 479, for the quasifibration comparison, and §4.1,
pp. 343–344 for relative disks. The criterion for general marked test spaces is derived here. -/
@[expose] def Compares (p : C(E, B)) (T : Set D) (s : T) (x : E) : Prop :=
  let valid (f : C(D, E)) := (∀ z ∈ T, p (f z) = p x) ∧ f s = x
  (∀ g : C(D, B), (∀ z ∈ T, g z = p x) → ∃ f : C(D, E), valid f ∧
    (p.comp f).HomotopicRel g T) ∧
  ∀ f g : C(D, E), valid f → valid g →
    (p.comp f).HomotopicRel (p.comp g) T → f.HomotopicWith g valid

private def into {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y] {U : Set Y}
    (f : C(Z, Y)) (h : ∀ z, f z ∈ U) : C(Z, U) := ⟨fun z ↦ ⟨f z, h z⟩, f.continuous.subtype_mk _⟩

/-- **Compact test-space comparisons assemble from subspaces of the base.** Suppose each
compact subset of $B$ is contained in some $U_i$. For a compact $D$, a subset $T$, a
mark $s\in T$, and $x\in E$, consider classes of maps taking $T$ into the fiber over
$p(x)$ and $s$ to $x$, under homotopies with the same conditions. Projection sends them
to maps of $D$ equal to $p(x)$ on $T$, up to homotopy fixing $T$. If this comparison is
bijective for $p:p^{-1}(U_i)\to U_i$ whenever $p(x)\in U_i$, then it is bijective for
$p:E\to B$ at $x$. The subspaces need not be nested, open or closed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Lemma 4K.3(b), p. 480, for increasing sequences and relative
disk comparisons. The compact-test and non-nested versions are derived here. -/
theorem compares_of_compact_stages [CompactSpace D] {ι : Type*} (U : ι → Set B)
    (hU : ∀ K : Set B, IsCompact K → ∃ i, K ⊆ U i) (p : C(E, B)) (T : Set D) (s : T) (x : E)
    (hs : ∀ i (hx : p x ∈ U i), Compares (p.restrictPreimage (U i)) T s ⟨x, hx⟩) :
    Compares p T s x := by
  constructor
  · intro g hg
    obtain ⟨i, hi⟩ := hU (range g) (isCompact_range g.continuous)
    have hx : p x ∈ U i := hg s s.2 ▸ hi (mem_range_self s.val)
    let q := p.restrictPreimage (U i)
    let gi := into g (fun z ↦ hi (mem_range_self z))
    obtain ⟨fi, hf, ⟨H⟩⟩ := (hs i hx).1 gi (fun z hz ↦ Subtype.ext (hg z hz))
    let f := (subtypeVal (p ⁻¹' U i)).comp fi
    refine ⟨f, ⟨fun z hz ↦ congrArg Subtype.val (hf.1 z hz), congrArg Subtype.val hf.2⟩, ?_⟩
    exact ⟨H.compContinuousMap (subtypeVal (U i))⟩
  · intro f g hf hg h; obtain ⟨H⟩ := h
    obtain ⟨i, hi⟩ := hU (range H.toContinuousMap) (isCompact_range H.continuous)
    have h₀ (z : D) : p (f z) ∈ U i := H.apply_zero z ▸ hi (mem_range_self (0, z))
    have h₁ (z : D) : p (g z) ∈ U i := H.apply_one z ▸ hi (mem_range_self (1, z))
    have hx : p x ∈ U i := hf.2 ▸ h₀ s
    let fi := into (U := p ⁻¹' U i) f h₀
    let gi := into (U := p ⁻¹' U i) g h₁
    let q := p.restrictPreimage (U i)
    have hfi : admissible q T s ⟨x, hx⟩ fi :=
      ⟨fun z hz ↦ Subtype.ext (hf.1 _ hz), Subtype.ext hf.2⟩
    have hgi : admissible q T s ⟨x, hx⟩ gi :=
      ⟨fun z hz ↦ Subtype.ext (hg.1 _ hz), Subtype.ext hg.2⟩
    have hfg : (q.comp fi).HomotopicRel (q.comp gi) T :=
      ⟨{ toContinuousMap := into H.toContinuousMap (fun z ↦ hi (mem_range_self z))
         map_zero_left := fun z ↦ Subtype.ext (H.apply_zero z)
         map_one_left := fun z ↦ Subtype.ext (H.apply_one z)
         prop' := fun t z hz ↦ Subtype.ext (H.prop t z hz) }⟩
    obtain ⟨L⟩ := (hs i hx).2 fi gi hfi hgi hfg
    exact ⟨{ toContinuousMap := (subtypeVal (p ⁻¹' U i)).comp L.toContinuousMap
             map_zero_left := fun z ↦ congrArg Subtype.val (L.apply_zero z)
             map_one_left := fun z ↦ congrArg Subtype.val (L.apply_one z)
             prop' := fun t ↦ ⟨fun z hz ↦ congrArg Subtype.val ((L.prop t).1 _ hz),
               congrArg Subtype.val (L.prop t).2⟩ }⟩

-- Fix the basepoint as a value of the projection, so the strict fiber contains the mark.
private abbrev projRep {n : ℕ} (p : C(E, B)) (s : Rim n) (x : E)
    (f : RelativeHomotopy.DiskMap s (⟨x, rfl⟩ : p ⁻¹' {p x})) :
    RelativeHomotopy.DiskMap s (⟨p x, rfl⟩ : ({p x} : Set B)) :=
  ⟨p.comp f.val, fun _ hz ↦ f.2.1 hz, congrArg p f.2.2⟩

/-- **Disk comparison is bijectivity on relative homotopy classes.** Fix $p:E\to B$,
$x\in E$, and a boundary mark on a positive-dimensional disk. The representative
comparison asks that every based disk downstairs be attained up to homotopy fixing the
boundary, and that such a homotopy between two projections imply a homotopy upstairs
preserving the fiber on the boundary and fixing the mark. These conditions hold exactly
when the induced map from the relative classes of $(E,p^{-1}(p(x)),x)$ to those of
$(B,\{p(x)\},p(x))$ is bijective. The map is characterized by postcomposition on disks.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.K, p. 479, and §4.1, pp. 343–344. The formulation by the
computation rule on representatives is derived here. -/
theorem compares_iff_bijective {n : ℕ} (p : C(E, B)) (s : Rim n) (x : E)
    (F : RelativeHomotopy.DiskClass s (⟨x, rfl⟩ : p ⁻¹' {p x}) →
      RelativeHomotopy.DiskClass s (⟨p x, rfl⟩ : ({p x} : Set B)))
    (hF : ∀ f : RelativeHomotopy.DiskMap s (⟨x, rfl⟩ : p ⁻¹' {p x}),
      F f.toClass = RelativeHomotopy.DiskMap.toClass
        (⟨p.comp f.val, fun _ hz ↦ f.2.1 hz, congrArg p f.2.2⟩ :
          RelativeHomotopy.DiskMap s (⟨p x, rfl⟩ : ({p x} : Set B)))) :
    Compares p (Rim n) s x ↔ Bijective F := by
  have rel {a b : RelativeHomotopy.DiskMap s (⟨p x, rfl⟩ : ({p x} : Set B))} :
      a.toClass = b.toClass ↔ a.val.HomotopicRel b.val (Rim n) := by
    constructor
    · intro e; obtain ⟨H⟩ := Quotient.exact e
      exact ⟨⟨H.toHomotopy, fun t z hz ↦ ((H.prop t).1 hz : H (t, z) = p x).trans
        (a.2.1 hz : a.val z = p x).symm⟩⟩
    · rintro ⟨H⟩; apply Quotient.sound
      exact ⟨⟨H.toHomotopy, fun t ↦ ⟨fun z hz ↦ (H.prop t z hz).trans (a.2.1 hz),
        (H.prop t s s.2).trans a.2.2⟩⟩⟩
  constructor
  · rintro ⟨onto, one⟩; constructor
    · rintro ⟨f⟩ ⟨g⟩ e; apply Quotient.sound
      change F f.toClass = F g.toClass at e; rw [hF, hF] at e
      exact one f.val g.val ⟨fun _ hz ↦ f.2.1 hz, f.2.2⟩ ⟨fun z hz ↦ g.2.1 hz, g.2.2⟩ (rel.mp e)
    · rintro ⟨g⟩; obtain ⟨f, hf, H⟩ := onto g.val (fun z hz ↦ g.2.1 hz)
      let a : RelativeHomotopy.DiskMap s (⟨x, rfl⟩ : p ⁻¹' {p x}) := ⟨f, fun z hz ↦ hf.1 z hz, hf.2⟩
      exact ⟨a.toClass, (hF a).trans ((rel (a := projRep p s x a) (b := g)).mpr H)⟩
  · rintro ⟨one, onto⟩; constructor
    · intro g hg
      let b : RelativeHomotopy.DiskMap s (⟨p x, rfl⟩ : ({p x} : Set B)) :=
        ⟨g, fun z hz ↦ hg z hz, hg s s.2⟩
      obtain ⟨⟨a⟩, h⟩ := onto b.toClass
      exact ⟨a.val, ⟨fun z hz ↦ a.2.1 hz, a.2.2⟩, rel.mp ((hF a).symm.trans h)⟩
    · intro f g hf hg H
      let a : RelativeHomotopy.DiskMap s (⟨x, rfl⟩ : p ⁻¹' {p x}) := ⟨f, fun z hz ↦ hf.1 z hz, hf.2⟩
      let b : RelativeHomotopy.DiskMap s (⟨x, rfl⟩ : p ⁻¹' {p x}) := ⟨g, fun z hz ↦ hg.1 z hz, hg.2⟩
      have eq := (rel (a := projRep p s x a) (b := projRep p s x b)).mpr H
      exact Quotient.exact (one ((hF a).trans (eq.trans (hF b).symm)))

/-- **Restriction of a relative disk representative to a stage containing its image.**
Let $f:(D^n,\partial D^n,s)\to(X,A,x)$ have image in $U\subseteq X$ with $x\in U$.
The same disk defines a representative for $(U,U\cap A,x)$ with the subspace topologies.
Its composite with the inclusion $U\to X$ is the given disk map.

Source: This corestriction makes explicit the relative representatives used in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, proof of Lemma 4K.3(b), p. 480; §4.1, p. 343 for disk classes. -/
@[expose] def diskInStage {n : ℕ} {A : Set E} {s : Rim n} {x : A}
    (f : RelativeHomotopy.DiskMap s x) (U : Set E) (hx : x.val ∈ U) (hf : ∀ z, f.val z ∈ U) :
    RelativeHomotopy.DiskMap s (⟨⟨x.val, hx⟩, x.2⟩ : (Subtype.val : U → E) ⁻¹' A) :=
  ⟨⟨fun z ↦ ⟨f.val z, hf z⟩, f.val.continuous.subtype_mk _⟩, fun _ hz ↦ f.2.1 hz, Subtype.ext f.2.2⟩

/-- **Equality of relative disk classes is witnessed in one stage.** Let the subspaces
$U_i$ of $X$ contain every compact subset in some single stage, and let $A\subseteq X$.
Two relative disks with mark $x\in A$ represent the same class for $(X,A,x)$ if and only
if their images lie in a common $U_i$ and their corestrictions represent the same class
for $(U_i,U_i\cap A,x)$. No compactness or closedness of $A$ is needed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, proof of Lemma 4K.3(b), p. 480, for the relative groups of a
fiber over an increasing sequence. Arbitrary subspaces and index families are derived here. -/
theorem diskClass_eq_iff_at_stage {ι : Type*} (U : ι → Set E)
    (hU : ∀ K : Set E, IsCompact K → ∃ i, K ⊆ U i) {A : Set E} {n : ℕ} {s : Rim n}
    {x : A} (f g : RelativeHomotopy.DiskMap s x) :
    f.toClass = g.toClass ↔ ∃ i hx hf hg,
      (diskInStage f (U i) hx hf).toClass = (diskInStage g (U i) hx hg).toClass := by
  constructor
  · intro e; obtain ⟨H⟩ := Quotient.exact e
    obtain ⟨i, hi⟩ := hU (range H.toContinuousMap) (isCompact_range H.continuous)
    have hf (z : Disk n) : f.val z ∈ U i := H.apply_zero z ▸ hi (mem_range_self (0, z))
    have hg (z : Disk n) : g.val z ∈ U i := H.apply_one z ▸ hi (mem_range_self (1, z))
    refine ⟨i, f.2.2 ▸ hf s.val, hf, hg, Quotient.sound ⟨?_⟩⟩
    exact { toContinuousMap := into H.toContinuousMap (fun z ↦ hi (mem_range_self z))
            map_zero_left := fun z ↦ Subtype.ext (H.apply_zero z)
            map_one_left := fun z ↦ Subtype.ext (H.apply_one z)
            prop' := fun t ↦ ⟨fun z hz ↦ (H.prop t).1 hz, Subtype.ext (H.prop t).2⟩ }
  · rintro ⟨i, hx, hf, hg, e⟩; obtain ⟨L⟩ := Quotient.exact e; apply Quotient.sound
    exact ⟨{ toContinuousMap := (subtypeVal _).comp L.toContinuousMap
             map_zero_left := fun z ↦ congrArg Subtype.val (L.apply_zero z)
             map_one_left := fun z ↦ congrArg Subtype.val (L.apply_one z)
             prop' := fun t ↦ ⟨fun z hz ↦ (L.prop t).1 hz, congrArg Subtype.val (L.prop t).2⟩ }⟩

end Quasifibration
open Quasifibration
local notation "Disk" n => Subtype (Membership.mem (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
local notation "Rim" n => (Set.ofPred fun z : Disk n ↦ ‖Subtype.val z‖ = 1)
variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

/-- **Quasifibration by the component and relative disk tests.** For $p:E\to B$, each
path component of $E$ must meet the fiber over every point in the path component of
its image. For every $x\in E$ and every positive degree, projection must induce a
bijection from the relative disk classes of $(E,p^{-1}(p(x)),x)$ to the based classes
of $B$ at $p(x)$. The degree-one comparison is one of pointed sets. These conditions
do not require a specified lift of each actual path or homotopy.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.K, p. 479, for path-connected bases. The componentwise
form for arbitrary bases is used here. -/
@[expose] def IsQuasifibration (p : C(E, B)) : Prop :=
  (∀ x : E, ∀ b : B, Joined (p x) b → ∃ y : E, p y = b ∧ Joined x y) ∧
    ∀ (n : ℕ) (s : Rim (n + 1)) (x : E), Compares p (Rim (n + 1)) s x

/-- **Quasifibrations over compactly cofinal stages.** Let $U_i$ be subspaces of $B$
such that each compact subset of $B$ is contained in a single $U_i$. If every
restriction $p^{-1}(U_i)\to U_i$ of $p:E\to B$ is a quasifibration, then $p$ is a
quasifibration. In particular this applies to an increasing sequence of stages with
the stated compact-containment property; a set-theoretic union alone is not assumed
to have that property.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Lemma 4K.3(b), p. 480, for increasing sequences over a
path-connected base. The arbitrary indexing and componentwise form are derived here. -/
theorem isQuasifibration_of_compact_stages {ι : Type*} (U : ι → Set B)
    (hU : ∀ K : Set B, IsCompact K → ∃ i, K ⊆ U i) (p : C(E, B))
    (hs : ∀ i, (p.restrictPreimage (U i)).IsQuasifibration) : p.IsQuasifibration := by
  constructor
  · rintro x b ⟨γ⟩; obtain ⟨i, hi⟩ := hU (range γ) (isCompact_range γ.continuous)
    have hx : p x ∈ U i := γ.source ▸ hi (mem_range_self 0)
    have hb : b ∈ U i := γ.target ▸ hi (mem_range_self 1)
    let xi : p ⁻¹' U i := ⟨x, hx⟩; let bi : U i := ⟨b, hb⟩
    have path : Joined ((p.restrictPreimage (U i)) xi) bi :=
      ⟨⟨into γ.toContinuousMap (fun t ↦ hi (mem_range_self t)), Subtype.ext γ.source,
        Subtype.ext γ.target⟩⟩
    obtain ⟨y, hy, ⟨δ⟩⟩ := (hs i).1 xi bi path
    exact ⟨y.val, congrArg Subtype.val hy, ⟨δ.map continuous_subtype_val⟩⟩
  · intro n s x; exact compares_of_compact_stages U hU p _ s x (fun i hx ↦ (hs i).2 n s ⟨x, hx⟩)

/-- **Quasifibrations over bases that contract to each point while fixing it.**
Let $p:E\to B$, and suppose that for every $b\in B$ the identity of $B$ contracts to
$b$ while fixing $b$. Then $p$ is a quasifibration if and only if $(E,p^{-1}(b))$ is
$n$-connected for every $b$ and every $n\ge0$. In particular, every path component of $E$
must meet every fiber; positive relative disk classes alone do not express this condition.

Source: This equivalence is derived here from the interval-base observation for mapping
cylinders in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.K, p. 479; §4.1, pp. 343 and 346 for relative connectivity. -/
theorem isQuasifibration_iff_isNConnectedPair (p : C(E, B))
    (contract : ∀ b : B, (ContinuousMap.id B).HomotopicRel (.const _ b) {b}) :
    p.IsQuasifibration ↔ ∀ b : B, ∀ n, IsNConnectedPair n (p ⁻¹' {b}) := by
  have null {D : Type} [TopologicalSpace D] {T : Set D} (b : B) (g : C(D, B))
      (hg : ∀ z ∈ T, g z = b) : g.HomotopicRel (.const _ b) T := by
    obtain ⟨C⟩ := contract b
    exact ⟨{ toHomotopy := C.toHomotopy.compContinuousMap g
             prop' := fun t z hz ↦ C.prop t (g z) (hg z hz) }⟩
  constructor
  · intro hp b n; constructor
    · intro x; obtain ⟨C⟩ := contract b
      obtain ⟨y, hy, γ⟩ := hp.1 x b ⟨C.toHomotopy.evalAt (p x)⟩
      exact ⟨⟨y, hy⟩, γ.symm⟩
    · intro k hk s f hf; have e : p (f s) = b := hf s.2
      have h : ∀ z ∈ Rim (k + 1), p (f z) = p (f s) := fun z hz ↦ (hf hz : p (f z) = b).trans e.symm
      let g : C(Disk (k + 1), E) := .const _ (f s)
      obtain ⟨H⟩ := (hp.2 k s (f s)).2 f g ⟨h, rfl⟩ ⟨fun _ _ ↦ rfl, rfl⟩ (null _ (p.comp f) h)
      exact ⟨⟨H.toHomotopy, fun t ↦ ⟨fun z hz ↦ ((H.prop t).1 z hz).trans e, (H.prop t).2⟩⟩⟩
  · intro hc; constructor
    · intro x b _; obtain ⟨y, γ⟩ := (hc b 0).1 x; exact ⟨y.val, y.2, γ.symm⟩
    · intro n s x; constructor
      · intro g hg; exact ⟨.const _ x, ⟨fun _ _ ↦ rfl, rfl⟩, (null _ g hg).symm⟩
      · intro f g hf hg _
        have liftNull (a : C(Disk (n + 1), E)) (ha : Quasifibration.admissible p _ s x a) :
            a.HomotopicWith (.const _ x) (Quasifibration.admissible p _ s x) := by
          obtain ⟨H⟩ := (hc (p x) (n + 1)).2 n (Nat.lt_succ_self _) s a (fun z hz ↦ ha.1 z hz)
          exact ⟨⟨H.toHomotopy.cast rfl (by rw [ha.2]), fun t ↦
            ⟨fun z hz ↦ (H.prop t).1 hz, ((H.prop t).2).trans ha.2⟩⟩⟩
        exact (liftNull f hf).trans (liftNull g hg).symm

/-- **Homeomorphisms are quasifibrations.** A homeomorphism $p:E\to B$ is a quasifibration.
For every $x\in E$ and $n\ge1$, projecting disks induces a bijection from the relative classes
of $(E,p^{-1}(p(x)),x)$ to the based classes of $(B,p(x))$.

Source: Derived here from the definition in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §4.K, p. 479. No connectedness of the base is needed. -/
theorem isQuasifibration_of_isHomeomorph (p : C(E, B)) (h : IsHomeomorph p) :
    p.IsQuasifibration := by
  let e := h.homeomorph p
  constructor
  · rintro x b ⟨γ⟩; refine ⟨e.symm b, e.apply_symm_apply b, ?_⟩
    exact ⟨(γ.map e.symm.continuous).cast (e.symm_apply_apply x).symm rfl⟩
  · intro n s x; constructor
    · intro g hg; let f := (⟨e.symm, e.symm.continuous⟩ : C(B, E)).comp g
      have eq : p.comp f = g := ContinuousMap.ext fun z ↦ e.apply_symm_apply _
      refine ⟨f, ⟨fun z hz ↦ (DFunLike.congr_fun eq z).trans (hg z hz), ?_⟩, ?_⟩
      · apply e.injective; exact (DFunLike.congr_fun eq s.val).trans (hg s s.2)
      · rw [eq]; exact HomotopicRel.refl _
    · rintro f g hf hg ⟨H⟩
      exact ⟨{ toContinuousMap := (⟨e.symm, e.symm.continuous⟩ : C(B, E)).comp H.toContinuousMap
               map_zero_left := fun z ↦
                 (congrArg e.symm (H.apply_zero z)).trans (e.symm_apply_apply _)
               map_one_left := fun z ↦
                 (congrArg e.symm (H.apply_one z)).trans (e.symm_apply_apply _)
               prop' := fun t ↦ ⟨fun z hz ↦
                 (e.apply_symm_apply _).trans ((H.prop t z hz).trans (hf.1 z hz)),
                 (congrArg e.symm (H.prop t s s.2)).trans ((e.symm_apply_apply _).trans hf.2)⟩ }⟩

end ContinuousMap

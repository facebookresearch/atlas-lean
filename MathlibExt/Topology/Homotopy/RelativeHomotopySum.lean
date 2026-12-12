/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.RelativeHomotopyCompression
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Algebra.Group.Opposite
import MathlibExt.Topology.Convenient.QuotientProduct

/-!
# Addition of relative disk classes

Regard the last coordinate of a relative cube as a path from the subspace to the basepoint.
The remaining coordinates give a cubical loop in that space of paths. This retains the order of
concatenation even in degree two, where commutativity is not available.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §4.1, pp. 340, 343.
  Page numbers here are those of that edition.
* J. P. May, [*A Concise Course in Algebraic
  Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), Chapter 9, §1, p. 65
  (relative path space), and Chapter 5, §2, p. 41 (compactly generated convention). Here the path
  direction is reversed and the ordinary compact-open topology is used for an arbitrary space.
-/

@[expose] public section

noncomputable section

open Set Metric ContinuousMap Topology
open scoped unitInterval Topology.Homotopy

namespace RelativeHomotopy

variable {m : ℕ} {X : Type*} [TopologicalSpace X] {A : Set X}

local notation "Cᵐ" => (Fin m → I)
local notation "D" => Subtype (Membership.mem (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))
local notation "B" => (Set.ofPred fun z : D ↦ ‖Subtype.val z‖ = 1)

/-- **Cubical presentation of the pointed disk.** Write the $(m+1)$-cube as $I^m\times I$.
A continuous surjection to the unit disk $D^{m+1}$ identifies the union $J$ of the top and side
faces to the chosen boundary point $s$, with no other identifications. The inverse image of the
boundary sphere is the whole boundary of the cube. For $m=0$ there are no side faces.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, p. 343. -/
structure DiskCubePresentation (s : B) where
  q : C(Cᵐ × I, D)
  onto : Function.Surjective q
  collapse : ∀ z, z.1 ∈ Cube.boundary (Fin m) ∨ z.2 = 1 → q z = s.val
  fibers : ∀ z w, q z = q w → z = w ∨
    (z.1 ∈ Cube.boundary (Fin m) ∨ z.2 = 1) ∧ (w.1 ∈ Cube.boundary (Fin m) ∨ w.2 = 1)
  boundary : ∀ z, q z ∈ B ↔ (z.1 ∈ Cube.boundary (Fin m) ∨ z.2 = 1) ∨ z.2 = 0

/-- **Relative path space.** For $x\in A\subseteq X$, take the paths in $X$ that start in $A$ and
end at $x$, with the subspace topology from the compact-open mapping space.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), Chapter 9, §1, p. 65,
for the relative path-space description; Chapter 5, §2, p. 41, for the compactly generated
convention. Here the path direction is reversed and the ordinary compact-open topology is used
for an arbitrary space. -/
abbrev RelativePath (x : A) := {p : C(I, X) // p 0 ∈ A ∧ p 1 = x.val}

def RelativePath.base (x : A) : RelativePath x := ⟨const _ x.val, x.property, rfl⟩

namespace DiskCubePresentation

-- Equality in the quotient obtained by collapsing the top and side faces.
def sideSetoid (m : ℕ) : Setoid ((Fin m → I) × I) where
  r z w := z = w ∨ (z.1 ∈ Cube.boundary _ ∨ z.2 = 1) ∧ (w.1 ∈ Cube.boundary _ ∨ w.2 = 1)
  iseqv := ⟨fun _ ↦ Or.inl rfl, fun h ↦ h.elim (fun e ↦ Or.inl e.symm) (fun h ↦ Or.inr h.symm),
    fun h k ↦ by
      rcases h with rfl | ⟨hz, hw⟩
      · exact k
      · rcases k with rfl | ⟨_, hw⟩
        · exact Or.inr ⟨hz, hw⟩
        · exact Or.inr ⟨hz, hw⟩⟩

variable {s : {z : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 // ‖z.val‖ = 1}}

-- Use the geometric input directly: a homeomorphism taking the collapsed point to s and
-- the image of the whole cubical boundary to the boundary sphere.
def ofHomeomorph (e : Quotient (sideSetoid m) ≃ₜ D)
    (hs : e (Quotient.mk _ (0, 1)) = s.val)
    (hB : (fun z ↦ e (Quotient.mk _ z)) ''
      {z : Cᵐ × I | (z.1 ∈ Cube.boundary _ ∨ z.2 = 1) ∨ z.2 = 0} = B) : DiskCubePresentation s where
  q := ⟨fun z ↦ e (Quotient.mk _ z), e.continuous.comp continuous_quot_mk⟩
  onto := e.surjective.comp Quotient.mk_surjective
  collapse z hz := (congrArg e (Quotient.sound
    (Or.inr ⟨hz, Or.inr rfl⟩ : (sideSetoid m).r z (0, 1)))).trans hs
  fibers _ _ h := Quotient.exact (e.injective h)
  boundary z := by
    change e (Quotient.mk _ z) ∈ B ↔ _
    rw [← hB]
    constructor
    · rintro ⟨w, hw, he⟩
      rcases (Quotient.exact (e.injective he) : (sideSetoid m).r w z) with rfl | ⟨_, hz⟩
      · exact hw
      · exact Or.inl hz
    · intro hz; exact ⟨z, hz, rfl⟩

variable (P : DiskCubePresentation (m := m) s) {x : A}

-- Pull back to the cube and read the last coordinate as the path parameter.
def toLoop (f : DiskMap s x) : GenLoop (Fin m) (RelativePath x) (.base x) := by
  let c := (f.1.comp P.q).curry
  have hc (u : Cᵐ) : c u 0 ∈ A ∧ c u 1 = x.val :=
    ⟨f.2.1 ((P.boundary (u, 0)).mpr (Or.inr rfl)),
      (congrArg f.1 (P.collapse (u, 1) (Or.inr rfl))).trans f.2.2⟩
  refine ⟨⟨fun u ↦ ⟨c u, hc u⟩, c.continuous.subtype_mk _⟩, fun u hu ↦ ?_⟩
  apply Subtype.ext; apply ContinuousMap.ext; intro t
  exact (congrArg f.1 (P.collapse (u, t) (Or.inl hu))).trans f.2.2

-- Descend a continuous family of relative cubes, including the single-cube and homotopy cases.
private theorem descend {T : Type*} [TopologicalSpace T] [LocallyCompactSpace T]
    (H : C(T × Cᵐ, RelativePath x)) (hb : ∀ t u, u ∈ Cube.boundary _ → H (t, u) = .base x) :
    ∃ G : C(T × D, X), (∀ t u i, G (t, P.q (u, i)) = (H (t, u)).val i) ∧
      ∀ t, (∀ z ∈ B, G (t, z) ∈ A) ∧ G (t, s.val) = x.val := by
  let H' : C(T × (Cᵐ × I), X) :=
    ((⟨fun p ↦ (H p).val, H.continuous.subtype_val⟩ : C(T × Cᵐ, C(I, X))).uncurry).comp
      (ContinuousMap.ofClass (Homeomorph.prodAssoc T Cᵐ I).symm)
  have hside (t : T) (z : Cᵐ × I) (hz : z.1 ∈ Cube.boundary _ ∨ z.2 = 1) :
      H' (t, z) = x.val := by
    change (H (t, z.1)).val z.2 = x.val
    rcases hz with h | h
    · rw [hb _ _ h]; rfl
    · rw [h]; exact (H (t, z.1)).2.2
  let Q := (ContinuousMap.id T).prodMap P.q
  have hq : IsQuotientMap P.q := .of_surjective_continuous P.onto P.q.continuous
  have hQ : IsQuotientMap Q := hq.prodMap_right
  have hk : Function.FactorsThrough H' Q := by
    rintro ⟨t, z⟩ ⟨t', w⟩ e
    obtain ⟨rfl, hw⟩ := Prod.mk.inj e
    rcases P.fibers z w hw with rfl | ⟨hz, hw⟩
    · rfl
    · exact (hside t z hz).trans (hside t w hw).symm
  let G := hQ.lift H' hk
  have hG (t : T) (z : Cᵐ × I) : G (t, P.q z) = H' (t, z) :=
    congrArg (fun F : C(_, X) ↦ F (t, z)) (hQ.lift_comp H' hk)
  refine ⟨G, fun t u i ↦ hG t (u, i), fun t ↦ ⟨?_, ?_⟩⟩
  · intro z hz; obtain ⟨w, rfl⟩ := P.onto z
    rw [hG]
    rcases (P.boundary w).mp hz with hw | hw
    · rw [hside _ _ hw]; exact x.property
    · change (H (t, w.1)).val w.2 ∈ A
      rw [hw]; exact (H (t, w.1)).2.1
  · rw [← P.collapse ((0 : Cᵐ), 1) (Or.inr rfl), hG, hside _ _ (Or.inr rfl)]

private theorem toLoop_bijective : Function.Bijective (P.toLoop (x := x)) := by
  constructor
  · intro f g h; apply Subtype.ext; apply ContinuousMap.ext; intro z
    obtain ⟨⟨u, t⟩, rfl⟩ := P.onto z
    exact congrArg (fun l : GenLoop (Fin m) (RelativePath x) (.base x) ↦ (l u).val t) h
  · intro l
    let H : C(Unit × Cᵐ, RelativePath x) := l.val.comp ⟨Prod.snd, continuous_snd⟩
    obtain ⟨G, hG, hB⟩ := P.descend H (fun _ u hu ↦ l.2 u hu)
    let f : DiskMap s x := ⟨G.comp ⟨fun z ↦ ((), z), continuous_const.prodMk continuous_id⟩,
      fun z hz ↦ (hB ()).1 z hz, (hB ()).2⟩
    refine ⟨f, GenLoop.ext _ _ fun u ↦ ?_⟩
    apply Subtype.ext; apply ContinuousMap.ext; exact fun t ↦ hG () u t

-- The change of representatives before quotienting by homotopy.
def repEquiv (x : A) : DiskMap s x ≃ GenLoop (Fin m) (RelativePath x) (.base x) :=
  Equiv.ofBijective P.toLoop (by exact P.toLoop_bijective)

private theorem homotopic_iff (f g : DiskMap s x) :
    f.1.HomotopicWith g.1 (fun h ↦ MapsTo h B A ∧ h s.val = x.val) ↔
    GenLoop.Homotopic (P.toLoop f) (P.toLoop g) := by
  constructor
  · rintro ⟨F⟩
    let c : C(I × Cᵐ, C(I, X)) :=
      ((F.toContinuousMap.comp ((ContinuousMap.id I).prodMap P.q)).comp
        (ContinuousMap.ofClass (Homeomorph.prodAssoc I Cᵐ I))).curry
    have hc (p : I × Cᵐ) : c p 0 ∈ A ∧ c p 1 = x.val := by
      refine ⟨(F.prop p.1).1 ((P.boundary (p.2, 0)).mpr (Or.inr rfl)), ?_⟩
      change F (p.1, P.q (p.2, 1)) = x.val
      rw [P.collapse _ (Or.inr rfl)]; exact (F.prop p.1).2
    refine ⟨{ toFun := fun p ↦ ⟨c p, hc p⟩, continuous_toFun := c.continuous.subtype_mk _,
              map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
    · intro u; apply Subtype.ext; apply ContinuousMap.ext; exact fun t ↦ F.apply_zero (P.q (u, t))
    · intro u; apply Subtype.ext; apply ContinuousMap.ext; exact fun t ↦ F.apply_one (P.q (u, t))
    · intro t u hu; apply Subtype.ext; apply ContinuousMap.ext; intro i
      change F (t, P.q (u, i)) = f.val (P.q (u, i))
      rw [P.collapse _ (Or.inl hu)]; exact (F.prop t).2.trans f.2.2.symm
  · rintro ⟨H⟩
    obtain ⟨G, hG, hB⟩ := P.descend H.toContinuousMap
      (fun t u hu ↦ (H.eq_fst t hu).trans ((P.toLoop f).2 u hu))
    refine ⟨{ toContinuousMap := G, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
    · intro z; obtain ⟨⟨u, i⟩, rfl⟩ := P.onto z
      exact (hG 0 u i).trans (congrArg (fun p : RelativePath x ↦ p.val i) (H.apply_zero u))
    · intro z; obtain ⟨⟨u, i⟩, rfl⟩ := P.onto z
      exact (hG 1 u i).trans (congrArg (fun p : RelativePath x ↦ p.val i) (H.apply_one u))
    · exact hB

/-- **Relative homotopy via the relative path space.** Fix the cubical presentation of
$(D^{m+1},S^m,s)$ collapsing the top and side faces. For $x\in A\subseteq X$, homotopy classes of
maps of triples into $(X,A,x)$ are in bijection with $\pi_m$ of the space of paths from $A$ to
$x$, based at the constant path.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), Chapter 9, §1, p. 65,
for the relative path-space description; Chapter 5, §2, p. 41, for the compactly generated
convention. Here the path direction is reversed and the ordinary compact-open topology is used
for an arbitrary space.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, p. 343 (disk and cube models). -/
def classEquiv (x : A) : DiskClass s x ≃ HomotopyGroup (Fin m) (RelativePath x) (.base x) :=
  Quotient.congr (P.repEquiv x) (by exact P.homotopic_iff)

@[simp] theorem classEquiv_toClass (f : DiskMap s x) :
    P.classEquiv x f.toClass = ⟦P.toLoop f⟧ := rfl

@[simp] theorem classEquiv_zero [Nonempty (Fin m)] :
    P.classEquiv x 0 = 1 := rfl

-- Cubical multiplication composes right-to-left. The opposite law puts the first summand first.
/-- **Group law on relative disk classes.** Given the boundary-collapse presentation of the
$(m+1)$-disk, if $m\ge1$ the relative classes form a group. Addition is concatenation in a
coordinate other than the last, with the first summand on the first half.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, pp. 340, 343. -/
@[instance_reducible] def addGroup [Nonempty (Fin m)] (x : A) : AddGroup (DiskClass s x) :=
  ((P.classEquiv x).trans (MulOpposite.opEquiv.trans Additive.ofMul)).addGroup

/-- **Commutativity in degree at least three.** For a boundary-collapse presentation of the
$(m+1)$-disk with $m\ge2$, relative disk classes form an abelian group under concatenation.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, p. 343. -/
@[instance_reducible] def addCommGroup [Nontrivial (Fin m)] (x : A) :
    AddCommGroup (DiskClass s x) :=
  ((P.classEquiv x).trans (MulOpposite.opEquiv.trans Additive.ofMul)).addCommGroup

theorem addGroup_zero [Nonempty (Fin m)] : (P.addGroup x).zero = (0 : DiskClass s x) := by
  apply (P.classEquiv x).injective
  change (P.classEquiv x) ((P.classEquiv x).symm 1) = _
  rw [Equiv.apply_symm_apply, classEquiv_zero]

theorem addCommGroup_add [Nontrivial (Fin m)] :
    (P.addCommGroup x).add = (P.addGroup x).add := rfl

-- The disk representative of the sum along one of the free coordinates.
def concat (i : Fin m) (f g : DiskMap s x) : DiskMap s x :=
  (P.repEquiv x).symm (GenLoop.transAt i (P.toLoop f) (P.toLoop g))

theorem concat_apply (i : Fin m) (f g : DiskMap s x) (u : Cᵐ) (t : I) :
    (P.concat i f g).val (P.q (u, t)) = if (u i : ℝ) ≤ 1 / 2 then
      f.val (P.q (Function.update u i (projIcc 0 1 zero_le_one (2 * u i)), t)) else
      g.val (P.q (Function.update u i (projIcc 0 1 zero_le_one (2 * u i - 1)), t)) := by
  have h := congrArg (fun l : GenLoop (Fin m) (RelativePath x) (.base x) ↦ (l u).val t)
    ((P.repEquiv x).apply_symm_apply (GenLoop.transAt i (P.toLoop f) (P.toLoop g)))
  calc
    _ = ((GenLoop.transAt i (P.toLoop f) (P.toLoop g)) u).val t := h
    _ = _ := by simp only [GenLoop.transAt, GenLoop.coe_copy]; split_ifs <;> rfl

theorem concat_midpoint (i : Fin m) (f g : DiskMap s x) (u : Cᵐ) (t : I)
    (hu : (u i : ℝ) = 1 / 2) : (P.concat i f g).val (P.q (u, t)) = x.val := by
  rw [P.concat_apply, ite_eq_left hu.le]
  apply (congrArg f.val (P.collapse _ (Or.inl ⟨i, Or.inr ?_⟩))).trans f.2.2
  simp only [Function.update_self]
  exact projIcc_eq_one.mpr (by linarith)

theorem concat_apply_right (i : Fin m) (f g : DiskMap s x) (u : Cᵐ) (t : I)
    (hu : 1 / 2 ≤ (u i : ℝ)) : (P.concat i f g).val (P.q (u, t)) =
      g.val (P.q (Function.update u i (projIcc 0 1 zero_le_one (2 * u i - 1)), t)) := by
  rcases hu.lt_or_eq with h | h
  · rw [P.concat_apply, ite_eq_right (not_le.mpr h)]
  · rw [P.concat_midpoint i f g u t h.symm]
    symm; apply (congrArg g.val (P.collapse _ (Or.inl ⟨i, Or.inl ?_⟩))).trans g.2.2
    simp only [Function.update_self]
    exact projIcc_eq_zero.mpr (by linarith)

theorem add_toClass [Nonempty (Fin m)] (i : Fin m) (f g : DiskMap s x) :
    (P.addGroup x).add f.toClass g.toClass = (P.concat i f g).toClass := by
  apply (P.classEquiv x).injective
  change (P.classEquiv x) ((P.classEquiv x).symm
    ((P.classEquiv x) g.toClass * (P.classEquiv x) f.toClass)) = _
  rw [Equiv.apply_symm_apply]
  exact (HomotopyGroup.mul_spec (i := i) (p := P.toLoop g) (q := P.toLoop f)).trans
    (congrArg (Quotient.mk _) ((P.repEquiv x).apply_symm_apply _).symm)

end DiskCubePresentation
end RelativeHomotopy

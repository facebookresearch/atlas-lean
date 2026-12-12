/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.EulerCharacteristic
public import MathlibExt.AlgebraicTopology.SingularHomology.Local
public import MathlibExt.AlgebraicTopology.SingularHomology.EuclideanLocal
public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology
public import Mathlib.Geometry.Manifold.Instances.Sphere
import MathlibExt.Geometry.Manifold.InvarianceOfDomain

/-!
# Local homology at Euclidean points and Euler characteristics of spheres

A point $x$ of a space $X$ has a Euclidean chart of dimension $m$ when some open neighborhood
of $x$ is homeomorphic to an open subset of $\mathbb R^m$. If $\{x\}$ is closed, the local
homology $H_i(X,X\setminus\{x\};G)$ is then $G$ for $i=m$ and zero otherwise, so the pair
$(X,X\setminus\{x\})$ has Euler characteristic $(-1)^m\,\ell_{\mathbb Z}(G)$. By invariance of
dimension, the dimension $m$ is determined by $x$.

Every point of a space homeomorphic to the unit sphere $S^m\subseteq\mathbb R^{m+1}$ has a
Euclidean chart of dimension $m$ (stereographic projection), and such a space has Euler
characteristic $\ell_{\mathbb Z}(G)\,(1+(-1)^m)$. With coefficients in $\mathbb Z/2$, where
lengths are $\mathbb F_2$-dimensions, the values are $(-1)^m$ and $1+(-1)^m$.

## Main statements

* `AlgebraicTopology.localSingularHomologyIsoOfChart`
* `AlgebraicTopology.HasEuclideanChartAt.dim_eq`
* `AlgebraicTopology.zmodTwo_localEulerChar_of_hasEuclideanChartAt`
* `AlgebraicTopology.hasEuclideanChartAt_of_homeomorph_sphere`
* `AlgebraicTopology.zmodTwo_localEulerChar_of_homeomorph_sphere`
* `AlgebraicTopology.zmodTwo_singularEulerChar_of_homeomorph_sphere`

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.1,
  Corollary 2.14, p. 114, Theorem 2.26 and its proof, p. 126, and the discussion of local
  homology following it; §2.2, Theorem 2.44, p. 146, and Exercise 41, p. 159.
  Page numbers here are those of that edition.
-/

@[expose] public section

open CategoryTheory Limits ZeroObject Set Topology

namespace AlgebraicTopology

/-- **Euclidean chart at a point.** A point $x$ of a space $X$ has a Euclidean chart of
dimension $m$ when there are an open set $U\subseteq X$ containing $x$, an open set
$V\subseteq\mathbb R^m$, and a homeomorphism $U\cong V$. -/
def HasEuclideanChartAt (m : ℕ) {X : Type*} [TopologicalSpace X] (x : X) : Prop :=
  ∃ (U : Set X) (V : Set (EuclideanSpace ℝ (Fin m))), IsOpen U ∧ x ∈ U ∧ IsOpen V ∧
    Nonempty (U ≃ₜ V)

/-- **Local homology at a Euclidean point.** Let $X$ be a space and $x\in X$ with $\{x\}$
closed, let $U\subseteq X$ be an open set containing $x$, and let $e:U\to V$ be a
homeomorphism onto an open set $V\subseteq\mathbb R^m$. For every abelian group $G$ and every
$i\ge 0$, $H_i(X,X\setminus\{x\};G)$ is isomorphic to $G$ if $i=m$ and is trivial otherwise.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, proof of Theorem 2.26, p. 126, and the discussion of local homology
following it, for integer coefficients. -/
noncomputable def localSingularHomologyIsoOfChart (G : AddCommGrpCat.{0}) (i : ℕ) {m : ℕ}
    {X : TopCat.{0}} {x : X} (hx : IsClosed ({x} : Set X)) {U : Set X} (hU : IsOpen U)
    (hxU : x ∈ U) {V : Set (EuclideanSpace ℝ (Fin m))} (hV : IsOpen V) (e : U ≃ₜ V) :
    localSingularHomology G i X x ≅ (if i = m then G else 0) := by
  let F := relativeSingularHomologyFunctor AddCommGrpCat.{0} G i
  let x' : U := ⟨x, hxU⟩
  let f : TopCat.of U ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hf : IsOpenEmbedding f := hU.isOpenEmbedding_subtypeVal
  let g : TopCat.of U ⟶ TopCat.of V := TopCat.ofHom ⟨e, e.continuous⟩
  have hg : IsOpenEmbedding g := e.isOpenEmbedding
  have h₁ : IsIso (F.map (puncturedPairMap f x' fun _ => hf.injective.ne)) :=
    isIso_localSingularHomologyMap_of_isOpenEmbedding G i f hf x' hx
  have h₂ : IsIso (F.map (puncturedPairMap g x' fun _ => hg.injective.ne)) :=
    isIso_localSingularHomologyMap_of_isOpenEmbedding G i g hg x' isClosed_singleton
  exact (asIso (F.map (puncturedPairMap f x' fun _ => hf.injective.ne))).symm ≪≫
    asIso (F.map (puncturedPairMap g x' fun _ => hg.injective.ne)) ≪≫
    openEuclideanLocalHomologyIso G m i hV (e x')

/-- **Local homology at a Euclidean point.** If $\{x\}$ is closed in $X$ and $x$ has a
Euclidean chart of dimension $m$, then for every abelian group $G$ and every $i\ge0$,
$H_i(X,X\setminus\{x\};G)$ is isomorphic to $G$ if $i=m$ and is trivial otherwise. -/
theorem HasEuclideanChartAt.nonempty_localSingularHomologyIso {m : ℕ} {X : TopCat.{0}} {x : X}
    (h : HasEuclideanChartAt m x) (hx : IsClosed ({x} : Set X)) (G : AddCommGrpCat.{0})
    (i : ℕ) : Nonempty (localSingularHomology G i X x ≅ (if i = m then G else 0)) := by
  obtain ⟨U, V, hU, hxU, hV, ⟨e⟩⟩ := h
  exact ⟨localSingularHomologyIsoOfChart G i hx hU hxU hV e⟩

/-- **Euler characteristic of a Euclidean point.** If $\{x\}$ is closed in $X$, $x$ has a
Euclidean chart of dimension $m$, and $G$ is an abelian group of finite length, then the pair
$(X,X\setminus\{x\})$ has finite relative singular homology with coefficients in $G$ and
$\chi_G(X,X\setminus\{x\})=(-1)^m\,\ell_{\mathbb Z}(G)$. -/
theorem localEulerChar_of_hasEuclideanChartAt {m : ℕ} {X : TopCat.{0}} {x : X}
    (h : HasEuclideanChartAt m x) (hx : IsClosed ({x} : Set X)) (G : AddCommGrpCat.{0})
    (hG : Module.length ℤ G ≠ ⊤) :
    HasFiniteRelativeSingularHomology G (TopPair.ofSubset ({x}ᶜ : Set X)) ∧
      relativeSingularEulerChar G (TopPair.ofSubset ({x}ᶜ : Set X)) =
        (-1 : ℤ) ^ m * ((Module.length ℤ G).toNat : ℤ) :=
  gradedFiniteLength_of_iso_ite (fun i => (h.nonempty_localSingularHomologyIso hx G i).some) hG

/-- **Mod-two Euler characteristic of a Euclidean point.** If $\{x\}$ is closed in $X$ and $x$
has a Euclidean chart of dimension $m$, then the pair $(X,X\setminus\{x\})$ has finite relative
singular homology with coefficients in $\mathbb Z/2$ and
$\chi_{\mathbb Z/2}(X,X\setminus\{x\})=(-1)^m$. -/
theorem zmodTwo_localEulerChar_of_hasEuclideanChartAt {m : ℕ} {X : TopCat.{0}} {x : X}
    (h : HasEuclideanChartAt m x) (hx : IsClosed ({x} : Set X)) :
    HasFiniteRelativeSingularHomology (AddCommGrpCat.of (ZMod 2))
        (TopPair.ofSubset ({x}ᶜ : Set X)) ∧
      relativeSingularEulerChar (AddCommGrpCat.of (ZMod 2))
        (TopPair.ofSubset ({x}ᶜ : Set X)) = (-1 : ℤ) ^ m := by
  have h₂ : Module.length ℤ (AddCommGrpCat.of (ZMod 2)) = 1 := length_zmod_two
  obtain ⟨h₁, h₃⟩ := localEulerChar_of_hasEuclideanChartAt h hx (AddCommGrpCat.of (ZMod 2))
    (by rw [h₂]; exact ENat.one_ne_top)
  refine ⟨h₁, ?_⟩
  rw [h₃, h₂]
  simp

/-- **Invariance of dimension at a point.** If a point $x$ of a space $X$ has Euclidean charts of
dimensions $m$ and $m'$, then $m=m'$: the two charts restrict to homeomorphic nonempty open
subsets of $\mathbb R^m$ and $\mathbb R^{m'}$, to which Brouwer's invariance of dimension
(`MathlibExt.Geometry.Manifold.InvarianceOfDomainWanted.invarianceOfDimension`) applies. -/
theorem HasEuclideanChartAt.dim_eq {m m' : ℕ} {X : Type*} [TopologicalSpace X] {x : X}
    (h : HasEuclideanChartAt m x) (h' : HasEuclideanChartAt m' x) : m = m' := by
  obtain ⟨U, V, hU, hxU, hV, ⟨e⟩⟩ := h
  obtain ⟨U', V', hU', hxU', hV', ⟨e'⟩⟩ := h'
  have hW : IsOpenEmbedding (Subtype.val : ↥(U ∩ U') → X) :=
    (hU.inter hU').isOpenEmbedding_subtypeVal
  have hi : IsOpenEmbedding (fun y : ↥(U ∩ U') => (⟨y.1, y.2.1⟩ : U)) :=
    (hU.isOpenEmbedding_subtypeVal.of_comp_iff _).1 hW
  have hi' : IsOpenEmbedding (fun y : ↥(U ∩ U') => (⟨y.1, y.2.2⟩ : U')) :=
    (hU'.isOpenEmbedding_subtypeVal.of_comp_iff _).1 hW
  have hφ := (hV.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding).comp hi
  have hψ := (hV'.isOpenEmbedding_subtypeVal.comp e'.isOpenEmbedding).comp hi'
  exact MathlibExt.Geometry.Manifold.InvarianceOfDomainWanted.invarianceOfDimension
    hφ.isOpen_range hψ.isOpen_range ⟨_, ⟨⟨x, hxU, hxU'⟩, rfl⟩⟩ ⟨_, ⟨⟨x, hxU, hxU'⟩, rfl⟩⟩
    ⟨hφ.isEmbedding.toHomeomorph.symm.trans hψ.isEmbedding.toHomeomorph⟩

/-! ## Spheres -/

/-- **Charts of a charted space.** In a space with an atlas modelled on $\mathbb R^m$, every
point has a Euclidean chart of dimension $m$: the source and target of its preferred chart. -/
theorem hasEuclideanChartAt_of_chartedSpace {X : Type*} [TopologicalSpace X] {m : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] (x : X) : HasEuclideanChartAt m x :=
  let c := chartAt (EuclideanSpace ℝ (Fin m)) x
  ⟨c.source, c.target, c.open_source, mem_chart_source (EuclideanSpace ℝ (Fin m)) x,
    c.open_target, ⟨c.toHomeomorphSourceTarget⟩⟩

/-- **Transport of charts.** If $h:X\to Y$ is a homeomorphism and $h(x)$ has a Euclidean chart
of dimension $m$, then so does $x$. -/
theorem HasEuclideanChartAt.of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {m : ℕ} (h : X ≃ₜ Y) {x : X} (hx : HasEuclideanChartAt m (h x)) :
    HasEuclideanChartAt m x := by
  obtain ⟨U, V, hU, hxU, hV, ⟨e⟩⟩ := hx
  exact ⟨h ⁻¹' U, V, hU.preimage h.continuous, hxU, hV,
    ⟨(h.subtype fun _ => Iff.rfl).trans e⟩⟩

/-- **Charts on a sphere.** If $M$ is homeomorphic to the unit sphere
$S^m\subseteq\mathbb R^{m+1}$, then every point of $M$ has a Euclidean chart of dimension
$m$, transported from a stereographic chart of the sphere. -/
theorem hasEuclideanChartAt_of_homeomorph_sphere {M : Type*} [TopologicalSpace M] {m : ℕ}
    (h : M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (x : M) :
    HasEuclideanChartAt m x :=
  HasEuclideanChartAt.of_homeomorph h (hasEuclideanChartAt_of_chartedSpace (h x))

/-- Points of a space homeomorphic to a sphere are closed. -/
theorem isClosed_singleton_of_homeomorph_sphere {M : Type*} [TopologicalSpace M] {d : ℕ}
    (h : M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (x : M) :
    IsClosed ({x} : Set M) :=
  have : T1Space M := h.isEmbedding.t1Space
  isClosed_singleton

/-- **Mod-two local Euler characteristic on a sphere.** If $M$ is homeomorphic to the unit
sphere $S^m\subseteq\mathbb R^{m+1}$, then for every $x\in M$ the pair $(M,M\setminus\{x\})$
has finite relative singular homology with coefficients in $\mathbb Z/2$ and
$\chi_{\mathbb Z/2}(M,M\setminus\{x\})=(-1)^m$. -/
theorem zmodTwo_localEulerChar_of_homeomorph_sphere {M : Type} [TopologicalSpace M] {m : ℕ}
    (h : M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (x : M) :
    HasFiniteRelativeSingularHomology (AddCommGrpCat.of (ZMod 2))
        (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))) ∧
      relativeSingularEulerChar (AddCommGrpCat.of (ZMod 2))
        (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))) = (-1 : ℤ) ^ m :=
  zmodTwo_localEulerChar_of_hasEuclideanChartAt (X := TopCat.of M)
    (hasEuclideanChartAt_of_homeomorph_sphere h x) (isClosed_singleton_of_homeomorph_sphere h x)

private noncomputable def sphereHomologyIso (G : AddCommGrpCat.{0}) {M : Type}
    [TopologicalSpace M] {m : ℕ} (h : M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (i : ℕ) :
    ((singularHomologyFunctor AddCommGrpCat.{0} i).obj G).obj (TopCat.of M) ≅
      ((singularHomologyFunctor AddCommGrpCat.{0} i).obj G).obj (TopCat.sphere.{0} m) :=
  singularHomologyIsoOfHomotopyEquiv G (h.trans Homeomorph.ulift.symm).toHomotopyEquiv i

/-- **Euler characteristic of a sphere.** If $M$ is homeomorphic to the unit sphere
$S^m\subseteq\mathbb R^{m+1}$ and $G$ is an abelian group of finite length, then $M$ has
finite singular homology with coefficients in $G$ and
$\chi_G(M)=\ell_{\mathbb Z}(G)\,(1+(-1)^m)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Corollary 2.14, p. 114 (homology of spheres), with the Euler
characteristic of §2.2, Theorem 2.44, p. 146. -/
theorem singularEulerChar_of_homeomorph_sphere (G : AddCommGrpCat.{0})
    (hG : Module.length ℤ G ≠ ⊤) {M : Type} [TopologicalSpace M] {m : ℕ}
    (h : M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    HasFiniteSingularHomology G (TopCat.of M) ∧
      singularEulerChar G (TopCat.of M) = ((Module.length ℤ G).toNat : ℤ) * (1 + (-1) ^ m) := by
  rw [HasFiniteSingularHomology, singularEulerChar,
    gradedFiniteLength_congr (sphereHomologyIso G h), gradedEulerChar_congr (sphereHomologyIso G h)]
  set H : ℕ → AddCommGrpCat.{0} := fun i =>
    ((singularHomologyFunctor AddCommGrpCat.{0} i).obj G).obj (TopCat.sphere.{0} m)
  have hN : ∀ i, m + 1 ≤ i → IsZero (H i) := fun i hi => by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact isZero_singularHomologyFunctor_of_totallyDisconnectedSpace AddCommGrpCat.{0} i G
        (TopCat.sphere.{0} 0) (by omega)
    · exact isZero_sphereHomology_of_ne G m i (by omega) (by omega)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- `S⁰` consists of two points: `H₀ ≅ G ⊞ G`.
    have h0 : Module.length ℤ (H 0) = Module.length ℤ G + Module.length ℤ G := by
      rw [length_eq_of_iso ((sphereZeroH0Iso G).trans (AddCommGrpCat.biprodIsoProd G G))]
      exact Module.length_prod ℤ G G
    refine ⟨⟨fun i => ?_, 1, hN⟩, ?_⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [h0]
        exact WithTop.add_ne_top.mpr ⟨hG, hG⟩
      · rw [length_eq_zero_of_isZero (hN i hi)]
        exact ENat.zero_ne_top
    · rw [gradedEulerChar_eq_sum hN, Finset.sum_range_one, h0, ENat.toNat_add hG hG]
      push_cast
      ring
  · have h0 : Module.length ℤ (H 0) = Module.length ℤ G :=
      length_eq_of_iso (spherePositiveH0Iso G m hm.ne')
    have hmm : Module.length ℤ (H m) = Module.length ℤ G :=
      length_eq_of_iso (sphereHomologyDiagonalIso G m hm.ne')
    have hz : ∀ i, i ≠ 0 → i ≠ m → IsZero (H i) := fun i hi him =>
      isZero_sphereHomology_of_ne G m i hi him
    refine ⟨⟨fun i => ?_, m + 1, hN⟩, ?_⟩
    · by_cases hi : i = 0
      · subst hi
        rw [h0]
        exact hG
      · by_cases him : i = m
        · subst him
          rw [hmm]
          exact hG
        · rw [length_eq_zero_of_isZero (hz i hi him)]
          exact ENat.zero_ne_top
    · rw [gradedEulerChar_eq_sum hN, Finset.sum_eq_add_of_mem 0 m (by simp) (by simp) hm.ne,
        h0, hmm]
      · simp only [pow_zero, one_mul]
        ring
      · intro i _ hi
        simp [length_eq_zero_of_isZero (hz i hi.1 hi.2)]

/-- **Mod-two Euler characteristic of a sphere.** If $M$ is homeomorphic to the unit sphere
$S^m\subseteq\mathbb R^{m+1}$, then $M$ has finite singular homology with coefficients in
$\mathbb Z/2$ and $\chi_{\mathbb Z/2}(M)=1+(-1)^m$. -/
theorem zmodTwo_singularEulerChar_of_homeomorph_sphere {M : Type} [TopologicalSpace M] {m : ℕ}
    (h : M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    HasFiniteSingularHomology (AddCommGrpCat.of (ZMod 2)) (TopCat.of M) ∧
      singularEulerChar (AddCommGrpCat.of (ZMod 2)) (TopCat.of M) = 1 + (-1) ^ m := by
  have h₂ : Module.length ℤ (AddCommGrpCat.of (ZMod 2)) = 1 := length_zmod_two
  obtain ⟨h₁, h₃⟩ := singularEulerChar_of_homeomorph_sphere (AddCommGrpCat.of (ZMod 2))
    (by rw [h₂]; exact ENat.one_ne_top) h
  refine ⟨h₁, ?_⟩
  rw [h₃, h₂]
  simp

/-- **Mod-two Euler characteristic of a sphere, ambient form.** If $M$ is homeomorphic to the
unit sphere $S^{d-1}\subseteq\mathbb R^d$ for some $d\ge0$, then $M$ has finite singular
homology with coefficients in $\mathbb Z/2$ and $\chi_{\mathbb Z/2}(M)=1-(-1)^d$. For $d=0$
the sphere, and hence $M$, is empty and the value is $0$. -/
theorem zmodTwo_singularEulerChar_of_homeomorph_sphere' {M : Type} [TopologicalSpace M] {d : ℕ}
    (h : M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    HasFiniteSingularHomology (AddCommGrpCat.of (ZMod 2)) (TopCat.of M) ∧
      singularEulerChar (AddCommGrpCat.of (ZMod 2)) (TopCat.of M) = 1 - (-1) ^ d := by
  cases d with
  | zero =>
    have : IsEmpty (TopCat.of M) := Function.isEmpty h
    obtain ⟨h₁, h₂⟩ := hasFiniteSingularHomology_of_isEmpty (AddCommGrpCat.of (ZMod 2))
      (TopCat.of M)
    exact ⟨h₁, by rw [h₂]; simp⟩
  | succ m =>
    obtain ⟨h₁, h₂⟩ := zmodTwo_singularEulerChar_of_homeomorph_sphere h
    exact ⟨h₁, by rw [h₂]; ring⟩

/-- **Mod-two local Euler characteristic on a sphere, ambient form.** If $M$ is homeomorphic to
the unit sphere $S^{d-1}\subseteq\mathbb R^d$, then for every $x\in M$ (so $d\ge1$) the pair
$(M,M\setminus\{x\})$ has finite relative singular homology with coefficients in
$\mathbb Z/2$ and $\chi_{\mathbb Z/2}(M,M\setminus\{x\})=-(-1)^d$. -/
theorem zmodTwo_localEulerChar_of_homeomorph_sphere' {M : Type} [TopologicalSpace M] {d : ℕ}
    (h : M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (x : M) :
    HasFiniteRelativeSingularHomology (AddCommGrpCat.of (ZMod 2))
        (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))) ∧
      relativeSingularEulerChar (AddCommGrpCat.of (ZMod 2))
        (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))) = -(-1 : ℤ) ^ d := by
  cases d with
  | zero => exact isEmptyElim (h x)
  | succ m =>
    obtain ⟨h₁, h₂⟩ := zmodTwo_localEulerChar_of_homeomorph_sphere h x
    exact ⟨h₁, by rw [h₂]; ring⟩

end AlgebraicTopology

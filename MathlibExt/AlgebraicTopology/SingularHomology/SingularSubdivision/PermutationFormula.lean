/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SingularHomology.SingularSubdivision.Operators
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.Tactic

/-! # A permutation formula for the subdivision of singular chains

The cone vertex comes first. Order the original vertices by when they are removed:
position zero in the resulting flag is the centroid of the whole simplex, and the
last position is the last surviving vertex. This convention needs no dimension sign.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite Function
open scoped Simplicial
namespace SubdivisionFlag

universe w u v
variable {V : Type w} [AddCommGroup V] [Module ℝ V] {n : ℕ}

/-- **The vertex tuple of a barycentric subdivision flag.**
Let $\sigma(0),\dots,\sigma(n)$ be vertices in a real vector space and let $p$ permute
$0,\dots,n$. Vertex $j$ of the flag is the centroid of the indexed points
$\sigma(p(j)),\dots,\sigma(p(n))$.

Source: Derived from the face barycenters in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, p. 120, for the formula posed in Exercise 25, p. 133. -/
def vertices (σ : Fin (n + 1) → V) (p : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) : V :=
  (Finset.Ici j).centroid ℝ (σ ∘ p)

@[simp] theorem vertices_zero (σ : Fin (n + 1) → V) (p : Equiv.Perm (Fin (n + 1))) :
    vertices σ p 0 = linSimplexBarycenter σ := by
  change (Finset.Ici (0 : Fin (n + 1))).centroid ℝ (σ ∘ p) = Finset.univ.centroid ℝ σ
  rw [show Finset.Ici (0 : Fin (n + 1)) = Finset.univ from Finset.Ici_bot]
  simpa only [Finset.univ_map_equiv_to_embedding, Equiv.coe_toEmbedding] using
    (Finset.univ.centroid_map ℝ p.toEmbedding σ).symm

@[simp] theorem vertices_last (σ : Fin (n + 1) → V) (p : Equiv.Perm (Fin (n + 1))) :
    vertices σ p (Fin.last n) = σ (p (Fin.last n)) := by
  rw [vertices, show Finset.Ici (Fin.last n) = {Fin.last n} from Finset.Ici_top,
    Finset.centroid_singleton]; rfl

private lemma peel (σ : Fin (n + 2) → V) (i : Fin (n + 2)) (p : Equiv.Perm (Fin (n + 1))) :
    vertices σ (Equiv.Perm.decomposeFin'Symm i p) =
      Matrix.vecCons (linSimplexBarycenter σ) (vertices (σ ∘ i.succAbove) p) := by
  funext j; cases j using Fin.cases with
  | zero => exact vertices_zero ..
  | succ j =>
    change (Finset.Ici j.succ).centroid ℝ _ = (Finset.Ici j).centroid ℝ _
    rw [← Fin.map_succEmb_Ici, Finset.centroid_map]; rfl

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)

private abbrev gen (σ : Fin (n + 1) → V) := SSet.ιChainComplex (X := linSSet V) (R := R) σ

private theorem recurse (σ : Fin (n + 2) → V) :
    gen R σ ≫ subdivision R V (n + 1) = ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
      ((gen R (σ ∘ i.succAbove) ≫ subdivision R V n) ≫ coneMap R V (linSimplexBarycenter σ) n) := by
  rw [subdivision_succ']; erw [Sigma.ι_comp_desc]; rw [freeBoundary_eq_d]
  change gen R σ ≫ ((linSSet V).chainComplex R).d (n + 1) n ≫ _ = _
  erw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  erw [Preadditive.zsmul_comp, Category.assoc]; rfl

/-- **Linear subdivision is a signed sum of suffix-centroid flags.**
Take unnormalized linear chains in a real vector space $V$, with coefficient object $R$ in a
preadditive category with coproducts. Barycentric subdivision $S$ fixes vertices; in positive
degree it subdivides the boundary and cones it to the barycenter, putting the cone vertex first.
For the generator with vertex tuple $\sigma$, its subdivision is the sum over all permutations
$p$ of $0,\dots,n$. The summand has coefficient $\operatorname{sgn}(p)$ and vertex $j$ equal to
the centroid of $\sigma(p(j)),\dots,\sigma(p(n))$.

Source: The explicit formula is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 25, p. 133. The linear recursion with the cone vertex first
is on pp. 121–122. The permutation indexing and coefficient-object version are derived here. -/
theorem linear (σ : Fin (n + 1) → V) :
    SSet.ιChainComplex (X := linSSet V) (R := R) σ ≫ subdivision R V n =
      ∑ p : Equiv.Perm (Fin (n + 1)), (p.sign : ℤ) •
        SSet.ιChainComplex (X := linSSet V) (R := R) (vertices σ p) := by
  induction n with
  | zero =>
    let : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    let : Unique (Equiv.Perm (Fin (0 + 1))) := ⟨⟨1⟩, fun _ ↦ Subsingleton.elim ..⟩
    rw [subdivision_zero]; erw [Category.comp_id]; rw [Fintype.sum_unique]
    have h : vertices σ (default : Equiv.Perm (Fin 1)) = σ := by
      funext i; fin_cases i; exact (vertices_last σ _).trans (congrArg σ (Subsingleton.elim ..))
    change gen R σ = ((default : Equiv.Perm (Fin 1)).sign : ℤ) • gen R (vertices σ default)
    rw [h, show (default : Equiv.Perm (Fin 1)) = 1 from Subsingleton.elim .., map_one]; simp
  | succ n ih =>
    rw [recurse]
    let term (p : Equiv.Perm (Fin (n + 2))) := (p.sign : ℤ) • gen R (vertices σ p)
    have enum : (∑ p, term p) = ∑ i : Fin (n + 2), ∑ q : Equiv.Perm (Fin (n + 1)),
        term (Equiv.Perm.decomposeFin'Symm i q) := by
      rw [← Fintype.sum_prod_type']
      exact (Equiv.sum_comp Equiv.Perm.decomposeFin'.symm term).symm
    change _ = ∑ p, term p; rw [enum]; apply Finset.sum_congr rfl; intro i _
    rw [ih]; erw [Preadditive.sum_comp]; rw [Finset.smul_sum]
    apply Finset.sum_congr rfl; intro q _
    erw [Preadditive.zsmul_comp, sigma_ι_comp_coneMap, smul_smul]
    simp only [term,
      Equiv.Perm.sign_decomposeFin'Symm, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, peel]; rfl

private lemma in_convex {K : Set V} (hK : Convex ℝ K) (σ : Fin (n + 1) → V)
    (hσ : ∀ i, σ i ∈ K) (p : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    vertices σ p j ∈ K := by
  rw [vertices, Finset.centroid_eq_centerMass _ Finset.nonempty_Ici]
  apply hK.centerMass_mem
  · intro i _; rw [Finset.centroidWeights_apply]; positivity
  · rw [(Finset.Ici j).sum_centroidWeights_eq_one_of_nonempty ℝ Finset.nonempty_Ici]; norm_num
  · exact fun i _ ↦ hσ (p i)

private def stdFlag (p : Equiv.Perm (Fin (n + 1))) :
    (linSSetIn _ (liftedStdSimplex.{w} n)).obj (op ⦋n⦌) :=
  ⟨vertices (liftedStdAffine n) p,
    in_convex (convex_liftedStdSimplex n) _ (liftedStdAffine_mem_liftedStdSimplex n) p⟩

private def onStd (p : Equiv.Perm (Fin (n + 1))) :
    (TopCat.toSSet.obj (SimplexCategory.toTop.{w}.obj ⦋n⦌)).obj (op ⦋n⦌) :=
  (TopCat.toSSet.map (liftedStdSimplexTopHom n)).app _
    ((realizeInNatTrans (liftedStdSimplex n) (convex_liftedStdSimplex n)).app _ (stdFlag p))

private lemma universal (pR : C) : univSubdivULift (C := C) pR n =
    ∑ p : Equiv.Perm (Fin (n + 1)), (p.sign : ℤ) •
      SSet.ιChainComplex (X := TopCat.toSSet.obj (SimplexCategory.toTop.{w}.obj ⦋n⦌))
        (R := pR) (onStd p) := by
  unfold univSubdivULift
  erw [← Category.assoc, linear, Preadditive.sum_comp]
  apply Finset.sum_congr rfl; intro p _
  erw [Preadditive.zsmul_comp]; congr 1
  erw [← Category.assoc, liftIn_ι, dite_eq_left (stdFlag.{w} p).property,
    ← Category.assoc, realizeInChain_ι, SSet.ι_chainComplexMap_f]; rfl

/-- **The affine parametrization of a barycentric subdivision flag.**
For a permutation $p$ of $0,\dots,n$, this affine self-map of the standard simplex $\Delta^n$
sends vertex $e_j$ to the barycenter of the face with vertices $e_{p(j)},\dots,e_{p(n)}$.

Source: Derived from the face barycenters in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, p. 120, for the formula posed in Exercise 25, p. 133. -/
def parameter (p : Equiv.Perm (Fin (n + 1))) :
    C(Convexity.StdSimplex ℝ (Fin (n + 1)), Convexity.StdSimplex ℝ (Fin (n + 1))) :=
  ⟨fun a ↦ (liftedStdSimplexHomeo.{0} n (affineRealizeIn _ (convex_liftedStdSimplex n)
    (stdFlag.{0} p).val (stdFlag p).property a)).down,
    Homeomorph.ulift.continuous.comp ((liftedStdSimplexHomeo n).continuous.comp
      (affineRealizeIn _ _ _ _).continuous)⟩

private lemma lifted_weight (p : Equiv.Perm (Fin (n + 1))) (j i : Fin (n + 1)) :
    (vertices (liftedStdAffine.{w} n) p j).down i =
      if j ≤ p.symm i then ((n + 1 - j.val : ℕ) : ℝ)⁻¹ else 0 := by
  let L : ULift.{w} (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj i).comp ULift.moduleEquiv.toLinearMap
  change L ((Finset.Ici j).centroid ℝ (liftedStdAffine n ∘ p)) = _
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    ((Finset.Ici j).sum_centroidWeights_eq_one_of_nonempty ℝ Finset.nonempty_Ici), map_sum]
  simp only [map_smul, smul_eq_mul, Finset.centroidWeights_apply, Fin.card_Ici]
  change (∑ x ∈ Finset.Ici j, _ * (Finsupp.single (p x) (1 : ℝ)) i) = _
  have e (x : Fin (n + 1)) : p x = i ↔ x = p.symm i := p.eq_symm_apply.symm
  simp only [Finsupp.single_apply, e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_Ici]

private lemma std_weight (p : Equiv.Perm (Fin (n + 1))) (a : Convexity.StdSimplex ℝ (Fin (n + 1)))
    (i : Fin (n + 1)) :
    ((liftedStdSimplexTopHom.{w} n (affineRealizeIn _ (convex_liftedStdSimplex n)
      (stdFlag p).val (stdFlag p).property a)).down).weights i =
      ∑ j, a.weights j * if j ≤ p.symm i then ((n + 1 - j.val : ℕ) : ℝ)⁻¹ else 0 := by
  change (Finsupp.equivFunOnFinite.symm
    ((affineRealize (vertices (liftedStdAffine.{w} n) p) a).down)) i = _
  rw [Finsupp.coe_equivFunOnFinite_symm, affineRealize_apply]
  let L : ULift.{w} (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj i).comp ULift.moduleEquiv.toLinearMap
  change L (∑ j, a.weights j • vertices (liftedStdAffine n) p j) = _
  simp only [map_sum, map_smul, smul_eq_mul]; apply Finset.sum_congr rfl; intro j _
  change _ * (vertices (liftedStdAffine.{w} n) p j).down i = _; rw [lifted_weight]

/-- **A subdivision restriction has an explicit barycentric coordinate formula.**
For a permutation $p$ of $0,\dots,n$ and a point of $\Delta^n$ with barycentric weights $a_j$,
coordinate $i$ of its image under the flag map is the sum of $a_j/(n+1-j)$ over
$j\le p^{-1}(i)$.

Source: Derived here from the face-centroid weights in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, p. 120, for the problem posed as an exercise in §2.1, Exercise 25, p. 133. -/
theorem parameter_weights (p : Equiv.Perm (Fin (n + 1))) (a : Convexity.StdSimplex ℝ (Fin (n + 1)))
    (i : Fin (n + 1)) : (parameter p a).weights i =
      ∑ j, a.weights j * if j ≤ p.symm i then ((n + 1 - j.val : ℕ) : ℝ)⁻¹ else 0 :=
  std_weight.{0} p a i

theorem parameter_vertex (p : Equiv.Perm (Fin (n + 1))) (j i : Fin (n + 1)) :
    (parameter p (Convexity.StdSimplex.single j)).weights i =
      if j ≤ p.symm i then ((n + 1 - j.val : ℕ) : ℝ)⁻¹ else 0 := by
  rw [parameter_weights, Convexity.StdSimplex.weights_single]
  simp only [Finsupp.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- **Before applying the singular simplex all flag parametrizations are distinct.**
For permutations $p$ and $q$ of $0,\dots,n$, equality of their affine flag maps
$\Delta^n\to\Delta^n$ implies $p=q$.

Source: Derived here for the permutation formula posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 25, p. 133; face-centroid coordinates on p. 120. -/
theorem parameter_injective : Injective (parameter (n := n)) := by
  intro p q h
  have support (r : Equiv.Perm (Fin (n + 1))) (i j : Fin (n + 1)) :
      (parameter r (Convexity.StdSimplex.single j)).weights i ≠ 0 ↔ j ≤ r.symm i := by
    rw [parameter_vertex]; split_ifs with e
    · have hpos : 0 < n + 1 - j.val := by omega
      exact iff_of_true (by positivity) e
    · simp [e]
  have cuts (i j : Fin (n + 1)) : j ≤ p.symm i ↔ j ≤ q.symm i := by
    rw [← support p, ← support q, h]
  have eq : p.symm = q.symm := Equiv.ext fun i ↦ le_antisymm
    ((cuts i _).mp le_rfl) ((cuts i _).mpr le_rfl)
  exact congrArg Equiv.symm eq

/-- **Singular subdivision is the alternating permutation sum of actual restrictions.**
Let $\sigma:\Delta^n\to X$ be a singular simplex of a topological space, and take unnormalized
singular chains with coefficient object $R$ in a preadditive category with coproducts.
Singular barycentric subdivision sends $\sigma$ to $\sigma_\sharp S(\Delta^n)$, the pushforward
of the linear subdivision obtained by coning each subdivided boundary to its barycenter, with
the cone vertex first. The result is the sum of the generators $\sigma\circ f_p$ with coefficients
$\operatorname{sgn}(p)$ over permutations $p$ of $0,\dots,n$. The affine map
$f_p:\Delta^n\to\Delta^n$ sends $e_j$ to the barycenter of $e_{p(j)},\dots,e_{p(n)}$.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 25, p. 133. Pages 121–122 give the cone recursion and pushforward
to general singular chains. The explicit signs, parametrizations and coefficient-object
generality are derived here. -/
theorem singular (X : TopCat.{w}) (σ : (TopCat.toSSet.obj X).obj (op ⦋n⦌)) :
    (TopCat.toSSet.obj X).ιChainComplex (R := R) σ ≫ (genericSingSubdivHomULift R X).f n =
      ∑ p : Equiv.Perm (Fin (n + 1)), (p.sign : ℤ) • (TopCat.toSSet.obj X).ιChainComplex
        (R := R) ((X.toSSetObjEquiv _).symm ((X.toSSetObjEquiv _ σ).comp (parameter p))) := by
  change _ ≫ genericSingSubdivULift R X n = _
  rw [genericSingSubdivULift_ι, universal, Preadditive.sum_comp]
  apply Finset.sum_congr rfl; intro p _
  erw [Preadditive.zsmul_comp, SSet.ι_chainComplexMap_f]; congr 1
  apply congrArg (fun τ : (TopCat.toSSet.obj X).obj (op ⦋n⦌) ↦
    (TopCat.toSSet.obj X).ιChainComplex (R := R) τ)
  apply (X.toSSetObjEquiv _).injective; ext a
  let f := X.toSSetTopHom (op ⦋n⦌) σ
  change f ((liftedStdSimplexTopHom.{w} n) (affineRealizeIn _ (convex_liftedStdSimplex n)
    (stdFlag p).val (stdFlag p).property a)) = f (ULift.up (parameter p a))
  apply congrArg f; apply ULift.down_injective; apply Convexity.StdSimplex.ext; ext i
  exact (std_weight.{w} p a i).trans (parameter_weights p a i).symm

/-- **Relabeling the parent vertices relabels each subdivision flag.**
Relabel the parent indices by a permutation $q$. Applying this relabeling to the
barycentric weights of the flag map for $p$ gives the flag map for $q p$ (apply
$p$ and then $q$). The parameter inside that flag is unchanged.

Source: Derived here for the formula posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 25, p. 133, using the face-centroid weights on p. 120. -/
theorem relabel (q p : Equiv.Perm (Fin (n + 1))) (a : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    Convexity.StdSimplex.map q (parameter p a) = parameter (q * p) a := by
  apply Convexity.StdSimplex.ext; ext i
  rw [Convexity.StdSimplex.weights_map, Finsupp.mapDomain_equiv_apply, parameter_weights,
    parameter_weights]; rfl

private def permute (X : TopCat.{w}) (σ : (TopCat.toSSet.obj X).obj (op ⦋n⦌))
    (q : Equiv.Perm (Fin (n + 1))) : (TopCat.toSSet.obj X).obj (op ⦋n⦌) :=
  (X.toSSetObjEquiv _).symm ((X.toSSetObjEquiv _ σ).comp
    ⟨Convexity.StdSimplex.map q, Convexity.StdSimplex.continuous_map (R := ℝ) q⟩)

private def restriction (X : TopCat.{w}) (σ : (TopCat.toSSet.obj X).obj (op ⦋n⦌))
    (p : Equiv.Perm (Fin (n + 1))) :=
  (X.toSSetObjEquiv _).symm ((X.toSSetObjEquiv _ σ).comp (parameter p))

private lemma reindex_restriction (X : TopCat.{w}) (σ : (TopCat.toSSet.obj X).obj (op ⦋n⦌))
    (q p : Equiv.Perm (Fin (n + 1))) :
    restriction X (permute X σ q) p = restriction X σ (q * p) := by
  apply (X.toSSetObjEquiv _).injective
  simp only [restriction, permute, Equiv.apply_symm_apply]; ext a
  exact congrArg (X.toSSetObjEquiv _ σ) (relabel q p a)

/-- **A transposition symmetry makes a subdivided chain vanish before normalization.**
If exchanging two distinct barycentric coordinates leaves a singular simplex unchanged as a map
on the whole standard simplex, the barycentric subdivision of its generator is zero in
unnormalized singular chains.

Source: Derived here from the signed formula posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 25, p. 133. -/
theorem swap_cancel (X : TopCat.{w}) (σ : (TopCat.toSSet.obj X).obj (op ⦋n⦌))
    {i j : Fin (n + 1)} (hne : i ≠ j) (h : ∀ a, X.toSSetObjEquiv _ σ
      (Convexity.StdSimplex.map (Equiv.swap i j) a) = X.toSSetObjEquiv _ σ a) :
    (TopCat.toSSet.obj X).ιChainComplex (R := R) σ ≫ (genericSingSubdivHomULift R X).f n = 0 := by
  let q := Equiv.swap i j
  have fixed : permute X σ q = σ := by
    apply (X.toSSetObjEquiv _).injective; rw [permute, Equiv.apply_symm_apply]; ext a; exact h a
  have label (p) : restriction X σ (q * p) = restriction X σ p := by
    rw [← reindex_restriction, fixed]
  rw [singular]
  change ∑ p : Equiv.Perm (Fin (n + 1)), (p.sign : ℤ) •
    (TopCat.toSSet.obj X).ιChainComplex (R := R) (restriction X σ p) = 0
  apply Finset.sum_ninvolution (fun p ↦ q * p)
  · intro p; rw [label, map_mul, show q.sign = -1 from Equiv.Perm.sign_swap hne]
    simp
  · intro p _ e; exact hne (Equiv.swap_mul_eq_iff.mp e)
  · exact fun _ ↦ Finset.mem_univ _
  · exact fun p ↦ Equiv.swap_mul_self_mul i j p

/-- **Barycentric subdivision kills every degenerate singular simplex.**
The barycentric subdivision of the generator of a simplicially degenerate singular simplex is
zero in unnormalized singular chains.

Source: Derived here from the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 25, p. 133, using the signs in the noninductive formula. -/
theorem degenerate (X : TopCat.{w}) (σ : (TopCat.toSSet.obj X).obj (op ⦋n⦌))
    (h : σ ∈ (TopCat.toSSet.obj X).degenerate n) :
    (TopCat.toSSet.obj X).ιChainComplex (R := R) σ ≫ (genericSingSubdivHomULift R X).f n = 0 := by
  cases n with
  | zero => simp at h
  | succ n =>
    simp only [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion, Set.mem_range] at h
    obtain ⟨i, τ, rfl⟩ := h
    apply swap_cancel R X _ (show i.castSucc ≠ i.succ from Fin.castSucc_lt_succ.ne); intro a
    change X.toSSetObjEquiv _ τ (Convexity.StdSimplex.map i.predAbove
      (Convexity.StdSimplex.map (Equiv.swap i.castSucc i.succ) a)) =
      X.toSSetObjEquiv _ τ (Convexity.StdSimplex.map i.predAbove a)
    rw [← Convexity.StdSimplex.map_comp]; congr 2; funext j
    by_cases e : j = i.castSucc
    · subst j; simp
    by_cases e' : j = i.succ
    · subst j; simp
    simp [Equiv.swap_apply_of_ne_of_ne e e']

end SubdivisionFlag

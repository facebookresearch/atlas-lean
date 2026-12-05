/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import MathlibExt.Analysis.Analytic.AugmentedTaylorEvaluation

/-!
# Substitution of truncated multivariate Taylor polynomials

A map analytic at `x` pulls back functions analytic at `g x` to functions analytic at `x`.
Over a complete nontrivially normed field of characteristic zero, this pullback induces an
algebra map on finite total-degree Taylor polynomials. It sends each target variable to the
Taylor polynomial of the corresponding component of `g`, minus its value at `x`. The input
and output spaces of `g` are finite powers of the field; analyticity is an explicit local
hypothesis. The resulting map respects composition, augmentations, and truncation.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Topology

namespace analyticAtSubalgebra

variable {𝕜 E F G A : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedRing A] [NormedAlgebra 𝕜 A]

/-- Pull back `A`-valued functions analytic at `g x` along a map `g` analytic at `x`.
The underlying function of the pullback of `f` is `f ∘ g`. -/
def pullback (A : Type*) [NormedRing A] [NormedAlgebra 𝕜 A]
    {g : E → F} {x : E} (hg : AnalyticAt 𝕜 g x) :
    analyticAtSubalgebra 𝕜 F A (g x) →ₐ[𝕜] analyticAtSubalgebra 𝕜 E A x where
  toFun f := ⟨f.val ∘ g, f.property.comp hg⟩
  map_one' := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  commutes' _ := Subtype.ext rfl

/-- The value of the pullback of `f` at `z` is `f (g z)`. -/
@[simp]
lemma pullback_apply {g : E → F} {x : E} (hg : AnalyticAt 𝕜 g x)
    (f : analyticAtSubalgebra 𝕜 F A (g x)) (z : E) : (pullback A hg f).val z = f.val (g z) :=
  rfl

/-- Pullback by an analytic composite is the composite of the two pullbacks in reverse order. -/
lemma pullback_comp {g : E → F} {h : F → G} {x : E} (hg : AnalyticAt 𝕜 g x)
    (hh : AnalyticAt 𝕜 h (g x)) :
    pullback A (hh.comp hg) = (pullback A hg).comp (pullback A hh) :=
  AlgHom.ext fun _ ↦ Subtype.ext rfl

variable {σ : Type*} [Fintype σ]

/-- The coordinate function `fun y ↦ y i` as a member of the subalgebra of scalar functions
analytic at `x : σ → 𝕜`. -/
def coordinate (x : σ → 𝕜) (i : σ) : analyticAtSubalgebra 𝕜 (σ → 𝕜) 𝕜 x :=
  ⟨fun y ↦ y i, (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : σ ↦ 𝕜) i).analyticAt x⟩

end analyticAtSubalgebra

namespace MvPolynomial.TruncatedTotalDegree

open analyticAtSubalgebra (coordinate pullback)

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]
variable {σ τ υ : Type*} [Fintype σ] [Fintype τ] [Fintype υ]

/-- Every truncated polynomial is the Taylor class of a polynomial in the centered coordinate
functions `fun y ↦ y i - x i`. -/
lemma taylor_surjective (x : σ → 𝕜) (k : ℕ) : Function.Surjective (taylor x k) := by
  let c : σ → analyticAtSubalgebra 𝕜 (σ → 𝕜) 𝕜 x :=
    fun i ↦ coordinate x i - algebraMap 𝕜 _ (x i)
  have h : (taylor x k).comp (aeval c) = mk k := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X, mk_X]
    change taylor x k (coordinate x i - algebraMap 𝕜 _ (x i)) = _
    rw [map_sub, show taylor x k (coordinate x i) = _ from taylor_coord i,
      AlgHom.commutes, add_sub_cancel_left]
  intro p
  obtain ⟨q, rfl⟩ := mk_surjective (k := k) p
  exact ⟨aeval c q, DFunLike.congr_fun h q⟩

/-- For a scalar function analytic at `x`, vanishing of a homogeneous Taylor polynomial of
order `m` implies vanishing of the full symmetric `m`th iterated derivative. -/
lemma iteratedFDeriv_eq_zero_of_mvTaylorTerm {f : (σ → 𝕜) → 𝕜} {x : σ → 𝕜} {m : ℕ}
    (hf : AnalyticAt 𝕜 f x) (h : mvTaylorTerm m f x = 0) : iteratedFDeriv 𝕜 m f x = 0 := by
  let L := iteratedFDeriv 𝕜 m f x
  have hdiag : (fun z : σ → 𝕜 ↦ L (fun _ ↦ z)) = 0 := by
    funext z
    have hz := congrArg (eval z) h
    rw [eval_mvTaylorTerm, map_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr m.factorial_ne_zero))
  apply ContinuousMultilinearMap.ext
  intro v
  have hsum : (∑ p : Equiv.Perm (Fin m), L (fun i ↦ v (p i))) = 0 := by
    calc
      _ = iteratedFDeriv 𝕜 m (fun z ↦ L (fun _ ↦ z)) 0 v :=
        (L.iteratedFDeriv_comp_diagonal 0 v).symm
      _ = 0 := by rw [hdiag]; simp
  have hsym (p : Equiv.Perm (Fin m)) : L (fun i ↦ v (p i)) = L v :=
    hf.contDiffAt.iteratedFDeriv_comp_perm v p
  simp_rw [hsym] at hsum
  simpa using hsum

/-- A Taylor class is zero exactly when every iterated derivative up to the truncation order
is zero, including degree zero. -/
lemma taylor_eq_zero_iff_iteratedFDeriv {x : σ → 𝕜} {k : ℕ}
    (f : analyticAtSubalgebra 𝕜 (σ → 𝕜) 𝕜 x) :
    taylor x k f = 0 ↔ ∀ m ≤ k, iteratedFDeriv 𝕜 m f.val x = 0 := by
  constructor
  · intro hf m hm
    apply iteratedFDeriv_eq_zero_of_mvTaylorTerm f.property
    have htr : mk k (MvPowerSeries.truncTotal (k + 1) (mvTaylorSeries f.val x)) = 0 := hf
    apply MvPolynomial.ext
    intro d
    rw [AddMonoidAlgebra.coeff_zero]
    by_cases hd : d.degree = m
    · have hle : d.degree ≤ k := hd.symm ▸ hm
      have hz := (mk_eq_zero_iff _).mp htr d hle
      rw [MvPowerSeries.coeff_truncTotal _ (Nat.lt_succ_of_le hle), coeff_mvTaylorSeries, hd] at hz
      exact hz
    · exact (isHomogeneous_mvTaylorTerm m f.val x).coeff_eq_zero hd
  · intro h
    rw [taylor_apply]
    have hp : (∑ m ∈ Finset.range (k + 1), mvTaylorTerm m f.val x) = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      rw [mvTaylorTerm, h m (Nat.le_of_lt_succ (Finset.mem_range.mp hm))]
      simp [MultilinearMap.diagonalMvPolynomial]
    rw [hp, map_zero]

variable {g : (σ → 𝕜) → (τ → 𝕜)} {x : σ → 𝕜} (hg : AnalyticAt 𝕜 g x)

/-- Pullback along `g` carries the kernel of the Taylor map at `g x` into the kernel of the Taylor
map at `x` in the same order. This uses the finite-order multilinear chain rule. -/
lemma taylor_pullback_eq_zero {k : ℕ} (f : analyticAtSubalgebra 𝕜 (τ → 𝕜) 𝕜 (g x))
    (h : taylor (g x) k f = 0) : taylor x k (pullback 𝕜 hg f) = 0 := by
  have hf := (taylor_eq_zero_iff_iteratedFDeriv f).mp h
  apply (taylor_eq_zero_iff_iteratedFDeriv _).mpr
  intro n hn
  change iteratedFDeriv 𝕜 n (f.val ∘ g) x = 0
  rw [iteratedFDeriv_comp (n := ⊤) f.property.contDiffAt hg.contDiffAt le_top]
  unfold FormalMultilinearSeries.taylorComp
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  apply ContinuousMultilinearMap.ext
  intro v
  rw [FormalMultilinearSeries.compAlongOrderedFinpartition_apply]
  have hc : ftaylorSeries 𝕜 f.val (g x) c.length = 0 := hf c.length (c.length_le.trans hn)
  rw [hc, zero_apply, zero_apply]

/-- Substitution by a map `g` analytic at `x` on order-`k` Taylor classes. On the Taylor class
of a function `f` analytic at `g x`, this gives the Taylor class of `f ∘ g` at `x`. -/
def analyticSubstitution (k : ℕ) :
    TruncatedTotalDegree τ 𝕜 k →ₐ[𝕜] TruncatedTotalDegree σ 𝕜 k :=
  AlgHom.liftOfSurjective (taylor (g x) k) (taylor_surjective (g x) k)
    ((taylor x k).comp (pullback 𝕜 hg)) fun f hf ↦ by
      exact taylor_pullback_eq_zero hg f hf

/-- The substitution map makes the square of Taylor maps and analytic pullback commute. -/
lemma analyticSubstitution_comp_taylor (k : ℕ) :
    (analyticSubstitution hg k).comp (taylor (g x) k) = (taylor x k).comp (pullback 𝕜 hg) :=
  AlgHom.liftOfSurjective_comp _ _ _ _

/-- Applying substitution to the Taylor class of `f` gives the Taylor class of `f ∘ g`. -/
@[simp]
lemma analyticSubstitution_taylor (k : ℕ) (f : analyticAtSubalgebra 𝕜 (τ → 𝕜) 𝕜 (g x)) :
    analyticSubstitution hg k (taylor (g x) k f) = taylor x k (pullback 𝕜 hg f) :=
  DFunLike.congr_fun (analyticSubstitution_comp_taylor hg k) f

/-- The target variable `X i` is carried to the finite Taylor class of `g`'s `i`th component
at `x`, minus its constant value at `x`. -/
lemma analyticSubstitution_X (k : ℕ) (i : τ) :
    analyticSubstitution hg k (X i) = taylor x k (pullback 𝕜 hg (coordinate (g x) i)) -
      algebraMap 𝕜 _ (g x i) := by
  have h := analyticSubstitution_taylor hg k (coordinate (g x) i)
  rw [show taylor (g x) k (coordinate (g x) i) = _ from taylor_coord i,
    map_add, AlgHom.commutes] at h
  rw [← h, add_sub_cancel_left]

/-- On a polynomial representative, analytic substitution is ordinary polynomial evaluation
at the Taylor classes of the centered components of `g`. -/
lemma analyticSubstitution_mk (k : ℕ) (p : MvPolynomial τ 𝕜) :
    analyticSubstitution hg k (mk k p) = aeval (fun i ↦
      taylor x k (pullback 𝕜 hg (coordinate (g x) i)) - algebraMap 𝕜 _ (g x i)) p := by
  have h : (analyticSubstitution hg k).comp (mk k) = aeval (fun i ↦
      taylor x k (pullback 𝕜 hg (coordinate (g x) i)) - algebraMap 𝕜 _ (g x i)) :=
    MvPolynomial.algHom_ext fun i ↦ by rw [AlgHom.comp_apply, mk_X, aeval_X, analyticSubstitution_X]
  exact DFunLike.congr_fun h p

/-- Analytic substitution preserves the augmentations, which evaluate the finite Taylor
classes at zero displacement. -/
lemma augmentation_comp_analyticSubstitution (k : ℕ) :
    augmentation.comp (analyticSubstitution hg k) = augmentation := by
  apply AlgHom.ext
  intro p
  obtain ⟨f, rfl⟩ := taylor_surjective (g x) k p
  rw [AlgHom.comp_apply, analyticSubstitution_taylor, augmentation_taylor, augmentation_taylor]
  rfl

/-- Analytic substitution commutes with lowering the total-degree cutoff. -/
lemma truncate_comp_analyticSubstitution {k l : ℕ} (h : k ≤ l) :
    (truncate h).comp (analyticSubstitution hg l) =
      (analyticSubstitution hg k).comp (truncate h) := by
  apply AlgHom.ext
  intro p
  obtain ⟨f, rfl⟩ := taylor_surjective (g x) l p
  simp only [AlgHom.comp_apply, analyticSubstitution_taylor]
  rw [← AlgHom.comp_apply (truncate h) (taylor x l), truncate_comp_taylor,
    ← AlgHom.comp_apply (truncate h) (taylor (g x) l), truncate_comp_taylor,
    analyticSubstitution_taylor]

/-- Substituting a composite of maps analytic at the indicated points is the composite of the
two substitutions in reverse order. -/
lemma analyticSubstitution_comp {h : (τ → 𝕜) → (υ → 𝕜)} (hh : AnalyticAt 𝕜 h (g x)) (k : ℕ) :
    analyticSubstitution (hh.comp hg) k = (analyticSubstitution hg k).comp
      (analyticSubstitution hh k) := by
  apply AlgHom.ext
  intro p
  obtain ⟨f, rfl⟩ := taylor_surjective (h (g x)) k p
  rw [AlgHom.comp_apply, analyticSubstitution_taylor hh, analyticSubstitution_taylor hg]
  exact analyticSubstitution_taylor (hh.comp hg) k f

/-- Two maps agreeing near `x` induce the same finite substitution at `x`. -/
lemma analyticSubstitution_congr {g' : (σ → 𝕜) → (τ → 𝕜)} (hg' : AnalyticAt 𝕜 g' x)
    (h : g =ᶠ[𝓝 x] g') (k : ℕ) : analyticSubstitution hg k = analyticSubstitution hg' k := by
  apply algHom_ext
  intro i
  rw [analyticSubstitution_X, analyticSubstitution_X, congrFun h.eq_of_nhds i]
  congr 1
  apply taylor_congr
  exact h.mono fun y hy ↦ congrFun hy i

/-- Substitution by the identity map on a finite coordinate space is the identity on Taylor
classes at each point. -/
@[simp]
lemma analyticSubstitution_id (x : σ → 𝕜) (hg : AnalyticAt 𝕜 (id : (σ → 𝕜) → (σ → 𝕜)) x)
    (k : ℕ) : analyticSubstitution hg k = AlgHom.id 𝕜 _ := by
  apply AlgHom.ext
  intro p
  obtain ⟨f, rfl⟩ := taylor_surjective x k p
  calc
    _ = taylor x k (pullback 𝕜 hg f) := analyticSubstitution_taylor (g := id) hg k f
    _ = _ := rfl

end MvPolynomial.TruncatedTotalDegree

namespace AlgHom

open analyticAtSubalgebra (coordinate pullback)
open MvPolynomial.TruncatedTotalDegree

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]
variable {σ τ : Type*} [Fintype σ] [Fintype τ]
variable {A : Type*} [CommRing A] [Algebra 𝕜 A] (ε : A →ₐ[𝕜] 𝕜)
variable {k : ℕ} (hε : RingHom.ker ε ^ (k + 1) = ⊥) (w : σ → A)
variable {g : (σ → 𝕜) → (τ → 𝕜)} (hg : AnalyticAt 𝕜 g (fun i ↦ ε (w i)))

/-- Push forward a tuple of coordinates in an augmented algebra by evaluating the components
of `g` in the order-`k` Taylor calculus at `w`. The map `g` must be analytic at the scalar body
`fun i ↦ ε (w i)`, and the augmentation ideal must have vanishing `(k+1)`st power. -/
def analyticTaylorPushforward : τ → A :=
  fun i ↦ ε.analyticTaylorEval hε w (pullback 𝕜 hg (coordinate (g (fun j ↦ ε (w j))) i))

/-- The scalar body of the Taylor-pushed tuple is `g` applied to the scalar body of `w`. -/
@[simp]
lemma augmentation_analyticTaylorPushforward (i : τ) :
    ε (ε.analyticTaylorPushforward hε w hg i) = g (fun j ↦ ε (w j)) i :=
  ε.apply_analyticTaylorEval hε w _

/-- Evaluation after pulling `f` back by `g` is evaluation of `f` at the Taylor-pushed tuple.
The basepoint of the latter evaluation is the scalar body of the pushed tuple. -/
lemma analyticTaylorEval_pullback
    (f : analyticAtSubalgebra 𝕜 (τ → 𝕜) 𝕜 (g (fun i ↦ ε (w i)))) :
    ε.analyticTaylorEval hε (ε.analyticTaylorPushforward hε w hg)
      ⟨f.val, by simpa only [augmentation_analyticTaylorPushforward] using f.property⟩ =
      ε.analyticTaylorEval hε w (pullback 𝕜 hg f) := by
  let x := fun i ↦ ε (w i)
  let v := ε.analyticTaylorPushforward hε w hg
  have hv : (fun j ↦ ε (v j)) = g x := funext (ε.augmentation_analyticTaylorPushforward hε w hg)
  let sourceLift := lift (R := 𝕜) (k := k) (fun i ↦ w i - algebraMap 𝕜 A (ε (w i)))
    (ε.span_range_sub_algebraMap_pow_succ hε w)
  let targetLift := lift (R := 𝕜) (k := k) (fun j ↦ v j - algebraMap 𝕜 A (ε (v j)))
    (ε.span_range_sub_algebraMap_pow_succ hε v)
  have hLift : sourceLift.comp (analyticSubstitution hg k) = targetLift := by
    apply algHom_ext
    intro j
    rw [AlgHom.comp_apply, analyticSubstitution_X, map_sub, AlgHom.commutes]
    change v j - algebraMap 𝕜 A (g x j) = targetLift (X j)
    rw [show targetLift (X j) = v j - algebraMap 𝕜 A (ε (v j)) from lift_X j,
      congrFun hv j]
  have hf : AnalyticAt 𝕜 f.val (fun j ↦ ε (v j)) := hv.symm ▸ f.property
  have htaylor : taylor (fun j ↦ ε (v j)) k ⟨f.val, hf⟩ = taylor (g x) k f := by
    rw [taylor_apply, taylor_apply]
    change MvPolynomial.TruncatedTotalDegree.mk k
      (∑ m ∈ Finset.range (k + 1), mvTaylorTerm m f.val (fun j ↦ ε (v j))) = _
    rw [hv]
  change targetLift (taylor (fun j ↦ ε (v j)) k ⟨f.val, hf⟩) =
    sourceLift (taylor x k (pullback 𝕜 hg f))
  rw [htaylor, ← hLift, AlgHom.comp_apply, analyticSubstitution_taylor]

/-- Taylor pushforward is natural in an augmentation-preserving algebra map `φ`, even when
the two augmented coefficient algebras are evaluated with different valid degree bounds. -/
lemma map_analyticTaylorPushforward {B : Type*} [CommRing B] [Algebra 𝕜 B]
    (ε' : B →ₐ[𝕜] 𝕜) {l : ℕ} (hε' : RingHom.ker ε' ^ (l + 1) = ⊥) (φ : A →ₐ[𝕜] B)
    (hφ : ∀ a, ε' (φ a) = ε a) (j : τ) :
    φ (ε.analyticTaylorPushforward hε w hg j) =
      ε'.analyticTaylorPushforward (g := g) hε' (fun i ↦ φ (w i))
        (by simpa only [hφ] using hg) j :=
  ε.map_analyticTaylorEval hε w ε' hε' φ hφ
    (pullback 𝕜 hg (coordinate (g (fun i ↦ ε (w i))) j))

end AlgHom

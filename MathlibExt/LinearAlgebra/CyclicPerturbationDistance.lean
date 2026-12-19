/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import MathlibExt.LinearAlgebra.InvariantFactorDecomposition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The rank distance from an endomorphism to cyclicity

A cyclic operator needs just one polynomial-module generator. A perturbation of rank `k` can
supply at most `k` additional generators, while reduction modulo a common irreducible divisor
shows that each invariant factor requires a generator. Conversely, joining successive cyclic
blocks at their terminal basis vectors costs one rank per join and preserves the characteristic
polynomial.
-/

open Polynomial

/-- A cyclic endomorphism at rank distance `r` from `T` gives `r + 1` generators
for the polynomial module defined by `T`. -/
private theorem exists_generators_aeval'_of_cyclic_perturbation
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (S T : Module.End K V)
    (hS : ∃ v : V, ∀ x : V, ∃ p : K[X], aeval S p v = x) :
    ∃ w : Fin (Module.finrank K (LinearMap.range (S - T)) + 1) → Module.AEval' T,
      Submodule.span K[X] (Set.range w) = ⊤ := by
  classical
  obtain ⟨v, hv⟩ := hS
  let D := LinearMap.range (S - T)
  let b := Module.finBasis K D
  let w : Fin (Module.finrank K D + 1) → Module.AEval' T :=
    Fin.cons (Module.AEval'.of T v) (fun i ↦ Module.AEval'.of T (b i : V))
  refine ⟨w, ?_⟩
  let P := Submodule.span K[X] (Set.range w)
  let U := (P.restrictScalars K).comap (Module.AEval'.of T).toLinearMap
  have hw (i) : w i ∈ P := Submodule.subset_span ⟨i, rfl⟩
  have hvU : v ∈ U := by simpa [w, U] using hw 0
  have hb : (⊤ : Submodule K D) ≤ U.comap D.subtype := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change Module.AEval'.of T (b i : V) ∈ P
    simpa [w] using hw i.succ
  have hD : D ≤ U := fun x hx ↦ hb (show (⟨x, hx⟩ : D) ∈ ⊤ from trivial)
  have hT : U ≤ U.comap T := by
    intro x hx
    change Module.AEval'.of T (T x) ∈ P
    rw [← Module.AEval'.X_smul_of]
    exact P.smul_mem X hx
  have hS' : U ≤ U.comap S := by
    intro x hx
    have hd : (S - T) x ∈ U := hD ⟨x, rfl⟩
    have ht : T x ∈ U := hT hx
    change S x ∈ U
    simpa only [LinearMap.sub_apply, sub_add_cancel] using U.add_mem hd ht
  apply top_unique
  intro y _
  obtain ⟨x, rfl⟩ := (Module.AEval'.of T).surjective y
  change x ∈ U
  obtain ⟨p, rfl⟩ := hv x
  exact aeval_apply_smul_mem_of_le_comap hvU p S hS'

open Polynomial

namespace MathlibExt.LinearAlgebra.InvariantFactors

/-- A product of `r + 1` cyclic polynomial modules with monic positive-degree moduli
in a divisibility chain needs at least `r + 1` generators. -/
private theorem length_le_of_span_cyclicQuotients {K : Type*} [Field K] {r m : ℕ}
    (f : Fin (r + 1) → K[X]) (hmonic : ∀ i, (f i).Monic)
    (hdeg : ∀ i, 0 < (f i).natDegree) (hdvd : ∀ i j, i ≤ j → f i ∣ f j)
    (w : Fin m → ∀ i, K[X] ⧸ Ideal.span ({f i} : Set K[X]))
    (hw : Submodule.span K[X] (Set.range w) = ⊤) : r + 1 ≤ m := by
  classical
  have hnu : ¬ IsUnit (f 0) := fun h => (hdeg 0).ne' (natDegree_eq_zero_of_isUnit h)
  obtain ⟨q, hq, hq₀⟩ := WfDvdMonoid.exists_irreducible_factor hnu (hmonic 0).ne_zero
  have hqi (i : Fin (r + 1)) : q ∣ f i := hq₀.trans (hdvd 0 i (Fin.zero_le i))
  let I := Ideal.span ({q} : Set K[X])
  let E := K[X] ⧸ I
  have : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hq
  let : Field E := Ideal.Quotient.field I
  let red (i : Fin (r + 1)) : (K[X] ⧸ Ideal.span ({f i} : Set K[X])) →ₗ[K[X]] E :=
    Submodule.factor (Ideal.span_singleton_le_span_singleton.mpr (hqi i))
  let ρ := LinearMap.pi fun i => (red i).comp (LinearMap.proj i)
  have hρ : Function.Surjective ρ := by
    intro y
    choose p hp using fun i => Ideal.Quotient.mk_surjective (y i)
    exact ⟨fun i => Ideal.Quotient.mk _ (p i), funext hp⟩
  -- Surjectivity gives a spanning family over the polynomial ring and hence over `E`.
  let s := Set.range (ρ ∘ w)
  have hR : Submodule.span K[X] s = ⊤ := by
    rw [show s = ρ '' Set.range w from Set.range_comp _ _, ← Submodule.map_span, hw,
      Submodule.map_top, LinearMap.range_eq_top.mpr hρ]
  have hE : Submodule.span E s = ⊤ := by
    have h := Submodule.span_le_restrictScalars K[X] E s
    rw [hR] at h
    exact top_unique fun x _ => h (Submodule.mem_top : x ∈ (⊤ : Submodule K[X] _))
  have hcard := finrank_range_le_card (R := E) (ρ ∘ w)
  change Module.finrank E (Submodule.span E s) ≤ Fintype.card (Fin m) at hcard
  rw [hE] at hcard
  simpa only [finrank_top, Module.finrank_pi, Fintype.card_fin] using hcard

end MathlibExt.LinearAlgebra.InvariantFactors

open Polynomial Module

namespace PolynomialQuotient

variable {K : Type*} [Field K]

/-- The polynomial quotient by the principal ideal `(f)`, with its quotient `K`-algebra. -/
private abbrev Q (f : K[X]) := K[X] ⧸ Ideal.span ({f} : Set K[X])

/-- Multiplication by the residue class of `X`, as a `K`-linear endomorphism. -/
private noncomputable def A (f : K[X]) : Module.End K (Q f) :=
  Algebra.lmul K (Q f) (Ideal.Quotient.mk _ X : Q f)

/-- A local instance factory: use `letI := finiteDimensional hf`. -/
private theorem finiteDimensional {f : K[X]} (hf : f ≠ 0) : FiniteDimensional K (Q f) :=
  Module.Finite.of_basis (AdjoinRoot.powerBasis hf).basis

/-- For a monic polynomial the `AdjoinRoot` power basis needs no transport. -/
private noncomputable def powerBasis {f : K[X]} (hf : f.Monic) : PowerBasis K (Q f) :=
  AdjoinRoot.powerBasis' hf

/-- The basis starts at `1` and multiplication by `X` advances it up to the last entry. -/
private theorem exists_shift_basis {f : K[X]} (hf : f.Monic) (hd : 0 < f.natDegree) :
    ∃ n : ℕ, ∃ b : Basis (Fin (n + 1)) K (Q f),
      ∀ j : Fin n, A f (b j.castSucc) = b j.succ := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let pb := powerBasis hf
  have hdim : pb.dim = n + 1 := hn
  refine ⟨n, pb.basis.reindex (finCongr hdim), fun j => ?_⟩
  simp only [Basis.reindex_apply, pb.basis_eq_pow]
  change pb.gen * pb.gen ^ j.val = pb.gen ^ (j.val + 1)
  exact (pow_succ' _ _).symm

/-- Evaluating `p` at the multiplication operator multiplies by the class of `p`. -/
private theorem aeval_A_apply (f p : K[X]) (x : Q f) :
    aeval (A f) p x = Ideal.Quotient.mk _ p * x := by
  rw [A, aeval_algHom_apply]
  exact congrArg (fun y : Q f => y * x) (AdjoinRoot.aeval_eq (f := f) p)

/-- The class of `1` is cyclic, even for `f = 0` or a constant polynomial. -/
private theorem exists_cyclic (f : K[X]) :
    ∃ v : Q f, ∀ x : Q f, ∃ p : K[X], aeval (A f) p v = x := by
  refine ⟨1, fun x => ?_⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨p, (aeval_A_apply f p 1).trans (mul_one _)⟩

end PolynomialQuotient

open Module Polynomial

namespace LinearMap

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {n : ℕ}

/-- The first basis vector generates the fusion as a polynomial module. -/
private theorem aeval_fusion_first_surjective (b : Basis (Fin (n + 1)) K V) (A : End K V)
    (hsucc : ∀ j : Fin n, A (b j.castSucc) = b j.succ) (B : End K W) (v : W)
    (hv : ∀ y : W, ∃ p : K[X], aeval B p v = y) (S : End K (V × W))
    (hS : ∀ x : V × W, S x = (A x.1, B x.2 + b.coord (Fin.last n) x.1 • v)) :
    ∀ x : V × W, ∃ p : K[X], aeval S p (b 0, 0) = x := by
  let U : Submodule K (V × W) := ((applyₗ (R := K) (b 0, (0 : W))).comp
    (aeval S).toLinearMap).range
  have stable {x : V × W} (hx : x ∈ U) : S x ∈ U := by
    obtain ⟨p, hp⟩ := hx
    change aeval S p (b 0, 0) = x at hp
    refine ⟨X * p, ?_⟩
    change aeval S (X * p) (b 0, 0) = S x
    rw [map_mul, aeval_X, mul_apply_eq_comp, hp]
  have basis_mem (i : Fin (n + 1)) : (b i, (0 : W)) ∈ U := by
    induction i using Fin.induction with
    | zero =>
      refine ⟨1, ?_⟩
      change aeval S 1 (b 0, 0) = _
      rw [map_one, one_apply_eq_self]
    | succ j ih =>
      simpa [hS, hsucc, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply,
        Fin.castSucc_ne_last] using stable ih
  have left_mem (x : V) : (x, (0 : W)) ∈ U := by
    have h : Submodule.span K (Set.range b) ≤ U.comap (inl K V W) :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact basis_mem i)
    exact h (b.mem_span x)
  have coupled : (A (b (Fin.last n)), v) ∈ U := by
    simpa [hS, Basis.coord_apply, Basis.repr_self] using stable (basis_mem (Fin.last n))
  let T := U.comap (inr K V W)
  have v_mem : v ∈ T := by
    change ((0 : V), v) ∈ U
    simpa [Prod.mk_sub_mk] using U.sub_mem coupled (left_mem (A (b (Fin.last n))))
  have B_stable : T ≤ T.comap B := by
    intro y hy
    change ((0 : V), B y) ∈ U
    change ((0 : V), y) ∈ U at hy
    simpa [hS] using stable hy
  rintro ⟨x, y⟩
  obtain ⟨p, rfl⟩ := hv y
  have right_mem : ((0 : V), aeval B p v) ∈ U :=
    aeval_apply_smul_mem_of_le_comap v_mem p B B_stable
  have both := U.add_mem (left_mem x) right_mem
  change (x, aeval B p v) ∈ U
  simpa [Prod.mk_add_mk] using both

/-- The rank-one fusion of the two blocks is cyclic. -/
private theorem exists_cyclicVector_fusion (b : Basis (Fin (n + 1)) K V) (A : End K V)
    (hsucc : ∀ j : Fin n, A (b j.castSucc) = b j.succ) (B : End K W) (v : W)
    (hv : ∀ y : W, ∃ p : K[X], aeval B p v = y) (S : End K (V × W))
    (hS : ∀ x : V × W, S x = (A x.1, B x.2 + b.coord (Fin.last n) x.1 • v)) :
    ∃ u : V × W, ∀ x : V × W, ∃ p : K[X], aeval S p u = x :=
  ⟨(b 0, 0), aeval_fusion_first_surjective b A hsucc B v hv S hS⟩

end LinearMap

open Module

namespace LinearMap

/-- A rank-one lower block preserves the product characteristic polynomial and costs at most
one extra dimension in the range of the difference from a block diagonal map. -/
private theorem charpoly_and_finrank_range_sub_prodMap_of_rankOne_lower
    {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (A : End K V) (B C : End K W) (φ : V →ₗ[K] K) (v : W) (S : End K (V × W))
    (hS : ∀ x, S x = (A x.1, B x.2 + φ x.1 • v)) :
    S.charpoly = A.charpoly * B.charpoly ∧
      finrank K (range (S - A.prodMap C)) ≤ finrank K (range (B - C)) + 1 := by
  classical
  constructor
  · let b := Module.Free.chooseBasis K V
    let c := Module.Free.chooseBasis K W
    have hM : toMatrix (b.prod c) (b.prod c) S =
        Matrix.fromBlocks (toMatrix b b A) 0 (Matrix.of fun i j ↦ c.repr (φ (b j) • v) i)
          (toMatrix c c B) := by
      ext (i | i) (j | j) <;> simp [Matrix.fromBlocks, toMatrix_apply, hS]
    rw [← charpoly_toMatrix S (b.prod c), hM, Matrix.charpoly_fromBlocks_zero₁₂,
      charpoly_toMatrix, charpoly_toMatrix]
  · let D := range (B - C)
    let F : D × K →ₗ[K] V × W :=
      (inr K V W).comp (D.subtype.coprod (toSpanSingleton K W v))
    have hle : range (S - A.prodMap C) ≤ range F := by
      rintro _ ⟨x, rfl⟩
      refine ⟨(⟨(B - C) x.2, ⟨x.2, rfl⟩⟩, φ x.1), ?_⟩
      change (0, (B x.2 - C x.2) + φ x.1 • v) = S x - (A x.1, C x.2)
      rw [hS]
      simp [sub_add_eq_add_sub]
    exact (Submodule.finrank_mono hle).trans (by simpa [D, finrank_prod] using F.finrank_range_le)

end LinearMap


open Module Polynomial LinearMap
namespace Module.End
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

private abbrev CyclicOp (S : End K V) := ∃ v : V, ∀ x : V, ∃ p : K[X], aeval S p v = x

private def Approx [FiniteDimensional K V] (T : End K V) (r : ℕ) :=
  ∃ S, CyclicOp S ∧ S.charpoly = T.charpoly ∧ finrank K (range (S - T)) ≤ r

private theorem pullApprox [FiniteDimensional K V] [FiniteDimensional K W] (e : V ≃ₗ[K] W)
    {T : End K V} {U : End K W} {r : ℕ} (h : ∀ x, e (T x) = U (e x))
    (ha : Approx U r) : Approx T r := by
  obtain ⟨B, ⟨v, hv⟩, hc, hd⟩ := ha
  let g := e.symm.conjAlgEquiv K
  have hg : g U = T := LinearMap.ext fun x => by
    change e.symm (U (e x)) = T x
    rw [← h, e.symm_apply_apply]
  refine ⟨g B, ⟨e.symm v, fun x => ?_⟩, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hv (e x)
    refine ⟨p, ?_⟩
    rw [aeval_algHom_apply]
    change e.symm ((aeval B p) (e (e.symm v))) = x
    rw [e.apply_symm_apply, hp, e.symm_apply_apply]
  · rw [← hg]
    exact (e.symm.charpoly_conj B).trans (hc.trans (e.symm.charpoly_conj U).symm)
  · rw [← hg, ← map_sub]
    change finrank K (range ((e.symm.toLinearMap ∘ₗ (B - U)) ∘ₗ e.toLinearMap)) ≤ r
    rw [LinearEquiv.range_comp, LinearMap.range_comp, LinearEquiv.finrank_map_eq]
    exact hd

private def splitHead {n : ℕ} (P : Fin (n + 1) → Type*) [∀ i, AddCommGroup (P i)]
    [∀ i, Module K (P i)] : ((i : Fin (n + 1)) → P i) ≃ₗ[K] P 0 × ((j : Fin n) → P j.succ) where
  toFun x := (x 0, fun j => x j.succ)
  invFun y := Fin.cons y.1 y.2
  left_inv x := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem approx_pi (r : ℕ) (P : Fin (r + 1) → Type*) [∀ i, AddCommGroup (P i)]
    [∀ i, Module K (P i)] [∀ i, FiniteDimensional K (P i)] (A : ∀ i, End K (P i))
    (ha : ∀ i, CyclicOp (A i)) (hb : ∀ i, ∃ n : ℕ, ∃ b : Basis (Fin (n + 1)) K (P i),
      ∀ j : Fin n, A i (b j.castSucc) = b j.succ) : Approx (piMap A) r := by
  induction r with
  | zero =>
    let _ : Unique (Fin (0 + 1)) := Fin.instUnique
    let e := LinearEquiv.piUnique K P
    exact pullApprox e (T := piMap A) (U := A default) (r := 0) (fun _ => rfl)
      ⟨A default, ha _, rfl, by rw [sub_self, range_zero, finrank_bot]⟩
  | succ r ih =>
    let H := P 0
    let W := (j : Fin (r + 1)) → P j.succ
    let C : End K W := piMap fun j => A j.succ
    obtain ⟨B, ⟨v, hv⟩, hc, hd⟩ := ih (fun j => P j.succ) (fun j => A j.succ)
      (fun j => ha j.succ) (fun j => hb j.succ)
    obtain ⟨n, b, hshift⟩ := hb 0
    let g := (b.coord (Fin.last n)) ∘ₗ (fst K H W)
    let S : End K (H × W) := ((A 0) ∘ₗ (fst K H W)).prod ((B ∘ₗ (snd K H W)) + g.smulRight v)
    have hS (x : H × W) : S x = (A 0 x.1, B x.2 + b.coord (Fin.last n) x.1 • v) := rfl
    have hcyc := exists_cyclicVector_fusion b (A 0) hshift B v hv S hS
    obtain ⟨hχ, hr⟩ := charpoly_and_finrank_range_sub_prodMap_of_rankOne_lower (A 0) B C
      (b.coord (Fin.last n)) v S hS
    apply pullApprox (splitHead P) (U := (A 0).prodMap C) (fun _ => rfl)
    exact ⟨S, hcyc, hχ.trans (by rw [charpoly_prodMap, hc]), hr.trans (Nat.add_le_add_right hd 1)⟩
end Module.End

namespace MathlibExt.LinearAlgebra.InvariantFactors

/-- The polynomial module of an endomorphism of a nonzero finite-dimensional vector space
is a nonempty product of cyclic modules with positive-degree monic invariant factors. -/
private theorem exists_invariantFactorPresentation {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Nontrivial V] (T : Module.End K V) :
    ∃ (r : ℕ) (f : Fin (r + 1) → K[X]),
      (∀ i, (f i).Monic) ∧ (∀ i, 0 < (f i).natDegree) ∧
      (∀ i j, i ≤ j → f i ∣ f j) ∧
      Nonempty (Module.AEval' T ≃ₗ[K[X]] (∀ i, K[X] ⧸ Ideal.span ({f i} : Set K[X]))) := by
  classical
  obtain ⟨n, k, a, ha, hu, hd, ⟨e⟩⟩ :=
    exists_invariantFactorDecomposition (R := K[X]) (Module.AEval' T)
  -- The minimal polynomial kills every vector, but cannot kill 1 in a free coordinate.
  have hkill (x : Module.AEval' T) : minpoly K T • x = 0 := by
    apply (Module.AEval'.of T).symm.injective
    simp [Module.AEval'.of, minpoly.aeval]
  have hn : n = 0 := by
    by_contra hn
    let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    obtain ⟨x, hx⟩ := e.surjective (fun _ => 1, 0)
    have h := congrArg (fun y => (e y).1 i) (hkill x)
    apply minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := K) T)
    simpa [map_smul, hx] using h
  subst n
  let e' := e.trans LinearEquiv.uniqueProd
  cases k with
  | zero =>
    obtain ⟨v, w, hvw⟩ := exists_pair_ne V
    exact (hvw ((Module.AEval'.of T).injective (e'.injective (Subsingleton.elim _ _)))).elim
  | succ r =>
    let f (i : Fin (r + 1)) := normalize (a i)
    have hm (i) : (f i).Monic := Polynomial.monic_normalize (ha i)
    have hassoc (i) : Associated (f i) (a i) := normalize_associated _
    refine ⟨r, f, hm, fun i => (hm i).natDegree_pos_of_not_isUnit ?_, ?_, ⟨?_⟩⟩
    · exact fun h => hu i ((hassoc i).isUnit_iff.mp h)
    · intro i j hij
      exact (hassoc i).dvd.trans ((hd i j hij).trans (hassoc j).symm.dvd)
    · exact e'.trans (LinearEquiv.piCongrRight fun i => Submodule.quotEquivOfEq _ _
        (Ideal.span_singleton_eq_span_singleton.mpr (hassoc i).symm))

end MathlibExt.LinearAlgebra.InvariantFactors

open MathlibExt.LinearAlgebra.InvariantFactors
namespace Module.End
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **Sharp rank distance to cyclic operators for a given invariant-factor presentation.**
Let $T$ be an endomorphism of a finite-dimensional vector space over any field. Suppose its
polynomial module has $r+1$ positive-degree monic invariant factors in divisibility order.
Every cyclic endomorphism $S$ satisfies $\operatorname{rank}(S-T)\ge r$. Some cyclic $S$
satisfies $\operatorname{rank}(S-T)=r$ and has the same characteristic polynomial as $T$.
Cyclic means that the polynomial multiples of a single vector exhaust the space.

Source: L. Glebsky and L. M. Rivera, *On low rank perturbations of complex matrices and some
discrete metric spaces*, Electron. J. Linear Algebra 18 (2009), 302–316, Theorem 2.3, pp. 304–305
([DOI](https://doi.org/10.13001/1081-3810.1315),
[publisher PDF](https://journals.uwyo.edu/index.php/ela/article/download/631/631#page=3)),
state the rank-one invariant-factor interlacing theorem over any field, attributing it to
Thompson. The sharp distance and attainment with fixed characteristic polynomial are derived
here by a direct polynomial-module argument. -/
public theorem cyclic_perturbation_rank_of_invariantFactors (T : End K V) {r : ℕ}
    (f : Fin (r + 1) → K[X]) (hm : ∀ i, (f i).Monic) (hd : ∀ i, 0 < (f i).natDegree)
    (hc : ∀ i j, i ≤ j → f i ∣ f j)
    (E : AEval' T ≃ₗ[K[X]] (∀ i, K[X] ⧸ Ideal.span ({f i} : Set K[X]))) :
    (∀ S : End K V, (∃ v : V, ∀ x : V, ∃ p : K[X], aeval S p v = x) →
      r ≤ finrank K (range (S - T))) ∧
      ∃ S : End K V, (∃ v : V, ∀ x : V, ∃ p : K[X], aeval S p v = x) ∧
        S.charpoly = T.charpoly ∧ finrank K (range (S - T)) = r := by
  have lower (S : End K V) (hS : CyclicOp S) : r ≤ finrank K (range (S - T)) := by
    obtain ⟨w, hw⟩ := exists_generators_aeval'_of_cyclic_perturbation S T hS
    apply Nat.succ_le_succ_iff.mp
    apply length_le_of_span_cyclicQuotients f hm hd hc (E ∘ w)
    rw [Set.range_comp]
    change Submodule.span K[X] (E.toLinearMap '' Set.range w) = ⊤
    rw [← Submodule.map_span, hw, Submodule.map_top, E.range]
  refine ⟨lower, ?_⟩
  let P i := PolynomialQuotient.Q (f i)
  let _ (i) : FiniteDimensional K (P i) := PolynomialQuotient.finiteDimensional (hm i).ne_zero
  let A (i) := PolynomialQuotient.A (f i)
  have hA : Approx (piMap A) r := approx_pi r P A (fun i => PolynomialQuotient.exists_cyclic _)
    (fun i => PolynomialQuotient.exists_shift_basis (hm i) (hd i))
  let e := (AEval'.of T).trans (E.restrictScalars K)
  have hcomm (x : V) : e (T x) = piMap A (e x) := by
    change E ((AEval'.of T) (T x)) = _
    rw [← AEval'.X_smul_of, map_smul]
    rfl
  obtain ⟨S, hS, hχ, hr⟩ := pullApprox e hcomm hA
  exact ⟨S, hS, hχ, le_antisymm hr (lower S hS)⟩

/-- **Minimum rank of a cyclic perturbation on a nonzero finite-dimensional space.**
Every endomorphism $T$ of a nonzero finite-dimensional vector space over a field has a
presentation with $r+1$ nonconstant monic invariant factors, and $r$ is the least rank of
$S-T$ among all cyclic endomorphisms $S$. Some cyclic $S$ attaining this minimum has the same
characteristic polynomial as $T$. The operator $T$ need not be invertible, and its
characteristic polynomial need not split.

Source: L. Glebsky and L. M. Rivera, *On low rank perturbations of complex matrices and some
discrete metric spaces*, Electron. J. Linear Algebra 18 (2009), 302–316, Theorem 2.3, pp. 304–305
([DOI](https://doi.org/10.13001/1081-3810.1315),
[publisher PDF](https://journals.uwyo.edu/index.php/ela/article/download/631/631#page=3)),
for the all-field rank-one interlacing criterion attributed there to Thompson. The minimum
and the same-characteristic-polynomial minimizer are derived here. -/
public theorem exists_invariantFactors_isLeast_cyclic_perturbation_rank [Nontrivial V]
    (T : End K V) :
    ∃ (r : ℕ) (f : Fin (r + 1) → K[X]), (∀ i, (f i).Monic) ∧
      (∀ i, 0 < (f i).natDegree) ∧ (∀ i j, i ≤ j → f i ∣ f j) ∧
      Nonempty (AEval' T ≃ₗ[K[X]] (∀ i, K[X] ⧸ Ideal.span ({f i} : Set K[X]))) ∧
      IsLeast {k : ℕ | ∃ S : End K V, (∃ v : V, ∀ x : V, ∃ p : K[X], aeval S p v = x) ∧
        finrank K (range (S - T)) = k} r ∧
      ∃ S : End K V, (∃ v : V, ∀ x : V, ∃ p : K[X], aeval S p v = x) ∧
        S.charpoly = T.charpoly ∧ finrank K (range (S - T)) = r := by
  obtain ⟨r, f, hm, hd, hc, ⟨e⟩⟩ := exists_invariantFactorPresentation T
  obtain ⟨hl, S, hs, hχ, hr⟩ := cyclic_perturbation_rank_of_invariantFactors T f hm hd hc e
  refine ⟨r, f, hm, hd, hc, ⟨e⟩, ⟨⟨S, hs, hr⟩, ?_⟩, S, hs, hχ, hr⟩
  rintro k ⟨U, hu, rfl⟩
  exact hl U hu

end Module.End

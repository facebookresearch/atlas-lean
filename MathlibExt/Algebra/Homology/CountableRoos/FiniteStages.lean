/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.CountableRoos.Completion
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Actual finite cokernel stages of the countable tail difference

At length `n + 1`, the matrix has first coordinate `ρ (a 0)` and
successive coordinates `a i - ρ (a (i + 1))`. Its cokernel is the actual
quotient by `range (ρ ^ (n + 1))`. A prescribed last coordinate gives an
explicit finite lift exactly when the weighted projection has the required
power value. The native cokernel chart retains the original projection from
the countable tail difference, so the completion projections are maps to
genuine finite short-complex homology objects.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace LinearMap.CountableRoos

variable {k : Type u} [CommRing k]
  {V : Type v} [AddCommGroup V] [Module k V]

abbrev FiniteSequences (V : Type v) (n : ℕ) := Fin (n + 1) → V

def prefix (n : ℕ) : Sequences V →ₗ[k] FiniteSequences V n :=
  LinearMap.pi (fun i => LinearMap.proj i.val)

@[simp]
theorem prefix_apply (n : ℕ) (a : Sequences V) (i : Fin (n + 1)) :
    prefix n a i = a i.val := rfl

theorem prefix_surjective (n : ℕ) : Function.Surjective (prefix (k := k) (V := V) n) := by
  intro a
  refine ⟨fun i => if h : i < n + 1 then a ⟨i, h⟩ else 0, ?_⟩
  funext i
  change (if h : i.val < n + 1 then a ⟨i.val, h⟩ else 0) = a i
  rw [dif_pos i.isLt]

def restrict (n : ℕ) : FiniteSequences V (n + 1) →ₗ[k] FiniteSequences V n :=
  LinearMap.pi (fun i => LinearMap.proj i.castSucc)

@[simp]
theorem restrict_apply (n : ℕ) (a : FiniteSequences V (n + 1)) (i : Fin (n + 1)) :
    restrict n a i = a i.castSucc := rfl

@[simp]
theorem restrict_prefix (n : ℕ) (a : Sequences V) : restrict n (prefix (n + 1) a) = prefix n a :=
  rfl

@[simp]
theorem restrict_snoc (n : ℕ) (a : FiniteSequences V n) (x : V) :
    restrict n (Fin.snoc a x) = a := by
  funext i
  exact Fin.snoc_castSucc

def finiteDifference (ρ : V →ₗ[k] V) (n : ℕ) :
    FiniteSequences V n →ₗ[k] FiniteSequences V n where
  toFun a := Fin.cases (ρ (a 0)) (fun i => a i.castSucc - ρ (a i.succ))
  map_add' a b := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [sub_add_sub_comm]
  map_smul' c a := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [smul_sub]

@[simp]
theorem finiteDifference_apply_zero (ρ : V →ₗ[k] V) (n : ℕ) (a : FiniteSequences V n) :
    finiteDifference ρ n a 0 = ρ (a 0) := rfl

@[simp]
theorem finiteDifference_apply_succ (ρ : V →ₗ[k] V) (n : ℕ)
    (a : FiniteSequences V n) (i : Fin n) :
    finiteDifference ρ n a i.succ = a i.castSucc - ρ (a i.succ) := rfl

theorem finiteDifference_prefix (ρ : V →ₗ[k] V) (n : ℕ) :
    (finiteDifference ρ n).comp (prefix n) = (prefix n).comp (tailDifference ρ) := by
  ext a i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem finiteDifference_restrict (ρ : V →ₗ[k] V) (n : ℕ) :
    (restrict n).comp (finiteDifference ρ (n + 1)) =
      (finiteDifference ρ n).comp (restrict n) := by
  ext a i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · have h : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
    change finiteDifference ρ (n + 1) a j.succ.castSucc =
      a j.castSucc.castSucc - ρ (a j.succ.castSucc)
    rw [h, finiteDifference_apply_succ]

theorem finiteDifference_last (ρ : V →ₗ[k] V) (n : ℕ)
    (a : FiniteSequences V (n + 1)) :
    finiteDifference ρ (n + 1) a (Fin.last (n + 1)) =
      a (Fin.last n).castSucc - ρ (a (Fin.last (n + 1))) := by
  change finiteDifference ρ (n + 1) a (Fin.last n).succ = _
  rw [finiteDifference_apply_succ]

theorem finiteDifference_snoc_last (ρ : V →ₗ[k] V) (n : ℕ)
    (a : FiniteSequences V n) (x : V) :
    finiteDifference ρ (n + 1) (Fin.snoc a x) (Fin.last (n + 1)) =
      a (Fin.last n) - ρ x := by
  rw [finiteDifference_last, Fin.snoc_castSucc, Fin.snoc_last]

def finiteApproximation (ρ : V →ₗ[k] V) : ∀ n : ℕ, FiniteSequences V n →ₗ[k] V
  | 0 => LinearMap.proj 0
  | n + 1 => (finiteApproximation ρ n).comp (restrict n) -
      (ρ ^ (n + 1)).comp (LinearMap.proj (Fin.last (n + 1)))

@[simp]
theorem finiteApproximation_zero (ρ : V →ₗ[k] V) (a : FiniteSequences V 0) :
    finiteApproximation ρ 0 a = a 0 := rfl

theorem finiteApproximation_succ (ρ : V →ₗ[k] V) (n : ℕ)
    (a : FiniteSequences V (n + 1)) :
    finiteApproximation ρ (n + 1) a = finiteApproximation ρ n (restrict n a) -
      (ρ ^ (n + 1)) (a (Fin.last (n + 1))) := rfl

theorem finiteApproximation_prefix (ρ : V →ₗ[k] V) (n : ℕ) (a : Sequences V) :
    finiteApproximation ρ n (prefix n a) = approximation ρ n a := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [finiteApproximation_succ, restrict_prefix, ih, approximation_succ]
      rfl

theorem finiteApproximation_difference (ρ : V →ₗ[k] V) (n : ℕ)
    (a : FiniteSequences V n) :
    finiteApproximation ρ n (finiteDifference ρ n a) = (ρ ^ (n + 1)) (a (Fin.last n)) := by
  obtain ⟨b, rfl⟩ := prefix_surjective n a
  have h := congrArg (fun f => f b) (finiteDifference_prefix ρ n)
  change finiteDifference ρ n (prefix n b) = prefix n (tailDifference ρ b) at h
  rw [h, finiteApproximation_prefix, approximation_tailDifference]
  rfl

/-- The exact finite lifting criterion retains its prescribed original
last coordinate. It is constructive finite linear algebra. -/
theorem finite_difference_lift (ρ : V →ₗ[k] V) (n : ℕ)
    (b : FiniteSequences V n) (x : V)
    (h : finiteApproximation ρ n b = (ρ ^ (n + 1)) x) :
    ∃ a : FiniteSequences V n, finiteDifference ρ n a = b ∧ a (Fin.last n) = x := by
  induction n generalizing b x with
  | zero =>
      refine ⟨fun _ => x, ?_, rfl⟩
      funext i
      have hi : i = 0 := Fin.eq_zero i
      subst i
      simpa only [finiteApproximation_zero, pow_one, finiteDifference_apply_zero] using h.symm
  | succ n ih =>
      let y := b (Fin.last (n + 1)) + ρ x
      have h' : finiteApproximation ρ n (restrict n b) = (ρ ^ (n + 1)) y := by
        rw [finiteApproximation_succ, pow_succ, Module.End.mul_apply] at h
        dsimp [y]
        rw [map_add]
        exact ((sub_eq_iff_eq_add).mp h).trans (add_comm _ _)
      obtain ⟨a, ha, hlast⟩ := ih (restrict n b) y h'
      refine ⟨Fin.snoc a x, ?_, Fin.snoc_last⟩
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [finiteDifference_snoc_last, hlast]
        simp only [y, add_sub_cancel_right]
      · have hR := congrArg (fun f => f (Fin.snoc a x)) (finiteDifference_restrict ρ n)
        change restrict n (finiteDifference ρ (n + 1) (Fin.snoc a x)) =
          finiteDifference ρ n (restrict n (Fin.snoc a x)) at hR
        rw [restrict_snoc, ha] at hR
        exact congrFun hR j

def finiteQuotientProjection (ρ : V →ₗ[k] V) (n : ℕ) :
    FiniteSequences V n →ₗ[k] FiniteQuotient ρ n :=
  (powerRange ρ (n + 1)).mkQ.comp (finiteApproximation ρ n)

theorem finiteQuotientProjection_exact (ρ : V →ₗ[k] V) (n : ℕ) :
    Function.Exact (finiteDifference ρ n) (finiteQuotientProjection ρ n) := by
  intro b
  constructor
  · intro hb
    have hm : finiteApproximation ρ n b ∈ powerRange ρ (n + 1) :=
      Submodule.Quotient.eq_zero_iff_mem.mp hb
    obtain ⟨x, hx⟩ := hm
    obtain ⟨a, ha, _⟩ := finite_difference_lift ρ n b x hx.symm
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    apply Submodule.Quotient.eq_zero_iff_mem.mpr
    change finiteApproximation ρ n (finiteDifference ρ n a) ∈ powerRange ρ (n + 1)
    rw [finiteApproximation_difference]
    exact ⟨a (Fin.last n), rfl⟩

theorem finiteQuotientProjection_prefix (ρ : V →ₗ[k] V) (n : ℕ) (a : Sequences V) :
    finiteQuotientProjection ρ n (prefix n a) =
      (powerRange ρ (n + 1)).mkQ (approximation ρ n a) := by
  change (powerRange ρ (n + 1)).mkQ (finiteApproximation ρ n (prefix n a)) = _
  rw [finiteApproximation_prefix]

theorem finiteQuotientProjection_surjective (ρ : V →ₗ[k] V) (n : ℕ) :
    Function.Surjective (finiteQuotientProjection ρ n) := by
  intro q
  obtain ⟨x, rfl⟩ := (powerRange ρ (n + 1)).mkQ_surjective q
  refine ⟨prefix n (Pi.single 0 x), ?_⟩
  rw [finiteQuotientProjection_prefix]
  have h : approximation ρ n (Pi.single 0 x) = x := by
    simp [approximation, Pi.single_apply]
  rw [h]

end LinearMap.CountableRoos

namespace ModuleCat.CountableRoos

open LinearMap.CountableRoos

variable {k : Type u} [CommRing k]
  {V : Type v} [AddCommGroup V] [Module k V]

def finiteCokernelIso (ρ : V →ₗ[k] V) (n : ℕ) :
    cokernel (ModuleCat.ofHom (finiteDifference ρ n)) ≅ ModuleCat.of k (FiniteQuotient ρ n) :=
  (cokernelIsCokernel (ModuleCat.ofHom (finiteDifference ρ n))).coconePointUniqueUpToIso
    (ModuleCat.isColimitCokernelCofork (ModuleCat.ofHom (finiteDifference ρ n))
      (ModuleCat.ofHom (finiteQuotientProjection ρ n))
      (finiteQuotientProjection_exact ρ n) (finiteQuotientProjection_surjective ρ n))

@[reassoc]
theorem finiteCokernelIso_projection (ρ : V →ₗ[k] V) (n : ℕ) :
    cokernel.π (ModuleCat.ofHom (finiteDifference ρ n)) ≫ (finiteCokernelIso ρ n).hom =
      ModuleCat.ofHom (finiteQuotientProjection ρ n) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ _ WalkingParallelPair.one

def finiteCokernelProjection (ρ : V →ₗ[k] V) (n : ℕ) :
    cokernel (ModuleCat.ofHom (tailDifference ρ)) ⟶
      cokernel (ModuleCat.ofHom (finiteDifference ρ n)) :=
  cokernel.map _ _ (ModuleCat.ofHom (prefix n)) (ModuleCat.ofHom (prefix n))
    (ModuleCat.hom_ext (finiteDifference_prefix ρ n).symm)

/-- The actual finite cokernel chart retains precisely the original
completion projection used in the nonzero obstruction client. -/
@[reassoc]
theorem finiteCokernelProjection_chart (ρ : V →ₗ[k] V) (n : ℕ) :
    finiteCokernelProjection ρ n ≫ (finiteCokernelIso ρ n).hom =
      (tailDifferenceCokernelIso ρ).hom ≫ ModuleCat.ofHom (finiteProjection ρ n) := by
  apply (cancel_epi (cokernel.π (ModuleCat.ofHom (tailDifference ρ)))).1
  simp only [finiteCokernelProjection, Category.assoc, cokernel.map, cokernel.π_desc_assoc,
    finiteCokernelIso_projection, tailDifferenceCokernelIso_projection_assoc]
  ext a
  exact finiteQuotientProjection_prefix ρ n a

def finiteShortComplex (ρ : V →ₗ[k] V) (n : ℕ) : ShortComplex (ModuleCat k) :=
  ShortComplex.mk (ModuleCat.ofHom (finiteDifference ρ n))
    (0 : ModuleCat.of k (FiniteSequences V n) ⟶ 0) (by simp)

def fullShortComplex (ρ : V →ₗ[k] V) : ShortComplex (ModuleCat k) :=
  ShortComplex.mk (ModuleCat.ofHom (tailDifference ρ))
    (0 : ModuleCat.of k (Sequences V) ⟶ 0) (by simp)

/-- The finite objects are actual native short-complex homology objects,
not independently chosen quotients. -/
def finiteHomologyIso (ρ : V →ₗ[k] V) (n : ℕ) :
    (finiteShortComplex ρ n).homology ≅ ModuleCat.of k (FiniteQuotient ρ n) :=
  (ShortComplex.RightHomologyData.ofHasCokernel (finiteShortComplex ρ n) rfl).homologyIso ≪≫
    finiteCokernelIso ρ n

def fullHomologyIso (ρ : V →ₗ[k] V) :
    (fullShortComplex ρ).homology ≅ ModuleCat.of k (TailCokernel ρ) :=
  (ShortComplex.RightHomologyData.ofHasCokernel (fullShortComplex ρ) rfl).homologyIso ≪≫
    tailDifferenceCokernelIso ρ

def finiteCokernelStep (ρ : V →ₗ[k] V) (n : ℕ) :
    cokernel (ModuleCat.ofHom (finiteDifference ρ (n + 1))) ⟶
      cokernel (ModuleCat.ofHom (finiteDifference ρ n)) :=
  cokernel.map _ _ (ModuleCat.ofHom (restrict n)) (ModuleCat.ofHom (restrict n))
    (ModuleCat.hom_ext (finiteDifference_restrict ρ n))

@[reassoc]
theorem finiteCokernelStep_chart (ρ : V →ₗ[k] V) (n : ℕ) :
    finiteCokernelStep ρ n ≫ (finiteCokernelIso ρ n).hom =
      (finiteCokernelIso ρ (n + 1)).hom ≫
        ModuleCat.ofHom (finiteTransition ρ n (n + 1) (Nat.le_succ n)) := by
  apply (cancel_epi (cokernel.π (ModuleCat.ofHom (finiteDifference ρ (n + 1))))).1
  simp only [finiteCokernelStep, cokernel.map, Category.assoc, cokernel.π_desc_assoc,
    finiteCokernelIso_projection_assoc, finiteCokernelIso_projection]
  ext a
  change (powerRange ρ (n + 1)).mkQ (finiteApproximation ρ n (restrict n a)) =
    finiteTransition ρ n (n + 1) (Nat.le_succ n)
      ((powerRange ρ (n + 2)).mkQ (finiteApproximation ρ (n + 1) a))
  rw [finiteTransition_mkQ, finiteApproximation_succ, map_sub]
  have hz : (powerRange ρ (n + 1)).mkQ
      ((ρ ^ (n + 1)) (a (Fin.last (n + 1)))) = 0 :=
    Submodule.Quotient.eq_zero_iff_mem.mpr ⟨a (Fin.last (n + 1)), rfl⟩
  rw [hz, sub_zero]

def nativeFiniteCokernelTower (ρ : V →ₗ[k] V) : ℕᵒᵖ ⥤ ModuleCat k :=
  Functor.ofOpSequence (X := fun n => cokernel (ModuleCat.ofHom (finiteDifference ρ n)))
    (finiteCokernelStep ρ)

def finiteCokernelTowerMap (ρ : V →ₗ[k] V) : nativeFiniteCokernelTower ρ ⟶ finiteTower ρ :=
  NatTrans.ofOpSequence (fun n => (finiteCokernelIso ρ n).hom) (fun n => by
    simp only [nativeFiniteCokernelTower, finiteTower, Functor.ofOpSequence_map_homOfLE_succ]
    exact finiteCokernelStep_chart ρ n)

/-- This natural isomorphism identifies the actual finite cokernel
diagram with the original power-range quotient tower, retaining its maps. -/
def finiteCokernelTowerIso (ρ : V →ₗ[k] V) : nativeFiniteCokernelTower ρ ≅ finiteTower ρ :=
  NatIso.ofComponents (fun j => finiteCokernelIso ρ j.unop)
    (by intro i j f; exact (finiteCokernelTowerMap ρ).naturality f)

theorem finiteCokernelProjection_step (ρ : V →ₗ[k] V) (n : ℕ) :
    finiteCokernelProjection ρ (n + 1) ≫ finiteCokernelStep ρ n =
      finiteCokernelProjection ρ n := by
  apply (cancel_epi (cokernel.π (ModuleCat.ofHom (tailDifference ρ)))).1
  simp only [finiteCokernelProjection, finiteCokernelStep, cokernel.map,
    Category.assoc, cokernel.π_desc_assoc, cokernel.π_desc]
  rfl

def nativeFiniteCokernelCone (ρ : V →ₗ[k] V) : Cone (nativeFiniteCokernelTower ρ) where
  pt := cokernel (ModuleCat.ofHom (tailDifference ρ))
  π := NatTrans.ofOpSequence (finiteCokernelProjection ρ) (fun n => by
    simp only [Functor.const_map, Category.id_comp, nativeFiniteCokernelTower,
      Functor.ofOpSequence_map_homOfLE_succ]
    exact (finiteCokernelProjection_step ρ n).symm)

def nativeFiniteCokernelCompletion (ρ : V →ₗ[k] V) :
    cokernel (ModuleCat.ofHom (tailDifference ρ)) ⟶ limit (nativeFiniteCokernelTower ρ) :=
  limit.lift _ (nativeFiniteCokernelCone ρ)

/-- The native comparison to the inverse limit of actual finite
cokernels is the same original completion map under the earned charts. -/
@[reassoc]
theorem nativeFiniteCokernelCompletion_chart (ρ : V →ₗ[k] V) :
    nativeFiniteCokernelCompletion ρ ≫ (lim.mapIso (finiteCokernelTowerIso ρ)).hom =
      (tailDifferenceCokernelIso ρ).hom ≫ completion ρ := by
  apply limit.hom_ext
  intro j
  cases j with
  | op n =>
      change (nativeFiniteCokernelCompletion ρ ≫ lim.map (finiteCokernelTowerIso ρ).hom) ≫
        limit.π (finiteTower ρ) (Opposite.op n) = _
      simp only [Category.assoc, limit.map_π, nativeFiniteCokernelCompletion,
        limit.lift_π_assoc, completion_π]
      exact finiteCokernelProjection_chart ρ n

end ModuleCat.CountableRoos

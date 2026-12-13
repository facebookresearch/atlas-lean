/-
Copyright (c) Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.Opposite
public import MathlibExt.Algebra.Homology.TensorSignsDownInt

/-!
# Horizontal homotopies of integer total complexes

Let `K` and `L` be integer chain bicomplexes with their actual coproduct
totals. A native outer-complex homotopy has components which are chain
maps in the second coordinate. Its total component sends the summand
`Kᵢⱼ` to `Lᵢ₊₁,ⱼ`; hence it preserves the second-coordinate filtration.

The total differential is `dₕ + (-1)ⁱ dᵥ`. The two vertical contributions
to the homotopy equation cancel because each homotopy component commutes
with `dᵥ` and `(-1)ⁱ⁺¹ = -(-1)ⁱ`. Passing to the opposite category gives
homotopies, and therefore equal cohomology maps, of the same product
totals. No bound on either integer coordinate is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {K L : HomologicalComplex₂ C (.down ℤ) (.down ℤ)}
  [K.HasTotal (.down ℤ)] [L.HasTotal (.down ℤ)]
  {f g : K ⟶ L} (H : Homotopy f g)

private def horizontalHomComponent (n m : ℤ) :
    (K.total (.down ℤ)).X n ⟶ (L.total (.down ℤ)).X m :=
  K.totalDesc (fun i j _ => (H.hom i (i + 1)).f j ≫
    L.ιTotalOrZero (.down ℤ) (i + 1) j m)

@[reassoc]
private theorem ι_horizontalHomComponent (i j n m : ℤ)
    (hij : ComplexShape.π (.down ℤ) (.down ℤ) (.down ℤ) (i, j) = n)
    (hnm : n + 1 = m) :
    K.ιTotal (.down ℤ) i j n hij ≫ horizontalHomComponent H n m =
      (H.hom i (i + 1)).f j ≫ L.ιTotal (.down ℤ) (i + 1) j m (by
        change i + 1 + j = m
        change i + j = n at hij
        omega) := by
  rw [horizontalHomComponent, ι_totalDesc, ιTotalOrZero_eq _ _ _ _ _ (by
    change i + 1 + j = m
    change i + j = n at hij
    omega)]

private theorem horizontalHomComponent_zero (n m : ℤ)
    (hnm : ¬ (ComplexShape.down ℤ).Rel m n) : horizontalHomComponent H n m = 0 := by
  apply total.hom_ext (.down ℤ)
  intro i j hij
  rw [horizontalHomComponent, ι_totalDesc, CategoryTheory.comp_zero,
    ιTotalOrZero_eq_zero _ _ _ _ _ (by
      change i + 1 + j ≠ m
      change i + j = n at hij
      intro he
      apply hnm
      change n + 1 = m
      omega), CategoryTheory.comp_zero]

@[reassoc]
private theorem ι_total_d_down (B : HomologicalComplex₂ C (.down ℤ) (.down ℤ))
    [B.HasTotal (.down ℤ)] (i j n m : ℤ)
    (hij : ComplexShape.π (.down ℤ) (.down ℤ) (.down ℤ) (i, j) = n)
    (hmn : m + 1 = n) :
    B.ιTotal (.down ℤ) i j n hij ≫ (B.total (.down ℤ)).d n m =
      (B.d i (i - 1)).f j ≫ B.ιTotal (.down ℤ) (i - 1) j m (by
        change i - 1 + j = m
        change i + j = n at hij
        omega) +
      i.negOnePow • ((B.X i).d j (j - 1) ≫
        B.ιTotal (.down ℤ) i (j - 1) m (by
          change i + (j - 1) = m
          change i + j = n at hij
          omega)) := by
  rw [total_d, Preadditive.comp_add, ι_D₁, ι_D₂,
    B.d₁_eq (.down ℤ) (show (ComplexShape.down ℤ).Rel i (i - 1) by
      change i - 1 + 1 = i
      omega) j m (by change i - 1 + j = m; change i + j = n at hij; omega),
    B.d₂_eq (.down ℤ) i (show (ComplexShape.down ℤ).Rel j (j - 1) by
      change j - 1 + 1 = j
      omega) m (by change i + (j - 1) = m; change i + j = n at hij; omega)]
  change (1 : ℤˣ) • _ + i.negOnePow • _ = _
  rw [one_smul]

private theorem horizontalHomComponent_comm (n : ℤ) :
    (total.map f (.down ℤ)).f n =
      (K.total (.down ℤ)).d n (n - 1) ≫ horizontalHomComponent H (n - 1) n +
      horizontalHomComponent H n (n + 1) ≫ (L.total (.down ℤ)).d (n + 1) n +
      (total.map g (.down ℤ)).f n := by
  apply total.hom_ext (.down ℤ)
  intro i j hij
  have hrow := HomologicalComplex.congr_hom (H.comm i) j
  rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i - 1) by
      change i - 1 + 1 = i; omega),
    prevD_eq _ (show (ComplexShape.down ℤ).Rel (i + 1) i by rfl)] at hrow
  have h := congrArg (fun a => a ≫ L.ιTotal (.down ℤ) i j n hij) hrow
  simp only [HomologicalComplex.comp_f, HomologicalComplex.add_f,
    Preadditive.add_comp, Category.assoc, sub_add_cancel] at h
  have hv := (H.hom i (i + 1)).comm_assoc j (j - 1)
    (L.ιTotal (.down ℤ) (i + 1) (j - 1) n (by
      change i + 1 + (j - 1) = n
      change i + j = n at hij
      omega))
  have hcancel :
      i.negOnePow • ((K.X i).d j (j - 1) ≫ (H.hom i (i + 1)).f (j - 1) ≫
        L.ιTotal (.down ℤ) (i + 1) (j - 1) n (by
          change i + 1 + (j - 1) = n; change i + j = n at hij; omega)) +
      (i + 1).negOnePow • ((H.hom i (i + 1)).f j ≫ (L.X (i + 1)).d j (j - 1) ≫
        L.ιTotal (.down ℤ) (i + 1) (j - 1) n (by
          change i + 1 + (j - 1) = n; change i + j = n at hij; omega)) = 0 := by
    rw [hv, Int.negOnePow_succ, Units.neg_smul]
    exact add_neg_cancel _
  simp only [Preadditive.comp_add, Category.assoc, ιTotal_map]
  rw [← Category.assoc, ι_total_d_down K i j n (n - 1) hij (by omega)]
  simp only [Preadditive.add_comp, Linear.units_smul_comp, Category.assoc]
  rw [ι_horizontalHomComponent H (i - 1) j (n - 1) n (by
      change i - 1 + j = n - 1; change i + j = n at hij; omega) (by omega),
    ι_horizontalHomComponent H i (j - 1) (n - 1) n (by
      change i + (j - 1) = n - 1; change i + j = n at hij; omega) (by omega)]
  simp only [sub_add_cancel]
  rw [ι_horizontalHomComponent_assoc H i j n (n + 1) hij rfl,
    ι_total_d_down L (i + 1) j (n + 1) n (by
      change i + 1 + j = n + 1; change i + j = n at hij; omega) rfl]
  simp only [Preadditive.comp_add, Linear.comp_units_smul, Category.assoc,
    add_sub_cancel_right]
  rw [h]
  have regroup {X Y : C} (a b c u v : X ⟶ Y) (huv : u + v = 0) :
      a + b + c = (a + u) + (b + v) + c := by
    calc
      a + b + c = (a + b + c) + (u + v) := by rw [huv, add_zero]
      _ = (a + u) + (b + v) + c := by abel
  exact regroup _ _ _ _ _ hcancel

/-- A native outer homotopy totalizes on the same integer coproduct totals.
Its components are inner chain maps, so the second coordinate is preserved. -/
def horizontalTotalHomotopy : Homotopy (total.map f (.down ℤ)) (total.map g (.down ℤ)) := by
  exact
    { hom := horizontalHomComponent H
      zero := horizontalHomComponent_zero H
      comm := fun n => by
        rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel n (n - 1) by
            change n - 1 + 1 = n; omega),
          prevD_eq _ (show (ComplexShape.down ℤ).Rel (n + 1) n by rfl)]
        exact horizontalHomComponent_comm H n }

/-- On the actual `(i,j)` summand, the total homotopy is the original
inner-chain-map component `Hᵢ,ᵢ₊₁` followed by the native total inclusion. -/
@[reassoc]
theorem ι_horizontalTotalHomotopy (i j n : ℤ)
    (hij : ComplexShape.π (.down ℤ) (.down ℤ) (.down ℤ) (i, j) = n) :
    K.ιTotal (.down ℤ) i j n hij ≫ (horizontalTotalHomotopy H).hom n (n + 1) =
      (H.hom i (i + 1)).f j ≫ L.ιTotal (.down ℤ) (i + 1) j (n + 1) (by
        change i + 1 + j = n + 1
        change i + j = n at hij
        omega) :=
  ι_horizontalHomComponent H i j n (n + 1) hij rfl

include H in
/-- Horizontal homotopies induce equal maps on every homology degree of
the same total complexes, whenever those two homology objects exist. -/
theorem horizontalTotalHomotopy_homologyMap_eq (n : ℤ)
    [(K.total (.down ℤ)).HasHomology n] [(L.total (.down ℤ)).HasHomology n] :
    homologyMap (total.map f (.down ℤ)) n = homologyMap (total.map g (.down ℤ)) n :=
  (horizontalTotalHomotopy H).homologyMap_eq n

end HomologicalComplex₂

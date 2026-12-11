/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open MeasureTheory MeasurableSpace Filter Set
open scoped ENNReal Topology symmDiff Function

/-- **Lower-coordinate boxes span a dense subspace of integrable scores.**
On a finite product of real lines with any finite Borel measure, consider axis-parallel
boxes whose sides are closed lower halflines or the entire line. Finite real linear
combinations of their indicators are dense in $L^1$. This includes the law of independent
standard Gaussian coordinates and requires no absolute continuity of the measure.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.1, p. 370, asks for density of finite linear combinations of
box indicators in Gaussian L¹. The version using lower-coordinate boxes with unrestricted sides
and allowing any finite Borel measure on a finite real product is proved here; the standard
Gaussian product is included. -/
theorem gaussian_box_indicator_density (n : ℕ) (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ] :
    let sides := insert (univ : Set ℝ) (range Iic)
    let boxes := Set.pi univ '' (Set.pi univ (fun _ : Fin n => sides))
    let V := {v : Lp ℝ 1 μ | ∃ (s : Set (Fin n → ℝ)) (hs : MeasurableSet s) (a : ℝ),
      s∈boxes ∧ v=indicatorConstLp 1 hs (measure_ne_top μ s) a}
    (Submodule.span ℝ V).topologicalClosure=⊤ := by
  classical
  intro sides boxes V
  let B := Submodule.span ℝ V
  let K := B.topologicalClosure
  have gen : (inferInstance : MeasurableSpace (Fin n → ℝ))=generateFrom boxes := by
    symm; apply generateFrom_eq_pi
    · intro i; dsimp only [sides]
      rw [MeasurableSpace.generateFrom_insert_univ,←borel_eq_generateFrom_Iic]; rfl
    · intro i; exact ⟨fun _ => univ,fun _ => mem_insert ..,iUnion_const _⟩
  have piS : IsPiSystem boxes := IsPiSystem.pi (fun _ => isPiSystem_Iic.insert_univ)
  let ind := fun (s : Set (Fin n → ℝ)) (h : MeasurableSet s) (a : ℝ) =>
    indicatorConstLp 1 h (measure_ne_top μ s) a
  have basic s (hs : MeasurableSet s) (hb : s∈boxes) a : ind s hs a ∈ K :=
    B.le_topologicalClosure (Submodule.subset_span ⟨s,hs,a,hb,rfl⟩)
  have all : univ∈boxes := ⟨fun _ => univ,fun _ _ => mem_insert ..,by simp⟩
  have every (a : ℝ) s (hs : MeasurableSet s) : ind s hs a ∈ K := by
    induction s,hs using MeasurableSpace.induction_on_inter gen piS with
    | empty => simp [ind,K]
    | basic t ht => exact basic t _ ht a
    | compl t ht ih =>
      have sum := indicatorConstLp_disjoint_union (μ := μ) (p := (1:ℝ≥0∞)) ht ht.compl
        (measure_ne_top μ _) (measure_ne_top μ _) disjoint_compl_right a
      have eq : ind tᶜ ht.compl a = ind univ .univ a-ind t ht a := by
        rw [eq_sub_iff_add_eq,add_comm]; simpa [ind] using sum.symm
      rw [eq]; exact K.sub_mem (basic univ _ all a) ih
    | iUnion f dis meas ih =>
      let U := fun k : ℕ => ⋃ i ∈ Finset.range k,f i
      have hm k : MeasurableSet (U k) := Finset.measurableSet_biUnion _ (fun i _ => meas i)
      have mem k : ind (U k) (hm k) a∈K := by
        induction k with
        | zero => simp [U,ind,K]
        | succ k prev =>
          have split : U (k+1)=f k ∪ U k := by
            simp only [U,Finset.mem_range,biUnion_lt_succ,union_comm]
          have dj : Disjoint (f k) (U k) := by
            simp only [U,disjoint_iUnion_right]
            exact fun j hj => dis (Nat.ne_of_gt (Finset.mem_range.mp hj))
          have eq : ind (U (k+1)) (hm _) a=ind (f k) (meas k) a+ind (U k) (hm _) a := by
            dsimp only [ind]; simp_rw [split]; exact indicatorConstLp_disjoint_union _ _ _ _ dj _
          rw [eq]; exact K.add_mem (ih k) prev
      have tail := tendsto_measure_biUnion_Ici_zero_of_pairwise_disjoint (μ := μ)
        (fun i => (meas i).nullMeasurableSet) dis
      have lim : Tendsto (fun k => μ (U k ∆ ⋃ i,f i)) atTop (𝓝 0) := by
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tail
        · exact Eventually.of_forall (fun _ => bot_le)
        · apply Eventually.of_forall; intro k; apply measure_mono; intro x hx
          have sub : U k ⊆ ⋃ i,f i := by
            intro z hz; obtain ⟨i,hi⟩ := mem_iUnion.mp hz; obtain ⟨_,h⟩ := mem_iUnion.mp hi
            exact mem_iUnion.mpr ⟨i,h⟩
          have h : x ∈ (⋃ i,f i) \ U k := by simpa [symmDiff_of_le sub] using hx
          obtain ⟨j,hj⟩ := mem_iUnion.mp h.1; apply mem_iUnion.mpr
          refine ⟨j,mem_iUnion.mpr ⟨?_,hj⟩⟩
          by_contra! early
          exact h.2 (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_range.mpr early,hj⟩⟩)
      exact B.isClosed_topologicalClosure.mem_of_tendsto
        (tendsto_indicatorConstLp_set (p := 1) (hs := .iUnion meas) (ht := hm) (by norm_num) lim)
        (Eventually.of_forall mem)
  suffices h : ∀ v : Lp ℝ 1 μ, v ∈ K from top_unique (fun v _ => h v)
  intro v; induction v using Lp.induction (p := 1) (by norm_num) with
  | indicatorConst a hs _ => exact every a _ hs
  | add hf hg dis ha hb => exact K.add_mem ha hb
  | isClosed => exact B.isClosed_topologicalClosure

end MathlibExt.Probability

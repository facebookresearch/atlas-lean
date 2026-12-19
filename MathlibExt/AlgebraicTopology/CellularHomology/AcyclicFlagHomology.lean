/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularHomology.AcyclicFlagBasis

/-!
# Acyclicity on the projected flag triangles

Classify the directed edge orbits in barycentric coordinates, and use their actual
endpoint incidences in the reduced flag complex. Its 26 triangles, 30 edges and five
vertices recover the same acyclicity as the two unsubdivided relator polygons.
-/

public noncomputable section

namespace AcyclicPresentation.Flags

open Polyhedron CategoryTheory Limits HomologicalComplex

abbrev Four := Bool × Bool
abbrev Faces := Rim × Bool
abbrev Signature := (Fin 3 × Bool) × (Fin 3 × Bool) × Sheet

def signature (x y : Name) : Signature := ((x.1,x.2.2), (y.1,y.2.2), y.2.1⁻¹ * x.2.1)

lemma signature_shift (g : Sheet) (x y : Name) : signature (shift g x) (shift g y) =
    signature x y := by simp [signature, shift, mul_assoc]

lemma signature_eq_iff (x y x' y' : Name) : signature x y = signature x' y' ↔
    ∃ g, shift g x = x' ∧ shift g y = y' := by
  rcases x with ⟨a,s,b⟩; rcases y with ⟨c,t,d⟩
  rcases x' with ⟨a',s',b'⟩; rcases y' with ⟨c',t',d'⟩
  constructor
  · intro h; simp only [signature, Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,e⟩
    refine ⟨t' * t⁻¹, ?_, ?_⟩
    · simp [shift, mul_assoc, e]
    · simp [shift, mul_assoc]
  · rintro ⟨g,hx,hy⟩; rw [← hx, ← hy, signature_shift]

@[expose] def edgeSignature : Edge → Signature
  | .inl (e,t) => ((0,false), (1,e), if t then step e else 1)
  | .inr (j,t) =>
    let f := flag j false
    if t then ((1,(side f.face f.slot).1), (2,f.face), source f.face f.slot)
    else ((0,false), (2,f.face), corner f.face f.slot)

lemma edgeSignature_injective : Function.Injective edgeSignature := by
  change ∀ i j, edgeSignature i = edgeSignature j → i = j; decide +kernel

/-- **Three geometric sides of a relator flag triangle.** At every sheet, omitting the
old vertex leaves the midpoint spoke, omitting the midpoint leaves the corner spoke, and
omitting the face center leaves the chosen half edge. The signatures of the ordered
endpoints record their colors, labels and relative sheet; equality means simultaneous
left translation. Thus these sides are the ones entering the signed flag boundary.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.38, printed p. 142, for the two attaching words.
The comparison of the barycentric sides with their edge orbits is derived here. -/
theorem geometric_sides (s : Sheet) (j : Rim) (t : Bool) : let f := flag j t
    signature (node s f 1) (node s f 2) = edgeSignature (spoke f) ∧
    signature (node s f 0) (node s f 2) = edgeSignature (radial f) ∧
    signature (node s f 0) (node s f 1) = edgeSignature (half f) := by
  intro f
  have h : ∀ (j : Rim) (t : Bool), let k := flag j t
      signature (node 1 k 1) (node 1 k 2) = edgeSignature (spoke k) ∧
      signature (node 1 k 0) (node 1 k 2) = edgeSignature (radial k) ∧
      signature (node 1 k 0) (node 1 k 1) = edgeSignature (half k) := by decide +kernel
  have he (c : Fin 3) : node s f c = shift s (node 1 f c) := by rw [shift_node, mul_one]
  simpa only [he, signature_shift] using (show _ from h j t :
    signature (node 1 f 1) (node 1 f 2) = _ ∧ _ ∧ _)

private lemma erase (s : Sheet) (f : Flag) (w : Δ) :
    (chart s f w).val.map Prod.fst = w := by
  change (w.map _).map _ = _; rw [Convexity.StdSimplex.map_map]; exact w.map_id

private lemma node_eq {s t : Sheet} {f h : Flag} {w : Δ} (e : chart s f w = chart t h w)
    (k : Fin 3) (hk : w.weights k ≠ 0) : node s f k = node t h k := by
  have a : (chart s f w).val.weights (node s f k) = w.weights k :=
    Finsupp.mapDomain_apply_of_injective (fun _ _ h => congrArg Prod.fst h) _ _
  rw [e] at a
  have hr : (chart t h w).val ∈ Set.range (Convexity.StdSimplex.map (node t h)) := ⟨w,rfl⟩
  have H := (Convexity.StdSimplex.mem_range_map_iff _ _).mp hr (node s f k)
  obtain ⟨j,hj⟩ : node s f k ∈ Set.range (node t h) :=
    not_not.mp (fun hn => hk (a.symm.trans (H hn)))
  have : j = k := congrArg Prod.fst hj; subst j; exact hj.symm

private lemma flags_separate : ∀ i j : Faces,
    (half (flag i.1 i.2), radial (flag i.1 i.2), spoke (flag i.1 i.2)) =
    (half (flag j.1 j.2), radial (flag j.1 j.2), spoke (flag j.1 j.2)) → i = j := by
  rintro ⟨i,t⟩ ⟨j,s⟩ h
  have hk (k : Rim) (u : Bool) : spoke (flag k u) = .inr (k,true) := by cases k <;> rfl
  have eq := congrArg (fun a : Edge × Edge × Edge => a.2.2) h
  simp only [hk, Sum.inr.injEq, Prod.mk.injEq, and_true] at eq; subst j
  have ht := congrArg (fun a : Edge × Edge × Edge => a.1) h
  congr 1
  rcases i with i|i <;> simp only [half, flag, Sum.inl.injEq, Prod.mk.injEq, true_and] at ht
  · cases he : (side false i).2 <;> simpa [he] using ht
  · cases he : (side true i).2 <;> simpa [he] using ht

/-- **Distinct triangle interiors in the quotient of filled Cayley polygons.** For a point
with all three barycentric weights nonzero, another flag chart projects to the same point
exactly when the flag and the weights agree. The starting sheet is irrelevant. Thus the
triangles in the incidence calculation label actual interiors in the quotient topology.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.38, printed p. 142, for the two cells. This
subdivision and its interior criterion are derived here. -/
theorem interior_iff (s t : Sheet) (i j : Faces) (w v : Δ) (hw : ∀ k, w.weights k ≠ 0) :
    project (chart s (flag i.1 i.2) w) = project (chart t (flag j.1 j.2) v) ↔ i = j ∧ w = v := by
  constructor
  · intro q; obtain ⟨g,h⟩ := covering.apply_eq_iff_mem_orbit.mp q
    change g • chart t (flag j.1 j.2) v = _ at h; rw [smul_chart] at h
    have hv := congrArg (fun x : Total => x.val.map Prod.fst) h
    simp only [erase] at hv; subst v
    have eq := node_eq h
    have a := geometric_sides s i.1 i.2; have b := geometric_sides (g*t) j.1 j.2
    dsimp only at a b
    have hs (k l : Fin 3) := congrArg₂ signature (eq k (hw k)) (eq l (hw l))
    refine ⟨flags_separate i j ?_,rfl⟩
    exact Prod.ext (edgeSignature_injective (a.2.2.symm.trans ((hs 0 1).symm.trans b.2.2)))
      (Prod.ext (edgeSignature_injective (a.2.1.symm.trans ((hs 0 2).symm.trans b.2.1)))
        (edgeSignature_injective (a.1.symm.trans ((hs 1 2).symm.trans b.1))))
  · rintro ⟨rfl,rfl⟩; apply covering.apply_eq_iff_mem_orbit.mpr
    refine ⟨s*t⁻¹, ?_⟩; change (s*t⁻¹) • chart t (flag i.1 i.2) w = _; rw [smul_chart]; simp

@[expose] def ends : Edge → Four → ℤ
  | .inl (e,_) => Pi.single (false,e) 1
  | .inr (j,t) =>
    let f := flag j false
    let c : Four → ℤ := Pi.single (true,f.face) 1
    if t then c - Pi.single (false,(side f.face f.slot).1) 1 else c

abbrev d₁ := Fintype.linearCombination ℤ ends

private def ins : (Faces → ℤ) →ₗ[ℤ] Index → ℤ :=
  LinearMap.pi fun i => match i with | .inl _ => 0 | .inr k => LinearMap.proj k

@[expose] def d₂ : (Faces → ℤ) →ₗ[ℤ] Edge → ℤ :=
  Fintype.linearCombination ℤ fun i : Faces => triangle (flag i.1 i.2)

lemma boundary_basis (x : Index → ℤ) : d₁ (edgeBasis x) = fun k => x (.inl k) := by
  let P := (d₁.comp edgeBasis.toLinearMap)
  let Q := LinearMap.funLeft ℤ ℤ (Sum.inl : Four → Index)
  have h : P = Q := by
    apply (Pi.basisFun ℤ Index).ext; intro i; rw [Pi.basisFun_apply]
    change d₁ (edgeBasis (Pi.single i 1)) = _; rw [edgeBasis_unit]
    rcases i with k | ⟨j,t⟩
    · change d₁ (Pi.single (tree k) 1) = _; rw [Fintype.linearCombination_apply_single, one_smul]
      rcases k with ⟨a,b⟩; cases a <;> cases b <;> funext p <;> rcases p with ⟨c,d⟩ <;>
        cases c <;> cases d <;> decide +kernel
    · change d₁ (triangle (flag j t)) = _
      rw [triangle, map_add, map_sub]; simp only [Fintype.linearCombination_apply_single, one_smul]
      change ends _ - ends _ + ends _ = _
      have he : ∀ (j : Rim) (t : Bool) (p : Four), ends (spoke (flag j t)) p -
          ends (radial (flag j t)) p + ends (half (flag j t)) p = 0 := by decide +kernel
      funext p; exact (he j t p).trans (by simp [Q])
  exact LinearMap.congr_fun h x

private lemma lifted (z : Faces → ℤ) : d₂ z = edgeBasis (ins z) := by
  have he : d₂ = edgeBasis.toLinearMap.comp ins := by
    apply (Pi.basisFun ℤ Faces).ext; intro i; rw [Pi.basisFun_apply]
    have hi : ins (Pi.single i 1) = Pi.single (.inr i) 1 := by
      funext j; rcases j with k|k <;> simp [ins, Pi.single_apply]
    rw [LinearMap.comp_apply, hi, LinearEquiv.coe_coe, edgeBasis_unit]
    exact (Fintype.linearCombination_apply_single ..).trans (one_smul ..)
  exact LinearMap.congr_fun he z

abbrev terms : ℕ → ModuleCat ℤ
  | 0 => ModuleCat.of ℤ (Four → ℤ)
  | 1 => ModuleCat.of ℤ (Edge → ℤ)
  | 2 => ModuleCat.of ℤ (Faces → ℤ)
  | _ + 3 => ModuleCat.of ℤ (Fin 0 → ℤ)

abbrev bd : (i : ℕ) → terms (i+1) ⟶ terms i
  | 0 => ModuleCat.ofHom d₁
  | 1 => ModuleCat.ofHom d₂
  | _ + 2 => 0

abbrev chains : ChainComplex (ModuleCat ℤ) ℕ := ChainComplex.of terms bd fun i => by
  match i with
  | 0 => apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
         change d₁ (d₂ z) = 0; rw [lifted, boundary_basis]; rfl
  | 1 | _ + 2 => exact zero_comp

lemma chains_d (i : ℕ) : chains.d (i+1) i = bd i := ChainComplex.of_d ..

private lemma cycle_fill (x : Edge → ℤ) (hx : d₁ x = 0) : ∃ z, d₂ z = x := by
  obtain ⟨v,rfl⟩ := edgeBasis.surjective x
  rw [boundary_basis] at hx
  refine ⟨fun j => v (.inr j), ?_⟩; rw [lifted]; congr 1
  funext i; cases i with
  | inl k => exact (congrFun hx k).symm
  | inr k => rfl

/-- **The reduced flag homology vanishes although the quotient is not contractible.**
The chain groups take the augmentation-zero chains on five vertex orbits, all thirty
directed edge orbits and all twenty-six flag triangles of the relator polygons. Their reduced
integral incidence complex has zero homology in every degree. The topological quotient of
the filled Cayley polygons is not contractible.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.38, printed p. 142, for the acyclic noncontractible
presentation space. The flag-chain proof and the matrix covering model are derived here. -/
theorem acyclic_noncontractible :
    (∀ n, IsZero (chains.homology n)) ∧ ¬ ContractibleSpace Space := by
  refine ⟨fun n => ExactAt.isZero_homology ?_, noncontractible.2⟩
  match n with
  | 0 => rw [chains.exactAt_iff' 1 0 0 (ChainComplex.prev ..) ChainComplex.next_nat_zero,
           ShortComplex.moduleCat_exact_iff]
         intro v _; refine ⟨edgeBasis (Sum.elim v (fun _ => 0)), ?_⟩
         change chains.d 1 0 _ = _; rw [chains_d]; exact boundary_basis _
  | 1 => rw [chains.exactAt_iff' 2 1 0 (ChainComplex.prev ..) (ChainComplex.next_nat_succ _),
           ShortComplex.moduleCat_exact_iff]
         intro x hx; change chains.d 1 0 x = 0 at hx; rw [chains_d] at hx
         obtain ⟨z,hz⟩ := cycle_fill x hx; refine ⟨z, ?_⟩; change chains.d 2 1 _ = _
         rw [chains_d]; exact hz
  | 2 => rw [chains.exactAt_iff' 3 2 1 (ChainComplex.prev ..) (ChainComplex.next_nat_succ _),
           ShortComplex.moduleCat_exact_iff]
         intro z hz; change chains.d 2 1 z = 0 at hz; rw [chains_d] at hz
         change d₂ z = 0 at hz; rw [lifted, ← edgeBasis.map_zero] at hz
         have he := edgeBasis.injective hz; have h : z = 0 := funext fun j => congrFun he (.inr j)
         subst z; exact ⟨0, map_zero _⟩
  | n + 3 => apply ExactAt.of_isZero; exact ModuleCat.isZero_iff_subsingleton.mpr
               (inferInstanceAs (Subsingleton (Fin 0 → ℤ)))

end AcyclicPresentation.Flags

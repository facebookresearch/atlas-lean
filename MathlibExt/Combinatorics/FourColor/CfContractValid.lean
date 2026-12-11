/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`theories/proof/cfcontract.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Licensed under the CeCILL-B license (https://cecill.info/licences/Licence_CeCILL-B_V1-en.html).
Authors: Georges Gonthier

`theories/proof/cfmap.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Licensed under the CeCILL-B license (https://cecill.info/licences/Licence_CeCILL-B_V1-en.html).
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.CfContractLemmas
public import MathlibExt.Combinatorics.FourColor.MinimalCounterexample

/-!
# Configuration contracts: validity

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, files
`cfcontract.v` and `cfmap.v`).

This file proves that the contract `cfcontract cf` of a configuration whose contracted program
`contractProg cf` exists is a valid contract for the ring of the configuration map: its edges
avoid the ring and are sparse, it has between one and four edges, and when it has four the
kernel of the ring has a triad for it.

## Main results

* `MetaMathlibExt.FourColor.cpmask1`, `MetaMathlibExt.FourColor.cpmask_adj`: the darts selected
  by a single kernel face mask and by the adjacency of a face mask.
* `MetaMathlibExt.FourColor.uniq_ctrenum`: the ring and the kernel edge transversal enumerate
  distinct edges.
* `MetaMathlibExt.FourColor.ctrband_correct`: the contract band selects the faces incident to
  the contract edges.
* `MetaMathlibExt.FourColor.sparse_cfctr`: the contract of a successful `cfctr` is sparse.
* `MetaMathlibExt.FourColor.validContract_of_contractProg`: the validity half of Gonthier's
  `contract_ctreeP`.

## References

* math-comp/fourcolor, `theories/proof/cfcontract.v` and `theories/proof/cfmap.v`.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open EcpDart Hypermap

/-! ### List helpers -/

section ListHelpers

variable {α : Type*}

private lemma bmask_eq_nil_of_forall : ∀ (m : List Bool) (s : List α), (∀ b ∈ m, b = false) →
    bmask m s = []
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | b :: m, x :: s, h => by
    have hb : b = false := h b List.mem_cons_self
    subst hb
    exact bmask_eq_nil_of_forall m s fun c hc => h c (List.mem_cons_of_mem _ hc)

private lemma bmask_range_beq : ∀ (s : List α) (i : ℕ) (d : α), i < s.length →
    bmask ((List.range s.length).map (· == i)) s = [s.getD i d]
  | [], _, _, h => by simp at h
  | x :: s, i, d, h => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    rcases i with _ | i
    · rw [bmask_cons_cons]
      simp only [beq_self_eq_true, ↓reduceIte, List.getD_cons_zero]
      rw [bmask_eq_nil_of_forall]
      simp
    · have e : (List.range s.length).map ((· == i + 1) ∘ Nat.succ) =
          (List.range s.length).map (· == i) := by
        refine List.map_congr_left fun k _ => ?_
        simp
      rw [e, bmask_cons_cons]
      simp only [List.getD_cons_succ]
      exact bmask_range_beq s i d (by simpa using h)

private lemma exists_mem_append_iff {l₁ l₂ : List α} {P : α → Prop} :
    (∃ z ∈ l₁ ++ l₂, P z) ↔ (∃ z ∈ l₁, P z) ∨ ∃ z ∈ l₂, P z := by
  simp only [List.mem_append, or_and_right, exists_or]

private lemma exists_mem_bmask_cons {b : Bool} {m : List Bool} {y : α} {s : List α} {P : α → Prop} :
    (∃ z ∈ bmask (b :: m) (y :: s), P z) ↔ (b = true ∧ P y) ∨ ∃ z ∈ bmask m s, P z := by
  cases b <;> simp

private lemma bmask_rot_perm (n : ℕ) (m : List Bool) (s : List α) (h : m.length = s.length) :
    (bmask (rot n m) (rot n s)).Perm (bmask m s) := by
  unfold rot
  rw [bmask_append _ _ _ _ (by simp [h])]
  refine List.perm_append_comm.trans ?_
  rw [← bmask_append _ _ _ _ (by simp [h]), List.take_append_drop, List.take_append_drop]

end ListHelpers

namespace Hypermap

variable {G : Hypermap}

private lemma fband_bmask_cons {b : Bool} {m : List Bool} {y : G.Dart} {s : List G.Dart}
    {u : G.Dart} :
    G.fband (bmask (b :: m) (y :: s)) u ↔ (b = true ∧ G.cface u y) ∨ G.fband (bmask m s) u := by
  cases b <;> simp [fband_cons]

private lemma fband_nil (u : G.Dart) : ¬ G.fband [] u := by simp [fband]

private lemma exists_mem_map_iff {β : Type*} {l : List β} {f : β → G.Dart} {P : G.Dart → Prop} :
    (∃ z ∈ l.map f, P z) ↔ ∃ y ∈ l, P (f y) := by
  simp

private lemma fband_map_iff {H : Hypermap} (f : G.Dart → H.Dart)
    (hf : ∀ x y, H.cface (f x) (f y) ↔ G.cface x y) {u : H.Dart} {x : G.Dart}
    (hux : H.cface u (f x)) (l : List G.Dart) : H.fband (l.map f) u ↔ G.fband l x := by
  simp only [fband, List.mem_map, exists_exists_and_eq_and]
  refine exists_congr fun y => and_congr_right fun _ => ?_
  rw [← hf]
  exact ⟨fun h => cface_trans (cface_symm hux) h, fun h => cface_trans hux h⟩

private lemma fband_map_of_not {H : Hypermap} (f : G.Dart → H.Dart) {u : H.Dart}
    (hu : ∀ y, ¬ H.cface u (f y)) (l : List G.Dart) : ¬ H.fband (l.map f) u := by
  simp only [fband, List.mem_map, exists_exists_and_eq_and, not_exists, not_and]
  exact fun y _ => hu y

end Hypermap

/-! ### Single kernel faces -/

/-- Gonthier's `cpmask1`: the single kernel face mask `cfmask1 cp i` selects the `i`-th dart of
the kernel of `cpmap cp`. -/
theorem cpmask1 {cp : Cprog} {i : ℕ} (hi : i < cpksize cp) (hcp : configProg cp = true) :
    cpmask (cfmask1 cp i) cp = [(cpker cp).getD i (cpmap cp).pt] := by
  unfold cpmask cfmask1
  rw [bmask_replicate_false, List.nil_append, ← size_cpker hcp]
  exact bmask_range_beq _ _ _ (by rwa [size_cpker hcp])

/-! ### Adjacency of face masks -/

namespace Hypermap

variable (G : Hypermap) (x₀ : G.Dart)

private lemma not_cface_ecpY_icpY (y : G.Dart) :
    ¬ (G.ecpY x₀).map.cface (G.ecpY x₀).pt (G.icpY x₀ y) := by
  rw [cface_ecpY, face_ecpY_pt]
  rintro (h | h) <;> exact absurd h nofun

private lemma not_cface_ecpY_node : ¬ (G.ecpY x₀).map.cface (G.ecpY x₀).pt
    ((G.ecpY x₀).map.node (G.ecpY x₀).pt) := by
  rw [cface_ecpY, face_ecpY_pt, node_ecpY]
  rintro (h | h) <;> exact absurd h nofun

private lemma not_cface_ecpH_icpH (hp : G.ProperCpring x₀) (y : G.Dart) :
    ¬ (G.ecpH x₀).map.cface (G.ecpH x₀).pt (G.icpH x₀ y) := by
  rw [cface_ecpH G x₀ hp, face_face_ecpH_pt G x₀ hp, face_ecpH_pt]
  rintro (h | h | h) <;> exact absurd h nofun

private lemma not_cface_ecpH_node (hp : G.ProperCpring x₀) : ¬ (G.ecpH x₀).map.cface (G.ecpH x₀).pt
    ((G.ecpH x₀).map.node (G.ecpH x₀).pt) := by
  rw [cface_ecpH G x₀ hp, face_face_ecpH_pt G x₀ hp, face_ecpH_pt, node_ecpH G x₀ hp, node_ecpY]
  rintro (h | h | h) <;> exact absurd h nofun

end Hypermap

section StepCore

private lemma prop_step_y {a0 a2 b0 b1 b2 C1 C2 F1 F2 A1 A2 E1 E2 : Prop}
    (IH : ((a0 ∧ C1 ∨ a2 ∧ C2 ∨ F1) ∨ F2) ↔ ((b0 ∧ A1 ∨ b2 ∧ A2 ∨ E1) ∨ E2)) :
    (((a0 ∨ b1) ∧ C1 ∨ (a2 ∨ b1) ∧ C2 ∨ F1) ∨ F2) ↔
      ((b0 ∧ A1 ∨ b1 ∧ (C1 ∨ C2) ∨ b2 ∧ A2 ∨ E1) ∨ E2) := by
  have e1 : (((a0 ∨ b1) ∧ C1 ∨ (a2 ∨ b1) ∧ C2 ∨ F1) ∨ F2) ↔
      (((a0 ∧ C1 ∨ a2 ∧ C2 ∨ F1) ∨ F2) ∨ b1 ∧ (C1 ∨ C2)) := by
    simp only [or_and_right, and_or_left, or_comm, or_left_comm]
  have e2 : ((b0 ∧ A1 ∨ b1 ∧ (C1 ∨ C2) ∨ b2 ∧ A2 ∨ E1) ∨ E2) ↔
      (((b0 ∧ A1 ∨ b2 ∧ A2 ∨ E1) ∨ E2) ∨ b1 ∧ (C1 ∨ C2)) := by
    simp only [and_or_left, or_comm, or_left_comm]
  rw [e1, e2, IH]

private lemma prop_step_h {a0 a1 a2 b0 b1 b1' b2 C1 C2 C3 F1 F2 A1 A2 A3 E1 E2 : Prop}
    (IH : ((a0 ∧ C1 ∨ a1 ∧ C2 ∨ a2 ∧ C3 ∨ F1) ∨ F2) ↔
      ((b0 ∧ A1 ∨ b1' ∧ A2 ∨ b2 ∧ A3 ∨ E1) ∨ E2)) :
    (((a0 ∨ b1) ∧ C1 ∨ (a2 ∨ b1) ∧ C3 ∨ F1) ∨ (a1 ∨ b1) ∧ C2 ∨ F2) ↔
      ((b0 ∧ A1 ∨ b1 ∧ (C1 ∨ C2 ∨ C3) ∨ b2 ∧ A3 ∨ E1) ∨ b1' ∧ A2 ∨ E2) := by
  have e1 : (((a0 ∨ b1) ∧ C1 ∨ (a2 ∨ b1) ∧ C3 ∨ F1) ∨ (a1 ∨ b1) ∧ C2 ∨ F2) ↔
      (((a0 ∧ C1 ∨ a1 ∧ C2 ∨ a2 ∧ C3 ∨ F1) ∨ F2) ∨ b1 ∧ (C1 ∨ C2 ∨ C3)) := by
    simp only [or_and_right, and_or_left, or_comm, or_left_comm]
  have e2 : ((b0 ∧ A1 ∨ b1 ∧ (C1 ∨ C2 ∨ C3) ∨ b2 ∧ A3 ∨ E1) ∨ b1' ∧ A2 ∨ E2) ↔
      (((b0 ∧ A1 ∨ b1' ∧ A2 ∨ b2 ∧ A3 ∨ E1) ∨ E2) ∨ b1 ∧ (C1 ∨ C2 ∨ C3)) := by
    simp only [and_or_left, or_comm, or_left_comm]
  rw [e1, e2, IH]

variable {G H : Hypermap} {x₀ : G.Dart} (f : G.Dart → H.Dart) {nX X : H.Dart}

/-- The combinatorial core of the `Y` step of Gonthier's `cpmask_adj`, for an abstract step
map `H` with injection `f`, new face `X` and ring head `nX`. -/
private lemma adj_step_y_core (hplainH : H.Plain) (hcf : ∀ x y, H.cface (f x) (f y) ↔ G.cface x y)
    (hadj : ∀ x y, H.adj (f x) (f y) ↔ G.adj x y) (hnX : H.cface nX (f (G.node x₀)))
    (hXf : ∀ y, ¬ H.cface X (f y)) (hXn : ¬ H.cface X nX)
    (hcover : ∀ u, (∃ x, H.cface u (f x)) ∨ H.cface X u)
    (hadjX : ∀ u, H.adj X u ↔ H.cface u (f (G.node x₀)) ∨ H.cface u (f x₀))
    {R K : List G.Dart} (hs : G.Simple (G.node x₀ :: x₀ :: R ++ K))
    {a0 a2 b0 b1 b2 : Bool} {mr mr' mk mk' : List Bool}
    (IH : ∀ x, G.fband (bmask (a0 :: a2 :: mr') (G.node x₀ :: x₀ :: R) ++ bmask mk' K) x ↔
      ∃ y ∈ bmask (b0 :: b2 :: mr) (G.node x₀ :: x₀ :: R) ++ bmask mk K, G.adj x y)
    (u : H.Dart) :
    H.fband (bmask ((a0 || b1) :: (b0 || b2) :: (a2 || b1) :: mr')
        (nX :: X :: f x₀ :: R.map f) ++ bmask mk' (K.map f)) u ↔
      ∃ y ∈ bmask (b0 :: b1 :: b2 :: mr) (nX :: X :: f x₀ :: R.map f) ++ bmask mk (K.map f),
        H.adj u y := by
  simp only [← map_bmask, fband_append, fband_bmask_cons, exists_mem_append_iff,
    exists_mem_bmask_cons, exists_mem_map_iff] at IH ⊢
  rcases hcover u with ⟨x, hux⟩ | hXu
  · have hF := fun l => fband_map_iff f hcf hux l
    have hc : ∀ y, H.cface u (f y) ↔ G.cface x y := fun y =>
      ⟨fun h => (hcf x y).mp (cface_trans (cface_symm hux) h),
        fun h => cface_trans hux ((hcf x y).mpr h)⟩
    have hcn : H.cface u nX ↔ G.cface x (G.node x₀) := by
      rw [← hc]; exact ⟨fun h => cface_trans h hnX, fun h => cface_trans h (cface_symm hnX)⟩
    have hcX : ¬ H.cface u X := fun h => hXf x (cface_trans (cface_symm h) hux)
    have ha : ∀ y, H.adj u (f y) ↔ G.adj x y := fun y => by
      rw [adj_of_cface_left hux, hadj]
    have han : H.adj u nX ↔ G.adj x (G.node x₀) := by
      rw [adj_of_cface_right hnX, ha]
    have haX : H.adj u X ↔ G.cface x (G.node x₀) ∨ G.cface x x₀ := by
      rw [← hc, ← hc, ← hadjX]
      exact ⟨adj_symm hplainH, adj_symm hplainH⟩
    simp only [hF, hc, hcn, hcX, ha, han, haX, and_false, false_or] at IH ⊢
    simp only [Bool.or_eq_true]
    exact prop_step_y (IH x)
  · have hF : ∀ l : List G.Dart, ¬ H.fband (l.map f) u := fun l =>
      fband_map_of_not _ (fun y h => hXf y (cface_trans hXu h)) l
    have hcn : ¬ H.cface u nX := fun h => hXn (cface_trans hXu h)
    have hcy : ¬ H.cface u (f x₀) := fun h => hXf x₀ (cface_trans hXu h)
    have hcX : H.cface u X := cface_symm hXu
    have ha : ∀ z, H.adj u z ↔ H.cface z (f (G.node x₀)) ∨ H.cface z (f x₀) := fun z => by
      rw [adj_of_cface_left (cface_symm hXu), hadjX]
    have han : H.adj u nX := (ha _).mpr (Or.inl hnX)
    have haX : ¬ H.adj u X := by
      rw [ha]
      rintro (h | h) <;> exact hXf _ h
    have hay : H.adj u (f x₀) := (ha _).mpr (Or.inr (cface_refl _ _))
    have hRK : ∀ y ∈ R ++ K, ¬ H.adj u (f y) := by
      intro y hy h
      rw [ha, hcf, hcf] at h
      rw [List.cons_append, List.cons_append, simple_cons, simple_cons] at hs
      rcases h with h | h
      · exact hs.1 ⟨y, List.mem_cons_of_mem _ hy, cface_symm h⟩
      · exact hs.2.1 ⟨y, hy, cface_symm h⟩
    have e1 : ¬ ∃ y ∈ bmask mr R, H.adj u (f y) := fun ⟨y, hy, h⟩ =>
      hRK y (List.mem_append_left _ (mem_of_mem_bmask hy)) h
    have e2 : ¬ ∃ y ∈ bmask mk K, H.adj u (f y) := fun ⟨y, hy, h⟩ =>
      hRK y (List.mem_append_right _ (mem_of_mem_bmask hy)) h
    simp only [hF, hcn, hcy, hcX, han, haX, hay, e1, e2, and_false, and_true, false_or,
      or_false]
    cases b0 <;> cases b2 <;> simp

/-- The combinatorial core of the `H` step of Gonthier's `cpmask_adj`, for an abstract step
map `H` with injection `f`, new face `X` and ring head `nX`; `e₀` stands for
`face (edge x₀)`. -/
private lemma adj_step_h_core (hplainH : H.Plain) (hcf : ∀ x y, H.cface (f x) (f y) ↔ G.cface x y)
    (hadj : ∀ x y, H.adj (f x) (f y) ↔ G.adj x y) (hnX : H.cface nX (f (G.node x₀)))
    (hXf : ∀ y, ¬ H.cface X (f y)) (hXn : ¬ H.cface X nX)
    (hcover : ∀ u, (∃ x, H.cface u (f x)) ∨ H.cface X u) {e₀ : G.Dart}
    (hadjX : ∀ u, H.adj X u ↔
      H.cface u (f (G.node x₀)) ∨ H.cface u (f x₀) ∨ H.cface u (f e₀))
    {R K : List G.Dart} (hs : G.Simple (G.node x₀ :: x₀ :: e₀ :: R ++ K))
    {a0 a1 a2 b0 b1 b1' b2 : Bool} {mr mr' mk mk' : List Bool}
    (IH : ∀ x, G.fband (bmask (a0 :: a1 :: a2 :: mr') (G.node x₀ :: x₀ :: e₀ :: R) ++
        bmask mk' K) x ↔
      ∃ y ∈ bmask (b0 :: b1' :: b2 :: mr) (G.node x₀ :: x₀ :: e₀ :: R) ++ bmask mk K, G.adj x y)
    (u : H.Dart) :
    H.fband (bmask ((a0 || b1) :: (b0 || b1' || b2) :: (a2 || b1) :: mr')
        (nX :: X :: f e₀ :: R.map f) ++ bmask ((a1 || b1) :: mk') (f x₀ :: K.map f)) u ↔
      ∃ y ∈ bmask (b0 :: b1 :: b2 :: mr) (nX :: X :: f e₀ :: R.map f) ++
        bmask (b1' :: mk) (f x₀ :: K.map f), H.adj u y := by
  simp only [← map_bmask, fband_append, fband_bmask_cons, exists_mem_append_iff,
    exists_mem_bmask_cons, exists_mem_map_iff] at IH ⊢
  rcases hcover u with ⟨x, hux⟩ | hXu
  · have hF := fun l => fband_map_iff f hcf hux l
    have hc : ∀ y, H.cface u (f y) ↔ G.cface x y := fun y =>
      ⟨fun h => (hcf x y).mp (cface_trans (cface_symm hux) h),
        fun h => cface_trans hux ((hcf x y).mpr h)⟩
    have hcn : H.cface u nX ↔ G.cface x (G.node x₀) := by
      rw [← hc]; exact ⟨fun h => cface_trans h hnX, fun h => cface_trans h (cface_symm hnX)⟩
    have hcX : ¬ H.cface u X := fun h => hXf x (cface_trans (cface_symm h) hux)
    have ha : ∀ y, H.adj u (f y) ↔ G.adj x y := fun y => by
      rw [adj_of_cface_left hux, hadj]
    have han : H.adj u nX ↔ G.adj x (G.node x₀) := by
      rw [adj_of_cface_right hnX, ha]
    have haX : H.adj u X ↔ G.cface x (G.node x₀) ∨ G.cface x x₀ ∨ G.cface x e₀ := by
      rw [← hc, ← hc, ← hc, ← hadjX]
      exact ⟨adj_symm hplainH, adj_symm hplainH⟩
    simp only [hF, hc, hcn, hcX, ha, han, haX, and_false, false_or] at IH ⊢
    simp only [Bool.or_eq_true]
    exact prop_step_h (IH x)
  · have hF : ∀ l : List G.Dart, ¬ H.fband (l.map f) u := fun l =>
      fband_map_of_not _ (fun y h => hXf y (cface_trans hXu h)) l
    have hcn : ¬ H.cface u nX := fun h => hXn (cface_trans hXu h)
    have hcy : ∀ y, ¬ H.cface u (f y) := fun y h => hXf y (cface_trans hXu h)
    have hcX : H.cface u X := cface_symm hXu
    have ha : ∀ z, H.adj u z ↔
        H.cface z (f (G.node x₀)) ∨ H.cface z (f x₀) ∨ H.cface z (f e₀) := fun z => by
      rw [adj_of_cface_left (cface_symm hXu), hadjX]
    have han : H.adj u nX := (ha _).mpr (Or.inl hnX)
    have haX : ¬ H.adj u X := by
      rw [ha]
      rintro (h | h | h) <;> exact hXf _ h
    have hay : H.adj u (f x₀) := (ha _).mpr (Or.inr (Or.inl (cface_refl _ _)))
    have hae : H.adj u (f e₀) := (ha _).mpr (Or.inr (Or.inr (cface_refl _ _)))
    have hRK : ∀ y ∈ R ++ K, ¬ H.adj u (f y) := by
      intro y hy h
      rw [ha, hcf, hcf, hcf] at h
      rw [List.cons_append, List.cons_append, List.cons_append, simple_cons, simple_cons,
        simple_cons] at hs
      rcases h with h | h | h
      · exact hs.1 ⟨y, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy), cface_symm h⟩
      · exact hs.2.1 ⟨y, List.mem_cons_of_mem _ hy, cface_symm h⟩
      · exact hs.2.2.1 ⟨y, hy, cface_symm h⟩
    have e1 : ¬ ∃ y ∈ bmask mr R, H.adj u (f y) := fun ⟨y, hy, h⟩ =>
      hRK y (List.mem_append_left _ (mem_of_mem_bmask hy)) h
    have e2 : ¬ ∃ y ∈ bmask mk K, H.adj u (f y) := fun ⟨y, hy, h⟩ =>
      hRK y (List.mem_append_right _ (mem_of_mem_bmask hy)) h
    simp only [hF, hcn, hcy, hcX, han, haX, hay, hae, e1, e2, and_false, and_true, false_or,
      or_false]
    cases b0 <;> cases b1' <;> cases b2 <;> simp

end StepCore

/-! ### Unfolding `cpmask` along a step -/

private lemma cpmask_cons_r (n : ℕ) (cp : Cprog) (cm : Cfmask) :
    cpmask cm (.r n :: cp) = bmask cm.ring (rot n ((cpmap cp).map.cpring (cpmap cp).pt)) ++
      bmask cm.kernel (cpker cp) := by
  have h := (cpmap cp).map.cpring_ecpR (cpmap cp).pt n
  change (cpmap cp).map.cpring _ = _ at h
  change bmask cm.ring ((cpmap cp).map.cpring ((cpmap cp).map.ecpR (cpmap cp).pt n).pt) ++
    bmask cm.kernel (cpker cp) = _
  rw [h]

private lemma cpmask_cons_y (cp : Cprog) (cm : Cfmask) :
    cpmask cm (.y :: cp) =
      bmask cm.ring (((cpmap cp).map.ecpY (cpmap cp).pt).map.cpring
        ((cpmap cp).map.ecpY (cpmap cp).pt).pt) ++
      bmask cm.kernel ((cpker cp).map ((cpmap cp).map.icpY (cpmap cp).pt)) := rfl

private lemma cpmask_cons_h {cp : Cprog} (hp : (cpmap cp).map.ProperCpring (cpmap cp).pt)
    (cm : Cfmask) :
    cpmask cm (.h :: cp) =
      bmask cm.ring (((cpmap cp).map.ecpH (cpmap cp).pt).map.cpring
        ((cpmap cp).map.ecpH (cpmap cp).pt).pt) ++
      bmask cm.kernel (((cpmap cp).pt :: cpker cp).map ((cpmap cp).map.icpH (cpmap cp).pt)) := by
  have e := cpker_cons_h hp
  unfold cpmask
  rw [e]
  rfl

private lemma cpmap0_adj (x y : cpmap0.Dart) : cpmap0.adj x y ↔ y = !x := by
  constructor
  · rintro ⟨z, hxz, hzy⟩
    rw [cpmap0_cface] at hxz
    have := cpmap0_cface.mp (show cpmap0.cface (cpmap0.edge z) y from hzy)
    rw [← this, ← hxz]
  · rintro rfl
    exact cpmap0.adj_edge x

private lemma cpmap0_fband (l : List cpmap0.Dart) (x : cpmap0.Dart) : cpmap0.fband l x ↔ x ∈ l := by
  constructor
  · rintro ⟨y, hy, h⟩
    rwa [cpmap0_cface.mp h]
  · exact fband_of_mem

/-- Gonthier's `cpmask_adj`, generalized to the empty program as in Gonthier's proof. -/
private lemma cpmask_adj_aux : ∀ {cp : Cprog} {cm : Cfmask}, (cp = [] ∨ configProg cp = true) →
    properCpmask cp cm = true → ∀ x : (cpmap cp).map.Dart,
    ((cpmap cp).map.fband (cpmask (cpadj cm cp) cp) x ↔
      ∃ y ∈ cpmask cm cp, (cpmap cp).map.adj x y)
  | [], ⟨mr, mq⟩, _, hm, x => by
    rw [properCpmask_iff] at hm
    obtain ⟨h1, h2⟩ := hm
    match mr, mq, h1, h2 with
    | [b0, b1], [], _, _ =>
      revert x
      change ∀ x : cpmap0.Dart, cpmap0.fband (bmask [b1, b0] (cpmap0.cpring true) ++
          bmask [] ([] : List cpmap0.Dart)) x ↔
        ∃ y ∈ bmask [b0, b1] (cpmap0.cpring true) ++ bmask [] ([] : List cpmap0.Dart),
          cpmap0.adj x y
      intro x
      rw [cpring0, cpmap0_fband]
      simp only [cpmap0_adj]
      cases b0 <;> cases b1 <;> cases x <;> simp
  | .r n :: cp, ⟨mr, mq⟩, hcp, hm, x => by
    have hcp' : configProg cp = true := by
      rcases hcp with h | h
      · cases h
      · exact h
    have hlen : mr.length = ((cpmap cp).map.cpring (cpmap cp).pt).length := by
      rw [size_ring_cpmap_of_cubic (cubicProg_of_configProg hcp')]
      exact ((properCpmask_iff _ _).mp hm).1
    have hm' : properCpmask cp ⟨rotr n mr, mq⟩ = true := by
      rw [properCpmask_iff] at hm ⊢
      exact ⟨by rw [length_rotr]; exact hm.1, hm.2⟩
    have ih := cpmask_adj_aux (Or.inr hcp') hm'
    have hp' := (properCpmask_iff _ _).mp (cpadj_proper cp _ hm')
    revert x
    change ∀ x : (cpmap cp).map.Dart,
      (cpmap cp).map.fband (cpmask (cpadj ⟨mr, mq⟩ (.r n :: cp)) (.r n :: cp)) x ↔
        ∃ y ∈ cpmask ⟨mr, mq⟩ (.r n :: cp), (cpmap cp).map.adj x y
    intro x
    rw [cpmask_cons_r, cpmask_cons_r]
    have e : cpadj ⟨mr, mq⟩ (.r n :: cp) =
        ⟨rot n (cpadj ⟨rotr n mr, mq⟩ cp).ring, (cpadj ⟨rotr n mr, mq⟩ cp).kernel⟩ := rfl
    rw [e]
    dsimp only
    have p1 := (bmask_rot_perm n (cpadj ⟨rotr n mr, mq⟩ cp).ring
      ((cpmap cp).map.cpring (cpmap cp).pt)
      (by rw [hp'.1, size_ring_cpmap_of_cubic (cubicProg_of_configProg hcp')])).append_right
      (bmask (cpadj ⟨rotr n mr, mq⟩ cp).kernel (cpker cp))
    have p2 := (bmask_rot_perm n (rotr n mr) ((cpmap cp).map.cpring (cpmap cp).pt)
      (by rw [length_rotr, hlen])).append_right (bmask mq (cpker cp))
    rw [rot_rotr] at p2
    rw [fband_of_perm p1]
    exact (ih x).trans ⟨fun ⟨y, hy, h⟩ => ⟨y, p2.mem_iff.mpr hy, h⟩,
      fun ⟨y, hy, h⟩ => ⟨y, p2.mem_iff.mp hy, h⟩⟩
  | .y :: cp, ⟨mr, mq⟩, hcp, hm, x => by
    have hcp' : cp = [] ∨ configProg cp = true := by
      rcases cp with _ | ⟨s, cp⟩
      · exact Or.inl rfl
      · rcases hcp with h | h
        · cases h
        · exact Or.inr h
    have hcub : cubicProg cp = true := by
      rcases hcp' with rfl | h
      · rfl
      · exact cubicProg_of_configProg h
    set G := (cpmap cp).map with hG
    set x₀ := (cpmap cp).pt with hx₀
    have hp : G.ProperCpring x₀ := cpmap_proper hcub
    have hplain : G.Plain := cpmap_plain hcub
    have hR := G.head_proper_cpring x₀ hp
    have hs : G.Simple (G.cpring x₀ ++ cpker cp) := by
      rcases hcp' with rfl | h
      · exact cpmap0_simple
      · exact cpmap_simple h
    have hlenG : (G.cpring x₀).length = cprsize cp := size_ring_cpmap_of_cubic hcub
    have h2 := (G.size_proper_cpring x₀).mp hp
    rw [properCpmask_iff] at hm
    obtain ⟨h1, hk⟩ := hm
    rcases mr with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, mr⟩⟩⟩
    · simp at h1
    · simp [cprsize_y] at h1; omega
    · simp [cprsize_y] at h1; omega
    have hm' : properCpmask cp ⟨b0 :: b2 :: mr, mq⟩ = true := by
      rw [properCpmask_iff]
      simp only [cprsize_y, cpksize_y, List.length_cons] at h1 hk ⊢
      exact ⟨by omega, hk⟩
    have ih := cpmask_adj_aux hcp' hm'
    have hp' := (properCpmask_iff _ _).mp (cpadj_proper cp _ hm')
    rcases hcm : cpadj ⟨b0 :: b2 :: mr, mq⟩ cp with ⟨_ | ⟨a0, _ | ⟨a2, mr'⟩⟩, mq'⟩ <;>
      rw [hcm] at hp' ih <;> simp only [List.length_cons, List.length_nil] at hp'
    · omega
    · omega
    have e : cpadj ⟨b0 :: b1 :: b2 :: mr, mq⟩ (.y :: cp) =
        ⟨(a0 || b1) :: (b0 || b2) :: (a2 || b1) :: mr', mq'⟩ := by
      simp only [cpadj, hcm]
    rw [e, cpmask_cons_y, cpmask_cons_y, cpring_ecpY, hR]
    unfold cpmask at ih
    rw [hR] at ih
    rw [hR] at hs
    refine adj_step_y_core (G.icpY x₀) (G.plain_ecpY x₀ hplain) (G.cface_icpY x₀)
      (G.adj_icpY x₀) (G.cface_node_ecpY x₀) (G.not_cface_ecpY_icpY x₀)
      (G.not_cface_ecpY_node x₀) (G.fband_icpY x₀) (fun u => ?_) hs ih x
    rw [adj_ecpY G x₀ hp, fband_cons, fband_cons, or_iff_left (fband_nil _)]
  | .h :: cp, ⟨mr, mq⟩, hcp, hm, x => by
    have hcp' : configProg cp = true := by
      rcases hcp with h | h
      · cases h
      · exact h
    have hcub := cubicProg_of_configProg hcp'
    set G := (cpmap cp).map with hG
    set x₀ := (cpmap cp).pt with hx₀
    have hp : G.ProperCpring x₀ := cpmap_proper hcub
    have hplain : G.Plain := cpmap_plain hcub
    have hl : G.LongCpring x₀ := cfmap_long hcp'
    have hR := G.head_long_cpring x₀ hl
    have hs : G.Simple (G.cpring x₀ ++ cpker cp) := cpmap_simple hcp'
    have hlenG : (G.cpring x₀).length = cprsize cp := size_ring_cpmap_of_cubic hcub
    have h3 := (G.size_long_cpring x₀).mp hl
    rw [properCpmask_iff] at hm
    obtain ⟨h1, hk⟩ := hm
    rcases mr with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, mr⟩⟩⟩
    · simp at h1; omega
    · simp at h1; omega
    · simp at h1; omega
    rcases mq with _ | ⟨b1', mq⟩
    · simp at hk
    have hm' : properCpmask cp ⟨b0 :: b1' :: b2 :: mr, mq⟩ = true := by
      rw [properCpmask_iff]
      simp only [cprsize_h, cpksize_h, List.length_cons] at h1 hk ⊢
      exact ⟨by omega, by omega⟩
    have ih := cpmask_adj_aux (Or.inr hcp') hm'
    have hp' := (properCpmask_iff _ _).mp (cpadj_proper cp _ hm')
    rcases hcm : cpadj ⟨b0 :: b1' :: b2 :: mr, mq⟩ cp with
      ⟨_ | ⟨a0, _ | ⟨a1, _ | ⟨a2, mr'⟩⟩⟩, mq'⟩ <;>
      rw [hcm] at hp' ih <;> simp only [List.length_cons, List.length_nil] at hp'
    · omega
    · omega
    · omega
    have e : cpadj ⟨b0 :: b1 :: b2 :: mr, b1' :: mq⟩ (.h :: cp) =
        ⟨(a0 || b1) :: (b0 || b1' || b2) :: (a2 || b1) :: mr', (a1 || b1) :: mq'⟩ := by
      simp only [cpadj, hcm, List.headD_cons]
    rw [e, cpmask_cons_h hp, cpmask_cons_h hp, cpring_ecpH G x₀ hp, hR]
    unfold cpmask at ih
    rw [hR] at ih
    rw [hR] at hs
    refine adj_step_h_core (G.icpH x₀) (G.plain_ecpH x₀ hplain) (G.cface_icpH x₀)
      (G.adj_icpH x₀) (G.cface_node_ecpH x₀ hp) (G.not_cface_ecpH_icpH x₀ hp)
      (G.not_cface_ecpH_node x₀ hp) (G.fband_icpH x₀) (fun u => ?_) hs ih x
    rw [adj_ecpH G x₀ hp, fband_cons, fband_cons, fband_cons, or_iff_left (fband_nil _)]
  | .r' :: _, _, hcp, _, _ => by rcases hcp with h | h <;> simp [configProg] at h
  | .u :: _, _, hcp, _, _ => by rcases hcp with h | h <;> simp [configProg] at h
  | .k :: _, _, hcp, _, _ => by rcases hcp with h | h <;> simp [configProg] at h
  | .a :: _, _, hcp, _, _ => by rcases hcp with h | h <;> simp [configProg] at h

/-- Gonthier's `cpmask_adj`: a dart lies in a face of a dart selected by `cpadj cm cp` if and
only if it is adjacent to a dart selected by `cm`. -/
theorem cpmask_adj {cp : Cprog} {cm : Cfmask} (hcp : configProg cp = true)
    (hm : properCpmask cp cm = true) (x : (cpmap cp).map.Dart) :
    (cpmap cp).map.fband (cpmask (cpadj cm cp) cp) x ↔
      ∃ y ∈ cpmask cm cp, (cpmap cp).map.adj x y :=
  cpmask_adj_aux (Or.inr hcp) hm x

/-! ### Edge closures -/

namespace Hypermap

variable {G : Hypermap}

private lemma insertE_eq_flatMap (l : List G.Dart) :
    G.insertE l = l.flatMap fun x => [x, G.edge x] := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [insertE, ih]

private lemma insertE_perm {l l' : List G.Dart} (h : l.Perm l') :
    (G.insertE l).Perm (G.insertE l') := by
  rw [insertE_eq_flatMap, insertE_eq_flatMap]
  exact h.flatMap_right _

private lemma insertE_map' {H : Hypermap} (f : G.Dart → H.Dart)
    (hf : ∀ x, H.edge (f x) = f (G.edge x)) (l : List G.Dart) :
    H.insertE (l.map f) = (G.insertE l).map f := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [insertE, ih, hf]

private lemma mem_insertE_of_mem {l : List G.Dart} {x : G.Dart} (h : x ∈ l) :
    x ∈ G.insertE l := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih h))

private lemma insertE_sublist {l l' : List G.Dart} (h : l.Sublist l') :
    (G.insertE l).Sublist (G.insertE l') := by
  induction h with
  | slnil => exact .slnil
  | cons a _ ih => exact (ih.cons _).cons _
  | cons_cons a _ ih => exact (ih.cons_cons _).cons_cons _

private lemma fband_insertE_cons (x : G.Dart) (l : List G.Dart) (u : G.Dart) :
    G.fband (G.insertE (x :: l)) u ↔
      G.cface u x ∨ G.cface u (G.edge x) ∨ G.fband (G.insertE l) u := by
  simp only [insertE, fband_cons]

end Hypermap

/-! ### Distinct edges of the ring and the kernel transversal -/

/-- Gonthier's `insertE_icpY`. -/
lemma insertE_icpY (G : Hypermap) (x₀ : G.Dart) (l : List G.Dart) :
    (G.ecpY x₀).map.insertE (l.map (G.icpY x₀)) = (G.insertE l).map (G.icpY x₀) :=
  Hypermap.insertE_map' (G.icpY x₀) (fun _ => rfl) l

/-- Gonthier's `insertE_icpH`. -/
lemma insertE_icpH (G : Hypermap) (x₀ : G.Dart) (l : List G.Dart) :
    (G.ecpH x₀).map.insertE (l.map (G.icpH x₀)) = (G.insertE l).map (G.icpH x₀) :=
  Hypermap.insertE_map' (G.icpH x₀) (fun _ => rfl) l

namespace Hypermap

variable (G : Hypermap) (x₀ : G.Dart)

private lemma uniq_step_y (L : List G.Dart) (hL : (G.insertE (G.cpring x₀ ++ L)).Nodup) :
    ((G.ecpY x₀).map.insertE ((G.ecpY x₀).map.cpring (G.ecpY x₀).pt ++
      (G.node x₀ :: L).map (G.icpY x₀))).Nodup := by
  rw [cpring_ecpY, node_ecpY]
  rw [G.head_cpring x₀] at hL
  set T := (G.cpring x₀).tail
  have hperm : (T ++ G.node x₀ :: L).Perm (G.node x₀ :: T ++ L) := List.perm_middle
  have hN : (G.insertE (T ++ G.node x₀ :: L)).Nodup := (insertE_perm hperm).nodup_iff.mpr hL
  have e : (G.ecpY x₀).map.insertE ((icp icpXe : (G.ecpY x₀).map.Dart) :: (G.ecpY x₀).pt ::
      T.map (G.icpY x₀) ++ (G.node x₀ :: L).map (G.icpY x₀)) =
      icp icpXe :: icp icpX :: icpX :: icpXe ::
        (G.insertE (T ++ G.node x₀ :: L)).map (G.icpY x₀) := by
    rw [List.cons_append, List.cons_append, ← List.map_append, insertE, insertE, insertE_icpY]
    rfl
  rw [e]
  have hinj := (List.nodup_map_iff (G.icpY_inj x₀)).mpr hN
  simp only [List.nodup_cons, List.mem_cons, List.mem_map, reduceCtorEq, EcpDart.icp.injEq,
    false_or, and_true, hinj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨a, -, h⟩ <;> cases h

private lemma uniq_step_h (hp : G.ProperCpring x₀) (L : List G.Dart)
    (hL : (G.insertE (G.cpring x₀ ++ L)).Nodup) :
    ((G.ecpH x₀).map.insertE ((G.ecpH x₀).map.cpring (G.ecpH x₀).pt ++
      ((G.ecpH x₀).map.face (G.ecpH x₀).pt :: (G.node x₀ :: x₀ :: L).map (G.icpH x₀)))).Nodup := by
  rw [cpring_ecpH G x₀ hp, node_ecpH G x₀ hp, node_ecpY, face_ecpH_pt]
  rw [G.head_proper_cpring x₀ hp] at hL
  set T := (G.cpring x₀).drop 2
  have hperm : (T ++ G.node x₀ :: x₀ :: L).Perm (G.node x₀ :: x₀ :: T ++ L) :=
    List.perm_middle.trans (List.Perm.cons _ List.perm_middle)
  have hN : (G.insertE (T ++ G.node x₀ :: x₀ :: L)).Nodup :=
    (insertE_perm hperm).nodup_iff.mpr hL
  have hinj := (List.nodup_map_iff (G.icpH_inj x₀)).mpr hN
  have e : ((G.ecpH x₀).map.insertE ((icp (icp icpXe) : (G.ecpH x₀).map.Dart) ::
      (G.ecpH x₀).pt :: T.map (G.icpH x₀) ++
      ((icp (G.ecpY x₀).pt : (G.ecpH x₀).map.Dart) ::
        (G.node x₀ :: x₀ :: L).map (G.icpH x₀)))).Perm
      (icp (icp icpXe) :: icp (icp icpX) :: icpX :: icpXe :: icp icpX :: icp icpXe ::
        (G.insertE (T ++ G.node x₀ :: x₀ :: L)).map (G.icpH x₀)) := by
    rw [List.cons_append, List.cons_append, insertE, insertE, insertE_append, insertE,
      insertE_icpH, insertE_icpH, insertE_append, List.map_append]
    refine List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ ?_)))
    exact List.perm_middle.trans (List.Perm.cons _ List.perm_middle)
  rw [e.nodup_iff]
  simp only [List.nodup_cons, List.mem_cons, List.mem_map, reduceCtorEq, EcpDart.icp.injEq,
    false_or, and_true, hinj]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro ⟨a, -, h⟩ <;> cases h

end Hypermap

private theorem uniq_ctrenum_aux : ∀ {cp : Cprog}, configProg cp = true →
    ((cpmap cp).map.insertE ((cpmap cp).map.cpring (cpmap cp).pt ++ ctrenum cp)).Nodup
  | .r n :: cp, hcp => by
    have ih := uniq_ctrenum_aux (cp := cp) hcp
    have h := (cpmap cp).map.cpring_ecpR (cpmap cp).pt n
    change (cpmap cp).map.cpring _ = _ at h
    change ((cpmap cp).map.insertE ((cpmap cp).map.cpring
      ((cpmap cp).map.ecpR (cpmap cp).pt n).pt ++ ctrenum cp)).Nodup
    rw [h]
    exact (Hypermap.insertE_perm ((rot_perm _ _).append_right _)).nodup_iff.mpr ih
  | [.y], _ => by
    change ((cpmap0.ecpY true).map.insertE ((cpmap0.ecpY true).map.cpring
      (cpmap0.ecpY true).pt ++ ([] : List (cpmap0.ecpY true).map.Dart))).Nodup
    rw [List.append_nil, cpring_ecpY, cpring0, node_ecpY]
    change [icp icpXe, icp icpX, icpX, icpXe, icp (icp true), icp (icp false)].Nodup
    decide
  | .y :: s :: cp, hcp => by
    have ih := uniq_ctrenum_aux (cp := s :: cp) hcp
    exact (cpmap (s :: cp)).map.uniq_step_y _ _ ih
  | .h :: cp, hcp => by
    have ih := uniq_ctrenum_aux (cp := cp) hcp
    exact (cpmap cp).map.uniq_step_h _ (cpmap_proper (cubicProg_of_configProg hcp)) _ ih
  | [], hcp => by simp [configProg] at hcp
  | .r' :: _, hcp => by simp [configProg] at hcp
  | .u :: _, hcp => by simp [configProg] at hcp
  | .k :: _, hcp => by simp [configProg] at hcp
  | .a :: _, hcp => by simp [configProg] at hcp

/-- Gonthier's `uniq_ctrenum`: the edges of the ring and of the kernel edge transversal of the map
of a configuration program are all distinct. -/
theorem uniq_ctrenum {cp : Cprog} (hcp : configProg cp = true) :
    ((cpmap cp).map.insertE ((cpmap cp).map.cpring (cpmap cp).pt ++ ctrenum cp)).Nodup :=
  uniq_ctrenum_aux hcp

/-! ### Contract bands -/

namespace Hypermap

variable (G : Hypermap) (x₀ : G.Dart)

private lemma face_icpH_edge_node (hp : G.ProperCpring x₀) :
    (G.ecpH x₀).map.face (G.icpH x₀ (G.edge (G.node x₀))) =
      (G.ecpH x₀).map.edge ((G.ecpH x₀).map.face (G.ecpH x₀).pt) := by
  have hp' : ¬ x₀ = G.node x₀ := hp
  have hp'' : ¬ G.node x₀ = x₀ := fun h => hp' h.symm
  simp [ecpH, ecpY, ecpUMap, ecpNMap, ecpNFace, ecpEdge, ecpUFace, ecpUNode, ecpNNode,
    LongCpring, G.face_edge_node, hp', hp'', G.edge_injective.eq_iff]

private lemma cface_edge_face_ecpH (hp : G.ProperCpring x₀) :
    (G.ecpH x₀).map.cface ((G.ecpH x₀).map.edge ((G.ecpH x₀).map.face (G.ecpH x₀).pt))
      (G.icpH x₀ x₀) := by
  rw [← face_icpH_edge_node G x₀ hp]
  refine cface_trans (cface_symm ((G.ecpH x₀).map.cface_face _)) ?_
  rw [cface_icpH]
  have e : G.face (G.edge (G.node x₀)) = x₀ := G.face_edge_node x₀
  conv_rhs => rw [← e]
  exact G.cface_face _

end Hypermap

section BandCore

variable {G H : Hypermap} {x₀ : G.Dart} (f : G.Dart → H.Dart) {nX X : H.Dart}

private lemma cface_edge_node_iff (x : G.Dart) :
    G.cface x (G.edge (G.node x₀)) ↔ G.cface x x₀ := by
  have h : G.cface (G.edge (G.node x₀)) x₀ := by
    conv_rhs => rw [← G.face_edge_node x₀]
    exact G.cface_face _
  exact ⟨fun h' => cface_trans h' h, fun h' => cface_trans h' (cface_symm h)⟩

/-- The combinatorial core of the `Y` step of Gonthier's `ctrband_correct`. -/
private lemma band_step_y_core (hcf : ∀ x y, H.cface (f x) (f y) ↔ G.cface x y)
    (hedge : ∀ x, H.edge (f x) = f (G.edge x)) (hnX : H.cface nX (f (G.node x₀)))
    (hXf : ∀ y, ¬ H.cface X (f y)) (hXn : ¬ H.cface X nX)
    (hcover : ∀ u, (∃ x, H.cface u (f x)) ∨ H.cface X u)
    {L R K : List G.Dart} {b1 a0 a1 : Bool} {cm mr mk : List Bool}
    (IH : ∀ x, G.fband (G.insertE (bmask cm L)) x ↔
      G.fband (bmask (a0 :: a1 :: mr) (G.node x₀ :: x₀ :: R) ++ bmask mk K) x)
    (u : H.Dart) :
    H.fband (H.insertE (bmask (b1 :: cm) ((G.node x₀ :: L).map f))) u ↔
      H.fband (bmask ((b1 || a0) :: false :: (b1 || a1) :: mr) (nX :: X :: f x₀ :: R.map f) ++
        bmask mk (K.map f)) u := by
  rw [← map_bmask, insertE_map' f hedge]
  simp only [← map_bmask, fband_append, fband_bmask_cons]
  rcases hcover u with ⟨x, hux⟩ | hXu
  · have hF := fun l => fband_map_iff f hcf hux l
    have hc : ∀ y, H.cface u (f y) ↔ G.cface x y := fun y =>
      ⟨fun h => (hcf x y).mp (cface_trans (cface_symm hux) h),
        fun h => cface_trans hux ((hcf x y).mpr h)⟩
    have hcn : H.cface u nX ↔ G.cface x (G.node x₀) := by
      rw [← hc]; exact ⟨fun h => cface_trans h hnX, fun h => cface_trans h (cface_symm hnX)⟩
    have hcX : ¬ H.cface u X := fun h => hXf x (cface_trans (cface_symm h) hux)
    simp only [hF, hc, hcn, hcX, and_false, false_or]
    have hx := IH x
    simp only [fband_append, fband_bmask_cons] at hx
    cases b1
    · simp only [bmask_cons_cons, Bool.false_eq_true, ↓reduceIte, hx, Bool.false_or]
    · simp only [bmask_cons_cons, ↓reduceIte, fband_insertE_cons, cface_edge_node_iff, hx,
        Bool.true_or, true_and]
      cases a0 <;> cases a1 <;> simp [or_assoc, or_comm, or_left_comm]
  · have hF : ∀ l : List G.Dart, ¬ H.fband (l.map f) u := fun l =>
      fband_map_of_not _ (fun y h => hXf y (cface_trans hXu h)) l
    have hcn : ¬ H.cface u nX := fun h => hXn (cface_trans hXu h)
    have hcy : ¬ H.cface u (f x₀) := fun h => hXf x₀ (cface_trans hXu h)
    simp only [hF, hcn, hcy, and_false, or_false, Bool.false_eq_true, false_and]

/-- The combinatorial core of the `H` step of Gonthier's `ctrband_correct`. -/
private lemma band_step_h_core (hcf : ∀ x y, H.cface (f x) (f y) ↔ G.cface x y)
    (hedge : ∀ x, H.edge (f x) = f (G.edge x)) (hnX : H.cface nX (f (G.node x₀)))
    (hXf : ∀ y, ¬ H.cface X (f y)) (hXn : ¬ H.cface X nX)
    (hcover : ∀ u, (∃ x, H.cface u (f x)) ∨ H.cface X u) {fX : H.Dart}
    (hfX : H.cface X fX) (hefX : H.cface (H.edge fX) (f x₀))
    {L R K : List G.Dart} {b0 b1 b2 a0 a1 a2 : Bool} {cm mr mk : List Bool}
    (IH : ∀ x, G.fband (G.insertE (bmask cm L)) x ↔
      G.fband (bmask (a0 :: a1 :: a2 :: mr) (G.node x₀ :: x₀ :: G.face (G.edge x₀) :: R) ++
        bmask mk K) x)
    (u : H.Dart) :
    H.fband (H.insertE (bmask (b1 :: b0 :: b2 :: cm)
        (fX :: (G.node x₀ :: x₀ :: L).map f))) u ↔
      H.fband (bmask ((b0 || a0) :: b1 :: (b2 || a2) :: mr)
          (nX :: X :: f (G.face (G.edge x₀)) :: R.map f) ++
        bmask ((b0 || b1 || b2 || a1) :: mk) (f x₀ :: K.map f)) u := by
  have hL : ∀ c : Bool, H.fband (H.insertE (bmask (c :: b0 :: b2 :: cm)
      (fX :: (G.node x₀ :: x₀ :: L).map f))) u ↔
      (c = true ∧ (H.cface u fX ∨ H.cface u (H.edge fX))) ∨
        H.fband ((G.insertE (bmask (b0 :: b2 :: cm) (G.node x₀ :: x₀ :: L))).map f) u := by
    intro c
    cases c
    · rw [bmask_cons_cons]
      simp only [Bool.false_eq_true, ↓reduceIte, false_and, false_or]
      rw [← map_bmask, insertE_map' f hedge]
    · rw [bmask_cons_cons]
      simp only [↓reduceIte, true_and]
      rw [fband_insertE_cons, ← map_bmask, insertE_map' f hedge, or_assoc]
  rw [hL]
  simp only [fband_append, fband_bmask_cons, ← map_bmask]
  rcases hcover u with ⟨x, hux⟩ | hXu
  · have hF := fun l => fband_map_iff f hcf hux l
    have hc : ∀ y, H.cface u (f y) ↔ G.cface x y := fun y =>
      ⟨fun h => (hcf x y).mp (cface_trans (cface_symm hux) h),
        fun h => cface_trans hux ((hcf x y).mpr h)⟩
    have hcn : H.cface u nX ↔ G.cface x (G.node x₀) := by
      rw [← hc]; exact ⟨fun h => cface_trans h hnX, fun h => cface_trans h (cface_symm hnX)⟩
    have hcX : ¬ H.cface u X := fun h => hXf x (cface_trans (cface_symm h) hux)
    have hcfX : ¬ H.cface u fX := fun h => hcX (cface_trans h (cface_symm hfX))
    have hcefX : H.cface u (H.edge fX) ↔ G.cface x x₀ := by
      rw [← hc]; exact ⟨fun h => cface_trans h hefX, fun h => cface_trans h (cface_symm hefX)⟩
    simp only [hF, hc, hcn, hcX, hcfX, hcefX, and_false, false_or]
    have hx := IH x
    simp only [fband_append, fband_bmask_cons, cface_face_right] at hx
    simp only [bmask_cons_cons, cface_face_right]
    cases b0 <;> cases b2 <;>
      simp only [↓reduceIte, Bool.false_eq_true, fband_insertE_cons, cface_edge_node_iff,
        hx] <;>
      cases a0 <;> cases a1 <;> cases a2 <;> cases b1 <;> simp [or_assoc, or_comm, or_left_comm]
  · have hF : ∀ l : List G.Dart, ¬ H.fband (l.map f) u := fun l =>
      fband_map_of_not _ (fun y h => hXf y (cface_trans hXu h)) l
    have hcn : ¬ H.cface u nX := fun h => hXn (cface_trans hXu h)
    have hcy : ∀ y, ¬ H.cface u (f y) := fun y h => hXf y (cface_trans hXu h)
    have hcX : H.cface u X := cface_symm hXu
    have hcfX : H.cface u fX := cface_trans hcX hfX
    have hcefX : ¬ H.cface u (H.edge fX) := fun h => hcy x₀ (cface_trans h hefX)
    simp only [hF, hcn, hcy, hcX, hcfX, hcefX, and_false, false_or, or_false, and_true]

end BandCore

private theorem ctrband_correct_aux : ∀ {cm : List Bool} {cp : Cprog}, cm.length = ctrmsize cp →
    configProg cp = true → ∀ x : (cpmap cp).map.Dart,
    ((cpmap cp).map.fband ((cpmap cp).map.insertE (bmask cm (ctrenum cp))) x ↔
      (cpmap cp).map.fband (cpmask (ctrband cm cp) cp) x)
  | cm, .r n :: cp, hcm, hcp, x => by
    have ih := ctrband_correct_aux (cm := cm) (cp := cp) hcm hcp
    have hpr := (properCpmask_iff _ _).mp (ctrband_proper cp cm hcm hcp)
    revert x
    change ∀ x : (cpmap cp).map.Dart,
      (cpmap cp).map.fband ((cpmap cp).map.insertE (bmask cm (ctrenum cp))) x ↔
        (cpmap cp).map.fband (cpmask (ctrband cm (.r n :: cp)) (.r n :: cp)) x
    intro x
    rw [cpmask_cons_r]
    have e : ctrband cm (.r n :: cp) = ⟨rot n (ctrband cm cp).ring, (ctrband cm cp).kernel⟩ := rfl
    rw [e]
    dsimp only
    have hlen : (ctrband cm cp).ring.length = ((cpmap cp).map.cpring (cpmap cp).pt).length := by
      rw [hpr.1, size_ring_cpmap_of_cubic (cubicProg_of_configProg (cp := cp) hcp)]
    have p1 := (bmask_rot_perm n (ctrband cm cp).ring ((cpmap cp).map.cpring (cpmap cp).pt)
      hlen).append_right (bmask (ctrband cm cp).kernel (cpker cp))
    exact (ih x).trans (fband_of_perm p1 x).symm
  | cm, [.y], _, _, x => by
    have e1 : bmask cm (ctrenum [.y]) = [] := bmask_nil_right _
    have e2 : cpmask (ctrband cm [.y]) [.y] = [] := by
      unfold cpmask
      rw [show ctrband cm [.y] = ⟨List.replicate 3 false, []⟩ from rfl]
      dsimp only
      rw [bmask_replicate_false, bmask_nil_left]
      rfl
    rw [e1, e2]
    exact iff_of_false (fband_nil _) (fband_nil _)
  | b1 :: cm, .y :: s :: cp, hcm, hcp, x => by
    have hcm' : cm.length = ctrmsize (s :: cp) := by
      simp only [ctrmsize, List.length_cons] at hcm; omega
    have ih := ctrband_correct_aux (cm := cm) (cp := s :: cp) hcm' hcp
    have hpr := (properCpmask_iff _ _).mp (ctrband_proper (s :: cp) cm hcm' hcp)
    have h3 := three_le_cprsize (cp := s :: cp) hcp
    set G := (cpmap (s :: cp)).map with hG
    set x₀ := (cpmap (s :: cp)).pt with hx₀
    have hcub := cubicProg_of_configProg (cp := s :: cp) hcp
    have hp : G.ProperCpring x₀ := cpmap_proper hcub
    have hR := G.head_proper_cpring x₀ hp
    rcases hcb : ctrband cm (s :: cp) with ⟨_ | ⟨a0, _ | ⟨a1, mr⟩⟩, mk⟩ <;>
      rw [hcb] at hpr ih <;> simp only [List.length_cons, List.length_nil] at hpr
    · omega
    · omega
    have e : ctrband (b1 :: cm) (.y :: s :: cp) =
        ⟨(b1 || a0) :: false :: (b1 || a1) :: mr, mk⟩ := by
      simp only [ctrband, hcb]
    rw [e, cpmask_cons_y, cpring_ecpY, hR]
    unfold cpmask at ih
    rw [hR] at ih
    exact band_step_y_core (G.icpY x₀) (G.cface_icpY x₀) (fun _ => rfl) (G.cface_node_ecpY x₀)
      (G.not_cface_ecpY_icpY x₀) (G.not_cface_ecpY_node x₀) (G.fband_icpY x₀) ih x
  | b1 :: b0 :: b2 :: cm, .h :: cp, hcm, hcp, x => by
    have hcm' : cm.length = ctrmsize cp := by
      simp only [ctrmsize, List.length_cons] at hcm; omega
    have ih := ctrband_correct_aux (cm := cm) (cp := cp) hcm' hcp
    have hpr := (properCpmask_iff _ _).mp (ctrband_proper cp cm hcm' hcp)
    have h3 := three_le_cprsize (cp := cp) hcp
    set G := (cpmap cp).map with hG
    set x₀ := (cpmap cp).pt with hx₀
    have hcub := cubicProg_of_configProg hcp
    have hp : G.ProperCpring x₀ := cpmap_proper hcub
    have hl : G.LongCpring x₀ := cfmap_long hcp
    have hR := G.head_long_cpring x₀ hl
    rcases hcb : ctrband cm cp with ⟨_ | ⟨a0, _ | ⟨a1, _ | ⟨a2, mr⟩⟩⟩, mk⟩ <;>
      rw [hcb] at hpr ih <;> simp only [List.length_cons, List.length_nil] at hpr
    · omega
    · omega
    · omega
    have e : ctrband (b1 :: b0 :: b2 :: cm) (.h :: cp) =
        ⟨(b0 || a0) :: b1 :: (b2 || a2) :: mr, (b0 || b1 || b2 || a1) :: mk⟩ := by
      simp only [ctrband, hcb]
    rw [e, cpmask_cons_h hp, cpring_ecpH G x₀ hp, hR]
    unfold cpmask at ih
    rw [hR] at ih
    exact band_step_h_core (G.icpH x₀) (G.cface_icpH x₀) (fun _ => rfl)
      (G.cface_node_ecpH x₀ hp) (G.not_cface_ecpH_icpH x₀ hp) (G.not_cface_ecpH_node x₀ hp)
      (G.fband_icpH x₀) ((G.ecpH x₀).map.cface_face _) (G.cface_edge_face_ecpH x₀ hp) ih x
  | [], .y :: _ :: _, hcm, _, _ => by simp [ctrmsize] at hcm
  | [], .h :: _, hcm, _, _ => by simp [ctrmsize] at hcm
  | [_], .h :: _, hcm, _, _ => by simp [ctrmsize] at hcm
  | [_, _], .h :: _, hcm, _, _ => by simp [ctrmsize] at hcm
  | _, [], _, hcp, _ => by simp [configProg] at hcp
  | _, .r' :: _, _, hcp, _ => by simp [configProg] at hcp
  | _, .u :: _, _, hcp, _ => by simp [configProg] at hcp
  | _, .k :: _, _, hcp, _ => by simp [configProg] at hcp
  | _, .a :: _, _, hcp, _ => by simp [configProg] at hcp

/-- Gonthier's `ctrband_correct` (the band part; properness is `ctrband_proper`): the contract
band `ctrband cm cp` selects exactly the faces incident to the contract edges selected by
`cm`. -/
theorem ctrband_correct {cm : List Bool} {cp : Cprog} (hcm : cm.length = ctrmsize cp)
    (hcp : configProg cp = true) (x : (cpmap cp).map.Dart) :
    (cpmap cp).map.fband ((cpmap cp).map.insertE (bmask cm (ctrenum cp))) x ↔
      (cpmap cp).map.fband (cpmask (ctrband cm cp) cp) x :=
  ctrband_correct_aux hcm hcp x

/-! ### Sparse contracts -/

namespace Hypermap

variable {G : Hypermap}

private lemma sparse_perm {l l' : List G.Dart} (h : l.Perm l') : G.Sparse l ↔ G.Sparse l' :=
  h.pairwise_iff fun h' h'' => h' (cnode_symm h'')

private lemma cnode_iff_of_cycle3 {a b c : G.Dart} (h1 : G.node a = b) (h2 : G.node b = c)
    (h3 : G.node c = a) (d : G.Dart) : G.cnode a d ↔ d = a ∨ d = b ∨ d = c := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := G.cnode_iff_exists_iterate.mp h
    have hper : Function.IsPeriodicPt G.node 3 a := by
      change G.node (G.node (G.node a)) = a
      rw [h1, h2, h3]
    rw [← hper.iterate_mod_apply]
    have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases this with h | h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (by change G.node (G.node a) = c; rw [h1, h2]))
  · rintro (rfl | rfl | rfl)
    · exact cnode_refl _ _
    · rw [← h1]; exact G.cnode_node a
    · rw [← h2, ← h1]; exact cnode_trans (G.cnode_node a) (G.cnode_node _)

private lemma cnode_map_of_off {H : Hypermap} (f : G.Dart → H.Dart) (hinj : Function.Injective f)
    (P : G.Dart → Prop) (hP : ∀ z, P z → P (G.node z))
    (hnode : ∀ z, P z → H.node (f z) = f (G.node z)) {x : G.Dart} (hx : P x) (y : G.Dart) :
    H.cnode (f x) (f y) ↔ G.cnode x y := by
  have hit : ∀ n, P (G.node^[n] x) ∧ H.node^[n] (f x) = f (G.node^[n] x) := by
    intro n
    induction n with
    | zero => exact ⟨hx, rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.2, hnode _ ih.1]
      exact ⟨hP _ ih.1, rfl⟩
  rw [cnode_iff_exists_iterate, cnode_iff_exists_iterate]
  refine exists_congr fun n => ?_
  rw [(hit n).2]
  exact hinj.eq_iff

end Hypermap

namespace Hypermap

variable (G : Hypermap) (x₀ : G.Dart)

private lemma node_icpY_node_ecpY :
    (G.ecpY x₀).map.node (G.icpY x₀ (G.node x₀)) = (G.ecpY x₀).map.edge
      ((G.ecpY x₀).map.node (G.ecpY x₀).pt) := by
  rw [node_ecpY]
  simp [ecpY, ecpUMap, ecpNMap, ecpNNode, ecpUNode, ecpEdge]

private lemma node_edge_node_ecpY :
    (G.ecpY x₀).map.node ((G.ecpY x₀).map.edge ((G.ecpY x₀).map.node (G.ecpY x₀).pt)) =
      (G.ecpY x₀).map.edge (G.ecpY x₀).pt := by
  rw [node_ecpY]
  simp [ecpY, ecpUMap, ecpNMap, ecpNNode, ecpEdge]

private lemma node_edge_ecpY :
    (G.ecpY x₀).map.node ((G.ecpY x₀).map.edge (G.ecpY x₀).pt) = G.icpY x₀ (G.node x₀) := by
  simp [ecpY, ecpUMap, ecpNMap, ecpNNode, ecpEdge, ecpUFace, icpY]

private lemma node_icpH_ecpH (hp : G.ProperCpring x₀) :
    (G.ecpH x₀).map.node (G.icpH x₀ x₀) = (G.ecpH x₀).map.face (G.ecpH x₀).pt := by
  have hp' : ¬ x₀ = G.node x₀ := hp
  simp [ecpH, ecpY, ecpUMap, ecpNMap, ecpNNode, ecpNFace, ecpUNode, ecpEdge, ecpUFace, LongCpring,
    hp']

private lemma node_face_ecpH :
    (G.ecpH x₀).map.node ((G.ecpH x₀).map.face (G.ecpH x₀).pt) =
      (G.ecpH x₀).map.edge (G.ecpH x₀).pt := by
  simp [ecpH, ecpY, ecpUMap, ecpNMap, ecpNNode, ecpNFace, ecpEdge]

private lemma node_edge_ecpH (hp : G.ProperCpring x₀) :
    (G.ecpH x₀).map.node ((G.ecpH x₀).map.edge (G.ecpH x₀).pt) = G.icpH x₀ x₀ := by
  have hp' : ¬ x₀ = G.node x₀ := hp
  simp [ecpH, ecpY, ecpUMap, ecpNMap, ecpNNode, ecpNFace, ecpUNode, ecpEdge, ecpUFace, icpH,
    LongCpring, hp', G.face_edge_node]

private lemma node_icpH_node_ecpH (hp : G.ProperCpring x₀) :
    (G.ecpH x₀).map.node (G.icpH x₀ (G.node x₀)) = (G.ecpH x₀).map.edge
      ((G.ecpH x₀).map.node (G.ecpH x₀).pt) := by
  rw [node_ecpH G x₀ hp, node_ecpY]
  simp [ecpH, ecpY, ecpUMap, ecpNMap, ecpNNode, ecpUNode, ecpEdge]

private lemma node_edge_node_ecpH (hp : G.ProperCpring x₀) :
    (G.ecpH x₀).map.node ((G.ecpH x₀).map.edge ((G.ecpH x₀).map.node (G.ecpH x₀).pt)) =
      (G.ecpH x₀).map.edge ((G.ecpH x₀).map.face (G.ecpH x₀).pt) := by
  rw [node_ecpH G x₀ hp, node_ecpY]
  simp [ecpH, ecpY, ecpUMap, ecpNMap, ecpNNode, ecpNFace, ecpEdge, ecpUFace]

private lemma node_edge_face_ecpH :
    (G.ecpH x₀).map.node ((G.ecpH x₀).map.edge ((G.ecpH x₀).map.face (G.ecpH x₀).pt)) =
      G.icpH x₀ (G.node x₀) := by
  simp [ecpH, ecpY, ecpUMap, ecpNMap, ecpNNode, ecpNFace, ecpUNode, ecpEdge, ecpUFace, icpH]

end Hypermap

section SparseCore

/-- The singleton selected by a bit: `[y]` if `b`, `[]` otherwise. -/
private def sel1 {α : Type*} (b : Bool) (y : α) : List α := if b then [y] else []

private lemma bmask_cons_sel1 {α : Type*} (b : Bool) (m : List Bool) (y : α) (s : List α) :
    bmask (b :: m) (y :: s) = sel1 b y ++ bmask m s := by
  cases b <;> rfl

private lemma map_sel1 {α β : Type*} (g : α → β) (b : Bool) (y : α) :
    (sel1 b y).map g = sel1 b (g y) := by
  cases b <;> rfl

private lemma mem_sel1 {α : Type*} {b : Bool} {y a : α} (h : a ∈ sel1 b y) : a = y := by
  cases b <;> simp_all [sel1]

private lemma insertE_sel1 {G : Hypermap} (b : Bool) (y : G.Dart) :
    G.insertE (sel1 b y) = sel1 b y ++ sel1 b (G.edge y) := by
  cases b <;> rfl

private lemma pairwise_sel1_of_nsp {α : Type*} {r : α → α → Prop} {b1 b2 b3 : Bool}
    (h : nsp b1 b2 b3 = false) (a1 a2 a3 : α) :
    (sel1 b1 a1 ++ sel1 b2 a2 ++ sel1 b3 a3).Pairwise r := by
  cases b1 <;> cases b2 <;> cases b3 <;> simp [nsp] at h <;> simp [sel1]

private lemma perm_of_count {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (h : ∀ a, l₁.count a = l₂.count a) : l₁.Perm l₂ :=
  List.perm_iff_count.mpr h

variable {G H : Hypermap} {x₀ : G.Dart} (f : G.Dart → H.Dart)

/-- The node structure of the `Y` step in Gonthier's `sparse_cfctr`, for the contract edges listed
in a convenient order. -/
private lemma sparse_sel_y (hinj : Function.Injective f) {X nX eX enX : H.Dart} {R : List G.Dart}
    (hringH : ∀ d, H.cnode X d → d = nX ∨ d = X ∨ d ∈ (x₀ :: R).map f)
    (hringG : ∀ z ∈ G.node x₀ :: x₀ :: R, G.cnode x₀ z) (hnx : G.node x₀ ∉ x₀ :: R)
    (hcnf : ∀ z y, ¬ G.cnode x₀ z → H.cnode (f z) (f y) → G.cnode z y)
    (hcyc : ∀ d, H.cnode (f (G.node x₀)) d ↔ d = f (G.node x₀) ∨ d = enX ∨ d = eX)
    (hdist : [nX, X, eX, enX].Nodup) (hdf : ∀ z, f z ∉ [nX, X, eX, enX])
    {b1 b2 b3 : Bool} (hnsp : nsp b1 b2 b3 = false) {P : List G.Dart} (hP : G.Sparse (x₀ :: P)) :
    H.Sparse (X :: (sel1 b1 enX ++ sel1 b2 eX ++ sel1 b3 (f (G.node x₀)) ++ P.map f)) := by
  unfold Sparse at hP ⊢
  rw [List.pairwise_cons] at hP
  obtain ⟨hoff, hPP⟩ := hP
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hdist
  have hdf' : ∀ z, f z ≠ nX ∧ f z ≠ X ∧ f z ≠ eX ∧ f z ≠ enX := fun z => by
    have := hdf z
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this
    exact this
  have hS : ∀ a ∈ sel1 b1 enX ++ sel1 b2 eX ++ sel1 b3 (f (G.node x₀)),
      a = enX ∨ a = eX ∨ a = f (G.node x₀) := by
    intro a ha
    simp only [List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · exact Or.inl (mem_sel1 ha)
    · exact Or.inr (Or.inl (mem_sel1 ha))
    · exact Or.inr (Or.inr (mem_sel1 ha))
  have hXd : ∀ d, H.cnode X d → d ≠ enX ∧ d ≠ eX ∧ ∀ z, d = f z → z ∈ x₀ :: R := by
    intro d hd
    rcases hringH d hd with rfl | rfl | hd
    · exact ⟨hdist.1.2.2, hdist.1.2.1, fun z hz => absurd hz.symm (hdf' z).1⟩
    · exact ⟨hdist.2.1.2, hdist.2.1.1, fun z hz => absurd hz.symm (hdf' z).2.1⟩
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hd
      exact ⟨(hdf' w).2.2.2, (hdf' w).2.2.1, fun z hz => hinj hz ▸ hw⟩
  refine List.pairwise_cons.mpr ⟨?_, List.pairwise_append.mpr ⟨?_, ?_, ?_⟩⟩
  · intro d hd hXd'
    rcases List.mem_append.mp hd with hd | hd
    · rcases hS d hd with rfl | rfl | rfl
      · exact (hXd _ hXd').1 rfl
      · exact (hXd _ hXd').2.1 rfl
      · exact hnx ((hXd _ hXd').2.2 _ rfl)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hd
      exact hoff y hy (hringG y (List.mem_cons_of_mem _ ((hXd _ hXd').2.2 y rfl)))
  · exact pairwise_sel1_of_nsp hnsp _ _ _
  · exact List.pairwise_map.mpr (hPP.imp_of_mem fun ha _ h hc => h (hcnf _ _ (hoff _ ha) hc))
  · intro a ha b hb hab
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    have h0 : H.cnode (f (G.node x₀)) a := by
      rw [hcyc]
      rcases hS a ha with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    rcases (hcyc (f y)).mp (cnode_trans h0 hab) with h | h | h
    · exact hoff _ hy (hinj h ▸ hringG _ List.mem_cons_self)
    · exact (hdf' y).2.2.2 h
    · exact (hdf' y).2.2.1 h

/-- The `Y` step of Gonthier's `sparse_cfctr`, for an abstract step map. -/
private lemma sparse_step_y_core (hinj : Function.Injective f)
    (hedge : ∀ z, H.edge (f z) = f (G.edge z)) {X nX : H.Dart} {R : List G.Dart}
    (hringH : ∀ d, H.cnode X d → d = nX ∨ d = X ∨ d ∈ (x₀ :: R).map f)
    (hringG : ∀ z ∈ G.node x₀ :: x₀ :: R, G.cnode x₀ z) (hnx : G.node x₀ ∉ x₀ :: R)
    (hcnf : ∀ z y, ¬ G.cnode x₀ z → H.cnode (f z) (f y) → G.cnode z y)
    (hcyc : ∀ d, H.cnode (f (G.node x₀)) d ↔
      d = f (G.node x₀) ∨ d = H.edge nX ∨ d = H.edge X)
    (hdist : [nX, X, H.edge X, H.edge nX].Nodup) (hdf : ∀ z, f z ∉ [nX, X, H.edge X, H.edge nX])
    {b1 b2 b3 : Bool} (hnsp : nsp b1 b2 b3 = false) {mr mc : List Bool} {L : List G.Dart}
    (IH : G.Sparse (x₀ :: ((bmask (b3 :: mr) (G.node x₀ :: x₀ :: R)).map G.edge ++
      G.insertE (bmask mc L)))) :
    H.Sparse (X :: ((bmask (b1 :: b2 :: mr) (nX :: X :: (x₀ :: R).map f)).map H.edge ++
      H.insertE (bmask (b3 :: mc) ((G.node x₀ :: L).map f)))) := by
  have key := sparse_sel_y f hinj hringH hringG hnx hcnf hcyc hdist hdf hnsp IH
  refine (sparse_perm (List.Perm.cons X ?_)).mpr key
  have e : (H.edge ∘ f) = (f ∘ G.edge) := funext hedge
  simp only [← map_bmask, bmask_cons_sel1, List.map_append, map_sel1, List.map_map, e,
    insertE_append, insertE_sel1, insertE_map' f hedge, hedge]
  refine perm_of_count fun a => ?_
  simp only [List.count_append]
  omega

/-- The node structure of the `H` step in Gonthier's `sparse_cfctr`, for the contract edges listed
in a convenient order. -/
private lemma sparse_sel_h (hinj : Function.Injective f) {X nX eX enX fX efX : H.Dart}
    {e₀ : G.Dart} {R : List G.Dart}
    (hringH : ∀ d, H.cnode X d → d = nX ∨ d = X ∨ d ∈ (e₀ :: R).map f)
    (hringG : ∀ z ∈ G.node x₀ :: x₀ :: e₀ :: R, G.cnode x₀ z) (hnx : G.node x₀ ∉ e₀ :: R)
    (hx : x₀ ∉ e₀ :: R) (hne : G.node x₀ ≠ x₀)
    (hcnf : ∀ z y, ¬ G.cnode x₀ z → H.cnode (f z) (f y) → G.cnode z y)
    (hcycX : ∀ d, H.cnode (f x₀) d ↔ d = f x₀ ∨ d = fX ∨ d = eX)
    (hcycY : ∀ d, H.cnode (f (G.node x₀)) d ↔ d = f (G.node x₀) ∨ d = enX ∨ d = efX)
    (hdist : [nX, X, eX, enX, fX, efX].Nodup) (hdf : ∀ z, f z ∉ [nX, X, eX, enX, fX, efX])
    {b1 b2 b3 b4 b5 : Bool} (hn1 : nsp b3 b1 b4 = false) (hn2 : nsp b3 b2 b5 = false)
    {P : List G.Dart} (hP : G.Sparse (x₀ :: P)) :
    H.Sparse (X :: ((sel1 b3 fX ++ sel1 b2 eX ++ sel1 b5 (f x₀)) ++
      (sel1 b3 efX ++ sel1 b1 enX ++ sel1 b4 (f (G.node x₀))) ++ P.map f)) := by
  unfold Sparse at hP ⊢
  rw [List.pairwise_cons] at hP
  obtain ⟨hoff, hPP⟩ := hP
  have hSX : ∀ a ∈ sel1 b3 fX ++ sel1 b2 eX ++ sel1 b5 (f x₀), a = fX ∨ a = eX ∨ a = f x₀ := by
    intro a ha
    simp only [List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · exact Or.inl (mem_sel1 ha)
    · exact Or.inr (Or.inl (mem_sel1 ha))
    · exact Or.inr (Or.inr (mem_sel1 ha))
  have hSY : ∀ a ∈ sel1 b3 efX ++ sel1 b1 enX ++ sel1 b4 (f (G.node x₀)),
      a = efX ∨ a = enX ∨ a = f (G.node x₀) := by
    intro a ha
    simp only [List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · exact Or.inl (mem_sel1 ha)
    · exact Or.inr (Or.inl (mem_sel1 ha))
    · exact Or.inr (Or.inr (mem_sel1 ha))
  have hXd : ∀ d, H.cnode X d → d ≠ eX ∧ d ≠ enX ∧ d ≠ fX ∧ d ≠ efX ∧
      ∀ z, d = f z → z ∈ e₀ :: R := by
    intro d hd
    rcases hringH d hd with rfl | rfl | hd
    · refine ⟨?_, ?_, ?_, ?_, fun z hz => absurd hz.symm fun h => hdf z (by simp [h])⟩ <;>
        intro h <;> simp [h] at hdist
    · refine ⟨?_, ?_, ?_, ?_, fun z hz => absurd hz.symm fun h => hdf z (by simp [h])⟩ <;>
        intro h <;> simp [h] at hdist
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hd
      refine ⟨?_, ?_, ?_, ?_, fun z hz => hinj hz ▸ hw⟩ <;> intro h <;> exact hdf w (by simp [h])
  have hoff' : ∀ y ∈ P, ∀ z ∈ G.node x₀ :: x₀ :: e₀ :: R, y ≠ z := fun y hy z hz h =>
    hoff y hy (h ▸ hringG z hz)
  refine List.pairwise_cons.mpr ⟨?_, List.pairwise_append.mpr ⟨List.pairwise_append.mpr
    ⟨pairwise_sel1_of_nsp hn2 _ _ _, pairwise_sel1_of_nsp hn1 _ _ _, ?_⟩, ?_, ?_⟩⟩
  · intro d hd hXd'
    have h := hXd _ hXd'
    rcases List.mem_append.mp hd with hd | hd
    · rcases List.mem_append.mp hd with hd | hd
      · rcases hSX d hd with rfl | rfl | rfl
        · exact h.2.2.1 rfl
        · exact h.1 rfl
        · exact hx (h.2.2.2.2 _ rfl)
      · rcases hSY d hd with rfl | rfl | rfl
        · exact h.2.2.2.1 rfl
        · exact h.2.1 rfl
        · exact hnx (h.2.2.2.2 _ rfl)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hd
      exact hoff' y hy y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h.2.2.2.2 y rfl))) rfl
  · intro a ha b hb hab
    have h0 : H.cnode (f x₀) a := by
      rw [hcycX]
      rcases hSX a ha with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    have h1 := (hcycX b).mp (cnode_trans h0 hab)
    rcases hSY b hb with rfl | rfl | rfl
    · rcases h1 with h | h | h
      · exact hdf x₀ (by simp [← h])
      · simp [h] at hdist
      · simp [h] at hdist
    · rcases h1 with h | h | h
      · exact hdf x₀ (by simp [← h])
      · simp [h] at hdist
      · simp [h] at hdist
    · rcases h1 with h | h | h
      · exact hne (hinj h)
      · exact hdf (G.node x₀) (by simp [h])
      · exact hdf (G.node x₀) (by simp [h])
  · exact List.pairwise_map.mpr (hPP.imp_of_mem fun ha _ h hc => h (hcnf _ _ (hoff _ ha) hc))
  · intro a ha b hb hab
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    rcases List.mem_append.mp ha with ha | ha
    · have h0 : H.cnode (f x₀) a := by
        rw [hcycX]
        rcases hSX a ha with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
      rcases (hcycX (f y)).mp (cnode_trans h0 hab) with h | h | h
      · exact hoff' y hy x₀ (List.mem_cons_of_mem _ List.mem_cons_self) (hinj h)
      · exact hdf y (by simp [h])
      · exact hdf y (by simp [h])
    · have h0 : H.cnode (f (G.node x₀)) a := by
        rw [hcycY]
        rcases hSY a ha with h | h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
      rcases (hcycY (f y)).mp (cnode_trans h0 hab) with h | h | h
      · exact hoff' y hy _ List.mem_cons_self (hinj h)
      · exact hdf y (by simp [h])
      · exact hdf y (by simp [h])

/-- The `H` step of Gonthier's `sparse_cfctr`, for an abstract step map. -/
private lemma sparse_step_h_core (hinj : Function.Injective f)
    (hedge : ∀ z, H.edge (f z) = f (G.edge z)) {X nX fX : H.Dart} {e₀ : G.Dart}
    {R : List G.Dart}
    (hringH : ∀ d, H.cnode X d → d = nX ∨ d = X ∨ d ∈ (e₀ :: R).map f)
    (hringG : ∀ z ∈ G.node x₀ :: x₀ :: e₀ :: R, G.cnode x₀ z) (hnx : G.node x₀ ∉ e₀ :: R)
    (hx : x₀ ∉ e₀ :: R) (hne : G.node x₀ ≠ x₀)
    (hcnf : ∀ z y, ¬ G.cnode x₀ z → H.cnode (f z) (f y) → G.cnode z y)
    (hcycX : ∀ d, H.cnode (f x₀) d ↔ d = f x₀ ∨ d = fX ∨ d = H.edge X)
    (hcycY : ∀ d, H.cnode (f (G.node x₀)) d ↔
      d = f (G.node x₀) ∨ d = H.edge nX ∨ d = H.edge fX)
    (hdist : [nX, X, H.edge X, H.edge nX, fX, H.edge fX].Nodup)
    (hdf : ∀ z, f z ∉ [nX, X, H.edge X, H.edge nX, fX, H.edge fX])
    {b1 b2 b3 b4 b5 : Bool} (hn1 : nsp b3 b1 b4 = false) (hn2 : nsp b3 b2 b5 = false)
    {mr mc : List Bool} {L : List G.Dart}
    (IH : G.Sparse (x₀ :: ((bmask (b4 :: b5 :: mr) (G.node x₀ :: x₀ :: e₀ :: R)).map G.edge ++
      G.insertE (bmask mc L)))) :
    H.Sparse (X :: ((bmask (b1 :: b2 :: mr) (nX :: X :: (e₀ :: R).map f)).map H.edge ++
      H.insertE (bmask (b3 :: b4 :: b5 :: mc) (fX :: (G.node x₀ :: x₀ :: L).map f)))) := by
  have key := sparse_sel_h f hinj hringH hringG hnx hx hne hcnf hcycX hcycY hdist hdf hn1 hn2 IH
  refine (sparse_perm (List.Perm.cons X ?_)).mpr key
  have e : (H.edge ∘ f) = (f ∘ G.edge) := funext hedge
  simp only [← map_bmask, bmask_cons_sel1, List.map_append, map_sel1, List.map_map, e,
    insertE_append, insertE_sel1, insertE_map' f hedge, hedge]
  refine perm_of_count fun a => ?_
  simp only [List.count_append]
  omega

end SparseCore

namespace Hypermap

variable (G : Hypermap) (x₀ : G.Dart)

private lemma cnode_icpY_of_off (z y : G.Dart) (hz : ¬ G.cnode x₀ z)
    (h : (G.ecpY x₀).map.cnode (G.icpY x₀ z) (G.icpY x₀ y)) : G.cnode z y := by
  refine (cnode_map_of_off (G.icpY x₀) (G.icpY_inj x₀) (fun w => ¬ G.cnode x₀ w)
    (fun w hw h' => hw ((G.cnode_node_right).mp h')) (fun w hw => ?_) hz y).mp h
  refine G.icpY_node x₀ (fun e => hw (e ▸ G.cnode_node x₀)) (fun e => hw (e ▸ cnode_refl _ _))

private lemma cnode_icpH_of_off (z y : G.Dart) (hz : ¬ G.cnode x₀ z)
    (h : (G.ecpH x₀).map.cnode (G.icpH x₀ z) (G.icpH x₀ y)) : G.cnode z y := by
  refine (cnode_map_of_off (G.icpH x₀) (G.icpH_inj x₀) (fun w => ¬ G.cnode x₀ w)
    (fun w hw h' => hw ((G.cnode_node_right).mp h')) (fun w hw => ?_) hz y).mp h
  refine G.icpH_node x₀ (fun e => hw (e ▸ G.cnode_node x₀)) (fun e => hw (e ▸ cnode_refl _ _))
    (fun e => hw ?_)
  rw [e]
  have h1 := G.cnode_node (G.face (G.edge x₀))
  rw [G.node_face_edge] at h1
  exact cnode_symm h1

private lemma ring_ecpY {R : List G.Dart} (hR : G.cpring x₀ = G.node x₀ :: x₀ :: R)
    (d : (G.ecpY x₀).map.Dart) (h : (G.ecpY x₀).map.cnode (G.ecpY x₀).pt d) :
    d = (G.ecpY x₀).map.node (G.ecpY x₀).pt ∨ d = (G.ecpY x₀).pt ∨
      d ∈ (x₀ :: R).map (G.icpY x₀) := by
  have := ((G.ecpY x₀).map.mem_cpring _ d).mpr h
  rw [cpring_ecpY, hR] at this
  simpa using this

private lemma ring_ecpH (hp : G.ProperCpring x₀) {e₀ : G.Dart} {R : List G.Dart}
    (hR : G.cpring x₀ = G.node x₀ :: x₀ :: e₀ :: R)
    (d : (G.ecpH x₀).map.Dart) (h : (G.ecpH x₀).map.cnode (G.ecpH x₀).pt d) :
    d = (G.ecpH x₀).map.node (G.ecpH x₀).pt ∨ d = (G.ecpH x₀).pt ∨
      d ∈ (e₀ :: R).map (G.icpH x₀) := by
  have := ((G.ecpH x₀).map.mem_cpring _ d).mpr h
  rw [cpring_ecpH G x₀ hp, hR] at this
  simpa using this

private lemma cyc_ecpY (d : (G.ecpY x₀).map.Dart) :
    (G.ecpY x₀).map.cnode (G.icpY x₀ (G.node x₀)) d ↔ d = G.icpY x₀ (G.node x₀) ∨
      d = (G.ecpY x₀).map.edge ((G.ecpY x₀).map.node (G.ecpY x₀).pt) ∨
      d = (G.ecpY x₀).map.edge (G.ecpY x₀).pt :=
  cnode_iff_of_cycle3 (G.node_icpY_node_ecpY x₀) (G.node_edge_node_ecpY x₀)
    (G.node_edge_ecpY x₀) d

private lemma cycX_ecpH (hp : G.ProperCpring x₀) (d : (G.ecpH x₀).map.Dart) :
    (G.ecpH x₀).map.cnode (G.icpH x₀ x₀) d ↔ d = G.icpH x₀ x₀ ∨
      d = (G.ecpH x₀).map.face (G.ecpH x₀).pt ∨ d = (G.ecpH x₀).map.edge (G.ecpH x₀).pt :=
  cnode_iff_of_cycle3 (G.node_icpH_ecpH x₀ hp) (G.node_face_ecpH x₀) (G.node_edge_ecpH x₀ hp) d

private lemma cycY_ecpH (hp : G.ProperCpring x₀) (d : (G.ecpH x₀).map.Dart) :
    (G.ecpH x₀).map.cnode (G.icpH x₀ (G.node x₀)) d ↔ d = G.icpH x₀ (G.node x₀) ∨
      d = (G.ecpH x₀).map.edge ((G.ecpH x₀).map.node (G.ecpH x₀).pt) ∨
      d = (G.ecpH x₀).map.edge ((G.ecpH x₀).map.face (G.ecpH x₀).pt) :=
  cnode_iff_of_cycle3 (G.node_icpH_node_ecpH x₀ hp) (G.node_edge_node_ecpH x₀ hp)
    (G.node_edge_face_ecpH x₀) d

private lemma dist_ecpY : [(G.ecpY x₀).map.node (G.ecpY x₀).pt, (G.ecpY x₀).pt,
    (G.ecpY x₀).map.edge (G.ecpY x₀).pt,
    (G.ecpY x₀).map.edge ((G.ecpY x₀).map.node (G.ecpY x₀).pt)].Nodup := by
  rw [node_ecpY]
  change ([icp icpXe, icpX, icpXe, icp icpX] : List (G.ecpY x₀).map.Dart).Nodup
  simp

private lemma distf_ecpY (z : G.Dart) : G.icpY x₀ z ∉ [(G.ecpY x₀).map.node (G.ecpY x₀).pt,
    (G.ecpY x₀).pt, (G.ecpY x₀).map.edge (G.ecpY x₀).pt,
    (G.ecpY x₀).map.edge ((G.ecpY x₀).map.node (G.ecpY x₀).pt)] := by
  rw [node_ecpY]
  intro h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h <;> cases h

private lemma dist_ecpH (hp : G.ProperCpring x₀) :
    [(G.ecpH x₀).map.node (G.ecpH x₀).pt, (G.ecpH x₀).pt,
    (G.ecpH x₀).map.edge (G.ecpH x₀).pt,
    (G.ecpH x₀).map.edge ((G.ecpH x₀).map.node (G.ecpH x₀).pt),
    (G.ecpH x₀).map.face (G.ecpH x₀).pt,
    (G.ecpH x₀).map.edge ((G.ecpH x₀).map.face (G.ecpH x₀).pt)].Nodup := by
  rw [node_ecpH G x₀ hp, node_ecpY, face_ecpH_pt]
  change ([icp (icp icpXe), icpX, icpXe, icp (icp icpX), icp icpX, icp icpXe] :
    List (G.ecpH x₀).map.Dart).Nodup
  simp

private lemma distf_ecpH (hp : G.ProperCpring x₀) (z : G.Dart) :
    G.icpH x₀ z ∉ [(G.ecpH x₀).map.node (G.ecpH x₀).pt, (G.ecpH x₀).pt,
    (G.ecpH x₀).map.edge (G.ecpH x₀).pt,
    (G.ecpH x₀).map.edge ((G.ecpH x₀).map.node (G.ecpH x₀).pt),
    (G.ecpH x₀).map.face (G.ecpH x₀).pt,
    (G.ecpH x₀).map.edge ((G.ecpH x₀).map.face (G.ecpH x₀).pt)] := by
  rw [node_ecpH G x₀ hp, node_ecpY, face_ecpH_pt]
  intro h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h <;> cases h

end Hypermap

private lemma Hypermap.sparse_cons_congr {G : Hypermap} {a b : G.Dart} {l l' : List G.Dart}
    (hab : G.cnode a b) (hl : l.Perm l') (h : G.Sparse (b :: l')) : G.Sparse (a :: l) := by
  unfold Sparse at h ⊢
  rw [List.pairwise_cons] at h ⊢
  refine ⟨fun c hc hac => h.1 c (hl.mem_iff.mp hc) (cnode_trans (cnode_symm hab) hac), ?_⟩
  exact (hl.pairwise_iff fun h' h'' => h' (cnode_symm h'')).mpr h.2

private theorem sparse_cfctr_aux : ∀ {mr mc : List Bool} {cp cpc : Cprog},
    cfctr mr mc cp = some cpc →
    mr.length = cprsize cp → mc.length = ctrmsize cp →
    (cpmap cp).map.Sparse ((cpmap cp).pt ::
      ((bmask mr ((cpmap cp).map.cpring (cpmap cp).pt)).map (cpmap cp).map.edge ++
        (cpmap cp).map.insertE (bmask mc (ctrenum cp))))
  | mr, mc, .r n :: cp, cpc, h, hl, hc => by
    simp only [cfctr, Option.map_eq_some_iff] at h
    obtain ⟨c, hc', -⟩ := h
    have ih := sparse_cfctr_aux hc' (by rw [length_rotr]; exact hl) hc
    have hcp := configProg_of_cfctr _ _ _ _ hc'
    have hlen : (rotr n mr).length = ((cpmap cp).map.cpring (cpmap cp).pt).length := by
      rw [length_rotr, hl, size_ring_cpmap_of_cubic (cubicProg_of_configProg hcp)]; rfl
    have hr := (cpmap cp).map.cpring_ecpR (cpmap cp).pt n
    change (cpmap cp).map.cpring _ = _ at hr
    change (cpmap cp).map.Sparse (((cpmap cp).map.ecpR (cpmap cp).pt n).pt ::
      ((bmask mr ((cpmap cp).map.cpring ((cpmap cp).map.ecpR (cpmap cp).pt n).pt)).map
        (cpmap cp).map.edge ++ (cpmap cp).map.insertE (bmask mc (ctrenum cp))))
    rw [hr]
    have p1 := bmask_rot_perm n (rotr n mr) _ hlen
    rw [rot_rotr] at p1
    refine Hypermap.sparse_cons_congr ?_ ((p1.map _).append_right _) ih
    refine cnode_symm ((cpmap cp).map.cnode_iff_exists_iterate.mpr ⟨_, rfl⟩)
  | [b1, b2, b3], mc, [.y], cpc, h, _, hc => by
    have hmc : mc = [] := List.eq_nil_of_length_eq_zero hc
    subst hmc
    have hn : nsp b1 b2 b3 = false := by
      simp only [cfctr] at h
      cases hb : nsp b1 b2 b3
      · rfl
      · simp [hb] at h
    have hR : cpmap0.cpring true = cpmap0.node true :: true :: [] := cpring0 true
    have hnd := cpmap0.cpring_uniq true
    rw [hR] at hnd
    have key := sparse_sel_y (cpmap0.icpY true) (cpmap0.icpY_inj true)
      (cpmap0.ring_ecpY true hR) (fun z hz => (cpmap0.mem_cpring true z).mp (hR ▸ hz))
      (List.nodup_cons.mp hnd).1 (cpmap0.cnode_icpY_of_off true) (cpmap0.cyc_ecpY true)
      (cpmap0.dist_ecpY true) (cpmap0.distf_ecpY true) hn (P := [])
      (List.pairwise_singleton _ _)
    change (cpmap0.ecpY true).map.Sparse ((cpmap0.ecpY true).pt ::
      ((bmask [b1, b2, b3] ((cpmap0.ecpY true).map.cpring (cpmap0.ecpY true).pt)).map
        (cpmap0.ecpY true).map.edge ++ ([] : List (cpmap0.ecpY true).map.Dart)))
    rw [cpring_ecpY, hR, List.append_nil]
    have he : (cpmap0.ecpUMap true).ecpEdge (cpmap0.icpY true true) = cpmap0.icpY true !true :=
      rfl
    simpa only [List.tail_cons, List.map_cons, List.map_nil, bmask_cons_sel1, bmask_nil_left,
      List.append_nil, List.map_append, map_sel1, List.append_assoc, he] using key
  | b1 :: b2 :: mr, b3 :: mc, .y :: s :: cp, cpc, h, hl, hc => by
    simp only [cfctr] at h
    have hn : nsp b1 b2 b3 = false := by
      cases hb : nsp b1 b2 b3
      · rfl
      · simp [hb] at h
    simp only [hn, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
    obtain ⟨c, hc', -⟩ := h
    have ih := sparse_cfctr_aux hc' (by simp only [cprsize_y, List.length_cons] at hl ⊢; omega)
      (by simp only [ctrmsize, List.length_cons] at hc; omega)
    have hcp := configProg_of_cfctr _ _ _ _ hc'
    set G := (cpmap (s :: cp)).map with hG
    set x₀ := (cpmap (s :: cp)).pt with hx₀
    have hp : G.ProperCpring x₀ := cpmap_proper (cubicProg_of_configProg hcp)
    have hR := G.head_proper_cpring x₀ hp
    have hnd := G.cpring_uniq x₀
    rw [hR] at hnd ih
    change (G.ecpY x₀).map.Sparse ((G.ecpY x₀).pt ::
      ((bmask (b1 :: b2 :: mr) ((G.ecpY x₀).map.cpring (G.ecpY x₀).pt)).map
        (G.ecpY x₀).map.edge ++ (G.ecpY x₀).map.insertE (bmask (b3 :: mc)
          ((G.node x₀ :: ctrenum (s :: cp)).map (G.icpY x₀)))))
    rw [cpring_ecpY, hR]
    exact sparse_step_y_core (G.icpY x₀) (G.icpY_inj x₀) (fun _ => rfl) (G.ring_ecpY x₀ hR)
      (fun z hz => (G.mem_cpring x₀ z).mp (hR ▸ hz)) (List.nodup_cons.mp hnd).1
      (G.cnode_icpY_of_off x₀) (G.cyc_ecpY x₀) (G.dist_ecpY x₀) (G.distf_ecpY x₀) hn ih
  | b1 :: b2 :: mr, b3 :: b4 :: b5 :: mc, .h :: cp, cpc, h, hl, hc => by
    simp only [cfctr] at h
    have hn : (nsp b3 b1 b4 || nsp b3 b2 b5) = false := by
      cases hb : (nsp b3 b1 b4 || nsp b3 b2 b5)
      · rfl
      · simp [hb] at h
    have h2 : (b1 && b2 && mr.all id) = false := by
      cases hb : (b1 && b2 && mr.all id)
      · rfl
      · simp [hn, hb] at h
    simp only [hn, h2, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
    obtain ⟨c, hc', -⟩ := h
    rw [Bool.or_eq_false_iff] at hn
    have ih := sparse_cfctr_aux hc' (by simp only [cprsize_h, List.length_cons] at hl ⊢; omega)
      (by simp only [ctrmsize, List.length_cons] at hc; omega)
    have hcp := configProg_of_cfctr _ _ _ _ hc'
    set G := (cpmap cp).map with hG
    set x₀ := (cpmap cp).pt with hx₀
    have hp : G.ProperCpring x₀ := cpmap_proper (cubicProg_of_configProg hcp)
    have hl3 : G.LongCpring x₀ := cfmap_long hcp
    have hR := G.head_long_cpring x₀ hl3
    have hnd := G.cpring_uniq x₀
    rw [hR] at hnd ih
    have hnd' := List.nodup_cons.mp hnd
    have hnd'' := List.nodup_cons.mp hnd'.2
    change (G.ecpH x₀).map.Sparse ((G.ecpH x₀).pt ::
      ((bmask (b1 :: b2 :: mr) ((G.ecpH x₀).map.cpring (G.ecpH x₀).pt)).map
        (G.ecpH x₀).map.edge ++ (G.ecpH x₀).map.insertE (bmask (b3 :: b4 :: b5 :: mc)
          ((G.ecpH x₀).map.face (G.ecpH x₀).pt ::
            (G.node x₀ :: x₀ :: ctrenum cp).map (G.icpH x₀)))))
    rw [cpring_ecpH G x₀ hp, hR]
    exact sparse_step_h_core (G.icpH x₀) (G.icpH_inj x₀) (fun _ => rfl) (G.ring_ecpH x₀ hp hR)
      (fun z hz => (G.mem_cpring x₀ z).mp (hR ▸ hz))
      (fun h' => hnd'.1 (List.mem_cons_of_mem _ h')) hnd''.1 (fun e => hp e.symm)
      (G.cnode_icpH_of_off x₀) (G.cycX_ecpH x₀ hp) (G.cycY_ecpH x₀ hp) (G.dist_ecpH x₀ hp)
      (G.distf_ecpH x₀ hp) hn.1 hn.2 ih
  | [], _, [.y], _, h, _, _ => by cases h
  | [_], _, [.y], _, h, _, _ => by cases h
  | [_, _], [], [.y], _, h, _, _ => by cases h
  | [b₁, b₂], _ :: _, [.y], _, h, _, _ => by
    simp only [cfctr] at h
    split_ifs at h <;> simp at h
  | _ :: _ :: _ :: _ :: _, _, [.y], _, _, hl, _ => by simp [cprsize] at hl
  | [], _, .y :: _ :: _, _, h, _, _ => by cases h
  | [_], _, .y :: _ :: _, _, h, _, _ => by cases h
  | _ :: _ :: _, [], .y :: _ :: _, _, h, _, _ => by cases h
  | [], _, .h :: _, _, h, _, _ => by cases h
  | [_], _, .h :: _, _, h, _, _ => by cases h
  | _ :: _ :: _, [], .h :: _, _, h, _, _ => by cases h
  | _ :: _ :: _, [_], .h :: _, _, h, _, _ => by cases h
  | _ :: _ :: _, [_, _], .h :: _, _, h, _, _ => by cases h
  | _, _, [], _, h, _, _ => by cases h
  | _, _, .r' :: _, _, h, _, _ => by cases h
  | _, _, .u :: _, _, h, _, _ => by cases h
  | _, _, .k :: _, _, h, _, _ => by cases h
  | _, _, .a :: _, _, h, _, _ => by cases h

/-- Gonthier's `sparse_cfctr`: when the contracted program `cfctr mr mc cp` exists, the reference
dart of `cpmap cp`, the edges of the ring darts selected by `mr` and the edge closure of the
kernel edges selected by `mc` are pairwise in distinct nodes. -/
theorem sparse_cfctr {mr mc : List Bool} {cp cpc : Cprog} (h : cfctr mr mc cp = some cpc)
    (hmr : mr.length = cprsize cp) (hmc : mc.length = ctrmsize cp) :
    (cpmap cp).map.Sparse ((cpmap cp).pt ::
      ((bmask mr ((cpmap cp).map.cpring (cpmap cp).pt)).map (cpmap cp).map.edge ++
        (cpmap cp).map.insertE (bmask mc (ctrenum cp)))) :=
  sparse_cfctr_aux h hmr hmc

/-! ### Valid contracts -/

section TriadHelpers

variable {α : Type*}

private lemma count_bmask_zip : ∀ (mc mt : List Bool) (q : List α), mc.length = mt.length →
    mt.length = q.length →
    (bmask mc mt).count true = (bmask (List.zipWith (· && ·) mc mt) q).length
  | [], _, _, _, _ => by simp
  | _ :: _, [], _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h
  | b :: mc, c :: mt, y :: q, h1, h2 => by
    have ih := count_bmask_zip mc mt q (by simpa using h1) (by simpa using h2)
    cases b <;> cases c <;> simp [ih]

private lemma mem_bmask_zip : ∀ {mc mt : List Bool} {q : List α} {y : α},
    y ∈ bmask (List.zipWith (· && ·) mc mt) q → y ∈ bmask mc q ∧ y ∈ bmask mt q
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h
  | b :: mc, c :: mt, z :: q, y, h => by
    cases b <;> cases c <;> simp only [List.zipWith_cons_cons, Bool.and_false, Bool.and_true,
      bmask_cons_cons, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at h ⊢
    · exact mem_bmask_zip h
    · exact ⟨(mem_bmask_zip h).1, Or.inr (mem_bmask_zip h).2⟩
    · exact ⟨Or.inr (mem_bmask_zip h).1, (mem_bmask_zip h).2⟩
    · rcases h with rfl | h
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inr (mem_bmask_zip h).1, Or.inr (mem_bmask_zip h).2⟩

end TriadHelpers

private lemma Hypermap.exists_bmask_not_fband {G : Hypermap} : ∀ {mc mt : List Bool}
    {q : List G.Dart}, G.Simple q → mc.length = mt.length → mt.length = q.length →
    (bmask mc mt).any (!·) = true → ∃ y ∈ bmask mc q, ¬ G.fband (bmask mt q) y
  | [], _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, h, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, h, _ => by simp at h
  | b :: mc, c :: mt, y :: q, hs, h1, h2, h => by
    rw [simple_cons] at hs
    have hnot : ∀ m, ¬ G.fband (bmask m q) y := fun m hy =>
      hs.1 (let ⟨z, hz, hyz⟩ := hy; ⟨z, mem_of_mem_bmask hz, hyz⟩)
    have hrec : (bmask mc mt).any (!·) = true →
        ∃ z ∈ bmask (b :: mc) (y :: q), ¬ G.fband (bmask (c :: mt) (y :: q)) z := by
      intro h'
      obtain ⟨z, hz, hzn⟩ := exists_bmask_not_fband hs.2 (by simpa using h1) (by simpa using h2) h'
      refine ⟨z, ?_, ?_⟩
      · cases b
        · exact hz
        · exact List.mem_cons_of_mem _ hz
      · rw [fband_bmask_cons]
        rintro (⟨-, hzy⟩ | hz')
        · exact hs.1 ⟨z, mem_of_mem_bmask hz, cface_symm hzy⟩
        · exact hzn hz'
    cases b <;> cases c
    · exact hrec (by simpa using h)
    · exact hrec (by simpa using h)
    · refine ⟨y, List.mem_cons_self, ?_⟩
      rw [fband_bmask_cons]
      rintro (⟨h', -⟩ | h')
      · simp at h'
      · exact hnot mt h'
    · exact hrec (by simpa using h)

private lemma cptriad_spec {ccm : Cfmask} {cp : Cprog} : ∀ {i : ℕ}, cptriad ccm cp i = true →
    ∃ j < i, (bmask ccm.ring (cpadj (cfmask1 cp j) cp).ring ++
        bmask ccm.kernel (cpadj (cfmask1 cp j) cp).kernel).any (!·) = true ∧
      2 < (bmask ccm.ring (cpadj (cfmask1 cp j) cp).ring ++
        bmask ccm.kernel (cpadj (cfmask1 cp j) cp).kernel).count true
  | 0, h => by simp [cptriad] at h
  | i + 1, h => by
    simp only [cptriad] at h
    split_ifs at h with hc
    · rw [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨i, Nat.lt_succ_self i, hc⟩
    · obtain ⟨j, hj, hj'⟩ := cptriad_spec h
      exact ⟨j, Nat.lt_succ_of_lt hj, hj'⟩

/-- The validity half of Gonthier's `contract_ctreeP`: when the contracted program of a
configuration exists, its contract is a valid contract for the ring of the configuration map. -/
theorem validContract_of_contractProg {cf : Config} {cpc : Cprog}
    (h : contractProg cf = some cpc) :
    (cfmap cf).map.ValidContract (cfring cf) (cfcontract cf) := by
  have hcf : cfctr (List.replicate (cprsize cf.prog) false) (cfcontractMask cf) cf.prog =
      some cpc ∧ validCtrm (cfcontractMask cf) cf.prog = true := by
    unfold contractProg at h
    dsimp only at h
    rcases hc : cfctr (List.replicate (cprsize cf.prog) false) (cfcontractMask cf) cf.prog with
      _ | c <;> rw [hc] at h
    · cases h
    · dsimp only at h
      by_cases hv : validCtrm (cfcontractMask cf) cf.prog = true
      · simp only [hv, ↓reduceIte, Option.some.injEq] at h
        exact ⟨h ▸ rfl, hv⟩
      · simp [hv] at h
  set cp := cf.prog with hcp_def
  set cm := cfcontractMask cf with hcm_def
  obtain ⟨hcfc, hv⟩ := hcf
  have hcp : configProg cp = true := configProg_of_cfctr _ _ _ _ hcfc
  set G := (cpmap cp).map with hG
  set x₀ := (cpmap cp).pt with hx₀
  have hlenr : (List.replicate (cprsize cp) false).length = cprsize cp := List.length_replicate
  have hlenc : cm.length = ctrmsize cp := length_ctrmask _ _
  have hring : (G.cpring x₀).length = cprsize cp :=
    size_ring_cpmap_of_cubic (cubicProg_of_configProg hcp)
  have hker : (cpker cp).length = cpksize cp := size_cpker hcp
  have hplain : G.Plain := cpmap_plain (cubicProg_of_configProg hcp)
  have hsize : (bmask cm (ctrenum cp)).length = cm.count true :=
    length_bmask _ _ (by rw [hlenc, length_ctrenum])
  change G.ValidContract (G.cpring x₀).reverse (bmask cm (ctrenum cp))
  have hvalid : validCtrm cm cp = true := hv
  unfold validCtrm at hvalid
  dsimp only at hvalid
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx hcc
    have hu := uniq_ctrenum hcp
    rw [Hypermap.insertE_append, List.nodup_append] at hu
    exact hu.2.2 x (Hypermap.mem_insertE_of_mem (List.mem_reverse.mp hx)) x
      ((Hypermap.insertE_sublist (bmask_sublist _ _)).subset hcc) rfl
  · have hs := sparse_cfctr hcfc hlenr hlenc
    rw [bmask_replicate_false, List.map_nil, List.nil_append] at hs
    exact List.Pairwise.of_cons hs
  · rw [hsize]
    split_ifs at hvalid with h4
    · omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid; exact hvalid.1
  · rw [hsize]
    split_ifs at hvalid with h4
    · omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid; have := hvalid.2; omega
  · intro h4
    rw [hsize] at h4
    simp only [h4, ↓reduceIte] at hvalid
    obtain ⟨j, hj, hany, hcount⟩ := cptriad_spec hvalid
    set t := cpadj (cfmask1 cp j) cp with ht
    set ccm := ctrband cm cp with hccm
    have ht' := (properCpmask_iff _ _).mp (cpadj_proper cp _ (properCpmask_cfmask1 cp j))
    have hc' := (properCpmask_iff _ _).mp (ctrband_proper cp cm hlenc hcp)
    set q := G.cpring x₀ ++ cpker cp with hq
    have hsq : G.Simple q := cpmap_simple hcp
    have hlq : q.length = cprsize cp + cpksize cp := by rw [List.length_append, hring, hker]
    have hmt : (t.ring ++ t.kernel).length = q.length := by
      rw [List.length_append, ht'.1, ht'.2, hlq]
    have hmc : (ccm.ring ++ ccm.kernel).length = q.length := by
      rw [List.length_append, hc'.1, hc'.2, hlq]
    have hmct : bmask ccm.ring t.ring ++ bmask ccm.kernel t.kernel =
        bmask (ccm.ring ++ ccm.kernel) (t.ring ++ t.kernel) :=
      (bmask_append _ _ _ _ (by rw [hc'.1, ht'.1])).symm
    have hcpt : cpmask t cp = bmask (t.ring ++ t.kernel) q :=
      (bmask_append _ _ _ _ (by rw [ht'.1, hring])).symm
    have hcpc : cpmask ccm cp = bmask (ccm.ring ++ ccm.kernel) q :=
      (bmask_append _ _ _ _ (by rw [hc'.1, hring])).symm
    rw [hmct] at hany hcount
    set x := (cpker cp).getD j x₀ with hx
    have hxk : x ∈ cpker cp := by
      have hlt : j < (cpker cp).length := by rw [hker]; exact hj
      rw [hx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact List.getElem_mem _
    have hA : ∀ y, G.fband (bmask (t.ring ++ t.kernel) q) y ↔ G.adj y x := by
      intro y
      rw [← hcpt]
      refine (cpmask_adj hcp (properCpmask_cfmask1 cp j) y).trans ?_
      rw [cpmask1 hj hcp]
      constructor
      · rintro ⟨z, hz, h⟩
        rw [List.mem_singleton] at hz
        rw [hz] at h
        exact h
      · exact fun h => ⟨x, List.mem_singleton_self _, h⟩
    have hC : ∀ y, G.fband (G.insertE (bmask cm (ctrenum cp))) y ↔
        G.fband (bmask (ccm.ring ++ ccm.kernel) q) y := by
      intro y
      rw [← hcpc]
      exact ctrband_correct hlenc hcp y
    refine ⟨x, ?_, ?_, ?_⟩
    · rw [Hypermap.kernel, Hypermap.fband_reverse]
      rintro ⟨y, hy, hxy⟩
      have := (List.pairwise_append.mp hsq).2.2 y hy x hxk
      exact this (cface_symm hxy)
    · set L := bmask (List.zipWith (· && ·) (ccm.ring ++ ccm.kernel) (t.ring ++ t.kernel)) q
      have hL : L.length = (bmask (ccm.ring ++ ccm.kernel) (t.ring ++ t.kernel)).count true :=
        (count_bmask_zip _ _ _ (by rw [hmc, hmt]) hmt).symm
      have hLs : G.Simple L := hsq.sublist (bmask_sublist _ _)
      have hadj : ∀ y ∈ L, G.adj x y ∧ G.fband (G.insertE (bmask cm (ctrenum cp))) y := by
        intro y hy
        obtain ⟨h1, h2⟩ := mem_bmask_zip hy
        exact ⟨adj_symm hplain ((hA y).mp (fband_of_mem h2)), (hC y).mpr (fband_of_mem h1)⟩
      choose z hz using fun i : Fin L.length => (hadj _ (List.getElem_mem i.2)).1
      let g : Fin L.length → {y // G.cface x y ∧
          G.fband (G.insertE (bmask cm (ctrenum cp))) (G.edge y)} := fun i =>
        ⟨z i, (hz i).1, (fband_of_cface (hz i).2).mpr (hadj _ (List.getElem_mem i.2)).2⟩
      have hg : Function.Injective g := by
        intro i k hik
        have e : z i = z k := congrArg Subtype.val hik
        have h1 := (hz i).2
        have h2 := (hz k).2
        rw [e] at h1
        have hc : G.cface L[i] L[k] := cface_trans (cface_symm h1) h2
        exact Fin.ext ((List.Nodup.getElem_inj_iff hLs.nodup).mp
          (hLs.eq_of_cface (List.getElem_mem _) (List.getElem_mem _) hc))
      have := Nat.card_le_card_of_injective g hg
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, hL] at this
      omega
    · intro hall
      obtain ⟨y, hy, hyn⟩ := Hypermap.exists_bmask_not_fband hsq (by rw [hmc, hmt]) hmt hany
      obtain ⟨w, hw, hyw⟩ := (hC y).mpr (fband_of_mem hy)
      have h1 : G.adj x y := (adj_of_cface_right hyw x).mpr (hall w hw)
      exact hyn ((hA y).mpr (adj_symm hplain h1))

end MetaMathlibExt.FourColor

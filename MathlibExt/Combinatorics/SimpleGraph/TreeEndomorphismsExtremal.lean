/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Trees with the fewest and the most endomorphisms (Open Problem Garden 37305)

Open Problem Garden, Extremal problem on the number of tree endomorphism (Zhicong Lin): an
endomorphism of a graph is a map of its vertex set that preserves edges. Among all trees on `n`
vertices, the star `S_n` has the most endomorphisms and the path `P_n` the fewest.

The extremal result is due to Csikvári and Lin, *Graph homomorphisms between trees*,
[Theorem 1.8](https://doi.org/10.37236/4096).
-/

namespace MathlibExt.GraphTheory.TreeEndomorphismsExtremalOpenGardenProblem37305Wanted

/-!
Source: Open Problem Garden, Extremal problem on the number of tree endomorphism (node 37305;
Zhicong Lin),
http://www.openproblemgarden.org/op/extremal_problem_on_the_number_of_tree_endomorphism.
UnsolvedMath record UM-00003283 (`OPG-37305`), dataset ulamai/UnsolvedMath v1.8.0.

Trees on `n` vertices are taken on the vertex set `Fin n` (every tree is isomorphic to one there and
the number of endomorphisms is an isomorphism invariant), with `n ≥ 1` written `n + 1` (there is no
tree on `0` vertices). An endomorphism is a graph homomorphism `T →g T`; the path is
`SimpleGraph.pathGraph` and the star is `SimpleGraph.starGraph` centred at `0`.
-/

@[expose] public section

/-- The number of endomorphisms of a graph `G` on a finite vertex type: the graph homomorphisms
`G →g G`, maps of the vertex set that send adjacent vertices to adjacent vertices. -/
noncomputable def numEndomorphisms {V : Type} (G : SimpleGraph V) : ℕ :=
  Nat.card (G →g G)

/-- Lin's conjecture: among all trees on `n + 1` vertices (labelled by `Fin (n + 1)`), the path
`P_{n+1}` has the fewest endomorphisms and the star `S_{n+1}` (centre `0`) the most. -/
def treeEndomorphismsExtremal : Prop :=
  ∀ (n : ℕ) (T : SimpleGraph (Fin (n + 1))), T.IsTree →
    numEndomorphisms (SimpleGraph.pathGraph (n + 1)) ≤ numEndomorphisms T ∧
      numEndomorphisms T ≤ numEndomorphisms (SimpleGraph.starGraph (0 : Fin (n + 1)))

end

open SimpleGraph

private def starFix {n : ℕ} (f : Fin n → Fin n) :
    starGraph (0 : Fin (n + 1)) →g starGraph (0 : Fin (n + 1)) where
  toFun := Fin.cases 0 (fun x ↦ (f x).succ)
  map_rel' := by
    intro u v h
    revert h
    refine Fin.cases ?_ (fun u' ↦ ?_) u <;> refine Fin.cases ?_ (fun v' ↦ ?_) v <;>
      simp [starGraph_adj, Ne.symm (Fin.succ_ne_zero _)]

private def starSwap {n : ℕ} (x : Fin n) :
    starGraph (0 : Fin (n + 1)) →g starGraph (0 : Fin (n + 1)) where
  toFun := Fin.cases x.succ (fun _ ↦ 0)
  map_rel' := by
    intro u v h
    revert h
    refine Fin.cases ?_ (fun u' ↦ ?_) u <;> refine Fin.cases ?_ (fun v' ↦ ?_) v <;>
      simp [starGraph_adj, Ne.symm (Fin.succ_ne_zero _)]

/-- A star endomorphism either fixes the centre and maps leaves freely, or maps the centre to
one leaf and every leaf to the centre. -/
private lemma star_count (n : ℕ) :
    numEndomorphisms (starGraph (0 : Fin (n + 1))) = n ^ n + n := by
  let F : ((Fin n → Fin n) ⊕ Fin n) →
      (starGraph (0 : Fin (n + 1)) →g starGraph (0 : Fin (n + 1))) := Sum.elim starFix starSwap
  have fix_zero (a : Fin n → Fin n) : starFix a 0 = 0 := rfl
  have fix_succ (a : Fin n → Fin n) (i : Fin n) : starFix a i.succ = (a i).succ := rfl
  have swap_zero (a : Fin n) : starSwap a 0 = a.succ := rfl
  have swap_succ (a i : Fin n) : starSwap a i.succ = 0 := rfl
  have hF : Function.Bijective F := by
    constructor
    · intro a b h
      have h_at (i : Fin (n + 1)) : F a i = F b i := congrArg (fun g ↦ g i) h
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          congr
          funext i
          exact Fin.succ_injective _ (by simpa [F, fix_succ] using h_at i.succ)
        | inr b =>
          exact (Fin.succ_ne_zero b ((h_at 0).symm)).elim
      | inr a =>
        cases b with
        | inl b =>
          exact (Fin.succ_ne_zero a (h_at 0)).elim
        | inr b =>
          congr
          exact Fin.succ_injective _ (by simpa [F, swap_zero] using h_at 0)
    · intro f
      have hadj (i : Fin n) : (starGraph (0 : Fin (n + 1))).Adj (f 0) (f i.succ) :=
        f.map_adj (starGraph_center_adj (Fin.succ_ne_zero i).symm)
      generalize hh : f 0 = z
      refine Fin.cases ?_ (fun x ↦ ?_) z hh
      · intro hh
        have hn (i : Fin n) : f i.succ ≠ 0 := by
          simpa [hh] using (hadj i).symm.ne
        refine ⟨Sum.inl (fun i ↦ (f i.succ).pred (hn i)), ?_⟩
        apply DFunLike.ext
        intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simpa [F, fix_zero] using hh.symm
        · simp [F, fix_succ]
      · intro hh
        refine ⟨Sum.inr x, ?_⟩
        apply DFunLike.ext
        intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simpa [F, swap_zero] using hh.symm
        · have hj := (starGraph_adj.mp (hadj j)).2.resolve_left (hh ▸ Fin.succ_ne_zero x)
          simpa [F, swap_succ] using hj.symm
  rw [numEndomorphisms, ← Nat.card_congr (Equiv.ofBijective F hF)]
  simp

private lemma star_count_of_center {n : ℕ} (r : Fin (n + 1)) :
    numEndomorphisms (starGraph r) = numEndomorphisms (starGraph (0 : Fin (n + 1))) := by
  let e : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap r 0
  have he : e r = 0 := Equiv.swap_apply_left r 0
  have h (x : Fin (n + 1)) : e x = 0 ↔ x = r := by
    calc
      e x = 0 ↔ e x = e r := by rw [he]
      _ ↔ x = r := e.apply_eq_iff_eq
  let g : starGraph r ≃g starGraph (0 : Fin (n + 1)) :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        simp only [starGraph_adj, h, ne_eq, e.apply_eq_iff_eq] }
  exact Nat.card_congr (g.homCongr g)

private lemma tree_dart_count {n : ℕ} {G : SimpleGraph (Fin (n + 1))} (hg : G.IsTree) :
    Nat.card G.Dart = 2 * n := by
  classical
  have he := hg.card_edgeFinset
  simp only [Fintype.card_fin] at he
  rw [Nat.card_eq_fintype_card, G.dart_card_eq_twice_card_edges,
    show G.edgeFinset.card = n by omega]

private lemma fin_two_ne_iff (a b : Fin 2) : a ≠ b ↔ a = b + 1 :=
  (by decide : ∀ a b : Fin 2, a ≠ b ↔ a = b + 1) a b

private lemma color_fiber_total {n : ℕ} (c : Fin (n + 1) → Fin 2) (i : Fin 2) :
    Nat.card {x // c x = i} + Nat.card {x // c x = i + 1} = n + 1 := by
  classical
  have he : (fun x ↦ c x = i + 1) = (fun x ↦ ¬ c x = i) :=
    funext fun x ↦ propext (fin_two_ne_iff (c x) i).symm
  rw [he, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_fin]
  have := Fintype.card_subtype_le (fun x ↦ c x = i)
  simp only [Fintype.card_fin] at this
  omega

private lemma graph_eq_star_of_color_fiber {V : Type} [Nontrivial V]
    {G : SimpleGraph V} (hg : G.Connected) (c : G.Coloring (Fin 2)) (r : V)
    (hr : ∀ x, c x = c r → x = r) : G = starGraph r := by
  classical
  have incident {x y : V} (h : G.Adj x y) : x = r ∨ y = r := by
    have hne := c.valid h
    by_cases hx : c x = c r
    · exact Or.inl (hr _ hx)
    · by_cases hy : c y = c r
      · exact Or.inr (hr _ hy)
      · exact (hne ((fin_two_ne_iff _ _).mp hx |>.trans ((fin_two_ne_iff _ _).mp hy).symm)).elim
  have center (x : V) (hx : x ≠ r) : G.Adj x r := by
    obtain ⟨y, hy⟩ := hg.preconnected.exists_adj_of_nontrivial x
    exact (incident hy).resolve_left hx ▸ hy
  ext x y
  rw [starGraph_adj]
  refine ⟨fun h ↦ ⟨h.ne, incident h⟩, ?_⟩
  rintro ⟨hne, rfl | rfl⟩
  · exact (center _ hne.symm).symm
  · exact center _ hne

/-- In a connected graph, the colour of one image determines the colour of every image. -/
private lemma hom_color_eq {V : Type} {G : SimpleGraph V} (hg : G.Connected)
    (c : G.Coloring (Fin 2)) {f g : G →g G} {u : V} (he : c (f u) = c (g u)) (v : V) :
    c (f v) = c (g v) := by
  have h := (reachable_iff_reflTransGen u v).mp (hg u v)
  induction h with
  | refl => exact he
  | tail _ hadj ih =>
    have hf := (fin_two_ne_iff _ _).mp (c.valid (f.map_adj hadj).symm)
    have hg' := (fin_two_ne_iff _ _).mp (c.valid (g.map_adj hadj).symm)
    rw [hf, hg', ih]

/-- A fixed source edge determines the images of its endpoints up to an image dart. At the
remaining vertices only the image in the prescribed colour class needs to be recorded. -/
private lemma end_le_of_small_color_fibers {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    (hg : G.IsTree) (c : G.Coloring (Fin 2)) {u v : Fin (n + 1)} (huv : G.Adj u v)
    {b : ℕ} (hb : ∀ i, Nat.card {x // c x = i} ≤ b) :
    numEndomorphisms G ≤ 2 * n * b ^ (n - 1) := by
  classical
  let e (i : Fin 2) : {x // c x = i} ↪ Fin b :=
    (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card (α := {x // c x = i})).symm).toEmbedding
      |>.trans (Fin.castLEEmb (hb i))
  let R := {x : Fin (n + 1) // ¬ (x = u ∨ x = v)}
  let F (f : G →g G) : G.Dart × (R → Fin b) :=
    (⟨(f u, f v), f.map_adj huv⟩, fun x ↦ e (c (f x)) ⟨f x, rfl⟩)
  have hF : Function.Injective F := by
    intro f g h
    have h₁ : f u = g u := congrArg (fun a ↦ a.1.fst) h
    have h₂ : f v = g v := congrArg (fun a ↦ a.1.snd) h
    apply DFunLike.ext
    intro x
    by_cases hx : x = u ∨ x = v
    · rcases hx with rfl | rfl
      · exact h₁
      · exact h₂
    · have hc := hom_color_eq hg.connected c (congrArg (fun x ↦ c x) h₁) x
      have hs : e (c (f x)) ⟨f x, rfl⟩ = e (c (g x)) ⟨g x, rfl⟩ :=
        congrArg (fun a ↦ a.2 ⟨x, hx⟩) h
      have code_congr (a : Fin (n + 1)) (i : Fin 2) (hi : c a = i) :
          e (c a) ⟨a, rfl⟩ = e i ⟨a, hi⟩ := by
        subst i
        rfl
      rw [code_congr (f x) (c (g x)) hc] at hs
      exact congrArg Subtype.val ((e _).injective hs)
  have hr : Nat.card R = n - 1 := by
    let : Fintype R := Fintype.ofFinite R
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq_or_eq_of_ne huv.ne, Fintype.card_fin]
    omega
  have hd := tree_dart_count hg
  calc
    numEndomorphisms G ≤ Nat.card (G.Dart × (R → Fin b)) := Nat.card_le_card_of_injective F hF
    _ = _ := by rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, hr, hd]

private lemma two_mul_pow_self_le (k : ℕ) (hk : 0 < k) : 2 * k ^ k ≤ (k + 1) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h := pow_add_mul_le_add_pow (a := m + 1) (b := 1) (Nat.zero_le _) (Nat.zero_le _) (m + 1)
  rw [Nat.cast_id, Nat.add_one_sub_one, mul_one, ← pow_succ' (m + 1) m] at h
  simpa only [two_mul, Nat.succ_eq_add_one] using h

private lemma end_le_star {n : ℕ} (G : SimpleGraph (Fin (n + 1))) (hg : G.IsTree) :
    numEndomorphisms G ≤ numEndomorphisms (starGraph (0 : Fin (n + 1))) := by
  classical
  cases n with
  | zero =>
    have hg' : G = starGraph (0 : Fin (0 + 1)) := by
      ext i j
      have hij : i = j := Fin.ext (by omega)
      simp [hij]
    rw [hg']
  | succ k =>
    let c := hg.coloringTwo
    by_cases hs : ∃ r, ∀ x, c x = c r → x = r
    · obtain ⟨r, hr⟩ := hs
      rw [graph_eq_star_of_color_fiber hg.connected c r hr, star_count_of_center r]
    · let u : Fin (k + 1 + 1) := 0
      obtain ⟨v, huv⟩ := hg.preconnected.exists_adj_of_nontrivial u
      have huvc : c u ≠ c v := c.valid huv
      have heach (i : Fin 2) : ∃ r, c r = i := by
        by_cases h : c u = i
        · exact ⟨u, h⟩
        · refine ⟨v, ?_⟩
          by_contra hv
          exact huvc (((fin_two_ne_iff _ _).mp h).trans ((fin_two_ne_iff _ _).mp hv).symm)
      have hlarge (i : Fin 2) : 2 ≤ Nat.card {x // c x = i} := by
        obtain ⟨r, hr⟩ := heach i
        have hn : ∃ x, c x = c r ∧ x ≠ r := by
          by_contra! hn
          exact hs ⟨r, hn⟩
        obtain ⟨x, hx, hxr⟩ := hn
        rw [Nat.card_eq_fintype_card]
        exact Fintype.one_lt_card_iff.mpr ⟨⟨x, hx.trans hr⟩, ⟨r, hr⟩, fun e ↦
          hxr (congrArg Subtype.val e)⟩
      have hsmall (i : Fin 2) : Nat.card {x // c x = i} ≤ k := by
        have := hlarge (i + 1)
        have := color_fiber_total c i
        omega
      have hk : 0 < k := by have := hlarge 0; have := hsmall 0; omega
      rw [star_count]
      calc
        _ ≤ 2 * (k + 1) * k ^ (k + 1 - 1) := end_le_of_small_color_fibers hg c huv hsmall
        _ = (k + 1) * (2 * k ^ k) := by rw [Nat.add_one_sub_one, Nat.mul_assoc, Nat.mul_left_comm 2]
        _ ≤ (k + 1) * (k + 1) ^ k := Nat.mul_le_mul_left _ (two_mul_pow_self_le _ hk)
        _ ≤ (k + 1) ^ (k + 1) + (k + 1) := by rw [← pow_succ']; exact Nat.le_add_right _ _

/-- A path homomorphism is determined by its minimum image and its signed steps. If its
minimum is in the last two vertices, only the two alternating maps are possible. -/
private lemma path_end_le_sharp (k : ℕ) :
    numEndomorphisms (pathGraph (k + 2)) ≤ k * 2 ^ (k + 1) + 2 := by
  let P := pathGraph (k + 2)
  let range (f : P →g P) : Finset (Fin (k + 2)) := Finset.univ.image (fun x ↦ f x)
  have hne (f : P →g P) : (range f).Nonempty := ⟨f 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  let m (f : P →g P) : Fin (k + 2) := (range f).min' (hne f)
  have hmin (f : P →g P) (i : Fin (k + 2)) : (m f).val ≤ (f i).val :=
    (range f).min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hhit (f : P →g P) : ∃ x, f x = m f := by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp ((range f).min'_mem (hne f))
    exact ⟨x, hx⟩
  let signs (f : P →g P) (j : Fin (k + 1)) : Bool :=
    decide ((f j.castSucc).val < (f j.succ).val)
  let F (f : P →g P) : (Fin k × (Fin (k + 1) → Bool)) ⊕ Bool :=
    if hf : (m f).val < k then Sum.inl (⟨(m f).val, hf⟩, signs f)
    else Sum.inr (decide ((f 0).val = k))
  have hstep (f : P →g P) (j : Fin (k + 1)) :
      (f j.castSucc).val + 1 = (f j.succ).val ∨
        (f j.succ).val + 1 = (f j.castSucc).val :=
    pathGraph_adj.mp (f.map_adj (pathGraph_adj.mpr (Or.inl rfl)))
  have htranslate {f g : P →g P} (h : signs f = signs g) (x : Fin (k + 2)) :
      (f x).val + (g 0).val = (g x).val + (f 0).val := by
    induction x using Fin.induction with
    | zero => exact Nat.add_comm _ _
    | succ j ih =>
      have hd : (f j.castSucc).val < (f j.succ).val ↔
          (g j.castSucc).val < (g j.succ).val :=
        by simpa [signs] using congrFun h j
      have hf := hstep f j
      have hg := hstep g j
      omega
  have hinj : Function.Injective F := by
    intro f g h
    by_cases hf : (m f).val < k <;> by_cases hg : (m g).val < k
    · have he : (⟨(m f).val, hf⟩ : Fin k) = ⟨(m g).val, hg⟩ ∧ signs f = signs g := by
        simpa only [F, dite_eq_left hf, dite_eq_left hg, Sum.inl.injEq, Prod.mk.injEq] using h
      have hm : (m f).val = (m g).val := congrArg (fun z : Fin k ↦ z.val) he.1
      obtain ⟨u, hu⟩ := hhit f
      obtain ⟨v, hv⟩ := hhit g
      have h₁ := htranslate he.2 u
      have h₂ := htranslate he.2 v
      have hu' := hmin g u
      have hv' := hmin f v
      rw [hu] at h₁
      rw [hv] at h₂
      have h₀ : (f 0).val = (g 0).val := by omega
      exact DFunLike.ext _ _ (fun x ↦ Fin.ext (by have := htranslate he.2 x; omega))
    · simp [F, hf, hg] at h
    · simp [F, hf, hg] at h
    · have h₀ : (f 0).val = k ↔ (g 0).val = k := by simpa [F, hf, hg] using h
      have hfa (x : Fin (k + 2)) : k ≤ (f x).val := (Nat.le_of_not_gt hf).trans (hmin f x)
      have hga (x : Fin (k + 2)) : k ≤ (g x).val := (Nat.le_of_not_gt hg).trans (hmin g x)
      apply DFunLike.ext
      intro x
      apply Fin.ext
      induction x using Fin.induction with
      | zero =>
        have := hfa 0
        have := hga 0
        omega
      | succ i ih =>
        have := hstep f i
        have := hstep g i
        have := hfa i.castSucc
        have := hga i.castSucc
        have := hfa i.succ
        have := hga i.succ
        omega
  calc
    _ ≤ Nat.card ((Fin k × (Fin (k + 1) → Bool)) ⊕ Bool) := Nat.card_le_card_of_injective F hinj
    _ = _ := by
      rw [Nat.card_sum, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_fin]
      simp only [Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma path_end_le (k : ℕ) :
    numEndomorphisms (pathGraph (k + 2)) ≤ (k + 1) * 2 ^ (k + 1) := by
  have h₂ : 2 ≤ 2 ^ (k + 1) := by
    simpa only [pow_one] using (pow_le_pow_right' (a := 2) (by decide) (show 1 ≤ k + 1 by omega))
  have h := Nat.add_le_add_left h₂ (k * 2 ^ (k + 1))
  exact (path_end_le_sharp k).trans (by simpa only [Nat.add_mul, Nat.one_mul] using h)

private lemma path_le_star (n : ℕ) (r : Fin (n + 1)) :
    numEndomorphisms (pathGraph (n + 1)) ≤ numEndomorphisms (starGraph r) := by
  rw [star_count_of_center r]
  exact end_le_star _ (isTree_pathGraph_add_one n)

/-- Vertices in one colour class can be sent independently to neighbours of a fixed vertex,
while all vertices in the other class are sent to that vertex. -/
private lemma degree_pow_le_end {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : G.Coloring (Fin 2)) (i : Fin 2) (r : V) :
    G.degree r ^ Nat.card {x // c x = i} ≤ numEndomorphisms G := by
  let F (f : {x // c x = i} → G.neighborSet r) : G →g G :=
    { toFun := fun x ↦ if hx : c x = i then (f ⟨x, hx⟩).val else r
      map_rel' := by
        intro u v huv
        have hne := c.valid huv
        by_cases hu : c u = i <;> by_cases hv : c v = i
        · exact (hne (hu.trans hv.symm)).elim
        · simpa only [dite_eq_left hu, dite_eq_right hv] using (f ⟨u, hu⟩).property.symm
        · simpa only [dite_eq_right hu, dite_eq_left hv, mem_neighborSet] using (f ⟨v, hv⟩).property
        · exact (hne (((fin_two_ne_iff _ _).mp hu).trans ((fin_two_ne_iff _ _).mp hv).symm)).elim }
  have hF : Function.Injective F := by
    intro f g h
    funext x
    apply Subtype.ext
    have hx : F f x = F g x := congrArg (fun a ↦ a x.val) h
    simpa only [F, RelHom.coeFn_mk, dite_eq_left x.property] using hx
  have h := Nat.card_le_card_of_injective F hF
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := G.neighborSet r),
    card_neighborSet_eq_degree] at h
  exact h

private lemma mul_four_pow_le_six_pow (a : ℕ) : a * 4 ^ a ≤ 6 ^ a := by
  have aux (b : ℕ) : (b + 2) * 4 ^ (b + 2) ≤ 6 ^ (b + 2) := by
    induction b with
    | zero => decide
    | succ b ih =>
      change (b + 2 + 1) * 4 ^ (b + 2 + 1) ≤ 6 ^ (b + 2 + 1)
      calc
        _ = (4 * (b + 2 + 1)) * 4 ^ (b + 2) := by
          rw [pow_succ' 4, ← Nat.mul_assoc, Nat.mul_comm (b + 2 + 1)]
        _ ≤ (6 * (b + 2)) * 4 ^ (b + 2) := Nat.mul_le_mul_right _ (by omega)
        _ = 6 * ((b + 2) * 4 ^ (b + 2)) := Nat.mul_assoc ..
        _ ≤ 6 * 6 ^ (b + 2) := Nat.mul_le_mul_left _ ih
        _ = _ := (pow_succ' 6 (b + 2)).symm
  cases a with
  | zero => decide
  | succ a => cases a with
    | zero => decide
    | succ a => exact aux a

private lemma path_le_of_large_degree {k : ℕ} (G : SimpleGraph (Fin (k + 2))) [DecidableRel G.Adj]
    (hg : G.IsTree) (r : Fin (k + 2)) (hr : 6 ≤ G.degree r) :
    numEndomorphisms (pathGraph (k + 2)) ≤ numEndomorphisms G := by
  let c := hg.coloringTwo
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, k + 2 ≤ 2 * Nat.card {x // c x = i} := by
    have h : Nat.card {x // c x = (0 : Fin 2)} + Nat.card {x // c x = (0 : Fin 2) + 1} =
        k + 2 := color_fiber_total c (n := k + 1) 0
    by_cases h₀ : k + 2 ≤ 2 * Nat.card {x // c x = (0 : Fin 2)}
    · exact ⟨0, h₀⟩
    · exact ⟨0 + 1, by omega⟩
  let a := Nat.card {x // c x = i}
  have hcount : 2 * ((k + 1) * 2 ^ (k + 1)) ≤ 2 * (a * 4 ^ a) := by
    calc
      _ = (k + 1) * 2 ^ (k + 2) := by rw [pow_succ' 2 (k + 1), Nat.mul_left_comm 2]
      _ ≤ (2 * a) * 2 ^ (2 * a) :=
        Nat.mul_le_mul ((Nat.le_succ _).trans hi) (pow_le_pow_right' (by decide) hi)
      _ = _ := by rw [Nat.mul_assoc, pow_mul]; rfl
  calc
    _ ≤ (k + 1) * 2 ^ (k + 1) := path_end_le k
    _ ≤ a * 4 ^ a := by omega
    _ ≤ 6 ^ a := mul_four_pow_le_six_pow a
    _ ≤ G.degree r ^ a := Nat.pow_le_pow_left hr _
    _ ≤ numEndomorphisms G := degree_pow_le_end c i r

private lemma sigma_subtype_ext {A B : Type} {p : A → B → Prop} {x y : Σ a, Subtype (p a)}
    (h₁ : x.1 = y.1) (h₂ : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨x, a⟩
  rcases y with ⟨y, b⟩
  dsimp at h₁ h₂
  subst y
  exact congrArg (Sigma.mk x) (Subtype.ext h₂)

/-- Restricting a homomorphism to the complement of a leaf leaves exactly one free choice:
the image of that leaf can be any neighbour of its parent's image. -/
private def restrictLeaf {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {a b : V}
    [DecidableEq V] (hab : G.Adj a b) (ha : ∀ x, G.Adj a x → x = b) :
    (G →g H) ≃ Σ f : G.induce ({a}ᶜ : Set V) →g H,
      H.neighborSet (f ⟨b, fun heq ↦ hab.ne heq.symm⟩) where
  toFun f := ⟨f.comp (SimpleGraph.Embedding.induce _).toHom, ⟨f a, f.map_adj hab.symm⟩⟩
  invFun p :=
    { toFun := fun x ↦ if hx : x = a then p.2.val else p.1 ⟨x, hx⟩
      map_rel' := by
        intro x y hxy
        by_cases hx : x = a
        · subst x
          have hy := ha y hxy
          subst y
          simpa only [dite_true, dite_eq_right hab.ne'] using p.2.property.symm
        · by_cases hy : y = a
          · subst y
            have hxb := ha x hxy.symm
            subst x
            simpa only [dite_true, dite_eq_right hab.ne', mem_neighborSet] using p.2.property
          · simpa only [dite_eq_right hx, dite_eq_right hy] using
              p.1.map_adj (show (G.induce ({a}ᶜ : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy) }
  left_inv f := by
    apply DFunLike.ext
    intro x
    by_cases hx : x = a <;> simp [hx]
  right_inv p := by
    apply sigma_subtype_ext
    · apply DFunLike.ext
      intro x
      have hx : x.val ≠ a := x.property
      simp [hx]
    · simp

/-- Counting by restriction at a leaf: each partial homomorphism extends in as many ways as
the degree of the image of the leaf's parent. -/
private lemma card_hom_remove_leaf {V W : Type} [Finite V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj] {a b : V}
    (hab : G.Adj a b) (ha : ∀ x, G.Adj a x → x = b) :
    let R := G.induce ({a}ᶜ : Set V)
    let hb : b ∈ ({a}ᶜ : Set V) := hab.ne'
    let _ : Fintype (R →g H) := Fintype.ofFinite _
    Nat.card (G →g H) = ∑ f : R →g H, H.degree (f ⟨b, hb⟩) := by
  classical
  let : Fintype (G.induce ({a}ᶜ : Set V) →g H) := Fintype.ofFinite _
  dsimp only
  rw [Nat.card_congr (restrictLeaf hab ha), Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]

/-- A tree of maximum degree two is spanned by any longest path. -/
private lemma path_iso_of_degree_le_two {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    [DecidableRel G.Adj] (hg : G.IsTree) (hdegree : ∀ x, G.degree x ≤ 2) :
    Nonempty (pathGraph (n + 1) ≃g G) := by
  classical
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have hclosed {x y : Fin (n + 1)} (hx : x ∈ p.support) (hxy : G.Adj x y) :
      y ∈ p.support := by
    by_contra hy
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    by_cases hzero : i = 0
    · subst i
      rw [Walk.getVert_zero] at hxy
      have h := hmax _ _ (p.cons hxy.symm) (hp.cons hy)
      simp only [Walk.length_cons] at h
      omega
    by_cases hend : i = p.length
    · subst i
      rw [Walk.getVert_length] at hxy
      have h := hmax _ _ (p.concat hxy) (hp.concat hy hxy)
      simp only [Walk.length_concat] at h
      omega
    let a := p.getVert (i - 1)
    let b := p.getVert (i + 1)
    have hab : a ≠ b := fun he ↦ by
      have hj := hp.getVert_injOn (show i - 1 ≤ p.length by omega)
        (show i + 1 ≤ p.length by omega) he
      omega
    have hya : y ≠ a := fun he ↦ hy (he ▸ p.getVert_mem_support (i - 1))
    have hyb : y ≠ b := fun he ↦ hy (he ▸ p.getVert_mem_support (i + 1))
    have ha : G.Adj (p.getVert i) a := by
      have h := p.adj_getVert_succ (i := i - 1) (by omega)
      simpa only [show i - 1 + 1 = i by omega] using h.symm
    have hb : G.Adj (p.getVert i) b := p.adj_getVert_succ (by omega)
    have hs : {y, a, b} ⊆ G.neighborFinset (p.getVert i) := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_neighborFinset]
      exact ⟨hxy, ha, hb⟩
    have hcard : ({y, a, b} : Finset (Fin (n + 1))).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hya, hyb]), Finset.card_pair hab]
    have h := Finset.card_le_card hs
    rw [hcard, card_neighborFinset_eq_degree] at h
    exact (by omega : ¬3 ≤ 2) (h.trans (hdegree _))
  have hspans (x : Fin (n + 1)) : x ∈ p.support := by
    have h := (reachable_iff_reflTransGen u x).mp (hg.connected u x)
    induction h with
    | refl => exact p.start_mem_support
    | tail _ hadj ih => exact hclosed ih hadj
  let f := hp.pathGraphCopy
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨i, hi, hil⟩ := Walk.mem_support_iff_exists_getVert.mp (hspans x)
    refine ⟨⟨i, by omega⟩, ?_⟩
    change p.support[i]'(by rw [Walk.length_support]; omega) = x
    simpa only [Walk.support_getElem_eq_getVert] using hi
  let e := Equiv.ofBijective f ⟨f.injective, hf⟩
  let Q := pathGraph (p.length + 1)
  let g := Iso.map e Q
  have hle : Q.map e ≤ G := f.toHom.map_le
  have hc : (Q.map e).Connected := g.connected_iff.mp (connected_pathGraph_add_one _)
  have heq : Q.map e = G := (isTree_iff_minimal_connected.mp hg).eq_of_le hc hle
  have hlen : p.length + 1 = n + 1 := by
    simpa only [Nat.card_fin] using Nat.card_congr e
  have htype : (Q ≃g Q.map e) = (Q ≃g G) :=
    congrArg (fun H : SimpleGraph (Fin (n + 1)) ↦ Q ≃g H) heq
  have hiso : Nonempty (pathGraph (p.length + 1) ≃g G) := ⟨cast htype g⟩
  exact (congrArg (fun m ↦ Nonempty (pathGraph m ≃g G)) hlen).mp hiso

private lemma path_le_of_degree_le_two {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    [DecidableRel G.Adj] (hg : G.IsTree) (hdegree : ∀ x, G.degree x ≤ 2) :
    numEndomorphisms (pathGraph (n + 1)) ≤ numEndomorphisms G := by
  obtain ⟨e⟩ := path_iso_of_degree_le_two hg hdegree
  exact le_of_eq (Nat.card_congr (e.homCongr e))

private noncomputable def degreeCount {V : Type} (G : SimpleGraph V) (x : V) : ℕ :=
  Nat.card (G.neighborSet x)

private lemma degreeCount_eq_degree {V : Type} (G : SimpleGraph V) (x : V)
    [Fintype (G.neighborSet x)] : degreeCount G x = G.degree x := by
  rw [degreeCount, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]

/-- Degree at an undeleted vertex drops by one precisely at the leaf's parent. -/
private lemma degreeCount_remove_leaf {V : Type} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {a b : V}
    (hab : G.Adj a b) (ha : ∀ x, G.Adj a x → x = b) (x : ({a}ᶜ : Set V)) :
    degreeCount G x.val = degreeCount (G.induce ({a}ᶜ : Set V)) x +
      if x.val = b then 1 else 0 := by
  classical
  let F := {y : G.neighborSet x.val // y.val = a}
  let B := {y : G.neighborSet x.val // y.val ≠ a}
  let e : (G.induce ({a}ᶜ : Set V)).neighborSet x ≃ B :=
    { toFun := fun y ↦ ⟨⟨y.val.val, y.property⟩, y.val.property⟩
      invFun := fun y ↦ ⟨⟨y.val.val, y.property⟩, y.val.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have he : Nat.card (G.neighborSet x.val) = Nat.card F + Nat.card B := by
    rw [← Nat.card_congr (Equiv.sumCompl (fun y : G.neighborSet x.val ↦ y.val = a))]
    exact Nat.card_sum
  have hF : Nat.card F = if x.val = b then 1 else 0 := by
    split
    · rename_i hx
      have hb : G.Adj x.val a := by rw [hx]; exact hab.symm
      exact Nat.card_eq_one_iff_exists.mpr ⟨⟨⟨a, hb⟩, rfl⟩, fun y ↦
        Subtype.ext (Subtype.ext y.property)⟩
    · rename_i hx
      have : IsEmpty F := ⟨fun y ↦ by
        have hy : G.Adj x.val y.val.val := y.val.property
        rw [y.property] at hy
        exact hx (ha _ hy.symm)⟩
      exact Nat.card_eq_zero.mpr (Or.inl ‹_›)
  rw [degreeCount, degreeCount, he, Nat.card_congr e, hF, Nat.add_comm]

/-- Unnormalized stationary weights for vertex factors `A` and neighbour masses `B`.
The exponent formula does not require choosing a root in the source tree. -/
private noncomputable def homWeight {V W : Type} [Fintype V] {S : SimpleGraph V} {U : SimpleGraph W}
    (A B : W → ℝ) (f : S →g U) : ℝ :=
  ∏ v, A (f v) * B (f v) ^ (1 - (degreeCount S v : ℤ))

private lemma homWeight_pos {V W : Type} [Fintype V] {S : SimpleGraph V} {U : SimpleGraph W}
    {A B : W → ℝ} (hA : ∀ x, 0 < A x) (hB : ∀ x, 0 < B x) (f : S →g U) :
    0 < homWeight A B f := by
  unfold homWeight
  exact Finset.prod_pos fun v _ ↦ mul_pos (hA _) (zpow_pos (hB _) _)

private lemma homWeight_remove_leaf {V W : Type} [Fintype V] [DecidableEq V]
    {S : SimpleGraph V} {U : SimpleGraph W} {a b : V} (A B : W → ℝ) (hB : ∀ x, 0 < B x)
    (hab : S.Adj a b) (ha : ∀ x, S.Adj a x → x = b) (hd : degreeCount S a = 1) (f : S →g U) :
    homWeight A B f = homWeight A B (restrictLeaf hab ha f).1 * A (f a) / B (f b) := by
  classical
  let R := S.induce ({a}ᶜ : Set V)
  let pb : ({a}ᶜ : Set V) := ⟨b, hab.ne'⟩
  let wt (x : ({a}ᶜ : Set V)) := A (f x) * B (f x) ^ (1 - (degreeCount R x : ℤ))
  let correction (x : ({a}ᶜ : Set V)) : ℝ := if x = pb then (B (f b))⁻¹ else 1
  have hterm (x : ({a}ᶜ : Set V)) :
      A (f x) * B (f x) ^ (1 - (degreeCount S x.val : ℤ)) = wt x * correction x := by
    rw [degreeCount_remove_leaf hab ha x]
    by_cases hx : x = pb
    · subst x
      simp only [wt, correction, pb, ite_eq_left rfl]
      change A (f b) * B (f b) ^ (1 - ((degreeCount R pb + 1 : ℕ) : ℤ)) =
        (A (f b) * B (f b) ^ (1 - (degreeCount R pb : ℤ))) * (B (f b))⁻¹
      rw [Nat.cast_add, Nat.cast_one, ← sub_sub, zpow_sub₀ (hB _).ne', zpow_one,
        div_eq_mul_inv, mul_assoc]
    · have hx' : x.val ≠ b := fun h ↦ hx (Subtype.ext h)
      simp [wt, correction, hx, hx', R]
  have hc : ∏ x : ({a}ᶜ : Set V), correction x = (B (f b))⁻¹ := by
    rw [Fintype.prod_eq_single pb (fun x hx ↦ ite_eq_right hx)]
    exact ite_eq_left rfl
  unfold homWeight
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ a]
  simp only [hd, Nat.cast_one, sub_self, zpow_zero, mul_one]
  calc
    _ = A (f a) * ∏ x : ({a}ᶜ : Set V), wt x * correction x := by
      congr 1
      exact Finset.prod_congr rfl fun x _ ↦ hterm x
    _ = _ := by
      rw [Finset.prod_mul_distrib, hc, div_eq_mul_inv, ← mul_assoc, mul_comm (A (f a))]
      rfl

/-- The stationary marginal at a fixed source vertex is `A x * B x`. Deleting a different
leaf cancels its parent's change of exponent against the sum of the permitted factors `A`. -/
private lemma homWeight_marginal {W : Type} [Fintype W] {U : SimpleGraph W}
    [DecidableRel U.Adj] [DecidableEq W] (A B : W → ℝ) (hB : ∀ x, 0 < B x)
    (hAB : ∀ x, (∑ y : U.neighborSet x, A y) = B x) (x : W) :
    ∀ (m : ℕ) {V : Type} [Fintype V] {S : SimpleGraph V}, Fintype.card V = m →
      S.IsTree → ∀ v : V,
      let _ : Fintype (S →g U) := Fintype.ofFinite _
      (∑ f : S →g U, if f v = x then homWeight A B f else 0) = A x * B x := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro V inst S hv hS v
    let : Fintype (S →g U) := Fintype.ofFinite _
    by_cases hm : m ≤ 1
    · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (hv ▸ hm)
      have : Unique V := ⟨⟨v⟩, fun y ↦ Subsingleton.elim y v⟩
      let f₀ : S →g U := ⟨fun _ ↦ x, fun h ↦ False.elim (h.ne (Subsingleton.elim _ _))⟩
      have hz : degreeCount S v = 0 := by
        have : IsEmpty (S.neighborSet v) := ⟨fun y ↦ y.property.ne (Subsingleton.elim _ _)⟩
        exact Nat.card_eq_zero.mpr (Or.inl ‹_›)
      dsimp only
      rw [Finset.sum_eq_single f₀]
      · change (if x = x then homWeight A B f₀ else 0) = _
        simp [homWeight, hz, f₀, show (default : V) = v from Subsingleton.elim _ _]
      · intro f _ hf
        apply ite_eq_right
        intro he
        apply hf
        exact DFunLike.ext _ _ (fun y ↦ (Subsingleton.elim y v) ▸ he)
      · simp
    · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨l, r, hlr, hl, hr⟩ := hS.exists_ne_and_degree_eq_one
      obtain ⟨a, hav, had⟩ : ∃ a, a ≠ v ∧ S.degree a = 1 := by
        by_cases h : l = v
        · exact ⟨r, fun hn ↦ hlr (h.trans hn.symm), hr⟩
        · exact ⟨l, h, hl⟩
      obtain ⟨b, hab, ha⟩ := (degree_eq_one_iff_existsUnique_adj.mp had)
      let R := S.induce ({a}ᶜ : Set V)
      let pv : ({a}ᶜ : Set V) := ⟨v, hav.symm⟩
      let pb : ({a}ᶜ : Set V) := ⟨b, hab.ne'⟩
      have hR : R.IsTree :=
        ⟨hS.connected.induce_compl_singleton_of_degree_eq_one had, hS.isAcyclic.induce _⟩
      have hc : Fintype.card ({a}ᶜ : Set V) < m := by
        rw [← hv]
        exact Fintype.card_subtype_lt (x := a) (p := (· ∈ ({a}ᶜ : Set V))) (by simp)
      let e := restrictLeaf (H := U) hab ha
      let Z (f : R →g U) : ℝ := if f pv = x then homWeight A B f else 0
      let : Fintype (R →g U) := Fintype.ofFinite _
      have hd : degreeCount S a = 1 := (degreeCount_eq_degree S a).trans had
      change (∑ f : S →g U, if f v = x then homWeight A B f else 0) = _
      calc
        _ = ∑ p : Σ f : R →g U, U.neighborSet (f pb), Z p.1 * A p.2 / B (p.1 pb) := by
          apply Fintype.sum_equiv e
          intro f
          change (if f v = x then homWeight A B f else 0) =
            (if f v = x then homWeight A B (e f).1 else 0) * A (f a) / B (f b)
          rw [homWeight_remove_leaf A B hB hab ha hd f]
          split <;> simp [e]
        _ = ∑ f : R →g U, Z f := by
          rw [Fintype.sum_sigma]
          apply Finset.sum_congr rfl
          intro f _
          change (∑ y : U.neighborSet (f pb), Z f * A y / B (f pb)) = Z f
          simp only [div_eq_mul_inv, mul_assoc]
          rw [← Finset.mul_sum, ← Finset.sum_mul, hAB, mul_inv_cancel₀ (hB _).ne', mul_one]
        _ = A x * B x := ih _ hc rfl hR pv

/-- Every observable of one image vertex has the degree-weighted marginal. -/
private lemma homWeight_eval {V W : Type} [Fintype V] [Fintype W]
    {S : SimpleGraph V} {U : SimpleGraph W} [DecidableRel U.Adj] (hS : S.IsTree)
    {A B : W → ℝ} (hB : ∀ x, 0 < B x)
    (hAB : ∀ x, (∑ y : U.neighborSet x, A y) = B x) (v : V) (g : W → ℝ) :
    let _ : Fintype (S →g U) := Fintype.ofFinite _
    (∑ f : S →g U, homWeight A B f * g (f v)) = ∑ x : W, A x * B x * g x := by
  classical
  let : Fintype (S →g U) := Fintype.ofFinite _
  change (∑ f : S →g U, homWeight A B f * g (f v)) = _
  calc
    _ = ∑ f : S →g U, ∑ x : W, (if f v = x then homWeight A B f else 0) * g x := by
      apply Finset.sum_congr rfl
      intro f _
      simp [ite_mul]
    _ = ∑ x : W, (∑ f : S →g U, if f v = x then homWeight A B f else 0) * g x := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [homWeight_marginal A B hB hAB x _ rfl hS v]

/-- Log-sum inequality against the uniform weights, without introducing a probability type. -/
private lemma log_le_of_weight {A : Type} [Fintype A] [Nonempty A] (w : A → ℝ)
    (hw : ∀ a, 0 < w a) :
    let s := ∑ a, w a
    s * (Real.log s - Real.log (Fintype.card A)) ≤ ∑ a, w a * Real.log (w a) := by
  classical
  let s := ∑ a, w a
  let c : ℝ := Fintype.card A
  have hs : 0 < s := Finset.sum_pos (fun a _ ↦ hw a) Finset.univ_nonempty
  have hc : 0 < c := Nat.cast_pos.mpr Fintype.card_pos
  have hpoint (a : A) : w a * (Real.log (s / c) - Real.log (w a)) ≤ s / c - w a := by
    have hsc := div_pos hs hc
    rw [← Real.log_div hsc.ne' (hw a).ne']
    calc
      _ ≤ w a * (s / c / w a - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hsc (hw a))) (hw a).le
      _ = _ := by rw [mul_sub, mul_one, mul_div_cancel₀ _ (hw a).ne']
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun a _ ↦ hpoint a)
  simp_rw [mul_sub] at hsum
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hsum
  change s * Real.log (s / c) - (∑ a, w a * Real.log (w a)) ≤ c * (s / c) - s at hsum
  rw [Real.log_div hs.ne' hc.ne', mul_div_cancel₀ _ hc.ne', sub_self, sub_nonpos] at hsum
  exact hsum

private lemma homWeight_log_sum {V W : Type} [Fintype V] [Fintype W]
    {S : SimpleGraph V} {U : SimpleGraph W} [DecidableRel U.Adj] (hS : S.IsTree)
    {A B : W → ℝ} (hA : ∀ x, 0 < A x) (hB : ∀ x, 0 < B x)
    (hAB : ∀ x, (∑ y : U.neighborSet x, A y) = B x) :
    let _ : Fintype (S →g U) := Fintype.ofFinite _
    (∑ f : S →g U, homWeight A B f * Real.log (homWeight A B f)) =
      Fintype.card V * (∑ x : W, A x * B x * Real.log (A x)) +
      (∑ v : V, (1 - (degreeCount S v : ℝ))) * (∑ x : W, A x * B x * Real.log (B x)) := by
  classical
  let : Fintype (S →g U) := Fintype.ofFinite _
  change (∑ f : S →g U, homWeight A B f * Real.log (homWeight A B f)) = _
  have hlog (f : S →g U) : Real.log (homWeight A B f) =
      (∑ v : V, Real.log (A (f v))) +
      ∑ v : V, (1 - (degreeCount S v : ℝ)) * Real.log (B (f v)) := by
    have hterm (v : V) : Real.log (A (f v) * B (f v) ^ (1 - (degreeCount S v : ℤ))) =
        Real.log (A (f v)) + (1 - (degreeCount S v : ℝ)) * Real.log (B (f v)) := by
      rw [Real.log_mul (hA _).ne' (zpow_ne_zero _ (hB _).ne'), Real.log_zpow,
        Int.cast_sub, Int.cast_one, Int.cast_natCast]
    unfold homWeight
    rw [Real.log_prod (fun v _ ↦ mul_ne_zero (hA _).ne' (zpow_ne_zero _ (hB _).ne'))]
    simp_rw [hterm, Finset.sum_add_distrib]
  have expand (p : V → ℝ) (g : W → ℝ) :
      (∑ f : S →g U, homWeight A B f * ∑ v : V, p v * g (f v)) =
      (∑ v : V, p v) * (∑ x : W, A x * B x * g x) := by
    calc
      _ = ∑ v : V, ∑ f : S →g U, homWeight A B f * (p v * g (f v)) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro v _
        calc
          _ = p v * ∑ f : S →g U, homWeight A B f * g (f v) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm ..
          _ = _ := by rw [homWeight_eval hS hB hAB v g]
  have h₁ := expand (fun _ ↦ 1) (fun x ↦ Real.log (A x))
  simp only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h₁
  simp_rw [hlog, mul_add, Finset.sum_add_distrib]
  rw [h₁, expand (fun v ↦ 1 - (degreeCount S v : ℝ)) (fun x ↦ Real.log (B x))]

private lemma tree_sum_degreeCount_of_card {V : Type} [Fintype V] {k : ℕ} {G : SimpleGraph V}
    (hG : G.IsTree) (hcard : Fintype.card V = k + 2) :
    (∑ v, degreeCount G v) = 2 * (k + 1) := by
  classical
  have he := hG.card_edgeFinset
  rw [hcard] at he
  simp_rw [degreeCount_eq_degree]
  rw [G.sum_degrees_eq_twice_card_edges, show G.edgeFinset.card = k + 1 by omega]

private lemma tree_sum_degreeCount {k : ℕ} {G : SimpleGraph (Fin (k + 2))} (hG : G.IsTree) :
    (∑ v, degreeCount G v) = 2 * (k + 1) :=
  tree_sum_degreeCount_of_card hG (Fintype.card_fin _)

/-- Stationary-weight lower bound with a first-order correction for nonuniform initial
edge weights. The mean conditional log-degree must be at least `log 2`. -/
private lemma end_ge_of_stationary_weights {V : Type} [Fintype V] {k : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) (hcard : Fintype.card V = k + 2) (A B : V → ℝ)
    (hA : ∀ x, 0 < A x) (hB : ∀ x, 0 < B x)
    (hAB : ∀ x, (∑ y : G.neighborSet x, A y) = B x)
    (hmean : (∑ x, A x * B x) * Real.log 2 ≤
      ∑ x, A x * B x * (Real.log (B x) - Real.log (A x))) :
    ((∑ x, A x * B x) - 2 * ∑ x, A x * B x * Real.log (A x)) * 2 ^ k ≤
      (numEndomorphisms G : ℝ) := by
  classical
  let : Fintype (G →g G) := Fintype.ofFinite _
  have : Nonempty (G →g G) := ⟨Hom.id⟩
  let D : ℝ := ∑ x, A x * B x
  let LA : ℝ := ∑ x, A x * B x * Real.log (A x)
  let LB : ℝ := ∑ x, A x * B x * Real.log (B x)
  let N : ℝ := Fintype.card (G →g G)
  have : Nonempty V := hG.connected.nonempty
  have hDpos : 0 < D := Finset.sum_pos (fun x _ ↦ mul_pos (hA x) (hB x)) Finset.univ_nonempty
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hmass : (∑ f : G →g G, homWeight A B f) = D := by
    obtain ⟨v⟩ := hG.connected.nonempty
    simpa only [mul_one] using homWeight_eval hG hB hAB v (fun _ ↦ 1)
  have hsum : (∑ v, (degreeCount G v : ℝ)) = 2 * (k + 1) := by
    exact_mod_cast tree_sum_degreeCount_of_card hG hcard
  have hcoef : (∑ v, (1 - (degreeCount G v : ℝ))) = -(k : ℝ) := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, hcard,
      nsmul_eq_mul, mul_one]
    push_cast
    ring
  have hcond : D * Real.log 2 ≤ LB - LA := by
    dsimp [LB, LA]
    rw [← Finset.sum_sub_distrib]
    simpa only [mul_sub] using hmean
  have hh := log_le_of_weight (homWeight (S := G) (U := G) A B) (homWeight_pos hA hB)
  dsimp only at hh
  rw [hmass, homWeight_log_sum hG hA hB hAB, hcoef, hcard] at hh
  change D * (Real.log D - Real.log N) ≤ ((k + 2 : ℕ) : ℝ) * LA + -(k : ℝ) * LB at hh
  push_cast at hh
  have hbound : D * (Real.log D - Real.log N) ≤ 2 * LA - (k : ℝ) * (D * Real.log 2) := by
    have he := mul_le_mul_of_nonneg_left hcond (Nat.cast_nonneg (α := ℝ) k)
    nlinarith only [hh, he]
  let C : ℝ := D * 2 ^ k
  have hCpos : 0 < C := mul_pos hDpos (by positivity)
  have hratio : -2 * LA / D ≤ Real.log (N / C) := by
    rw [Real.log_div hNpos.ne' hCpos.ne']
    dsimp [C]
    rw [Real.log_mul hDpos.ne' (by positivity), Real.log_pow, div_le_iff₀ hDpos]
    nlinarith only [hbound]
  have hlin := hratio.trans (Real.log_le_sub_one_of_pos (div_pos hNpos hCpos))
  have hdiv : -2 * LA / D + 1 ≤ N / C := by linarith only [hlin]
  rw [numEndomorphisms, Nat.card_eq_fintype_card]
  change (D - 2 * LA) * 2 ^ k ≤ N
  calc
    _ = (-2 * LA / D + 1) * C := by
      dsimp [C]
      field_simp [hDpos.ne']
      ring
    _ ≤ _ := (le_div_iff₀ hCpos).mp hdiv

/-- The stationary-degree criterion is the specialization where each vertex factor is one. -/
private lemma end_ge_of_log_degrees {k : ℕ} {G : SimpleGraph (Fin (k + 2))} (hG : G.IsTree)
    (hlog : (2 * (k + 1) : ℝ) * Real.log 2 ≤
      ∑ v, (degreeCount G v : ℝ) * Real.log (degreeCount G v)) :
    (k + 1) * 2 ^ (k + 1) ≤ numEndomorphisms G := by
  classical
  let B (x : Fin (k + 2)) : ℝ := degreeCount G x
  have hpos (v : Fin (k + 2)) : 0 < B v := by
    dsimp [B]
    exact Nat.cast_pos.mpr ((degreeCount_eq_degree G v).symm ▸
      hG.preconnected.degree_pos_of_nontrivial v)
  have hAB (x : Fin (k + 2)) : (∑ _y : G.neighborSet x, (1 : ℝ)) = B x := by
    simp [B, degreeCount, Nat.card_eq_fintype_card]
  have hsum : (∑ v, B v) = 2 * (k + 1) := by
    dsimp [B]
    exact_mod_cast tree_sum_degreeCount hG
  have hw := end_ge_of_stationary_weights hG (Fintype.card_fin _)
    (fun _ ↦ 1) B (fun _ ↦ zero_lt_one) hpos hAB
    (by simpa only [one_mul, Real.log_one, sub_zero, hsum, B] using hlog)
  simp only [one_mul, Real.log_one, mul_zero, Finset.sum_const_zero, sub_zero, hsum] at hw
  rw [pow_succ' 2, ← Nat.mul_assoc, Nat.mul_comm (k + 1) 2]
  exact_mod_cast hw

private noncomputable def degreeLogDefect (d : ℕ) : ℝ :=
  (d : ℝ) * Real.log d - (2 * (d : ℝ) - 2) * Real.log 2

private lemma degreeLogDefect_ge_four {d : ℕ} (hd : 4 ≤ d) :
    2 * Real.log 2 ≤ degreeLogDefect d := by
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog : 2 * Real.log 2 ≤ Real.log d := calc
    _ = Real.log ((2 : ℝ) ^ 2) := by rw [Real.log_pow]; norm_num
    _ ≤ _ := Real.log_le_log (by positivity) (by norm_num; exact hd)
  have hb := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) d)
  dsimp only [degreeLogDefect]
  nlinarith only [hb]

private lemma degreeLogDefect_ge_three {d : ℕ} (hd : 3 ≤ d) :
    (2 / 3 : ℝ) * Real.log 2 ≤ degreeLogDefect d := by
  by_cases h : 4 ≤ d
  · apply le_trans _ (degreeLogDefect_ge_four h)
    exact mul_le_mul_of_nonneg_right (by norm_num) (Real.log_pos (by norm_num)).le
  · have he : d = 3 := by omega
    subst d
    have hlog : Real.log ((2 : ℝ) ^ 14) ≤ Real.log ((3 : ℝ) ^ 9) :=
      Real.log_le_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlog
    norm_num [degreeLogDefect] at hlog ⊢
    linarith only [hlog]

private lemma degreeLogDefect_nonneg {d : ℕ} (hd : 0 < d) : 0 ≤ degreeLogDefect d := by
  by_cases h : 3 ≤ d
  · exact le_trans (by positivity) (degreeLogDefect_ge_three h)
  · obtain rfl | rfl : d = 1 ∨ d = 2 := by omega
    · norm_num [degreeLogDefect]
    · norm_num [degreeLogDefect]

/-- A vertex of degree at least four, or three branching vertices, pay for the full deficit
between the baseline degree sum and the degree-weighted log sum. -/
private lemma log_degrees_ge_of_branching {k : ℕ} {G : SimpleGraph (Fin (k + 2))} (hG : G.IsTree)
    (hbranch : (∃ v, 4 ≤ degreeCount G v) ∨
      3 ≤ (Finset.univ.filter fun v ↦ 3 ≤ degreeCount G v).card) :
    (2 * (k + 1) : ℝ) * Real.log 2 ≤
      ∑ v, (degreeCount G v : ℝ) * Real.log (degreeCount G v) := by
  classical
  have hpos (v : Fin (k + 2)) : 0 < degreeCount G v := by
    rw [degreeCount_eq_degree]
    exact hG.preconnected.degree_pos_of_nontrivial v
  have hdef : 2 * Real.log 2 ≤ ∑ v, degreeLogDefect (degreeCount G v) := by
    rcases hbranch with ⟨v, hv⟩ | hv
    · exact (degreeLogDefect_ge_four hv).trans
        (Finset.single_le_sum (f := fun x ↦ degreeLogDefect (degreeCount G x))
          (fun x _ ↦ degreeLogDefect_nonneg (hpos x)) (Finset.mem_univ v))
    · let s := Finset.univ.filter fun v ↦ 3 ≤ degreeCount G v
      have hs : (3 : ℝ) ≤ s.card := by exact_mod_cast hv
      calc
        _ = (3 : ℝ) * ((2 / 3 : ℝ) * Real.log 2) := by ring
        _ ≤ (s.card : ℝ) * ((2 / 3 : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_right hs (by positivity)
        _ = ∑ _v ∈ s, (2 / 3 : ℝ) * Real.log 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ s, degreeLogDefect (degreeCount G v) :=
          Finset.sum_le_sum fun _ hv ↦ degreeLogDefect_ge_three (Finset.mem_filter.mp hv).2
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun x _ _ ↦ degreeLogDefect_nonneg (hpos x)
  have hsum : (∑ v, (degreeCount G v : ℝ)) = 2 * (k + 1) := by
    exact_mod_cast tree_sum_degreeCount hG
  simp_rw [degreeLogDefect] at hdef
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hdef
  push_cast at hdef
  nlinarith only [hdef]

private lemma path_le_of_branching {k : ℕ} {G : SimpleGraph (Fin (k + 2))} (hG : G.IsTree)
    (hbranch : (∃ v, 4 ≤ degreeCount G v) ∨
      3 ≤ (Finset.univ.filter fun v ↦ 3 ≤ degreeCount G v).card) :
    numEndomorphisms (pathGraph (k + 2)) ≤ numEndomorphisms G :=
  (path_end_le k).trans (end_ge_of_log_degrees hG (log_degrees_ge_of_branching hG hbranch))

private lemma sum_indicator_card {V : Type} [Fintype V] (p : V → Prop) [DecidablePred p] :
    (∑ v, if p v then (1 : ℝ) else 0) = (Nat.card {v // p v} : ℝ) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_filter]
  simp

/-- In a nontrivial subcubic tree there are exactly two more leaves than trivalent vertices. -/
private lemma subcubic_leaf_count {k : ℕ} {G : SimpleGraph (Fin (k + 2))} (hG : G.IsTree)
    (hmax : ∀ v, degreeCount G v ≤ 3) :
    let l := Nat.card {v // degreeCount G v = 1}
    let b := Nat.card {v // degreeCount G v = 3}
    l = b + 2 ∧ l + b ≤ k + 2 := by
  classical
  have hpos (v : Fin (k + 2)) : 0 < degreeCount G v := by
    rw [degreeCount_eq_degree]
    exact hG.preconnected.degree_pos_of_nontrivial v
  let l := Nat.card {v // degreeCount G v = 1}
  let b := Nat.card {v // degreeCount G v = 3}
  let I (i : ℕ) (v : Fin (k + 2)) : ℝ := if degreeCount G v = i then 1 else 0
  have ht (v : Fin (k + 2)) : (degreeCount G v : ℝ) = 2 + I 3 v - I 1 v := by
    have h : degreeCount G v = 1 ∨ degreeCount G v = 2 ∨ degreeCount G v = 3 := by
      have := hpos v
      have := hmax v
      omega
    rcases h with h | h | h <;> norm_num [I, h]
  have hs : (∑ v, (degreeCount G v : ℝ)) = 2 * (k + 1) := by
    exact_mod_cast tree_sum_degreeCount hG
  have h₁ : (∑ v, I 1 v) = l := sum_indicator_card _
  have h₃ : (∑ v, I 3 v) = b := sum_indicator_card _
  have hcount : (l : ℝ) = (b : ℝ) + 2 := by
    simp_rw [ht] at hs
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, h₁, h₃,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    push_cast at hs
    linarith only [hs]
  have hdisj (v : Fin (k + 2)) : I 1 v + I 3 v ≤ 1 := by
    by_cases hl : degreeCount G v = 1
    · norm_num [I, hl]
    · by_cases hb : degreeCount G v = 3 <;> simp [I, hl, hb]
  have hle := Finset.sum_le_sum (s := Finset.univ) (fun v _ ↦ hdisj v)
  rw [Finset.sum_add_distrib, h₁, h₃, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hle
  exact ⟨by exact_mod_cast hcount, by exact_mod_cast hle⟩

private noncomputable def leafNbrCount {V : Type} (G : SimpleGraph V) (x : V) : ℕ :=
  Nat.card {y : G.neighborSet x // degreeCount G y.val = 1}

private lemma sum_leafNbrCount {V : Type} [Fintype V] (G : SimpleGraph V) :
    (∑ x, (leafNbrCount G x : ℝ)) = (Nat.card {v // degreeCount G v = 1} : ℝ) := by
  classical
  have h (x : V) : (leafNbrCount G x : ℝ) =
      ∑ y : V, if G.Adj x y ∧ degreeCount G y = 1 then 1 else 0 := by
    let e : {y : G.neighborSet x // degreeCount G y.val = 1} ≃
        {y : V // G.Adj x y ∧ degreeCount G y = 1} :=
      { toFun := fun y ↦ ⟨y.val.val, y.val.property, y.property⟩
        invFun := fun y ↦ ⟨⟨y.val, y.property.1⟩, y.property.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [leafNbrCount, Nat.card_congr e, sum_indicator_card]
  simp_rw [h]
  rw [Finset.sum_comm, ← sum_indicator_card]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : degreeCount G y = 1
  · simp only [hy, and_true, ite_true]
    have hs : (∑ x : V, if G.Adj x y then (1 : ℝ) else 0) = degreeCount G y := by
      calc
        _ = ∑ x : V, if G.Adj y x then (1 : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          have hxy : G.Adj x y ↔ G.Adj y x := ⟨Adj.symm, Adj.symm⟩
          simp only [hxy]
        _ = _ := sum_indicator_card _
    rw [hs, hy]
    norm_num
  · simp [hy]

private lemma leafFactors_sum {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (w : ℝ) (x : V) :
    (∑ y : G.neighborSet x, if degreeCount G y.val = 1 then w else 1) =
      (degreeCount G x : ℝ) - (1 - w) * (leafNbrCount G x : ℝ) := by
  classical
  have hh (y : G.neighborSet x) : (if degreeCount G y.val = 1 then w else 1) =
      1 - (1 - w) * (if degreeCount G y.val = 1 then 1 else 0) := by
    split <;> ring
  simp_rw [hh, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_indicator_card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card]
  rfl

/-- If every neighbour of a vertex is a leaf, connectedness makes that vertex universal. -/
private lemma universal_of_leafNeighbours {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (r : V) (h : ∀ x, G.Adj r x → degreeCount G x = 1) :
    G.IsUniversal r := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have hh (v : V) : v = r ∨ G.Adj r v := by
    have hv := (reachable_iff_reflTransGen r v).mp (hG r v)
    induction hv with
    | refl => exact Or.inl rfl
    | tail _ hadj ih =>
      rcases ih with h₁ | h₁
      · exact Or.inr (h₁ ▸ hadj)
      · have hdeg := (degreeCount_eq_degree G _).symm.trans (h _ h₁)
        obtain ⟨_, _, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
        exact Or.inl ((hu _ hadj).trans (hu _ h₁.symm).symm)
  intro v hv
  exact (hh v).resolve_left (Ne.symm hv)

private lemma leafNbrCount_lt_of_nonuniversal {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (x : V) (hx : ¬G.IsUniversal x) :
    leafNbrCount G x < degreeCount G x := by
  classical
  let : Fintype V := Fintype.ofFinite V
  obtain ⟨y, hy, hd⟩ : ∃ y, G.Adj x y ∧ degreeCount G y ≠ 1 := by
    by_contra! hn
    exact hx (universal_of_leafNeighbours hG x hn)
  rw [leafNbrCount, degreeCount, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_lt (x := ⟨y, hy⟩) hd

private noncomputable def leafFactor (d : ℕ) (w : ℝ) : ℝ := if d = 1 then w else 1

private noncomputable def leafMass (d l : ℕ) (w : ℝ) : ℝ := d - (1 - w) * l

private lemma leafFactor_pos (d : ℕ) {w : ℝ} (hw : 0 < w) : 0 < leafFactor d w := by
  unfold leafFactor
  split <;> positivity

private lemma leafMass_pos {d l : ℕ} {w : ℝ} (hl : l < d) (hw : 0 < w) :
    0 < leafMass d l w := by
  have hld : (l : ℝ) < d := by exact_mod_cast hl
  have hn : (0 : ℝ) ≤ l := by positivity
  unfold leafMass
  nlinarith only [hld, mul_nonneg hw.le hn]

private lemma leaf_moments {k : ℕ} {G : SimpleGraph (Fin (k + 2))} (hG : G.IsTree)
    (hl : ∀ x, leafNbrCount G x < degreeCount G x) (w : ℝ) :
    let A := fun x ↦ leafFactor (degreeCount G x) w
    let B := fun x ↦ leafMass (degreeCount G x) (leafNbrCount G x) w
    let l : ℝ := Nat.card {v // degreeCount G v = 1}
    (∑ x, A x * B x) = 2 * (k + 1) - 2 * (1 - w) * l ∧
      (∑ x, A x * B x * Real.log (A x)) = l * (w * Real.log w) := by
  classical
  let I (x : Fin (k + 2)) : ℝ := if degreeCount G x = 1 then 1 else 0
  let A (x : Fin (k + 2)) : ℝ := leafFactor (degreeCount G x) w
  let B (x : Fin (k + 2)) : ℝ := leafMass (degreeCount G x) (leafNbrCount G x) w
  let l : ℝ := Nat.card {v // degreeCount G v = 1}
  have hI : (∑ x, I x) = l := sum_indicator_card _
  have hN : (∑ x, (leafNbrCount G x : ℝ)) = l := sum_leafNbrCount G
  have hsum : (∑ x, (degreeCount G x : ℝ)) = 2 * (k + 1) := by
    exact_mod_cast tree_sum_degreeCount hG
  have hmass (x : Fin (k + 2)) :
      A x * B x = (degreeCount G x : ℝ) - (1 - w) * (leafNbrCount G x : ℝ) - (1 - w) * I x := by
    by_cases hx : degreeCount G x = 1
    · have hl0 := hl x
      have h0 : leafNbrCount G x = 0 := by omega
      simp [A, B, I, leafFactor, leafMass, hx, h0]
    · simp [A, B, I, leafFactor, leafMass, hx]
  have hlog (x : Fin (k + 2)) : A x * B x * Real.log (A x) = I x * (w * Real.log w) := by
    by_cases hx : degreeCount G x = 1
    · have hl0 := hl x
      have h0 : leafNbrCount G x = 0 := by omega
      simp [A, B, I, leafFactor, leafMass, hx, h0]
    · simp [A, I, leafFactor, hx]
  change (∑ x, A x * B x) = 2 * (k + 1) - 2 * (1 - w) * l ∧
    (∑ x, A x * B x * Real.log (A x)) = l * (w * Real.log w)
  constructor
  · simp_rw [hmass, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, hN, hI]
    ring
  · simp_rw [hlog, ← Finset.sum_mul, hI]

private noncomputable def halfLeafCharge : ℝ := (3 / 2) * (2 * Real.log 2 - Real.log 3)

/-- With half weight on leaves the local log contribution pays one charge per long arm
at a trivalent vertex, and costs one charge at each degree-two vertex next to a leaf. -/
private lemma half_leaf_local {d l : ℕ} (hd : d ≤ 3) (hl : l < d) :
    let A := leafFactor d (1 / 2)
    let B := leafMass d l (1 / 2)
    halfLeafCharge * (2 * (if d = 3 then 1 else 0) - (l : ℝ)) ≤
      A * B * (Real.log B - Real.log A - Real.log 2) := by
  have h₁ : 3 * Real.log 2 ≤ 2 * Real.log 3 := by
    have h : Real.log ((2 : ℝ) ^ 3) ≤ Real.log ((3 : ℝ) ^ 2) :=
      Real.log_le_log (by positivity) (by norm_num)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have h₂ : 16 * Real.log 2 ≤ 5 * Real.log 5 + 3 * Real.log 3 := by
    have h : Real.log ((2 : ℝ) ^ 16) ≤ Real.log ((5 : ℝ) ^ 5 * (3 : ℝ) ^ 3) :=
      Real.log_le_log (by positivity) (by norm_num)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow, Real.log_pow] at h
    exact h
  have hcases : (d = 1 ∧ l = 0) ∨ (d = 2 ∧ l = 0) ∨ (d = 2 ∧ l = 1) ∨
      (d = 3 ∧ l = 0) ∨ (d = 3 ∧ l = 1) ∨ (d = 3 ∧ l = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> norm_num [leafFactor, leafMass, halfLeafCharge, Real.log_div] <;>
    linarith only [h₁, h₂]

private lemma seven_twelfths_le_log_two : (7 / 12 : ℝ) ≤ Real.log 2 := by
  have h₁ := Real.log_le_sub_one_of_pos (x := (3 / 4 : ℝ)) (by positivity)
  have h₂ := Real.log_le_sub_one_of_pos (x := (2 / 3 : ℝ)) (by positivity)
  have h₃ : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [Real.log_div (by norm_num) (by norm_num), h₃] at h₁
  rw [Real.log_div (by norm_num) (by norm_num)] at h₂
  linarith only [h₁, h₂]

/-- The four-leaf subcubic case, using half weight at leaves rather than switching arms. -/
private lemma path_le_of_two_trivalent {k : ℕ} {G : SimpleGraph (Fin (k + 2))} (hG : G.IsTree)
    (hmax : ∀ v, degreeCount G v ≤ 3) (hb : Nat.card {v // degreeCount G v = 3} = 2) :
    numEndomorphisms (pathGraph (k + 2)) ≤ numEndomorphisms G := by
  classical
  obtain ⟨hleaf, hsize⟩ := subcubic_leaf_count hG hmax
  rw [hb] at hleaf hsize
  have hk : 4 ≤ k := by omega
  have hlocal (v : Fin (k + 2)) : leafNbrCount G v < degreeCount G v := by
    apply leafNbrCount_lt_of_nonuniversal hG.connected v
    rw [← G.degree_lt_card_sub_one, ← degreeCount_eq_degree, Fintype.card_fin]
    have := hmax v
    omega
  let A (v : Fin (k + 2)) := leafFactor (degreeCount G v) (1 / 2)
  let B (v : Fin (k + 2)) := leafMass (degreeCount G v) (leafNbrCount G v) (1 / 2)
  have hA (v : Fin (k + 2)) : 0 < A v := leafFactor_pos _ (by norm_num)
  have hB (v : Fin (k + 2)) : 0 < B v := leafMass_pos (hlocal v) (by norm_num)
  have hAB (v : Fin (k + 2)) : (∑ y : G.neighborSet v, A y) = B v := leafFactors_sum _ _
  have hsumNbr : (∑ v, (leafNbrCount G v : ℝ)) = 4 := by
    rw [sum_leafNbrCount, hleaf]
    norm_num
  have hsumBranch : (∑ v, if degreeCount G v = 3 then (1 : ℝ) else 0) = 2 := by
    rw [sum_indicator_card, hb]
    norm_num
  have hzero : (∑ v, halfLeafCharge *
      (2 * (if degreeCount G v = 3 then (1 : ℝ) else 0) - (leafNbrCount G v : ℝ))) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumBranch, hsumNbr]
    ring
  have hmean : (∑ v, A v * B v) * Real.log 2 ≤
      ∑ v, A v * B v * (Real.log (B v) - Real.log (A v)) := by
    have hh := Finset.sum_le_sum (s := Finset.univ)
      (fun v _ ↦ half_leaf_local (hmax v) (hlocal v))
    change (∑ v, halfLeafCharge * _) ≤
      ∑ v, A v * B v * (Real.log (B v) - Real.log (A v) - Real.log 2) at hh
    rw [hzero] at hh
    have hterm (v : Fin (k + 2)) :
        A v * B v * (Real.log (B v) - Real.log (A v) - Real.log 2) =
          A v * B v * (Real.log (B v) - Real.log (A v)) - A v * B v * Real.log 2 := mul_sub ..
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul] at hh
    exact sub_nonneg.mp hh
  obtain ⟨hD, hLA⟩ := leaf_moments hG hlocal (1 / 2)
  change (∑ v, A v * B v) = _ at hD
  change (∑ v, A v * B v * Real.log (A v)) = _ at hLA
  rw [hleaf] at hD hLA
  have hD' : (∑ v, A v * B v) = 2 * (k + 1) - 4 := by rw [hD]; norm_num
  have hLA' : (∑ v, A v * B v * Real.log (A v)) = -2 * Real.log 2 := by
    rw [hLA, Real.log_div (by norm_num) (by norm_num), Real.log_one]
    push_cast
    ring
  have he := end_ge_of_stationary_weights hG (Fintype.card_fin _) A B hA hB hAB hmean
  rw [hD', hLA'] at he
  have hpow : (16 : ℝ) ≤ 2 ^ k := by
    have hh := pow_le_pow_right' (a := (2 : ℕ)) (by decide) hk
    exact_mod_cast hh
  have he' : (k : ℝ) * 2 ^ (k + 1) + 2 ≤ (numEndomorphisms G : ℝ) := by
    apply le_trans _ he
    rw [pow_succ' 2 k]
    have hh := mul_le_mul_of_nonneg_right seven_twelfths_le_log_two
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k)
    nlinarith only [hh, hpow]
  exact (path_end_le_sharp k).trans (by exact_mod_cast he')

private lemma twenty_five_twenty_fourths_le_log_three : (25 / 24 : ℝ) ≤ Real.log 3 := by
  let q : ℝ := 11 / 10
  have hq : (1 / 11 : ℝ) ≤ Real.log q := by
    have hh := Real.log_le_sub_one_of_pos (x := q⁻¹) (by positivity)
    rw [Real.log_inv, show q⁻¹ - 1 = -(1 / 11 : ℝ) by norm_num [q]] at hh
    linarith only [hh]
  have hr : Real.log (q ^ 11 / 3) ≤ -(1 / 24 : ℝ) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by norm_num [q])
  rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at hr
  norm_num at hr
  linarith only [hq, hr]

private lemma third_leaf_local {d l : ℕ} (hd : d ≤ 3) (hl : l < d) (hb : d = 3 → l = 0) :
    let A := leafFactor d (1 / 3)
    let B := leafMass d l (1 / 3)
    A * B * (Real.log B - Real.log A - Real.log 2) =
      (Real.log 3 - Real.log 2) * (3 * (if d = 3 then 1 else 0) +
        (1 / 3) * (if d = 1 then 1 else 0) - (4 / 3) * (l : ℝ)) := by
  have hcases : (d = 1 ∧ l = 0) ∨ (d = 2 ∧ l = 0) ∨ (d = 2 ∧ l = 1) ∨ (d = 3 ∧ l = 0) := by
    omega
  have hfour : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num [leafFactor, leafMass, Real.log_div, hfour] <;> ring

/-- The three-leaf case with no leaf adjacent to the trivalent vertex. -/
private lemma path_le_of_one_trivalent_long_arms {k : ℕ} {G : SimpleGraph (Fin (k + 2))}
    (hG : G.IsTree) (hmax : ∀ v, degreeCount G v ≤ 3)
    (hb : Nat.card {v // degreeCount G v = 3} = 1)
    (hnon : ∀ v, ¬G.IsUniversal v) (hno : ∀ v, degreeCount G v = 3 → leafNbrCount G v = 0) :
    numEndomorphisms (pathGraph (k + 2)) ≤ numEndomorphisms G := by
  classical
  have hleaf : Nat.card {v // degreeCount G v = 1} = 3 := by
    have h := (subcubic_leaf_count hG hmax).1
    change Nat.card {v // degreeCount G v = 1} = Nat.card {v // degreeCount G v = 3} + 2 at h
    rw [hb] at h
    exact h
  have hlocal (v : Fin (k + 2)) : leafNbrCount G v < degreeCount G v :=
    leafNbrCount_lt_of_nonuniversal hG.connected v (hnon v)
  let I (i : ℕ) (v : Fin (k + 2)) : ℝ := if degreeCount G v = i then 1 else 0
  let A (v : Fin (k + 2)) := leafFactor (degreeCount G v) (1 / 3)
  let B (v : Fin (k + 2)) := leafMass (degreeCount G v) (leafNbrCount G v) (1 / 3)
  have hA (v : Fin (k + 2)) : 0 < A v := leafFactor_pos _ (by norm_num)
  have hB (v : Fin (k + 2)) : 0 < B v := leafMass_pos (hlocal v) (by norm_num)
  have hAB (v : Fin (k + 2)) : (∑ y : G.neighborSet v, A y) = B v := leafFactors_sum _ _
  have hsumNbr : (∑ v, (leafNbrCount G v : ℝ)) = 3 := by
    rw [sum_leafNbrCount, hleaf]
    norm_num
  have hI₁ : (∑ v, I 1 v) = 3 := by
    change (∑ v, if degreeCount G v = 1 then (1 : ℝ) else 0) = 3
    rw [sum_indicator_card, hleaf]
    norm_num
  have hI₃ : (∑ v, I 3 v) = 1 := by
    change (∑ v, if degreeCount G v = 3 then (1 : ℝ) else 0) = 1
    rw [sum_indicator_card, hb]
    norm_num
  have hslots (v : Fin (k + 2)) : (leafNbrCount G v : ℝ) + I 1 v + I 3 v ≤ 1 := by
    by_cases h1 : degreeCount G v = 1
    · have h := hlocal v
      have hl : leafNbrCount G v = 0 := by omega
      simp [I, h1, hl]
    · by_cases h3 : degreeCount G v = 3
      · simp [I, h3, hno v h3]
      · have h := hlocal v
        have hm := hmax v
        have hl : leafNbrCount G v ≤ 1 := by omega
        simpa [I, h1, h3] using (show (leafNbrCount G v : ℝ) ≤ 1 by exact_mod_cast hl)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ ↦ hslots v)
  simp only [Finset.sum_add_distrib, hsumNbr, hI₁, hI₃, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
  have hk : 5 ≤ k := by
    have h : (5 : ℝ) ≤ k := by push_cast at hs; linarith only [hs]
    exact_mod_cast h
  have hsum : (∑ v, A v * B v * (Real.log (B v) - Real.log (A v) - Real.log 2)) = 0 := by
    have ht (v : Fin (k + 2)) := third_leaf_local (hmax v) (hlocal v) (hno v)
    change ∀ v, A v * B v * (Real.log (B v) - Real.log (A v) - Real.log 2) =
      (Real.log 3 - Real.log 2) * (3 * I 3 v + (1 / 3) * I 1 v - (4 / 3) * leafNbrCount G v) at ht
    simp_rw [ht, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hI₁, hI₃, hsumNbr]
    ring
  have hmean : (∑ v, A v * B v) * Real.log 2 ≤
      ∑ v, A v * B v * (Real.log (B v) - Real.log (A v)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum ⊢
    linarith only [hsum]
  obtain ⟨hD, hLA⟩ := leaf_moments hG hlocal (1 / 3)
  change (∑ v, A v * B v) = _ at hD
  change (∑ v, A v * B v * Real.log (A v)) = _ at hLA
  rw [hleaf] at hD hLA
  have hD' : (∑ v, A v * B v) = 2 * (k + 1) - 4 := by rw [hD]; norm_num
  have hLA' : (∑ v, A v * B v * Real.log (A v)) = -Real.log 3 := by
    rw [hLA, Real.log_div (by norm_num) (by norm_num), Real.log_one]
    push_cast
    ring
  have he := end_ge_of_stationary_weights hG (Fintype.card_fin _) A B hA hB hAB hmean
  rw [hD', hLA'] at he
  have hpow : (32 : ℝ) ≤ 2 ^ k := by
    have hh := pow_le_pow_right' (a := (2 : ℕ)) (by decide) hk
    exact_mod_cast hh
  have he' : (k : ℝ) * 2 ^ (k + 1) + 2 ≤ (numEndomorphisms G : ℝ) := by
    apply le_trans _ he
    rw [pow_succ' 2 k]
    have hh := mul_le_mul_of_nonneg_right twenty_five_twenty_fourths_le_log_three
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k)
    nlinarith only [hh, hpow]
  exact (path_end_le_sharp k).trans (by exact_mod_cast he')

/-- The only residual case is a non-star tree with one trivalent vertex and a leaf adjacent
to it. A residual vertex has one or two leaf neighbours, not three. -/
private lemma path_le_or_short_starlike {n : ℕ} {G : SimpleGraph (Fin (n + 1))} (hG : G.IsTree) :
    numEndomorphisms (pathGraph (n + 1)) ≤ numEndomorphisms G ∨
      ((∀ v, degreeCount G v ≤ 3) ∧ Nat.card {v // degreeCount G v = 3} = 1 ∧
        ∃ r, degreeCount G r = 3 ∧ 1 ≤ leafNbrCount G r ∧ leafNbrCount G r ≤ 2) := by
  classical
  cases n with
  | zero =>
    left
    apply path_le_of_degree_le_two hG
    intro v
    have hv := G.degree_lt_card_verts v
    simp only [Fintype.card_fin] at hv
    omega
  | succ k =>
    by_cases hstar : ∃ r, G.IsUniversal r
    · obtain ⟨r, hr⟩ := hstar
      left
      rw [eq_starGraph_of_isUniversal_of_cliqueFree_three hr hG.isAcyclic.cliqueFree_three]
      exact path_le_star _ r
    have hnon (r : Fin (k + 2)) : ¬G.IsUniversal r := fun hr ↦ hstar ⟨r, hr⟩
    by_cases hlarge : ∃ v, 4 ≤ degreeCount G v
    · exact Or.inl (path_le_of_branching hG (Or.inl hlarge))
    have hmax (v : Fin (k + 2)) : degreeCount G v ≤ 3 := by
      by_contra! hv
      exact hlarge ⟨v, hv⟩
    let b := Nat.card {v // degreeCount G v = 3}
    by_cases hb : 3 ≤ b
    · left
      apply path_le_of_branching hG
      right
      have hiff (v : Fin (k + 2)) : 3 ≤ degreeCount G v ↔ degreeCount G v = 3 := by
        have := hmax v
        omega
      have he : (Finset.univ.filter fun v ↦ 3 ≤ degreeCount G v).card = b := by
        simp only [b, Nat.card_eq_fintype_card, Fintype.card_subtype, hiff]
      exact he ▸ hb
    have hcases : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    rcases hcases with h₀ | h₁ | h₂
    · left
      apply path_le_of_degree_le_two hG
      intro v
      rw [← degreeCount_eq_degree]
      have hd : degreeCount G v ≠ 3 := by
        intro hv
        have : Nonempty {x // degreeCount G x = 3} := ⟨⟨v, hv⟩⟩
        have : 0 < b := Nat.card_pos
        omega
      have := hmax v
      omega
    · by_cases hshort : ∃ r, degreeCount G r = 3 ∧ 1 ≤ leafNbrCount G r
      · obtain ⟨r, hr, hl⟩ := hshort
        have hlt := leafNbrCount_lt_of_nonuniversal hG.connected r (hnon r)
        exact Or.inr ⟨hmax, h₁, r, hr, hl, by omega⟩
      · left
        refine path_le_of_one_trivalent_long_arms hG hmax h₁ hnon ?_
        intro r hr
        by_contra! hl
        exact hshort ⟨r, hr, Nat.pos_of_ne_zero hl⟩
    · exact Or.inl (path_le_of_two_trivalent hG hmax h₂)

private noncomputable def rootWalk {V : Type} {G : SimpleGraph V} (hG : G.IsTree) (r x : V) :
    G.Walk r x := (hG.connected.exists_isPath r x).choose

private lemma rootWalk_isPath {V : Type} {G : SimpleGraph V} (hG : G.IsTree) (r x : V) :
    (rootWalk hG r x).IsPath := (hG.connected.exists_isPath r x).choose_spec

private lemma rootWalk_eq {V : Type} {G : SimpleGraph V} (hG : G.IsTree) {r x : V}
    (p : G.Walk r x) (hp : p.IsPath) : rootWalk hG r x = p :=
  congrArg Subtype.val <| (hG.isAcyclic.subsingleton_path r x).elim
    ⟨_, rootWalk_isPath hG r x⟩ ⟨p, hp⟩

private noncomputable def rootDepth {V : Type} {G : SimpleGraph V} (hG : G.IsTree) (r x : V) : ℕ :=
  (rootWalk hG r x).length

private noncomputable def rootBranch {V : Type} {G : SimpleGraph V} (hG : G.IsTree) (r x : V) : V :=
  (rootWalk hG r x).snd

private lemma rootDepth_zero_iff {V : Type} {G : SimpleGraph V} (hG : G.IsTree) (r x : V) :
    rootDepth hG r x = 0 ↔ x = r := by
  constructor
  · exact fun h ↦ (Walk.eq_of_length_eq_zero (p := rootWalk hG r x) h).symm
  · rintro rfl
    rw [rootDepth, rootWalk_eq hG Walk.nil Walk.IsPath.nil, Walk.length_nil]

private lemma rootDepth_one_iff {V : Type} {G : SimpleGraph V} (hG : G.IsTree) (r x : V) :
    rootDepth hG r x = 1 ↔ G.Adj r x := by
  constructor
  · exact fun h ↦ Walk.adj_of_length_eq_one (p := rootWalk hG r x) h
  · intro h
    rw [rootDepth, rootWalk_eq hG h.toWalk (Path.singleton h).isPath, Adj.length_toWalk]

private lemma rootBranch_of_depth_one {V : Type} {G : SimpleGraph V} (hG : G.IsTree) {r x : V}
    (h : rootDepth hG r x = 1) : rootBranch hG r x = x := by
  have hx := (rootDepth_one_iff hG r x).mp h
  unfold rootBranch
  rw [rootWalk_eq hG hx.toWalk (Path.singleton hx).isPath]
  rfl

private lemma root_adj_branch {V : Type} {G : SimpleGraph V} (hG : G.IsTree) {r x : V}
    (hx : x ≠ r) : G.Adj r (rootBranch hG r x) := by
  apply (rootWalk hG r x).adj_snd
  exact Walk.not_nil_iff_lt_length.mpr
    (Nat.pos_of_ne_zero fun hs ↦ hx ((rootDepth_zero_iff hG r x).mp hs))

private lemma snd_concat_of_length_pos {V : Type} {G : SimpleGraph V} {r x y : V}
    (p : G.Walk r x) (h : G.Adj x y) (hp : 0 < p.length) : (p.concat h).snd = p.snd := by
  cases p with
  | nil => simp at hp
  | cons => simp only [Walk.concat_cons, Walk.snd_cons]

private lemma rootWalk_adj_cases {V : Type} {G : SimpleGraph V} (hG : G.IsTree) (r : V)
    {x y : V} (hxy : G.Adj x y) :
    rootWalk hG r y = (rootWalk hG r x).concat hxy ∨
      rootWalk hG r x = (rootWalk hG r y).concat hxy.symm := by
  classical
  by_cases hy : y ∈ (rootWalk hG r x).support
  · exact Or.inr (hG.isAcyclic.path_concat (rootWalk_isPath hG r y)
      (rootWalk_isPath hG r x) hxy.symm hy)
  · exact Or.inl (rootWalk_eq hG _ ((rootWalk_isPath hG r x).concat hy hxy))

private lemma root_parent {V : Type} {G : SimpleGraph V} (hG : G.IsTree) {r x : V}
    (hx : x ≠ r) : ∃ p, G.Adj p x ∧ rootDepth hG r x = rootDepth hG r p + 1 ∧
      (p ≠ r → rootBranch hG r p = rootBranch hG r x) := by
  let w := rootWalk hG r x
  have hw : ¬w.Nil := Walk.not_nil_iff_lt_length.mpr (Nat.pos_of_ne_zero fun hs ↦
    hx ((rootDepth_zero_iff hG r x).mp hs))
  let p := w.penultimate
  have hp : G.Adj p x := w.adj_penultimate hw
  have hdrop : rootWalk hG r p = w.dropLast := rootWalk_eq hG _ (rootWalk_isPath hG r x).dropLast
  refine ⟨p, hp, ?_, ?_⟩
  · unfold rootDepth
    rw [hdrop]
    exact (w.length_dropLast_add_one hw).symm
  · intro hpr
    unfold rootBranch
    have hd : 0 < (rootWalk hG r p).length := Nat.pos_of_ne_zero fun hz ↦
      hpr ((rootDepth_zero_iff hG r p).mp hz)
    rw [hdrop] at hd ⊢
    change w.dropLast.snd = w.snd
    have hstep := snd_concat_of_length_pos w.dropLast hp hd
    rw [Walk.concat_dropLast hp] at hstep
    exact hstep.symm

private lemma three_le_degreeCount_of_neighbors {V : Type} [Finite V] {G : SimpleGraph V}
    {v a b c : V} (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ degreeCount G v := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have hs : {a, b, c} ⊆ G.neighborFinset v := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_neighborFinset]
    exact ⟨ha, hb, hc⟩
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have h := Finset.card_le_card hs
  rw [hcard, card_neighborFinset_eq_degree, ← degreeCount_eq_degree] at h
  exact h

private lemma rootChild_unique {V : Type} [Finite V] {G : SimpleGraph V} (hG : G.IsTree)
    {r p x y : V} (hdeg : degreeCount G p ≤ 2) (hp : p ≠ r) (hx : G.Adj p x) (hy : G.Adj p y)
    (hxd : rootDepth hG r x = rootDepth hG r p + 1)
    (hyd : rootDepth hG r y = rootDepth hG r p + 1) : x = y := by
  by_contra hne
  obtain ⟨q, hq, hd, _⟩ := root_parent hG hp
  have hxq : x ≠ q := by
    intro h
    rw [h] at hxd
    omega
  have hyq : y ≠ q := by
    intro h
    rw [h] at hyd
    omega
  have := three_le_degreeCount_of_neighbors hx hy hq.symm hne hxq hyq
  omega

/-- At most one vertex in an arm at a given positive depth. -/
private lemma root_position_injective {V : Type} [Finite V] {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) (hdeg : ∀ v, v ≠ r → degreeCount G v ≤ 2) :
    ∀ (d : ℕ) (x y : V), rootDepth hG r x = d → rootDepth hG r y = d →
      rootBranch hG r x = rootBranch hG r y → x = y := by
  intro d
  induction d with
  | zero =>
    intro x y hx hy _
    exact ((rootDepth_zero_iff hG r x).mp hx).trans ((rootDepth_zero_iff hG r y).mp hy).symm
  | succ d ih =>
    intro x y hx hy hab
    by_cases hd : d = 0
    · subst d
      rw [rootBranch_of_depth_one hG hx, rootBranch_of_depth_one hG hy] at hab
      exact hab
    have hxr : x ≠ r := by
      intro h
      have hz := (rootDepth_zero_iff hG r x).mpr h
      omega
    have hyr : y ≠ r := by
      intro h
      have hz := (rootDepth_zero_iff hG r y).mpr h
      omega
    obtain ⟨a, ha, hxa, hba⟩ := root_parent hG hxr
    obtain ⟨b, hb, hyb, hbb⟩ := root_parent hG hyr
    have had : rootDepth hG r a = d := by omega
    have hbd : rootDepth hG r b = d := by omega
    have har : a ≠ r := fun h ↦ hd (had.symm.trans ((rootDepth_zero_iff hG r a).mpr h))
    have hbr : b ≠ r := fun h ↦ hd (hbd.symm.trans ((rootDepth_zero_iff hG r b).mpr h))
    have he := ih a b had hbd ((hba har).trans (hab.trans (hbb hbr).symm))
    subst b
    exact rootChild_unique hG (hdeg a har) har ha hb hxa hyb

private lemma root_adj_iff_position {V : Type} [Finite V] {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) (hdeg : ∀ v, v ≠ r → degreeCount G v ≤ 2) {x y : V} (hx : x ≠ r) (hy : y ≠ r) :
    G.Adj x y ↔ rootBranch hG r x = rootBranch hG r y ∧
      (rootDepth hG r x + 1 = rootDepth hG r y ∨ rootDepth hG r y + 1 = rootDepth hG r x) := by
  constructor
  · intro h
    rcases rootWalk_adj_cases hG r h with hs | hs
    · have hp : 0 < (rootWalk hG r x).length := Nat.pos_of_ne_zero fun he ↦
        hx ((rootDepth_zero_iff hG r x).mp he)
      exact ⟨by unfold rootBranch; rw [hs, snd_concat_of_length_pos _ _ hp],
        Or.inl (by unfold rootDepth; rw [hs, Walk.length_concat])⟩
    · have hp : 0 < (rootWalk hG r y).length := Nat.pos_of_ne_zero fun he ↦
        hy ((rootDepth_zero_iff hG r y).mp he)
      exact ⟨by unfold rootBranch; rw [hs, snd_concat_of_length_pos _ _ hp],
        Or.inr (by unfold rootDepth; rw [hs, Walk.length_concat])⟩
  · rintro ⟨hb, h | h⟩
    · obtain ⟨p, hpy, hd, hs⟩ := root_parent hG hy
      have hpx : rootDepth hG r p = rootDepth hG r x := by omega
      have hp : p ≠ r := fun he ↦ hx ((rootDepth_zero_iff hG r x).mp
        (hpx.symm.trans ((rootDepth_zero_iff hG r p).mpr he)))
      have he := root_position_injective hG r hdeg _ p x hpx rfl ((hs hp).trans hb.symm)
      exact he ▸ hpy
    · obtain ⟨p, hpx, hd, hs⟩ := root_parent hG hx
      have hpy : rootDepth hG r p = rootDepth hG r y := by omega
      have hp : p ≠ r := fun he ↦ hy ((rootDepth_zero_iff hG r y).mp
        (hpy.symm.trans ((rootDepth_zero_iff hG r p).mpr he)))
      have he := root_position_injective hG r hdeg _ p y hpy rfl ((hs hp).trans hb)
      exact he ▸ hpx.symm

private lemma root_reach_depth {V : Type} {G : SimpleGraph V} (hG : G.IsTree)
    (r x : V) (d : ℕ) (hd : 0 < d) (hx : d ≤ rootDepth hG r x) :
    ∃ y, rootDepth hG r y = d ∧ rootBranch hG r y = rootBranch hG r x := by
  generalize hm : rootDepth hG r x = m at hx
  induction m using Nat.strong_induction_on generalizing x with
  | ind m ih =>
    by_cases he : d = m
    · exact ⟨x, hm.trans he.symm, rfl⟩
    have hxr : x ≠ r := by
      intro h
      have hz := (rootDepth_zero_iff hG r x).mpr h
      omega
    obtain ⟨p, _, hp, hb⟩ := root_parent hG hxr
    have hd' : d ≤ rootDepth hG r p := by omega
    have hpr : p ≠ r := by
      intro h
      have hz := (rootDepth_zero_iff hG r p).mpr h
      omega
    obtain ⟨y, hy, hby⟩ := ih (rootDepth hG r p) (by omega) p rfl hd'
    exact ⟨y, hy, hby.trans (hb hpr)⟩

private noncomputable def armSet {V : Type} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) (a : G.neighborSet r) : Finset V := by
  classical
  exact Finset.univ.filter (fun v ↦ v ≠ r ∧ rootBranch hG r v = a.val)

private lemma mem_armSet {V : Type} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) (a : G.neighborSet r) (v : V) :
    v ∈ armSet hG r a ↔ v ≠ r ∧ rootBranch hG r v = a.val := by
  classical
  simp [armSet]

private noncomputable def armLength {V : Type} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) (a : G.neighborSet r) : ℕ := (armSet hG r a).sup (rootDepth hG r)

private lemma arm_head_mem {V : Type} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) (a : G.neighborSet r) : a.val ∈ armSet hG r a :=
  (mem_armSet hG r a a.val).mpr ⟨a.property.ne',
    rootBranch_of_depth_one hG ((rootDepth_one_iff hG r a.val).mpr a.property)⟩

private lemma armLength_pos {V : Type} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) (a : G.neighborSet r) : 0 < armLength hG r a := by
  have hh := Finset.le_sup (f := rootDepth hG r) (arm_head_mem hG r a)
  rw [(rootDepth_one_iff hG r a.val).mpr a.property] at hh
  exact hh

private lemma arm_positions {V : Type} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) (r : V)
    (a : G.neighborSet r) (d : ℕ) (hd : 0 < d) (hl : d ≤ armLength hG r a) :
    ∃ x, rootDepth hG r x = d ∧ rootBranch hG r x = a.val := by
  obtain ⟨v, hv, hv'⟩ := Finset.exists_mem_eq_sup (armSet hG r a) ⟨a, arm_head_mem hG r a⟩
    (rootDepth hG r)
  have hle : d ≤ rootDepth hG r v := hl.trans_eq hv'
  obtain ⟨x, hx, hb⟩ := root_reach_depth hG r v d hd hle
  exact ⟨x, hx, hb.trans ((mem_armSet hG r a v).mp hv).2⟩

/-- The centre is `none`. An arm coordinate starts at zero, adjacent to the centre. -/
private def armsAdj {I : Type} (L : I → ℕ) :
    Option (Σ i, Fin (L i)) → Option (Σ i, Fin (L i)) → Prop
  | none, none => False
  | none, some y => y.2.val = 0
  | some x, none => x.2.val = 0
  | some x, some y => x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)

private def armsGraph {I : Type} (L : I → ℕ) : SimpleGraph (Option (Σ i, Fin (L i))) where
  Adj := armsAdj L
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro x h
    cases x with
    | none => exact h
    | some x => have := h.2; omega⟩

private lemma armCoord_ext {I : Type} {L : I → ℕ} {p q : Σ i, Fin (L i)}
    (h : p.1 = q.1) (hd : p.2.val = q.2.val) : p = q := by
  rcases p with ⟨i, a⟩
  rcases q with ⟨j, b⟩
  dsimp at h hd
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext hd)

/-- Position in an arm, together with the centre itself, gives an exhaustive graph isomorphism. -/
private noncomputable def rootArmIso {V : Type} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) (hdeg : ∀ v, v ≠ r → degreeCount G v ≤ 2) : G ≃g armsGraph (armLength hG r) := by
  classical
  let L := armLength hG r
  have hpos (x : V) (hx : x ≠ r) : 0 < rootDepth hG r x :=
    Nat.pos_of_ne_zero fun h ↦ hx ((rootDepth_zero_iff hG r x).mp h)
  let mark (x : V) (hx : x ≠ r) : G.neighborSet r := ⟨rootBranch hG r x, root_adj_branch hG hx⟩
  let code (x : V) (hx : x ≠ r) : Σ i, Fin (L i) :=
    ⟨mark x hx, ⟨rootDepth hG r x - 1, by
      have h := Finset.le_sup (f := rootDepth hG r)
        ((mem_armSet hG r (mark x hx) x).mpr ⟨hx, rfl⟩)
      change rootDepth hG r x ≤ L (mark x hx) at h
      have := hpos x hx
      omega⟩⟩
  let F (x : V) : Option (Σ i, Fin (L i)) := if hx : x = r then none else some (code x hx)
  have hF : Function.Bijective F := by
    constructor
    · intro x y h
      by_cases hx : x = r <;> by_cases hy : y = r
      · exact hx.trans hy.symm
      · simp [F, hx, hy] at h
      · simp [F, hx, hy] at h
      · have he : code x hx = code y hy := by
          simpa only [F, dite_eq_right hx, dite_eq_right hy, Option.some.injEq] using h
        have hb : rootBranch hG r x = rootBranch hG r y :=
          congrArg (fun z : Σ a, Fin (L a) ↦ z.1.val) he
        have hd : rootDepth hG r x - 1 = rootDepth hG r y - 1 :=
          congrArg (fun z : Σ a, Fin (L a) ↦ z.2.val) he
        have := hpos x hx
        have := hpos y hy
        exact root_position_injective hG r hdeg _ x y (by omega) rfl hb
    · intro z
      cases z with
      | none => exact ⟨r, by simp [F]⟩
      | some z =>
        obtain ⟨a, j⟩ := z
        obtain ⟨x, hx, hb⟩ := arm_positions hG r a (j.val + 1) (by omega) j.isLt
        have hxr : x ≠ r := by
          intro he
          have hz := (rootDepth_zero_iff hG r x).mpr he
          omega
        refine ⟨x, ?_⟩
        simp only [F, dite_eq_right hxr, Option.some.injEq]
        apply armCoord_ext (Subtype.ext hb)
        change rootDepth hG r x - 1 = j.val
        omega
  refine { toEquiv := Equiv.ofBijective F hF, map_rel_iff' := ?_ }
  intro x y
  change armsAdj L (F x) (F y) ↔ G.Adj x y
  by_cases hx : x = r <;> by_cases hy : y = r
  · simp [hx, hy, F, armsAdj]
  · subst x
    simp only [F, dite_eq_left rfl, dite_eq_right hy, armsAdj]
    change rootDepth hG r y - 1 = 0 ↔ G.Adj r y
    rw [← rootDepth_one_iff hG r y]
    have := hpos y hy
    omega
  · subst y
    simp only [F, dite_eq_right hx, dite_eq_left rfl, armsAdj]
    change rootDepth hG r x - 1 = 0 ↔ G.Adj x r
    rw [show G.Adj x r ↔ G.Adj r x from ⟨Adj.symm, Adj.symm⟩, ← rootDepth_one_iff hG r x]
    have := hpos x hx
    omega
  · simp only [F, dite_eq_right hx, dite_eq_right hy, armsAdj]
    rw [root_adj_iff_position hG r hdeg hx hy]
    have hmark : mark x hx = mark y hy ↔ rootBranch hG r x = rootBranch hG r y := Subtype.ext_iff
    change mark x hx = mark y hy ∧
      ((rootDepth hG r x - 1) + 1 = rootDepth hG r y - 1 ∨
        (rootDepth hG r y - 1) + 1 = rootDepth hG r x - 1) ↔ _
    rw [hmark]
    refine and_congr_right fun _ ↦ ?_
    have hxpos := hpos x hx
    have hypos := hpos y hy
    omega

private lemma armLength_one_iff_leaf {V : Type} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) (hdeg : ∀ v, v ≠ r → degreeCount G v ≤ 2) (a : G.neighborSet r) :
    armLength hG r a = 1 ↔ degreeCount G a.val = 1 := by
  classical
  have ha : rootDepth hG r a.val = 1 := (rootDepth_one_iff hG r a.val).mpr a.property
  have hab : rootBranch hG r a.val = a.val := rootBranch_of_depth_one hG ha
  rw [degreeCount_eq_degree, degree_eq_one_iff_existsUnique_adj]
  constructor
  · intro hL
    refine ⟨r, a.property.symm, fun v hv ↦ ?_⟩
    by_contra hvr
    have ⟨hb, hdist⟩ := (root_adj_iff_position hG r hdeg a.property.ne' hvr).mp hv
    have hzero : rootDepth hG r v ≠ 0 := fun he ↦ hvr ((rootDepth_zero_iff hG r v).mp he)
    have hm := (mem_armSet hG r a v).mpr ⟨hvr, hb.symm.trans hab⟩
    have hh := Finset.le_sup (f := rootDepth hG r) hm
    change rootDepth hG r v ≤ armLength hG r a at hh
    omega
  · intro h
    have hpos := armLength_pos hG r a
    by_contra hne
    obtain ⟨v, hv, hb⟩ := arm_positions hG r a 2 (by decide) (by omega)
    have hvr : v ≠ r := fun he ↦ by
      have hz := (rootDepth_zero_iff hG r v).mpr he
      omega
    have hav : G.Adj a.val v := (root_adj_iff_position hG r hdeg a.property.ne' hvr).mpr
      ⟨hab.trans hb.symm, Or.inl (by omega)⟩
    obtain ⟨u, _, hu⟩ := h
    exact hvr ((hu v hav).trans (hu r a.property.symm).symm)

private def armsGraph_reindex {I J : Type} (e : I ≃ J) (L : J → ℕ) :
    armsGraph (fun i ↦ L (e i)) ≃g armsGraph L where
  toEquiv := (Equiv.sigmaCongrLeft (β := fun j ↦ Fin (L j)) e).optionCongr
  map_rel_iff' := by
    intro x y
    cases x <;> cases y
    · rfl
    · rfl
    · rfl
    · simp only [armsGraph, armsAdj, Equiv.optionCongr, Equiv.sigmaCongrLeft,
        Equiv.coe_fn_mk, Option.map_some, e.apply_eq_iff_eq]

private abbrev threeLengths (a b c : ℕ) : Fin 3 → ℕ :=
  Fin.cases a (Fin.cases b (fun _ ↦ c))

private lemma card_arms {I : Type} [Fintype I] (L : I → ℕ) :
    Nat.card (Option (Σ i, Fin (L i))) = (∑ i, L i) + 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma]
  simp only [Fintype.card_fin]

/-- In the short starlike case the unique trivalent vertex yields three disjoint arms,
with exhaustive support and exact positive lengths `1`, `a`, `c`. -/
private lemma shortStarlike_normal_form {n : ℕ} {G : SimpleGraph (Fin (n + 1))} (hG : G.IsTree)
    (hmax : ∀ v, degreeCount G v ≤ 3) (hb : Nat.card {v // degreeCount G v = 3} = 1)
    {r : Fin (n + 1)} (hr : degreeCount G r = 3) (hshort : 1 ≤ leafNbrCount G r) :
    ∃ a c : ℕ, 0 < a ∧ 0 < c ∧ n = 1 + a + c ∧
      Nonempty (G ≃g armsGraph (threeLengths 1 a c)) := by
  classical
  have hs : Subsingleton {v // degreeCount G v = 3} := (Nat.card_eq_one_iff_unique.mp hb).1
  have hd (x : Fin (n + 1)) (hx : x ≠ r) : degreeCount G x ≤ 2 := by
    by_contra! h
    have hm := hmax x
    have he : degreeCount G x = 3 := by omega
    exact hx (congrArg Subtype.val (hs.elim ⟨x, he⟩ ⟨r, hr⟩))
  obtain ⟨s⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card
    {v : G.neighborSet r // degreeCount G v.val = 1} from hshort)).1
  have hsz : Fintype.card (G.neighborSet r) = 3 := by
    rw [← Nat.card_eq_fintype_card]
    exact hr
  let e₀ := Fintype.equivFinOfCardEq hsz
  let e := e₀.trans (Equiv.swap (e₀ s.val) 0)
  have he : e s.val = 0 := Equiv.swap_apply_left (e₀ s.val) 0
  let L := armLength hG r
  let M (i : Fin 3) := L (e.symm i)
  let u := rootArmIso hG r hd
  let uv : G ≃g armsGraph M := (armsGraph_reindex e.symm L).symm.comp u
  have hM0 : M 0 = 1 := by
    have h : e.symm 0 = s.val := (e.symm_apply_eq).mpr he.symm
    change L (e.symm 0) = 1
    rw [h]
    exact (armLength_one_iff_leaf hG r hd s.val).mpr s.property
  refine ⟨M 1, M 2, armLength_pos hG r _, armLength_pos hG r _, ?_, ?_⟩
  · have h := Nat.card_congr uv.toEquiv
    rw [Nat.card_fin, card_arms] at h
    simp [Fin.sum_univ_succ] at h
    omega
  · have hM : M = threeLengths 1 (M 1) (M 2) := by
      funext i
      fin_cases i
      · exact hM0
      · rfl
      · rfl
    exact ⟨cast (congrArg (fun N : Fin 3 → ℕ ↦ G ≃g armsGraph N) hM) uv⟩

private abbrev RootedPathMaps {V : Type} (G : SimpleGraph V) (m : ℕ) (v : V) :=
  {f : pathGraph (m + 1) →g G // f 0 = v}

private noncomputable def pathWalkCount {V : Type} (G : SimpleGraph V) (m : ℕ) (v : V) : ℕ :=
  Nat.card (RootedPathMaps G m v)

private def pathShift (m : ℕ) : pathGraph (m + 1) →g pathGraph (m + 2) where
  toFun := Fin.succ
  map_rel' := by
    intro x y h
    rw [pathGraph_adj] at h ⊢
    simp only [Fin.val_succ]
    omega

private def prependPathMap {V : Type} {G : SimpleGraph V} {x y : V} {m : ℕ}
    (h : G.Adj x y) (f : RootedPathMaps G m y) : RootedPathMaps G (m + 1) x := by
  refine ⟨{ toFun := Fin.cases x (fun i ↦ f.val i), map_rel' := ?_ }, rfl⟩
  intro u v huv
  revert huv
  refine Fin.cases ?_ (fun u' ↦ ?_) u <;> refine Fin.cases ?_ (fun v' ↦ ?_) v
  · exact fun ha ↦ (pathGraph (m + 2)).irrefl ha |>.elim
  · intro ha
    have hz : v' = 0 := by
      apply Fin.ext
      rw [pathGraph_adj] at ha
      simp only [Fin.val_zero] at ⊢
      simp only [Fin.val_zero, Fin.val_succ] at ha
      omega
    subst v'
    change G.Adj x (f.val 0)
    rw [f.property]
    exact h
  · intro ha
    have hz : u' = 0 := by
      apply Fin.ext
      rw [pathGraph_adj] at ha
      simp only [Fin.val_zero] at ⊢
      simp only [Fin.val_zero, Fin.val_succ] at ha
      omega
    subst u'
    change G.Adj (f.val 0) x
    rw [f.property]
    exact h.symm
  · intro ha
    change G.Adj (f.val u') (f.val v')
    apply f.val.map_adj
    rw [pathGraph_adj] at ha ⊢
    simp only [Fin.val_succ] at ha
    omega

/-- Splitting off the first step of a rooted path map. -/
private def rootedPathMaps_succ {V : Type} (G : SimpleGraph V) (m : ℕ) (x : V) :
    RootedPathMaps G (m + 1) x ≃ Σ y : G.neighborSet x, RootedPathMaps G m y.val where
  toFun f := ⟨⟨f.val (Fin.succ 0), by
    have hh := f.val.map_adj (pathGraph_adj.mpr (Or.inl rfl) :
      (pathGraph (m + 2)).Adj 0 (Fin.succ 0))
    rw [f.property] at hh
    exact hh⟩, ⟨f.val.comp (pathShift m), rfl⟩⟩
  invFun p := prependPathMap p.1.property p.2
  left_inv f := by
    apply Subtype.ext
    apply DFunLike.ext
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact f.property.symm
    · rfl
  right_inv p := by
    apply sigma_subtype_ext
    · apply Subtype.ext
      exact p.2.property
    · apply DFunLike.ext
      intro i
      rfl

private lemma pathWalkCount_zero {V : Type} (G : SimpleGraph V) (x : V) :
    pathWalkCount G 0 x = 1 := by
  let f : RootedPathMaps G 0 x := ⟨⟨fun _ ↦ x, fun h ↦ False.elim (h.ne (by
    apply Fin.ext
    omega))⟩, rfl⟩
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨f, fun g ↦ ?_⟩
  apply Subtype.ext
  apply DFunLike.ext
  intro i
  have hi : i = 0 := Fin.ext (by omega)
  subst i
  exact g.property

private lemma pathWalkCount_succ {V : Type} [Finite V] (G : SimpleGraph V) (m : ℕ) (x : V)
    [Fintype (G.neighborSet x)] :
    pathWalkCount G (m + 1) x = ∑ y : G.neighborSet x, pathWalkCount G m y.val := by
  rw [pathWalkCount, Nat.card_congr (rootedPathMaps_succ G m x), Nat.card_sigma]
  rfl

private lemma pathWalkCount_one {V : Type} [Finite V] (G : SimpleGraph V) (x : V) :
    pathWalkCount G 1 x = degreeCount G x := by
  let : Fintype (G.neighborSet x) := Fintype.ofFinite _
  rw [pathWalkCount_succ]
  simp only [pathWalkCount_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    degreeCount, Nat.card_eq_fintype_card, Nat.cast_id]

private lemma pathWalkCount_le_mul {V : Type} [Finite V] {G : SimpleGraph V} {d : ℕ}
    (hd : ∀ x, degreeCount G x ≤ d) (m : ℕ) (x : V) :
    pathWalkCount G (m + 1) x ≤ d * pathWalkCount G m x := by
  induction m generalizing x with
  | zero => simpa only [Nat.zero_add, pathWalkCount_zero, pathWalkCount_one, mul_one] using hd x
  | succ m ih =>
    let : Fintype (G.neighborSet x) := Fintype.ofFinite _
    rw [pathWalkCount_succ G (m + 1), pathWalkCount_succ G m, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ ↦ ih y.val

private lemma pathWalkCount_mono_length {V : Type} [Finite V] {G : SimpleGraph V}
    (hpos : ∀ x, 0 < degreeCount G x) (m : ℕ) (x : V) :
    pathWalkCount G m x ≤ pathWalkCount G (m + 1) x := by
  induction m generalizing x with
  | zero =>
    simpa only [Nat.zero_add, pathWalkCount_zero, pathWalkCount_one] using
      Nat.succ_le_of_lt (hpos x)
  | succ m ih =>
    let : Fintype (G.neighborSet x) := Fintype.ofFinite _
    rw [pathWalkCount_succ G m, pathWalkCount_succ G (m + 1)]
    exact Finset.sum_le_sum fun y _ ↦ ih y.val

private lemma pathWalkCount_le_pow {V : Type} [Finite V] {G : SimpleGraph V} {d : ℕ}
    (hd : ∀ x, degreeCount G x ≤ d) (m : ℕ) (x : V) : pathWalkCount G m x ≤ d ^ m := by
  induction m with
  | zero => simp only [pathWalkCount_zero, pow_zero, le_refl]
  | succ m ih =>
    rw [pow_succ' d m]
    exact (pathWalkCount_le_mul hd m x).trans (Nat.mul_le_mul_left _ ih)

private lemma pathWalkCount_ge_potential {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (y : V → ℝ) (ρ : V → ℕ) (hy : ∀ v, y v ≤ 1)
    (hρ : ∀ {u v}, G.Adj u v → ρ u ≤ ρ v + 1)
    (hs : ∀ v, 0 < ρ v → 2 * y v ≤ ∑ w : G.neighborSet v, y w.val) :
    ∀ (m : ℕ) (v : V), m ≤ ρ v → (2 : ℝ) ^ m * y v ≤ pathWalkCount G m v := by
  intro m
  induction m with
  | zero =>
    intro v _
    simpa only [pow_zero, one_mul, pathWalkCount_zero, Nat.cast_one] using hy v
  | succ m ih =>
    intro v h
    rw [pathWalkCount_succ, Nat.cast_sum, pow_succ]
    calc
      _ = (2 : ℝ)^m * (2 * y v) := mul_assoc ..
      _ ≤ (2 : ℝ)^m * ∑ w : G.neighborSet v, y w.val :=
        mul_le_mul_of_nonneg_left (hs v (by omega)) (by positivity)
      _ ≤ _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro w _
        have hn := hρ w.property
        exact ih w.val (by omega)

private def intoArm {I : Type} (L : I → ℕ) (i : I) : pathGraph (L i + 1) →g armsGraph L where
  toFun := Fin.cases none (fun j ↦ some ⟨i, j⟩)
  map_rel' := by
    intro u v h
    revert h
    refine Fin.cases ?_ (fun u' ↦ ?_) u <;> refine Fin.cases ?_ (fun v' ↦ ?_) v
    · exact fun h ↦ (pathGraph (L i + 1)).irrefl h |>.elim
    · intro h
      rw [pathGraph_adj] at h
      simp only [Fin.val_zero, Fin.val_succ] at h
      change v'.val = 0
      omega
    · intro h
      rw [pathGraph_adj] at h
      simp only [Fin.val_zero, Fin.val_succ] at h
      change u'.val = 0
      omega
    · intro h
      rw [pathGraph_adj] at h
      simp only [Fin.val_succ] at h
      change i = i ∧ (u'.val + 1 = v'.val ∨ v'.val + 1 = u'.val)
      exact ⟨rfl, by omega⟩

private abbrev RootedArmMaps {I W : Type} (L : I → ℕ) (H : SimpleGraph W) (x : W) :=
  {f : armsGraph L →g H // f none = x}

private def joinArmMaps {I W : Type} (L : I → ℕ) (H : SimpleGraph W) (x : W)
    (f : ∀ i, RootedPathMaps H (L i) x) : RootedArmMaps L H x := by
  let j (z : Option (Σ i, Fin (L i))) := match z with
    | none => x
    | some p => (f p.1).val p.2.succ
  refine ⟨{ toFun := j, map_rel' := ?_ }, rfl⟩
  intro u v h
  cases u with
  | none =>
    cases v with
    | none => exact (show False from h).elim
    | some p =>
      have hj : p.2.val = 0 := h
      have hadj : (pathGraph (L p.1 + 1)).Adj 0 p.2.succ := pathGraph_adj.mpr
        (Or.inl (by simp only [Fin.val_zero, Fin.val_succ, hj]))
      have hp := (f p.1).val.map_adj hadj
      rw [(f p.1).property] at hp
      exact hp
  | some q =>
    cases v with
    | none =>
      have hj : q.2.val = 0 := h
      have hadj : (pathGraph (L q.1 + 1)).Adj 0 q.2.succ := pathGraph_adj.mpr
        (Or.inl (by simp only [Fin.val_zero, Fin.val_succ, hj]))
      have hp := (f q.1).val.map_adj hadj
      rw [(f q.1).property] at hp
      exact hp.symm
    | some p =>
      obtain ⟨i, a⟩ := q
      obtain ⟨j, b⟩ := p
      change i = j ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val) at h
      obtain ⟨rfl, hd⟩ := h
      apply (f i).val.map_adj
      rw [pathGraph_adj]
      simp only [Fin.val_succ]
      omega

/-- A rooted map on the arms is exactly a tuple of rooted path maps. -/
private def rootedArmMaps_equiv {I W : Type} (L : I → ℕ) (H : SimpleGraph W) (x : W) :
    RootedArmMaps L H x ≃ ∀ i, RootedPathMaps H (L i) x where
  toFun f i := ⟨f.val.comp (intoArm L i), f.property⟩
  invFun := joinArmMaps L H x
  left_inv f := by
    apply Subtype.ext
    apply DFunLike.ext
    intro u
    cases u
    · exact f.property.symm
    · rfl
  right_inv f := by
    funext i
    apply Subtype.ext
    apply DFunLike.ext
    intro u
    refine Fin.cases ?_ (fun j ↦ ?_) u
    · exact (f i).property.symm
    · rfl

/-- Summing over the centre image, each arm contributes its independent rooted-walk count. -/
private lemma card_hom_arms {I W : Type} [Fintype I] [Fintype W] (L : I → ℕ)
    (H : SimpleGraph W) : Nat.card (armsGraph L →g H) = ∑ x : W, ∏ i, pathWalkCount H (L i) x := by
  let e : (armsGraph L →g H) ≃ Σ x : W, RootedArmMaps L H x :=
    { toFun := fun f ↦ ⟨f none, ⟨f, rfl⟩⟩
      invFun := fun p ↦ p.2.val
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ sigma_subtype_ext p.2.property rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro x _
  rw [Nat.card_congr (rootedArmMaps_equiv L H x), Nat.card_pi]
  rfl

private instance armsGraphDecidableAdj {I : Type} [DecidableEq I] (L : I → ℕ) :
    DecidableRel (armsGraph L).Adj := fun x y ↦ by
  cases x <;> cases y <;> unfold armsGraph armsAdj <;> infer_instance

private def armHead {I : Type} {L : I → ℕ} (i : I) (h : 0 < L i) : Option (Σ i, Fin (L i)) :=
  some ⟨i, ⟨0, h⟩⟩

private def armPrev {I : Type} {L : I → ℕ} (i : I) (j : Fin (L i)) :
    Option (Σ i, Fin (L i)) :=
  if h : j.val = 0 then none else some ⟨i, ⟨j.val - 1, by have := j.isLt; omega⟩⟩

private def armNext {I : Type} {L : I → ℕ} (i : I) (j : Fin (L i)) (h : j.val + 1 < L i) :
    Option (Σ i, Fin (L i)) := some ⟨i, ⟨j.val + 1, h⟩⟩

private lemma armAdj_prev {I : Type} {L : I → ℕ} (i : I) (j : Fin (L i)) :
    (armsGraph L).Adj (some ⟨i, j⟩) (armPrev i j) := by
  by_cases h : j.val = 0
  · simpa only [armPrev, dite_eq_left h, armsGraph, armsAdj] using h
  · simp only [armPrev, dite_eq_right h, armsGraph, armsAdj]
    exact ⟨trivial, Or.inr (by omega)⟩

private lemma armAdj_next {I : Type} {L : I → ℕ} (i : I) (j : Fin (L i))
    (h : j.val + 1 < L i) : (armsGraph L).Adj (some ⟨i, j⟩) (armNext i j h) :=
  ⟨rfl, Or.inl rfl⟩

private lemma armPrev_ne_next {I : Type} {L : I → ℕ} (i : I) (j : Fin (L i))
    (h : j.val + 1 < L i) : armPrev i j ≠ armNext i j h := by
  unfold armPrev armNext
  split
  · simp
  · intro he
    have hv := congrArg (fun p : Σ i, Fin (L i) ↦ p.2.val) (Option.some.inj he)
    dsimp at hv
    omega

private lemma armAdj_iff_prev_next {I : Type} {L : I → ℕ} (i : I) (j : Fin (L i))
    (v : Option (Σ i, Fin (L i))) : (armsGraph L).Adj (some ⟨i, j⟩) v ↔
      v = armPrev i j ∨ ∃ h : j.val + 1 < L i, v = armNext i j h := by
  constructor
  · intro hv
    cases v with
    | none =>
      have hh : j.val = 0 := hv
      exact Or.inl (by simp [armPrev, hh])
    | some w =>
      obtain ⟨k, a⟩ := w
      change i = k ∧ (j.val + 1 = a.val ∨ a.val + 1 = j.val) at hv
      rcases hv with ⟨rfl, ha | ha⟩
      · have hh : j.val + 1 < L i := ha ▸ a.isLt
        exact Or.inr ⟨hh, congrArg some (armCoord_ext rfl ha.symm)⟩
      · have hh : j.val ≠ 0 := by omega
        left
        simp only [armPrev, dite_eq_right hh, Option.some.injEq]
        refine armCoord_ext rfl ?_
        change a.val = j.val - 1
        omega
  · rintro (rfl | ⟨h, rfl⟩)
    · exact armAdj_prev i j
    · exact armAdj_next i j h

private lemma sum_arm_neighbours {I M : Type} [Fintype I] [DecidableEq I] [AddCommMonoid M]
    {L : I → ℕ} (i : I) (j : Fin (L i)) (f : Option (Σ i, Fin (L i)) → M) :
    (∑ v : (armsGraph L).neighborSet (some ⟨i, j⟩), f v.val) =
      f (armPrev i j) + if h : j.val + 1 < L i then f (armNext i j h) else 0 := by
  classical
  let F := (armsGraph L).neighborFinset (some ⟨i, j⟩)
  have heq : (∑ v : (armsGraph L).neighborSet (some ⟨i, j⟩), f v.val) =
      ∑ v ∈ F, f v := (Finset.sum_subtype F
        (fun v ↦ (armsGraph L).mem_neighborFinset _ v) f).symm
  rw [heq]
  change (∑ v ∈ (armsGraph L).neighborFinset (some ⟨i, j⟩), f v) = _
  by_cases h : j.val + 1 < L i
  · have he : (armsGraph L).neighborFinset (some ⟨i, j⟩) = {armPrev i j, armNext i j h} := by
      ext v
      simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
        armAdj_iff_prev_next]
      exact or_congr Iff.rfl ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨h, hv⟩⟩
    rw [he, Finset.sum_pair (armPrev_ne_next i j h), dite_eq_left h]
  · have he : (armsGraph L).neighborFinset (some ⟨i, j⟩) = {armPrev i j} := by
      ext v
      simp only [mem_neighborFinset, Finset.mem_singleton, armAdj_iff_prev_next]
      exact ⟨fun hv ↦ hv.elim id (fun ⟨h', _⟩ ↦ (h h').elim), Or.inl⟩
    rw [he, Finset.sum_singleton, dite_eq_right h, add_zero]

private lemma sum_centre_neighbours {I M : Type} [Fintype I] [DecidableEq I] [AddCommMonoid M]
    {L : I → ℕ} (hl : ∀ i, 0 < L i) (f : Option (Σ i, Fin (L i)) → M) :
    (∑ v : (armsGraph L).neighborSet none, f v.val) = ∑ i, f (armHead i (hl i)) := by
  let F (i : I) : (armsGraph L).neighborSet none := ⟨armHead i (hl i), rfl⟩
  have hF : Function.Bijective F := by
    constructor
    · intro a b h
      have hh : armHead a (hl a) = armHead b (hl b) := congrArg Subtype.val h
      exact congrArg Sigma.fst (Option.some.inj hh)
    · rintro ⟨v, hv⟩
      cases v with
      | none => exact (show False from hv).elim
      | some p =>
        refine ⟨p.1, Subtype.ext ?_⟩
        change armHead p.1 (hl _) = some p
        have hp : p.2.val = 0 := hv
        exact congrArg some (armCoord_ext rfl hp.symm)
  exact (Fintype.sum_equiv (Equiv.ofBijective F hF) _ _ fun _ ↦ rfl).symm

private lemma pathWalkCount_arm {I : Type} [Finite I]
    {L : I → ℕ} (m : ℕ) (i : I) (j : Fin (L i)) :
    pathWalkCount (armsGraph L) (m + 1) (some ⟨i, j⟩) =
      pathWalkCount (armsGraph L) m (armPrev i j) +
        if h : j.val + 1 < L i then pathWalkCount (armsGraph L) m (armNext i j h) else 0 := by
  classical
  let : Fintype I := Fintype.ofFinite I
  rw [pathWalkCount_succ, sum_arm_neighbours]

private lemma pathWalkCount_centre {I : Type} [Fintype I]
    {L : I → ℕ} (hl : ∀ i, 0 < L i) (m : ℕ) :
    pathWalkCount (armsGraph L) (m + 1) none =
      ∑ i, pathWalkCount (armsGraph L) m (armHead i (hl i)) := by
  classical
  exact (pathWalkCount_succ (armsGraph L) m none).trans (sum_centre_neighbours hl _)

private abbrev twoLengths (a c : ℕ) : Fin 2 → ℕ := Fin.cases a (fun _ ↦ c)

private lemma finTwo_eq_one_of_ne_zero {i : Fin 2} (h : i ≠ 0) : i = 1 := by
  fin_cases i <;> simp_all

private def twoArmIndex (a c : ℕ) : Option (Σ i, Fin (twoLengths a c i)) → Fin (a + c + 1)
  | none => ⟨a, by omega⟩
  | some ⟨i, j⟩ =>
      if hi : i = 0 then ⟨a - (j.val + 1), by omega⟩
      else ⟨a + (j.val + 1), by
        have hi' := finTwo_eq_one_of_ne_zero hi
        subst i
        have h : j.val < c := j.isLt
        omega⟩

private def twoArmVertex (a c : ℕ) (v : Fin (a + c + 1)) :
    Option (Σ i, Fin (twoLengths a c i)) :=
  if h : v.val < a then some ⟨0, ⟨a - (v.val + 1), by change _ < a; omega⟩⟩
  else if h' : v.val = a then none
  else some ⟨1, ⟨v.val - (a + 1), by change _ < c; have := v.isLt; omega⟩⟩

private lemma twoArmIndex_left (a c : ℕ) (j : Fin (twoLengths a c 0)) :
    (twoArmIndex a c (some ⟨0, j⟩)).val = a - (j.val + 1) := rfl

private lemma twoArmIndex_right (a c : ℕ) (j : Fin (twoLengths a c 1)) :
    (twoArmIndex a c (some ⟨1, j⟩)).val = a + (j.val + 1) := rfl

private lemma twoArmIndex_separated (a u v : ℕ) (hu : u < a) :
    ¬ (a - (u + 1) + 1 = a + (v + 1) ∨ a + (v + 1) + 1 = a - (u + 1)) := by
  omega

/-- A pair of arms is the path, with the centre labelled by the length of the left arm. -/
private def twoArmIso (a c : ℕ) : armsGraph (twoLengths a c) ≃g pathGraph (a + c + 1) where
  toEquiv :=
    { toFun := twoArmIndex a c
      invFun := twoArmVertex a c
      left_inv := by
        intro v
        cases v with
        | none => simp [twoArmIndex, twoArmVertex]
        | some v =>
          rcases v with ⟨i, j⟩
          by_cases hi : i = 0
          · subst i
            have hj : j.val < a := j.isLt
            have hl : a - (j.val + 1) < a := by omega
            unfold twoArmVertex
            rw [dite_eq_left (show (twoArmIndex a c (some ⟨0, j⟩)).val < a from hl)]
            apply congrArg some
            exact armCoord_ext rfl (show a - (a - (j.val + 1) + 1) = j.val by omega)
          · have hi' := finTwo_eq_one_of_ne_zero hi
            subst i
            unfold twoArmVertex
            rw [dite_eq_right (show ¬ (twoArmIndex a c (some ⟨1, j⟩)).val < a from by
                  rw [twoArmIndex_right]; omega),
              dite_eq_right (show ¬ (twoArmIndex a c (some ⟨1, j⟩)).val = a from by
                  rw [twoArmIndex_right]; omega)]
            apply congrArg some
            exact armCoord_ext rfl (show a + (j.val + 1) - (a + 1) = j.val by omega)
      right_inv := by
        intro v
        by_cases hv : v.val < a
        · unfold twoArmVertex
          rw [dite_eq_left hv]
          apply Fin.ext
          rw [twoArmIndex_left]
          change a - (a - (v.val + 1) + 1) = v.val
          omega
        · by_cases he : v.val = a
          · simp only [twoArmVertex, dite_eq_right hv, dite_eq_left he]
            exact Fin.ext he.symm
          · simp only [twoArmVertex, dite_eq_right hv, dite_eq_right he]
            apply Fin.ext
            rw [twoArmIndex_right]
            change a + (v.val - (a + 1) + 1) = v.val
            omega }
  map_rel_iff' := by
    intro x y
    change (pathGraph (a + c + 1)).Adj (twoArmIndex a c x) (twoArmIndex a c y) ↔ armsAdj _ x y
    rw [pathGraph_adj]
    cases x with
    | none =>
      cases y with
      | none => simp [twoArmIndex, armsAdj]
      | some y =>
        rcases y with ⟨i, j⟩
        by_cases h : i = 0
        · subst i
          have hj : j.val < a := j.isLt
          change a + 1 = a - (j.val + 1) ∨ a - (j.val + 1) + 1 = a ↔ j.val = 0
          omega
        · have hi := finTwo_eq_one_of_ne_zero h
          subst i
          change a + 1 = a + (j.val + 1) ∨ a + (j.val + 1) + 1 = a ↔ j.val = 0
          omega
    | some x =>
      rcases x with ⟨i, j⟩
      cases y with
      | none =>
        by_cases h : i = 0
        · subst i
          have hj : j.val < a := j.isLt
          change a - (j.val + 1) + 1 = a ∨ a + 1 = a - (j.val + 1) ↔ j.val = 0
          omega
        · have hi := finTwo_eq_one_of_ne_zero h
          subst i
          change a + (j.val + 1) + 1 = a ∨ a + 1 = a + (j.val + 1) ↔ j.val = 0
          omega
      | some y =>
        rcases y with ⟨k, z⟩
        have hi : i = 0 ∨ i = 1 := by
          by_cases h : i = 0
          · exact Or.inl h
          · exact Or.inr (finTwo_eq_one_of_ne_zero h)
        have hk : k = 0 ∨ k = 1 := by
          by_cases h : k = 0
          · exact Or.inl h
          · exact Or.inr (finTwo_eq_one_of_ne_zero h)
        rcases hi with rfl | rfl <;> rcases hk with rfl | rfl
        · have hj : j.val < a := j.isLt
          have hz : z.val < a := z.isLt
          simp only [twoArmIndex_left, armsAdj, true_and]
          omega
        · have hj : j.val < a := j.isLt
          change (a - (j.val + 1) + 1 = a + (z.val + 1) ∨
            a + (z.val + 1) + 1 = a - (j.val + 1)) ↔ _
          simp only [armsAdj, Fin.zero_ne_one, false_and]
          exact iff_false_intro (twoArmIndex_separated a j.val z.val hj)
        · have hz : z.val < a := z.isLt
          change (a + (j.val + 1) + 1 = a - (z.val + 1) ∨
            a - (z.val + 1) + 1 = a + (j.val + 1)) ↔ _
          simp only [armsAdj, show (1 : Fin 2) ≠ 0 by decide, false_and]
          exact iff_false_intro fun h ↦ twoArmIndex_separated a z.val j.val hz h.symm
        · simp only [twoArmIndex_right, armsAdj, true_and]
          omega

private def armSafety {I : Type} [DecidableEq I] {L : I → ℕ} (tail : I) :
    Option (Σ i, Fin (L i)) → ℕ
  | none => L tail
  | some p => if p.1 = tail then L tail - (p.2.val + 1) else L tail + (p.2.val + 1)

private noncomputable def armPotential {I : Type} [DecidableEq I] {L : I → ℕ} (tail : I) :
    Option (Σ i, Fin (L i)) → ℝ
  | none => 1
  | some p => if p.1 = tail then 1 else ((L p.1 : ℝ) - p.2.val) / (L p.1 + 1)

private lemma armSafety_adj {I : Type} [DecidableEq I] {L : I → ℕ} (tail : I)
    {u v : Option (Σ i, Fin (L i))} (huv : (armsGraph L).Adj u v) :
    armSafety tail u ≤ armSafety tail v + 1 := by
  cases u with
  | none =>
    cases v with
    | none => exact (show False from huv).elim
    | some v =>
      have hv : v.2.val = 0 := huv
      by_cases h : v.1 = tail <;> simp only [armSafety, h, ite_true, ite_false, hv] <;> omega
  | some u =>
    cases v with
    | none =>
      have hu : u.2.val = 0 := huv
      by_cases h : u.1 = tail <;> simp only [armSafety, h, ite_true, ite_false, hu] <;> omega
    | some v =>
      obtain ⟨i, j⟩ := u
      obtain ⟨k, l⟩ := v
      change i = k ∧ (j.val + 1 = l.val ∨ l.val + 1 = j.val) at huv
      obtain ⟨rfl, hh⟩ := huv
      by_cases h : i = tail <;> simp only [armSafety, h, ite_true, ite_false] <;> omega

private lemma armPotential_le_one {I : Type} [DecidableEq I] {L : I → ℕ} (tail : I)
    (v : Option (Σ i, Fin (L i))) : armPotential tail v ≤ 1 := by
  cases v with
  | none => exact le_rfl
  | some v =>
    by_cases h : v.1 = tail
    · simp [armPotential, h]
    · simp only [armPotential, ite_eq_right h]
      apply (div_le_one (by positivity)).mpr
      have hj : (0 : ℝ) ≤ v.2.val := Nat.cast_nonneg _
      linarith

private lemma armPotential_super {I : Type} [Fintype I] [DecidableEq I] {L : I → ℕ}
    (tail : I) (hL : ∀ i, 0 < L i)
    (hcentre : 2 ≤ ∑ i, armPotential tail (armHead i (hL i)))
    (v : Option (Σ i, Fin (L i))) (h : 0 < armSafety tail v) :
    2 * armPotential tail v ≤ ∑ w : (armsGraph L).neighborSet v, armPotential tail w.val := by
  cases v with
  | none =>
    rw [sum_centre_neighbours hL]
    simpa only [armPotential, mul_one] using hcentre
  | some v =>
    obtain ⟨i, j⟩ := v
    rw [sum_arm_neighbours]
    by_cases hi : i = tail
    · subst i
      have hj : j.val + 1 < L tail := by simpa [armSafety] using h
      have hp : armPotential tail (armPrev tail j) = 1 := by
        unfold armPrev
        split <;> simp [armPotential]
      rw [hp, dite_eq_left hj]
      norm_num [armPotential, armNext]
    · let d : ℝ := (L i : ℝ) + 1
      have hd : d ≠ 0 := by dsimp [d]; positivity
      have hprev : armPotential tail (armPrev i j) = (d - j.val) / d := by
        by_cases hj : j.val = 0
        · simp [armPrev, hj, armPotential, hd]
        · simp only [armPrev, dite_eq_right hj, armPotential, ite_eq_right hi]
          change ((L i : ℝ) - ((j.val - 1 : ℕ) : ℝ)) / d = (d - j.val) / d
          rw [Nat.cast_sub (by omega), Nat.cast_one]
          dsimp [d]
          ring
      have hnext : (if h : j.val + 1 < L i then armPotential tail (armNext i j h) else 0) =
          ((L i : ℝ) - j.val - 1) / d := by
        by_cases hnext : j.val + 1 < L i
        · simp only [dite_eq_left hnext, armNext, armPotential, ite_eq_right hi]
          change ((L i : ℝ) - ((j.val + 1 : ℕ) : ℝ)) / d = _
          push_cast
          ring
        · have hj : j.val + 1 = L i := by have := j.isLt; omega
          have hj' : (j.val : ℝ) + 1 = (L i : ℝ) := by exact_mod_cast hj
          rw [dite_eq_right hnext, ← hj']
          ring
      rw [hprev, hnext]
      simp only [armPotential, ite_eq_right hi]
      change 2 * (((L i : ℝ) - j.val) / d) ≤ (d - j.val) / d + ((L i : ℝ) - j.val - 1) / d
      apply le_of_eq
      dsimp [d]
      ring

private lemma threeLengths_pos {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∀ i, 0 < threeLengths a b c i := by
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

/-- The walk lower bound on a three-arm tree holds for times not reaching a step out of
its far tail endpoint. In particular it holds at the centre up to the length of the tail. -/
private lemma pathWalkCount_ge_threeArm_potential {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (m : ℕ) (v : Option (Σ i, Fin (threeLengths a b c i))) (hv : m ≤ armSafety 2 v) :
    (2 : ℝ)^m * armPotential 2 v ≤ pathWalkCount (armsGraph (threeLengths a b c)) m v := by
  let L := threeLengths a b c
  have hL : ∀ i, 0 < L i := threeLengths_pos ha hb hc
  have hcentre : 2 ≤ ∑ i, armPotential (L := L) 2 (armHead i (hL i)) := by
    suffices hh : 2 ≤ (a : ℝ) / (a + 1) + ((b : ℝ) / (b + 1) + 1) by
      simpa [Fin.sum_univ_succ, armPotential, armHead, L, threeLengths] using hh
    have h₁ : (1 / 2 : ℝ) ≤ (a : ℝ) / (a + 1) := by
      rw [le_div_iff₀ (by positivity)]
      have h' : (1 : ℝ) ≤ a := by exact_mod_cast (Nat.succ_le_of_lt ha)
      linarith
    have h₂ : (1 / 2 : ℝ) ≤ (b : ℝ) / (b + 1) := by
      rw [le_div_iff₀ (by positivity)]
      have h' : (1 : ℝ) ≤ b := by exact_mod_cast (Nat.succ_le_of_lt hb)
      linarith
    linarith
  exact pathWalkCount_ge_potential (armPotential (L := L) 2) (armSafety 2)
    (armPotential_le_one 2) (fun {_ _} ↦ armSafety_adj 2) (armPotential_super 2 hL hcentre) m v hv

private lemma twoLengths_pos {a c : ℕ} (ha : 0 < a) (hc : 0 < c) : ∀ i, 0 < twoLengths a c i := by
  intro i
  fin_cases i
  · exact ha
  · exact hc

private lemma arms_degree_centre {I : Type} [Fintype I] {L : I → ℕ} (hL : ∀ i, 0 < L i) :
    degreeCount (armsGraph L) none = Fintype.card I := by
  rw [← pathWalkCount_one, pathWalkCount_centre hL 0]
  simp [pathWalkCount_zero]

private lemma arms_degree_arm {I : Type} [Finite I] {L : I → ℕ} (i : I) (j : Fin (L i)) :
    degreeCount (armsGraph L) (some ⟨i, j⟩) = if j.val + 1 < L i then 2 else 1 := by
  rw [← pathWalkCount_one, pathWalkCount_arm 0]
  by_cases h : j.val + 1 < L i <;> simp [pathWalkCount_zero, h]

private lemma twoArms_degree_le_two {a c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (v : Option (Σ i, Fin (twoLengths a c i))) :
    degreeCount (armsGraph (twoLengths a c)) v ≤ 2 := by
  cases v with
  | none => rw [arms_degree_centre (twoLengths_pos ha hc), Fintype.card_fin]
  | some p => rw [arms_degree_arm]; split <;> decide

private lemma twoArms_degree_pos {a c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (v : Option (Σ i, Fin (twoLengths a c i))) :
    0 < degreeCount (armsGraph (twoLengths a c)) v := by
  cases v with
  | none => rw [arms_degree_centre (twoLengths_pos ha hc), Fintype.card_fin]; decide
  | some p => rw [arms_degree_arm]; split <;> decide

private lemma walkCount_threeCentre_ge {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (m : ℕ) (hm : m ≤ c) : 2 ^ m ≤ pathWalkCount (armsGraph (threeLengths a b c)) m none := by
  have hh := pathWalkCount_ge_threeArm_potential ha hb hc m none hm
  change (2 : ℝ)^m * 1 ≤ _ at hh
  rw [mul_one] at hh
  exact_mod_cast hh

/-- Comparing a three-arm tree with a path along their common last arm. -/
private lemma walkCount_tail_compare {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∀ (m : ℕ) (j : Fin c), m ≤ c →
      pathWalkCount (armsGraph (twoLengths (a + b) c)) m (some ⟨1, j⟩) ≤
        pathWalkCount (armsGraph (threeLengths a b c)) m (some ⟨2, j⟩) := by
  have hs : 0 < a + b := by omega
  intro m
  induction m with
  | zero => intro j _; simp only [pathWalkCount_zero, le_refl]
  | succ m ih =>
    intro j hm
    have hm' : m ≤ c := by omega
    have hP := pathWalkCount_arm (L := twoLengths (a + b) c) m 1 j
    have hY := pathWalkCount_arm (L := threeLengths a b c) m 2 j
    refine hP.le.trans ((Nat.add_le_add ?_ ?_).trans hY.ge)
    · by_cases h : j.val = 0
      · simp only [armPrev, dite_eq_left h]
        exact (pathWalkCount_le_pow (twoArms_degree_le_two hs hc) m none).trans
          (walkCount_threeCentre_ge ha hb hc m hm')
      · simp only [armPrev, dite_eq_right h]
        exact ih ⟨j.val - 1, by have := j.isLt; omega⟩ hm'
    · by_cases h : j.val + 1 < c
      · have hP : j.val + 1 < twoLengths (a + b) c 1 := h
        have hY : j.val + 1 < threeLengths a b c 2 := h
        simp only [dite_eq_left hP, dite_eq_left hY, armNext]
        exact ih ⟨j.val + 1, h⟩ hm'
      · have hP : ¬ j.val + 1 < twoLengths (a + b) c 1 := h
        have hY : ¬ j.val + 1 < threeLengths a b c 2 := h
        simp only [dite_eq_right hP, dite_eq_right hY, le_refl]

private lemma end_count_three (a b c : ℕ) :
    numEndomorphisms (armsGraph (threeLengths a b c)) =
      ∑ x, pathWalkCount (armsGraph (threeLengths a b c)) a x *
        pathWalkCount (armsGraph (threeLengths a b c)) b x *
        pathWalkCount (armsGraph (threeLengths a b c)) c x := by
  unfold numEndomorphisms
  rw [card_hom_arms]
  apply Finset.sum_congr rfl
  intro x _
  simp [Fin.prod_univ_succ, threeLengths, mul_assoc]

private lemma end_count_two (a c : ℕ) :
    numEndomorphisms (pathGraph (a + c + 1)) =
      ∑ x, pathWalkCount (armsGraph (twoLengths a c)) a x *
        pathWalkCount (armsGraph (twoLengths a c)) c x := by
  unfold numEndomorphisms
  let e := twoArmIso a c
  rw [← Nat.card_congr (e.homCongr e), card_hom_arms]
  apply Finset.sum_congr rfl
  intro x _
  simp [Fin.prod_univ_succ, twoLengths]

private lemma sum_twoArms {M : Type} [AddCommMonoid M] {a c : ℕ}
    (f : Option (Σ i, Fin (twoLengths a c i)) → M) :
    (∑ x, f x) = f none + (∑ j : Fin a, f (some ⟨0, j⟩)) + ∑ j : Fin c, f (some ⟨1, j⟩) := by
  rw [Fintype.sum_option, Fintype.sum_sigma]
  simp [Fin.sum_univ_succ, twoLengths, add_assoc]; rfl

private lemma sum_threeArms {M : Type} [AddCommMonoid M] {a b c : ℕ}
    (f : Option (Σ i, Fin (threeLengths a b c i)) → M) :
    (∑ x, f x) = f none + (∑ j : Fin a, f (some ⟨0, j⟩)) +
      (∑ j : Fin b, f (some ⟨1, j⟩)) + ∑ j : Fin c, f (some ⟨2, j⟩) := by
  rw [Fintype.sum_option, Fintype.sum_sigma]
  simp [Fin.sum_univ_succ, threeLengths, add_assoc]; rfl

private lemma walk2_arm_value {I : Type} [Finite I] {L : I → ℕ} (i : I) (j : Fin (L i)) :
    pathWalkCount (armsGraph L) 2 (some ⟨i, j⟩) =
      degreeCount (armsGraph L) (armPrev i j) +
        if h : j.val + 1 < L i then degreeCount (armsGraph L) (armNext i j h) else 0 := by
  simpa only [pathWalkCount_one] using pathWalkCount_arm (L := L) 1 i j

private lemma walk2_arm_tip_le {I : Type} [Finite I] {L : I → ℕ} {d : ℕ}
    (hd : ∀ x, degreeCount (armsGraph L) x ≤ d) (i : I) (j : Fin (L i))
    (h : ¬ j.val + 1 < L i) : pathWalkCount (armsGraph L) 2 (some ⟨i, j⟩) ≤ d := by
  rw [walk2_arm_value i j, dite_eq_right h, add_zero]
  exact hd _

private lemma walk2_arm_before_tip_le {I : Type} [Finite I] {L : I → ℕ} {d : ℕ}
    (hd : ∀ x, degreeCount (armsGraph L) x ≤ d) (i : I) (j : Fin (L i))
    (h : j.val + 1 < L i) (h' : ¬ j.val + 2 < L i) :
    pathWalkCount (armsGraph L) 2 (some ⟨i, j⟩) ≤ d + 1 := by
  rw [walk2_arm_value i j, dite_eq_left h]
  have hnext : degreeCount (armsGraph L) (armNext i j h) = 1 := by
    have hh := arms_degree_arm (L := L) i ⟨j.val + 1, h⟩
    change degreeCount (armsGraph L) (armNext i j h) =
      (if j.val + 1 + 1 < L i then 2 else 1) at hh
    simpa only [ite_eq_right h'] using hh
  rw [hnext]
  exact Nat.add_le_add_right (hd _) 1

private lemma sum_fin_add_two {M : Type} [AddCommMonoid M] {s : ℕ} (f : Fin (s + 2) → M) :
    (∑ j, f j) = (∑ j : Fin s, f j.castSucc.castSucc) +
      f (Fin.last s).castSucc + f (Fin.last (s + 1)) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]

set_option maxHeartbeats 1000000 in
-- Elaborating the two aligned sums requires comparing the dependent Fin arm indices.
/-- Two short arms: the centre and the penultimate tail vertex pay for the two
extra path starts and for the deficit at the common tip, respectively. -/
private lemma path_le_cherry (s : ℕ) :
    numEndomorphisms (pathGraph (2 + (s + 2) + 1)) ≤
      numEndomorphisms (armsGraph (threeLengths 1 1 (s + 2))) := by
  let c := s + 2
  let P := armsGraph (twoLengths 2 c)
  let Y := armsGraph (threeLengths 1 1 c)
  let p (x : Option (Σ i, Fin (twoLengths 2 c i))) :=
    pathWalkCount P 2 x * pathWalkCount P c x
  let q (x : Option (Σ i, Fin (threeLengths 1 1 c i))) :=
    pathWalkCount Y 1 x * pathWalkCount Y 1 x * pathWalkCount Y c x
  have hc : 0 < c := by dsimp [c]; omega
  have hP := twoArms_degree_le_two (by decide : 0 < 2) hc
  have hPP := twoArms_degree_pos (by decide : 0 < 2) hc
  have hcmp (j : Fin c) : pathWalkCount P c (some ⟨1, j⟩) ≤
      pathWalkCount Y c (some ⟨2, j⟩) :=
    walkCount_tail_compare (a := 1) (b := 1) (by decide) (by decide) hc c j le_rfl
  have hPbound (x : Option (Σ i, Fin (twoLengths 2 c i))) : pathWalkCount P c x ≤ 2 ^ c :=
    pathWalkCount_le_pow hP c x
  have hroot : p none + (∑ j : Fin 2, p (some ⟨0, j⟩)) ≤ q none := by
    have hp : p none ≤ 4 * 2 ^ c := Nat.mul_le_mul (pathWalkCount_le_pow hP 2 none) (hPbound _)
    have hp₀ : p (some ⟨0, (0 : Fin 2)⟩) ≤ 3 * 2 ^ c := Nat.mul_le_mul
      (walk2_arm_before_tip_le (L := twoLengths 2 c) hP 0 (0 : Fin 2)
        (by change 1 < 2; decide) (by change ¬2 < 2; decide))
      (hPbound (some ⟨0, (0 : Fin 2)⟩))
    have hp₁ : p (some ⟨0, (1 : Fin 2)⟩) ≤ 2 * 2 ^ c := Nat.mul_le_mul
      (walk2_arm_tip_le (L := twoLengths 2 c) hP 0 (1 : Fin 2) (by change ¬2 < 2; decide))
      (hPbound (some ⟨0, (1 : Fin 2)⟩))
    have hY : pathWalkCount Y 1 none = 3 := by
      exact (pathWalkCount_one Y none).trans (arms_degree_centre
        (threeLengths_pos (a := 1) (b := 1) (by decide) (by decide) hc))
    have hq : 9 * 2 ^ c ≤ q none := by
      dsimp only [q]
      rw [hY]
      exact Nat.mul_le_mul_left 9
        (walkCount_threeCentre_ge (a := 1) (b := 1) (by decide) (by decide) hc c le_rfl)
    have he : (∑ j : Fin 2, p (some ⟨0, j⟩)) = p (some ⟨0, (0 : Fin 2)⟩) +
        p (some ⟨0, (1 : Fin 2)⟩) := by simp [Fin.sum_univ_succ]
    rw [he]
    omega
  let fp (j : Fin c) := p (some ⟨1, j⟩)
  let fy (j : Fin c) := q (some ⟨2, j⟩)
  let near : Fin c := (Fin.last s).castSucc
  let tip : Fin c := Fin.last (s + 1)
  have hmid (j : Fin c) (hj : j.val + 1 < c) :
      pathWalkCount Y 1 (some ⟨2, j⟩) = 2 :=
    (pathWalkCount_one Y _).trans ((arms_degree_arm (L := threeLengths 1 1 c) 2 j).trans
      (ite_eq_left hj))
  have htip : pathWalkCount Y 1 (some ⟨2, tip⟩) = 1 :=
    (pathWalkCount_one Y _).trans ((arms_degree_arm (L := threeLengths 1 1 c) 2 tip).trans
      (ite_eq_right (by change ¬ s + 1 + 1 < s + 2; omega)))
  have hNear : near.val + 1 < c := by change s + 1 < s + 2; omega
  have hTip : ¬ tip.val + 1 < c := by change ¬ s + 1 + 1 < s + 2; omega
  have hpair : fp near + fp tip ≤ fy near + fy tip := by
    have hpnear : fp near ≤ 3 * pathWalkCount P c (some ⟨1, near⟩) :=
      Nat.mul_le_mul_right _ (walk2_arm_before_tip_le hP 1 near hNear
        (by change ¬ s + 2 < s + 2; omega))
    have hptip : fp tip ≤ 2 * pathWalkCount P c (some ⟨1, tip⟩) :=
      Nat.mul_le_mul_right _ (walk2_arm_tip_le hP 1 tip hTip)
    have hprev : armPrev (L := twoLengths 2 c) 1 tip = some ⟨1, near⟩ := by
      have hne : tip.val ≠ 0 := by change s + 1 ≠ 0; omega
      simp only [armPrev, dite_eq_right hne, Option.some.injEq]
      exact armCoord_ext rfl (show s + 1 - 1 = s by omega)
    have hdec : pathWalkCount P c (some ⟨1, tip⟩) ≤ pathWalkCount P c (some ⟨1, near⟩) := by
      have hh := pathWalkCount_arm (L := twoLengths 2 c) (s + 1) 1 tip
      have hTip' : ¬ tip.val + 1 < twoLengths 2 c 1 := hTip
      rw [hprev, dite_eq_right hTip', add_zero] at hh
      rw [show pathWalkCount P c (some ⟨1, tip⟩) =
        pathWalkCount P (s + 1) (some ⟨1, near⟩) from hh]
      exact pathWalkCount_mono_length hPP (s + 1) _
    have hn := hcmp near
    have ht := hcmp tip
    simp only [fy, q, hmid near hNear, htip, Nat.reduceMul, one_mul]
    omega
  have htail : (∑ j : Fin c, fp j) ≤ ∑ j : Fin c, fy j := by
    have hprefix : (∑ j : Fin s, fp j.castSucc.castSucc) ≤ ∑ j : Fin s, fy j.castSucc.castSucc := by
      apply Finset.sum_le_sum
      intro j _
      let i : Fin c := j.castSucc.castSucc
      have hi : i.val + 1 < c := by dsimp [i, c]; have := j.isLt; omega
      change fp i ≤ fy i
      dsimp only [fp, fy, p, q]
      rw [hmid i hi]
      exact Nat.mul_le_mul (pathWalkCount_le_pow hP 2 _) (hcmp i)
    rw [sum_fin_add_two, sum_fin_add_two]
    change _ + fp near + fp tip ≤ _ + fy near + fy tip
    omega
  rw [end_count_two 2 c, end_count_three 1 1 c, sum_twoArms, sum_threeArms]
  change p none + (∑ j : Fin 2, p (some ⟨0, j⟩)) + (∑ j : Fin c, fp j) ≤
    q none + (∑ j : Fin 1, q (some ⟨0, j⟩)) +
      (∑ j : Fin 1, q (some ⟨1, j⟩)) + ∑ j : Fin c, fy j
  omega

private def pathWalkCountExec {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℕ → V → ℕ
  | 0, _ => 1
  | m + 1, v => ∑ w, if G.Adj v w then pathWalkCountExec G m w else 0

private lemma pathWalkCount_eq_exec {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : ℕ) (v : V) : pathWalkCount G m v = pathWalkCountExec G m v := by
  induction m generalizing v with
  | zero => exact pathWalkCount_zero G v
  | succ m ih =>
    rw [pathWalkCount_succ, pathWalkCountExec, ← Finset.sum_filter]
    simp_rw [ih]
    exact (Finset.sum_subtype _ (by simp) (pathWalkCountExec G m)).symm

private lemma end_Y122 : numEndomorphisms (armsGraph (threeLengths 1 2 2)) = 156 := by
  rw [end_count_three]
  simp only [pathWalkCount_eq_exec]
  decide

private lemma path_le_Y122 : numEndomorphisms (pathGraph 6) ≤
    numEndomorphisms (armsGraph (threeLengths 1 2 2)) := by
  rw [end_Y122]
  exact (path_end_le_sharp 4).trans (by decide)

private lemma pathWalkCount_le_pow_mul {V : Type} [Finite V] {G : SimpleGraph V} {d : ℕ}
    (hd : ∀ x, degreeCount G x ≤ d) (m t : ℕ) (x : V) :
    pathWalkCount G (m + t) x ≤ d ^ t * pathWalkCount G m x := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      _ ≤ d * pathWalkCount G (m + t) x := pathWalkCount_le_mul hd (m + t) x
      _ ≤ d * (d ^ t * pathWalkCount G m x) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ' d t, mul_assoc]

private lemma walk_arm_tip_eq {I : Type} [Finite I] {L : I → ℕ}
    (m : ℕ) (i : I) (j : Fin (L i)) (h : ¬ j.val + 1 < L i) :
    pathWalkCount (armsGraph L) (m + 1) (some ⟨i, j⟩) =
      pathWalkCount (armsGraph L) m (armPrev i j) := by
  rw [pathWalkCount_arm m i j, dite_eq_right h, add_zero]

private lemma armPrev_tip_succ {I : Type} {L : I → ℕ} (i : I) (j : Fin (L i))
    (h : j.val + 1 < L i) : armPrev i ⟨j.val + 1, h⟩ = some ⟨i, j⟩ := by
  unfold armPrev
  simp only [Nat.add_one_ne_zero, dite_false, Nat.add_one_sub_one]

private lemma shortArms12_coefficients {c : ℕ} (hc : 1 < c) :
    let Y := armsGraph (threeLengths 1 2 c)
    let w := fun x ↦ pathWalkCount Y 1 x * pathWalkCount Y 2 x
    w none = 15 ∧ w (some ⟨0, (0 : Fin 1)⟩) = 3 ∧
      w (some ⟨1, (0 : Fin 2)⟩) = 8 ∧ w (some ⟨1, (1 : Fin 2)⟩) = 2 := by
  let L := threeLengths 1 2 c
  let Y := armsGraph L
  let x₀ : Option (Σ i, Fin (L i)) := some ⟨0, (0 : Fin 1)⟩
  let x₁ : Option (Σ i, Fin (L i)) := some ⟨1, (0 : Fin 2)⟩
  let x₂ : Option (Σ i, Fin (L i)) := some ⟨1, (1 : Fin 2)⟩
  let hTail : 0 < c := by omega
  let hL : ∀ i, 0 < L i := threeLengths_pos (a := 1) (b := 2) (by decide) (by decide) hTail
  have hd : degreeCount Y none = 3 := arms_degree_centre hL
  have hd₀ : degreeCount Y x₀ = 1 := arms_degree_arm (L := L) 0 (0 : Fin 1)
  have hd₁ : degreeCount Y x₁ = 2 := arms_degree_arm (L := L) 1 (0 : Fin 2)
  have hd₂ : degreeCount Y x₂ = 1 := arms_degree_arm (L := L) 1 (1 : Fin 2)
  have hd₃ : degreeCount Y (armHead 2 (hL 2)) = 2 :=
    (arms_degree_arm (L := L) 2 ⟨0, hL 2⟩).trans (ite_eq_left hc)
  have hw : pathWalkCount Y 2 none = 5 := by
    have hh := pathWalkCount_centre hL 1
    change pathWalkCount Y 2 none = _ at hh
    rw [hh]
    simp only [pathWalkCount_one, Fin.sum_univ_succ, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fintype.sum_empty, add_zero]
    change degreeCount Y x₀ + (degreeCount Y x₁ + degreeCount Y (armHead 2 (hL 2))) = 5
    rw [hd₀, hd₁, hd₃]
  have hw₀ : pathWalkCount Y 2 x₀ = degreeCount Y none + 0 :=
    walk2_arm_value (L := L) 0 (0 : Fin 1)
  have hw₁ : pathWalkCount Y 2 x₁ = degreeCount Y none + degreeCount Y x₂ :=
    walk2_arm_value (L := L) 1 (0 : Fin 2)
  have hw₂ : pathWalkCount Y 2 x₂ = degreeCount Y x₁ + 0 :=
    walk2_arm_value (L := L) 1 (1 : Fin 2)
  change pathWalkCount Y 1 none * pathWalkCount Y 2 none = 15 ∧
    pathWalkCount Y 1 x₀ * pathWalkCount Y 2 x₀ = 3 ∧
    pathWalkCount Y 1 x₁ * pathWalkCount Y 2 x₁ = 8 ∧
    pathWalkCount Y 1 x₂ * pathWalkCount Y 2 x₂ = 2
  simp only [pathWalkCount_one, hw, hw₀, hw₁, hw₂, hd, hd₀, hd₁, hd₂]
  decide

private lemma walk3_next_tip_le {I : Type} [Finite I] {L : I → ℕ} {d : ℕ}
    (hd : ∀ x, degreeCount (armsGraph L) x ≤ d) (i : I) (j : Fin (L i))
    (h : j.val + 1 < L i) (h' : ¬ j.val + 2 < L i) :
    pathWalkCount (armsGraph L) 3 (armNext i j h) ≤ d + 1 := by
  have hh := walk_arm_tip_eq (L := L) 2 i ⟨j.val + 1, h⟩ h'
  rw [armPrev_tip_succ i j h] at hh
  exact hh.le.trans (walk2_arm_before_tip_le hd i j h h')

set_option maxHeartbeats 1000000 in
-- The proof specializes the rooted-count comparisons to several dependent arm indices.
/-- The remaining small pair of short arms, of lengths one and two, with a tail of length ≥3. -/
private lemma path_le_Y12tail (s : ℕ) : numEndomorphisms (pathGraph (3 + (s + 3) + 1)) ≤
    numEndomorphisms (armsGraph (threeLengths 1 2 (s + 3))) := by
  let c := s + 3
  let P := armsGraph (twoLengths 3 c)
  let Y := armsGraph (threeLengths 1 2 c)
  let p (x : Option (Σ i, Fin (twoLengths 3 c i))) :=
    pathWalkCount P 3 x * pathWalkCount P c x
  let q (x : Option (Σ i, Fin (threeLengths 1 2 c i))) :=
    pathWalkCount Y 1 x * pathWalkCount Y 2 x * pathWalkCount Y c x
  let B : ℕ := 2 ^ (s + 1)
  have hc : 0 < c := by dsimp [c]; omega
  have hc₂ : 2 ≤ c := by dsimp [c]; omega
  have hP := twoArms_degree_le_two (a := 3) (by decide) hc
  have hB : 2 ^ c = 4 * B := by
    change 2 ^ (s + 1 + 2) = 4 * 2 ^ (s + 1)
    rw [pow_add, Nat.mul_comm]
    rfl
  have hB' : 2 ^ (s + 2) = 2 * B := pow_succ' 2 (s + 1)
  have hcmp (m : ℕ) (j : Fin c) (hm : m ≤ c) : pathWalkCount P m (some ⟨1, j⟩) ≤
      pathWalkCount Y m (some ⟨2, j⟩) :=
    walkCount_tail_compare (a := 1) (b := 2) (by decide) (by decide) hc m j hm
  have bound₁ (x : Option (Σ i, Fin (twoLengths 3 c i))) (h : pathWalkCount P 1 x ≤ 1) :
      pathWalkCount P c x ≤ 2 * B := by
    have hh := pathWalkCount_le_pow_mul hP 1 (s + 2) x
    rw [show 1 + (s + 2) = c by dsimp [c]; omega, hB'] at hh
    exact hh.trans (by simpa using Nat.mul_le_mul_left (2 * B) h)
  have hx : p none ≤ 8 * (4 * B) := Nat.mul_le_mul (pathWalkCount_le_pow hP 3 none)
    ((pathWalkCount_le_pow hP c none).trans_eq hB)
  let l₀ : Option (Σ i, Fin (twoLengths 3 c i)) := some ⟨0, (0 : Fin 3)⟩
  let l₁ : Option (Σ i, Fin (twoLengths 3 c i)) := some ⟨0, (1 : Fin 3)⟩
  let l₂ : Option (Σ i, Fin (twoLengths 3 c i)) := some ⟨0, (2 : Fin 3)⟩
  have hl₀ : p l₀ ≤ 8 * (4 * B) := Nat.mul_le_mul (pathWalkCount_le_pow hP 3 l₀)
    ((pathWalkCount_le_pow hP c l₀).trans_eq hB)
  have hl₁₂ : pathWalkCount P 2 l₁ ≤ 3 :=
    walk2_arm_before_tip_le (L := twoLengths 3 c) hP 0 (1 : Fin 3)
      (by change 2 < 3; decide) (by change ¬3 < 3; decide)
  have hl₁₃ : pathWalkCount P 3 l₁ ≤ 6 :=
    (pathWalkCount_le_mul hP 2 l₁).trans (Nat.mul_le_mul_left 2 hl₁₂)
  have hl₁c : pathWalkCount P c l₁ ≤ B * 3 := by
    have hh := pathWalkCount_le_pow_mul hP 2 (s + 1) l₁
    rw [show 2 + (s + 1) = c by dsimp [c]; omega] at hh
    exact hh.trans (Nat.mul_le_mul_left B hl₁₂)
  have hl₁ : p l₁ ≤ 6 * (B * 3) := Nat.mul_le_mul hl₁₃ hl₁c
  have hl₂₃ : pathWalkCount P 3 l₂ ≤ 3 :=
    walk3_next_tip_le (L := twoLengths 3 c) hP 0 (1 : Fin 3)
      (by change 2 < 3; decide) (by change ¬3 < 3; decide)
  have hl₂₁ : pathWalkCount P 1 l₂ = 1 :=
    (pathWalkCount_one P l₂).trans (arms_degree_arm (L := twoLengths 3 c) 0 (2 : Fin 3))
  have hl₂ : p l₂ ≤ 3 * (2 * B) := Nat.mul_le_mul hl₂₃ (bound₁ l₂ hl₂₁.le)
  obtain ⟨hy, hy₀, hy₁, hy₂⟩ := shortArms12_coefficients (c := c) (by omega)
  let x₀ : Option (Σ i, Fin (threeLengths 1 2 c i)) := some ⟨0, (0 : Fin 1)⟩
  let x₁ : Option (Σ i, Fin (threeLengths 1 2 c i)) := some ⟨1, (0 : Fin 2)⟩
  let x₂ : Option (Σ i, Fin (threeLengths 1 2 c i)) := some ⟨1, (1 : Fin 2)⟩
  have hroot : 15 * (4 * B) ≤ q none := by
    change pathWalkCount Y 1 none * pathWalkCount Y 2 none = 15 at hy
    dsimp only [q]
    rw [hy]
    exact Nat.mul_le_mul_left 15 ((le_of_eq hB.symm).trans
      (walkCount_threeCentre_ge (a := 1) (b := 2) (by decide) (by decide) hc c le_rfl))
  have hOff : 30 * B ≤ q x₀ + q x₁ + q x₂ := by
    have hpw (x : Option (Σ i, Fin (threeLengths 1 2 c i))) (h : c ≤ armSafety 2 x) :=
      pathWalkCount_ge_threeArm_potential (a := 1) (b := 2) (by decide) (by decide) hc c x h
    have hh₀ := hpw x₀ (by change c ≤ c + 1; omega)
    have hh₁ := hpw x₁ (by change c ≤ c + 1; omega)
    have hh₂ := hpw x₂ (by change c ≤ c + 2; omega)
    have ha₀ : armPotential 2 x₀ = (1 / 2 : ℝ) := by norm_num [armPotential, x₀, threeLengths]
    have hlen : threeLengths 1 2 c 1 = 2 := rfl
    have ha₁ : armPotential 2 x₁ = (2 / 3 : ℝ) := by norm_num [armPotential, x₁, hlen]
    have ha₂ : armPotential 2 x₂ = (1 / 3 : ℝ) := by norm_num [armPotential, x₂, hlen]
    rw [ha₀] at hh₀
    rw [ha₁] at hh₁
    rw [ha₂] at hh₂
    have hBR : (2 : ℝ) ^ c = 4 * (B : ℝ) := by exact_mod_cast hB
    rw [hBR] at hh₀ hh₁ hh₂
    change pathWalkCount Y 1 x₀ * pathWalkCount Y 2 x₀ = 3 at hy₀
    change pathWalkCount Y 1 x₁ * pathWalkCount Y 2 x₁ = 8 at hy₁
    change pathWalkCount Y 1 x₂ * pathWalkCount Y 2 x₂ = 2 at hy₂
    dsimp only [q]
    rw [hy₀, hy₁, hy₂]
    have hh : (30 : ℝ) * B ≤ 3 * (pathWalkCount Y c x₀ : ℝ) +
        8 * (pathWalkCount Y c x₁ : ℝ) + 2 * (pathWalkCount Y c x₂ : ℝ) :=
      by linarith only [hh₀, hh₁, hh₂]
    exact_mod_cast hh
  let fp (j : Fin c) := p (some ⟨1, j⟩)
  let fy (j : Fin c) := q (some ⟨2, j⟩)
  let tip : Fin c := Fin.last (s + 2)
  let near : Fin c := (Fin.last (s + 1)).castSucc
  have hnear : near.val + 1 < c := by change s + 1 + 1 < s + 3; omega
  have htip : ¬ tip.val + 1 < c := by change ¬ s + 2 + 1 < s + 3; omega
  have hval (j : Fin c) (h : j.val + 1 < c) :
      pathWalkCount Y 1 (some ⟨2, j⟩) = 2 :=
    (pathWalkCount_one Y _).trans
      ((arms_degree_arm (L := threeLengths 1 2 c) 2 j).trans (ite_eq_left h))
  have hmid (j : Fin c) (hj : j.val + 1 < c) : fp j ≤ fy j := by
    dsimp only [fp, fy, p, q]
    rw [hval j hj]
    exact Nat.mul_le_mul
      ((pathWalkCount_le_mul hP 2 _).trans (Nat.mul_le_mul_left 2 (hcmp 2 j hc₂))) (hcmp c j le_rfl)
  have hPt3 : pathWalkCount P 3 (some ⟨1, tip⟩) ≤ 3 :=
    walk3_next_tip_le (L := twoLengths 3 c) hP 1 near hnear
      (by change ¬ s + 1 + 2 < s + 3; omega)
  have hPt1 : pathWalkCount P 1 (some ⟨1, tip⟩) = 1 :=
    (pathWalkCount_one P _).trans
      ((arms_degree_arm (L := twoLengths 3 c) 1 tip).trans (ite_eq_right htip))
  have hYt1 : pathWalkCount Y 1 (some ⟨2, tip⟩) = 1 :=
    (pathWalkCount_one Y _).trans
      ((arms_degree_arm (L := threeLengths 1 2 c) 2 tip).trans (ite_eq_right htip))
  have hYt2 : pathWalkCount Y 2 (some ⟨2, tip⟩) = 2 := by
    have hh := walk_arm_tip_eq (L := threeLengths 1 2 c) 1 2 ⟨near.val + 1, hnear⟩ htip
    rw [armPrev_tip_succ (L := threeLengths 1 2 c) 2 near hnear] at hh
    exact hh.trans (hval near hnear)
  have hTipTerm : fp tip ≤ fy tip + 2 * B := by
    have h₁ : fp tip ≤ 3 * pathWalkCount P c (some ⟨1, tip⟩) := Nat.mul_le_mul_right _ hPt3
    have h₂ : 2 * pathWalkCount P c (some ⟨1, tip⟩) ≤ fy tip := by
      dsimp only [fy, q]
      rw [hYt1, hYt2, one_mul]
      exact Nat.mul_le_mul_left 2 (hcmp c tip le_rfl)
    have h₃ := bound₁ (some ⟨1, tip⟩) hPt1.le
    omega
  have htail : (∑ j : Fin c, fp j) ≤ (∑ j : Fin c, fy j) + 2 * B := by
    have hh : (∑ j : Fin (s + 2), fp j.castSucc) ≤ ∑ j : Fin (s + 2), fy j.castSucc :=
      Finset.sum_le_sum fun j _ ↦ hmid j.castSucc (by
        have := j.isLt
        change j.val + 1 < s + 3
        omega)
    rw [Fin.sum_univ_castSucc (n := s + 2) fp, Fin.sum_univ_castSucc (n := s + 2) fy]
    change _ + fp tip ≤ _ + fy tip + 2 * B
    omega
  rw [end_count_two 3 c, end_count_three 1 2 c, sum_twoArms, sum_threeArms]
  change p none + (∑ j : Fin 3, p (some ⟨0, j⟩)) + (∑ j : Fin c, fp j) ≤
    q none + (∑ j : Fin 1, q (some ⟨0, j⟩)) +
      (∑ j : Fin 2, q (some ⟨1, j⟩)) + (∑ j : Fin c, fy j)
  have hps : (∑ j : Fin 3, p (some ⟨0, j⟩)) = p l₀ + (p l₁ + p l₂) := by
    simp [Fin.sum_univ_succ, l₀, l₁, l₂]
  have hqs₀ : (∑ j : Fin 1, q (some ⟨0, j⟩)) = q x₀ := by simp [x₀]
  have hqs₁ : (∑ j : Fin 2, q (some ⟨1, j⟩)) = q x₁ + q x₂ := by
    simp [Fin.sum_univ_succ, x₁, x₂]
  rw [hps, hqs₀, hqs₁]
  omega

/-- Separate signed path maps by their minimum image: maps starting in the upper interval
can be translated exactly into the shorter target. -/
private lemma path_end_le_cut (k r : ℕ) : numEndomorphisms (pathGraph (k + 1)) ≤
    r * 2 ^ k + Nat.card (pathGraph (k + 1) →g pathGraph (k + 1 - r)) := by
  let P := pathGraph (k + 1)
  let Q := pathGraph (k + 1 - r)
  let im (f : P →g P) : Finset (Fin (k + 1)) := Finset.univ.image (fun i ↦ f i)
  have hn (f : P →g P) : (im f).Nonempty := ⟨f 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  let m (f : P →g P) : Fin (k + 1) := (im f).min' (hn f)
  have hmin (f : P →g P) (i : Fin (k + 1)) : (m f).val ≤ (f i).val :=
    (im f).min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hhit (f : P →g P) : ∃ i, f i = m f := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ((im f).min'_mem (hn f))
    exact ⟨i, hi⟩
  let sign (f : P →g P) (j : Fin k) : Bool := decide ((f j.castSucc).val < (f j.succ).val)
  let down (f : P →g P) (hf : ¬(m f).val < r) : P →g Q :=
    { toFun := fun i ↦ ⟨(f i).val - r, by have := hmin f i; have := (f i).isLt; omega⟩
      map_rel' := by
        intro i j h
        have ha := pathGraph_adj.mp (f.map_adj h)
        apply pathGraph_adj.mpr
        change (f i).val - r + 1 = (f j).val - r ∨ (f j).val - r + 1 = (f i).val - r
        have := hmin f i
        have := hmin f j
        omega }
  let E (f : P →g P) : (Fin r × (Fin k → Bool)) ⊕ (P →g Q) :=
    if hf : (m f).val < r then Sum.inl (⟨(m f).val, hf⟩, sign f) else Sum.inr (down f hf)
  have translate {f g : P →g P} (h : sign f = sign g) (x : Fin (k + 1)) :
      (f x).val + (g 0).val = (g x).val + (f 0).val := by
    induction x using Fin.induction with
    | zero => exact Nat.add_comm _ _
    | succ j ih =>
      have hd : (f j.castSucc).val < (f j.succ).val ↔ (g j.castSucc).val < (g j.succ).val :=
        by simpa [sign] using congrFun h j
      have hadj : P.Adj j.castSucc j.succ := pathGraph_adj.mpr (Or.inl rfl)
      have h₁ := pathGraph_adj.mp (f.map_adj hadj)
      have h₂ := pathGraph_adj.mp (g.map_adj hadj)
      omega
  have he : Function.Injective E := by
    intro f g h
    by_cases hf : (m f).val < r <;> by_cases hg : (m g).val < r
    · have hfg : (⟨(m f).val, hf⟩ : Fin r) = ⟨(m g).val, hg⟩ ∧ sign f = sign g := by
        simpa only [E, dite_eq_left hf, dite_eq_left hg, Sum.inl.injEq, Prod.mk.injEq] using h
      have hm : (m f).val = (m g).val := congrArg (fun x : Fin r ↦ x.val) hfg.1
      obtain ⟨x, hx⟩ := hhit f
      obtain ⟨y, hy⟩ := hhit g
      have h₁ := translate hfg.2 x
      have h₂ := translate hfg.2 y
      have h₃ := hmin g x
      have h₄ := hmin f y
      rw [hx] at h₁
      rw [hy] at h₂
      have h₀ : (f 0).val = (g 0).val := by omega
      exact DFunLike.ext _ _ fun i ↦ Fin.ext (by have := translate hfg.2 i; omega)
    · simp [E, hf, hg] at h
    · simp [E, hf, hg] at h
    · have hd : down f hf = down g hg := by
        simpa only [E, dite_eq_right hf, dite_eq_right hg, Sum.inr.injEq] using h
      apply DFunLike.ext
      intro i
      have hi : (f i).val - r = (g i).val - r :=
        congrArg (fun z : P →g Q ↦ (z i).val) hd
      have := hmin f i
      have := hmin g i
      exact Fin.ext (by omega)
  calc
    _ ≤ Nat.card ((Fin r × (Fin k → Bool)) ⊕ (P →g Q)) := Nat.card_le_card_of_injective E he
    _ = _ := by
      rw [Nat.card_sum, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_fin]
      simp only [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, P, Q]

private lemma card_path_hom {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ) :
    Nat.card (pathGraph (t + 1) →g G) = ∑ v, pathWalkCount G t v := by
  let F : (pathGraph (t + 1) →g G) ≃ Σ v : V, RootedPathMaps G t v :=
    { toFun := fun f ↦ ⟨f 0, ⟨f, rfl⟩⟩
      invFun := fun p ↦ p.2.val
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ sigma_subtype_ext p.2.property rfl }
  rw [Nat.card_congr F, Nat.card_sigma]
  rfl

private lemma card_path_hom_into_three (s : ℕ) :
    Nat.card (pathGraph (s + 7 + 1) →g pathGraph 3) ≤ 2 ^ (s + 5) := by
  rw [card_path_hom]
  have hd (v : Fin 3) : degreeCount (pathGraph 3) v ≤ 2 := by
    rw [← pathWalkCount_one, pathWalkCount_eq_exec]
    exact (by decide : ∀ v : Fin 3, pathWalkCountExec (pathGraph 3) 1 v ≤ 2) v
  induction s with
  | zero =>
    simp only [Nat.zero_add, pathWalkCount_eq_exec]
    decide
  | succ s ih =>
    have ht : s + 1 + 7 = s + 7 + 1 := by omega
    have ht' : s + 1 + 5 = s + 5 + 1 := by omega
    rw [ht, ht', pow_succ' 2 (s + 5)]
    calc
      _ ≤ 2 * ∑ v, pathWalkCount (pathGraph 3) (s + 7) v := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun v _ ↦ pathWalkCount_le_mul hd (s + 7) v
      _ ≤ _ := Nat.mul_le_mul_left 2 ih

private lemma path_end_le_last_three (s : ℕ) :
    numEndomorphisms (pathGraph (s + 7 + 1)) ≤ (s + 5) * 2 ^ (s + 7) + 2 ^ (s + 5) := by
  have h := path_end_le_cut (s + 7) (s + 5)
  rw [show s + 7 + 1 - (s + 5) = 3 by omega] at h
  exact h.trans (Nat.add_le_add_left (card_path_hom_into_three s) _)

private noncomputable def longArmFactorAt (d : ℕ) : ℝ :=
  if d = 0 then 1 / 3 else if d = 1 then 1 / 2 else 1

private noncomputable def longArmMassAt (d : ℕ) : ℝ :=
  if d = 0 then 1 / 2 else if d = 1 then 4 / 3 else if d = 2 then 3 / 2 else 2

private lemma longArm_local_mass (d : ℕ) : longArmFactorAt (d + 1) +
    (if 0 < d then longArmFactorAt (d - 1) else 0) = longArmMassAt d := by
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ 3 ≤ d := by omega
  rcases hd with rfl | rfl | rfl | hd
  · norm_num [longArmFactorAt, longArmMassAt]
  · norm_num [longArmFactorAt, longArmMassAt]
  · norm_num [longArmFactorAt, longArmMassAt]
  · have hd₀ : 0 < d := by omega
    have hd₁ : d - 1 ≠ 0 := by omega
    have hd₂ : d - 1 ≠ 1 := by omega
    simp [longArmFactorAt, longArmMassAt, hd₀, hd₀.ne', hd₁, hd₂,
      show d ≠ 1 by omega, show d ≠ 2 by omega]
    norm_num

private abbrev longShape (a c : ℕ) := threeLengths 1 (a + 3) (c + 3)

private noncomputable def longFactor {a c : ℕ} : Option (Σ i, Fin (longShape a c i)) → ℝ
  | none => 1
  | some p => if p.1 = 0 then 2 / 3 else longArmFactorAt (longShape a c p.1 - (p.2.val + 1))

private noncomputable def longMass {a c : ℕ} : Option (Σ i, Fin (longShape a c i)) → ℝ
  | none => 8 / 3
  | some p => if p.1 = 0 then 1 else longArmMassAt (longShape a c p.1 - (p.2.val + 1))

private lemma longShape_ge_three {a c : ℕ} {i : Fin 3} (hi : i ≠ 0) : 3 ≤ longShape a c i := by
  fin_cases i
  · exact (hi rfl).elim
  · change 3 ≤ a + 3
    omega
  · change 3 ≤ c + 3
    omega

private lemma longShape_positive (a c : ℕ) : ∀ i, 0 < longShape a c i :=
  threeLengths_pos (a := 1) (by decide) (by omega) (by omega)

private lemma longFactor_pos {a c : ℕ} (v : Option (Σ i, Fin (longShape a c i))) :
    0 < longFactor v := by
  cases v with
  | none => exact zero_lt_one
  | some x =>
    unfold longFactor
    split
    · positivity
    · unfold longArmFactorAt
      split <;> positivity

private lemma longMass_pos {a c : ℕ} (v : Option (Σ i, Fin (longShape a c i))) :
    0 < longMass v := by
  cases v with
  | none => change (0 : ℝ) < 8 / 3; norm_num
  | some x =>
    unfold longMass
    split
    · positivity
    · unfold longArmMassAt
      split <;> positivity

private lemma longFactor_prev {a c : ℕ} {i : Fin 3} (hi : i ≠ 0) (j : Fin (longShape a c i)) :
    longFactor (armPrev i j) = longArmFactorAt (longShape a c i - (j.val + 1) + 1) := by
  by_cases hz : j.val = 0
  · have hL := longShape_ge_three (a := a) (c := c) hi
    simp [armPrev, hz, longFactor, longArmFactorAt, show longShape a c i - 1 ≠ 0 by omega]
  · simp only [armPrev, dite_eq_right hz, longFactor, ite_eq_right hi]
    congr 1
    have := j.isLt
    omega

private lemma longFactor_next {a c : ℕ} {i : Fin 3} (hi : i ≠ 0) (j : Fin (longShape a c i)) :
    (if h : j.val + 1 < longShape a c i then longFactor (armNext i j h) else 0) =
      if 0 < longShape a c i - (j.val + 1) then
        longArmFactorAt (longShape a c i - (j.val + 1) - 1) else 0 := by
  by_cases h : j.val + 1 < longShape a c i
  · have hp : 0 < longShape a c i - (j.val + 1) := by omega
    simp only [dite_eq_left h, ite_eq_left hp, armNext, longFactor, ite_eq_right hi]
    congr 1
  · have hn : ¬0 < longShape a c i - (j.val + 1) := by omega
    simp only [dite_eq_right h, ite_eq_right hn]

private lemma longMass_eq_sum {a c : ℕ} (v : Option (Σ i, Fin (longShape a c i))) :
    (∑ y : (armsGraph (longShape a c)).neighborSet v, longFactor y.val) = longMass v := by
  cases v with
  | none =>
    rw [sum_centre_neighbours (longShape_positive a c)]
    have hx (i : Fin 3) (hi : i ≠ 0) :
        longFactor (armHead (L := longShape a c) i (longShape_positive a c i)) = 1 := by
      have hL := longShape_ge_three (a := a) (c := c) hi
      simp only [armHead, longFactor, ite_eq_right hi, longArmFactorAt]
      simp [show longShape a c i - 1 ≠ 0 by omega, show longShape a c i - 1 ≠ 1 by omega]
    have h₁ := hx 1 (by decide)
    have h₂ := hx 2 (by decide)
    simp only [Fin.sum_univ_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Fintype.sum_empty, add_zero, h₁, h₂, longMass]
    change (2 / 3 : ℝ) + (1 + 1) = 8 / 3
    norm_num
  | some v =>
    obtain ⟨i, j⟩ := v
    rw [sum_arm_neighbours i j]
    by_cases hi : i = 0
    · subst i
      have hj : j.val = 0 := by
        have hL : j.val < 1 := j.isLt
        omega
      simp [armPrev, hj, longFactor, longMass]
    · rw [longFactor_prev hi j, longFactor_next hi j, longArm_local_mass]
      simp only [longMass, ite_eq_right hi]

private lemma sum_fin_add_three {M : Type} [AddCommMonoid M] {s : ℕ}
    (f : Fin (s + 3) → M) :
    (∑ j, f j) = (∑ j : Fin s, f j.castSucc.castSucc.castSucc) +
      f (Fin.last s).castSucc.castSucc + f (Fin.last (s + 1)).castSucc + f (Fin.last (s + 2)) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]

private lemma longArm_reduce_sum (F : ℝ → ℝ → ℝ) (s : ℕ) :
    (∑ j : Fin (s + 3), F (longArmFactorAt (s + 3 - (j.val + 1)))
      (longArmMassAt (s + 3 - (j.val + 1)))) =
      (s : ℝ) * F 1 2 + F 1 (3 / 2) + F (1 / 2) (4 / 3) + F (1 / 3) (1 / 2) := by
  let f (j : Fin (s + 3)) :=
    F (longArmFactorAt (s + 3 - (j.val + 1))) (longArmMassAt (s + 3 - (j.val + 1)))
  change (∑ j, f j) = _
  rw [sum_fin_add_three]
  have hsum : (∑ j : Fin s, f j.castSucc.castSucc.castSucc) = (s : ℝ) * F 1 2 := by
    calc
      _ = ∑ _j : Fin s, F 1 2 := by
        apply Finset.sum_congr rfl
        intro j _
        have h : 3 ≤ s + 3 - (j.val + 1) := by have := j.isLt; omega
        change F (longArmFactorAt (s + 3 - (j.val + 1)))
          (longArmMassAt (s + 3 - (j.val + 1))) = F 1 2
        have h₀ : s + 3 - (j.val + 1) ≠ 0 := by omega
        have h₁ : s + 3 - (j.val + 1) ≠ 1 := by omega
        have h₂ : s + 3 - (j.val + 1) ≠ 2 := by omega
        simp only [longArmFactorAt, longArmMassAt, ite_eq_right h₀, ite_eq_right h₁,
          ite_eq_right h₂]
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]
  simp [f, Fin.val_castSucc, Fin.val_last, longArmFactorAt, longArmMassAt]

/-- The two long arms contribute identical three-vertex boundary profiles. -/
private lemma longMoment {a c : ℕ} (F : ℝ → ℝ → ℝ) :
    (∑ x : Option (Σ i, Fin (longShape a c i)), F (longFactor x) (longMass x)) =
      F 1 (8 / 3) + F (2 / 3) 1 + ((a : ℝ) + c) * F 1 2 +
        2 * (F 1 (3 / 2) + F (1 / 2) (4 / 3) + F (1 / 3) (1 / 2)) := by
  rw [sum_threeArms (a := 1) (b := a + 3) (c := c + 3), Fin.sum_univ_one]
  change F 1 (8 / 3) + F (2 / 3) 1 +
      (∑ j : Fin (a + 3), F (longArmFactorAt (a + 3 - (j.val + 1)))
        (longArmMassAt (a + 3 - (j.val + 1)))) +
      (∑ j : Fin (c + 3), F (longArmFactorAt (c + 3 - (j.val + 1)))
        (longArmMassAt (c + 3 - (j.val + 1)))) = _
  rw [longArm_reduce_sum F a, longArm_reduce_sum F c]
  ring

private lemma longMoment_mass (a c : ℕ) :
    (∑ x : Option (Σ i, Fin (longShape a c i)), longFactor x * longMass x) =
      2 * ((a : ℝ) + c + 4) := by
  rw [longMoment (fun x y ↦ x * y)]
  ring

private lemma longMoment_log_factor (a c : ℕ) :
    (∑ x : Option (Σ i, Fin (longShape a c i)),
        longFactor x * longMass x * Real.log (longFactor x)) =
      -Real.log 3 - (2 / 3) * Real.log 2 := by
  rw [longMoment (fun x y ↦ x * y * Real.log x)]
  norm_num [Real.log_div]
  ring

private lemma longMoment_mean (a c : ℕ) :
    (∑ x : Option (Σ i, Fin (longShape a c i)), longFactor x * longMass x) * Real.log 2 ≤
      ∑ x : Option (Σ i, Fin (longShape a c i)), longFactor x * longMass x *
        (Real.log (longMass x) - Real.log (longFactor x)) := by
  have hzero : (∑ x : Option (Σ i, Fin (longShape a c i)), longFactor x * longMass x *
      (Real.log (longMass x) - Real.log (longFactor x) - Real.log 2)) = 0 := by
    rw [longMoment (fun x y ↦ x * y * (Real.log y - Real.log x - Real.log 2))]
    have hfour : Real.log 4 = 2 * Real.log 2 := by
      have h := Real.log_pow 2 2
      norm_num at h ⊢
      exact h
    have height : Real.log 8 = 3 * Real.log 2 := by
      have h := Real.log_pow 2 3
      norm_num at h ⊢
      exact h
    norm_num [Real.log_div, hfour, height]
    ring
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hzero ⊢
  linarith only [hzero]

private lemma path_le_long_shortArm (a c : ℕ) (hY : (armsGraph (longShape a c)).IsTree) :
    numEndomorphisms (pathGraph (a + c + 7 + 1)) ≤
      numEndomorphisms (armsGraph (longShape a c)) := by
  let s := a + c
  have hcard : Fintype.card (Option (Σ i, Fin (longShape a c i))) = s + 6 + 2 := by
    rw [← Nat.card_eq_fintype_card, card_arms]
    simp [Fin.sum_univ_succ, s]
    omega
  have hw := end_ge_of_stationary_weights (k := s + 6) hY hcard
    longFactor longMass longFactor_pos longMass_pos longMass_eq_sum (longMoment_mean a c)
  rw [longMoment_mass, longMoment_log_factor] at hw
  have hr : ((s + 5 : ℕ) : ℝ) * 2 ^ (s + 7) + 2 ^ (s + 5) ≤
      (numEndomorphisms (armsGraph (longShape a c)) : ℝ) := by
    apply le_trans _ hw
    have hseven : (2 : ℝ) ^ (s + 7) = 2 ^ (s + 5) * 4 := by
      rw [show s + 7 = s + 5 + 2 by omega, pow_add]
      norm_num
    have hsix : (2 : ℝ) ^ (s + 6) = 2 ^ (s + 5) * 2 := by
      rw [show s + 6 = s + 5 + 1 by omega, pow_succ]
    rw [hseven, hsix]
    have h := mul_le_mul_of_nonneg_right
      (show (5 : ℝ) ≤ 4 * Real.log 3 + (8 / 3) * Real.log 2 by
        linarith only [twenty_five_twenty_fourths_le_log_three, seven_twelfths_le_log_two])
      (by positivity : 0 ≤ (2 : ℝ) ^ (s + 5))
    dsimp [s] at *
    push_cast
    nlinarith only [h]
  exact (path_end_le_last_three s).trans (by exact_mod_cast hr)

private def swapLongArms (a c : ℕ) :
    armsGraph (threeLengths 1 a c) ≃g armsGraph (threeLengths 1 c a) := by
  let e : Fin 3 ≃ Fin 3 := Equiv.swap 1 2
  let L := threeLengths 1 c a
  have he : (fun i ↦ L (e i)) = threeLengths 1 a c := by
    funext i
    fin_cases i <;> rfl
  exact cast (congrArg (fun M ↦ armsGraph M ≃g armsGraph L) he) (armsGraph_reindex e L)

private lemma end_arms111 : numEndomorphisms (armsGraph (threeLengths 1 1 1)) = 30 := by
  rw [end_count_three]
  simp only [pathWalkCount_eq_exec]
  decide

private lemma path_le_shortArms_sorted (a c : ℕ) (ha : 0 < a) (hac : a ≤ c)
    (hY : (armsGraph (threeLengths 1 a c)).IsTree) :
    numEndomorphisms (pathGraph (1 + a + c + 1)) ≤
      numEndomorphisms (armsGraph (threeLengths 1 a c)) := by
  by_cases h₁ : a = 1
  · subst a
    by_cases hc : c = 1
    · subst c
      rw [end_arms111]
      exact (path_end_le_sharp 2).trans (by decide)
    · obtain ⟨s, rfl⟩ : ∃ s, c = s + 2 := ⟨c - 2, by omega⟩
      exact path_le_cherry s
  · by_cases h₂ : a = 2
    · subst a
      by_cases hc : c = 2
      · subst c
        exact path_le_Y122
      · obtain ⟨s, rfl⟩ : ∃ s, c = s + 3 := ⟨c - 3, by omega⟩
        exact path_le_Y12tail s
    · obtain ⟨b, rfl⟩ : ∃ b, a = b + 3 := ⟨a - 3, by omega⟩
      obtain ⟨d, rfl⟩ : ∃ d, c = d + 3 := ⟨c - 3, by omega⟩
      have he : 1 + (b + 3) + (d + 3) + 1 = b + d + 7 + 1 := by omega
      rw [he]
      exact path_le_long_shortArm b d hY

private lemma path_le_shortArms (a c : ℕ) (ha : 0 < a) (hc : 0 < c)
    (hY : (armsGraph (threeLengths 1 a c)).IsTree) :
    numEndomorphisms (pathGraph (1 + a + c + 1)) ≤
      numEndomorphisms (armsGraph (threeLengths 1 a c)) := by
  by_cases h : a ≤ c
  · exact path_le_shortArms_sorted a c ha h hY
  · let e := swapLongArms a c
    have he : numEndomorphisms (armsGraph (threeLengths 1 a c)) =
        numEndomorphisms (armsGraph (threeLengths 1 c a)) := Nat.card_congr (e.homCongr e)
    rw [he, show 1 + a + c + 1 = 1 + c + a + 1 by omega]
    exact path_le_shortArms_sorted c a hc (le_of_lt (lt_of_not_ge h)) (e.isTree_iff.mp hY)

/--
Resolved true: Csikvári and Lin proved that every tree `T_n` on `n` vertices satisfies `|End(P_n)| ≤
|End(T_n)| ≤ |End(S_n)|`. Source: Open Problem Garden, Extremal problem on the number of tree
endomorphism (node 37305; Zhicong Lin),
http://www.openproblemgarden.org/op/extremal_problem_on_the_number_of_tree_endomorphism; resolution:
P. Csikvári and Z. Lin, Graph homomorphisms between trees, Electron. J. Combin. 21(4) (2014), #P4.9,
doi:10.37236/4096; arXiv:1307.6721, Theorem 1.8: for all trees T_n on n vertices, |End(P_n)| ≤
|End(T_n)| ≤ |End(S_n)|, where End(G) is the set of homomorphisms from G to itself (Section 1),
https://doi.org/10.37236/4096.
-/
public theorem treeEndomorphismsExtremal_holds : treeEndomorphismsExtremal := by
  intro n T hT
  refine ⟨?_, end_le_star T hT⟩
  rcases path_le_or_short_starlike hT with hl | ⟨hmax, hb, r, hr, hshort, _⟩
  · exact hl
  · obtain ⟨a, c, ha, hc, hn, ⟨e⟩⟩ := shortStarlike_normal_form hT hmax hb hr hshort
    have he : numEndomorphisms T = numEndomorphisms (armsGraph (threeLengths 1 a c)) :=
      Nat.card_congr (e.homCongr e)
    rw [he, hn]
    exact path_le_shortArms a c ha hc (e.isTree_iff.mp hT)

end MathlibExt.GraphTheory.TreeEndomorphismsExtremalOpenGardenProblem37305Wanted

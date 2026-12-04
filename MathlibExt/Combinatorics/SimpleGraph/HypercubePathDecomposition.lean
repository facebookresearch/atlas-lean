/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Linarith.Frontend
public import MathlibExt.Combinatorics.SimpleGraph.HypercubeExtremal
public import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Simple-path edge partitions and the odd-dimensional hypercube

The proof is promoted from this repository's FormalizedPapers formalization of
*Edge Decompositions of Hypercubes by Paths* by Anick and Ramras (arXiv:1308.4949v1),
in `FormalizedPapers.Combinatorics.AnickRamras.HypercubePaths.Paths`.
The hypercube criterion combines Theorems 4 and 5, with the path and graph
divisibility conventions of Section 2. The cutoff `q < 2 ^ 32` comes from the
copied construction and ensures that the exponent of 2 in a positive admissible
path length is less than 32. Necessity holds for every odd dimension. Joshua Erde
proved the full criterion for all odd dimensions in *Decomposing the cube into
paths* (arXiv:1310.6776, Discrete Math. 336 (2014), 41–45).
-/

namespace SimpleGraph

-- Only propositions are public; private constructions need kernel reduction, not runtime code.
noncomputable section

open Function
open scoped BigOperators

private def cubeGraph (A : Type*) : SimpleGraph (A → ZMod 2) where
  Adj x y := ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  symm.symm := by
    rintro x y ⟨i, hi, h⟩
    exact ⟨i, Ne.symm hi, fun j hj => (h j hj).symm⟩
  loopless.irrefl := by
    rintro x ⟨i, hi, _⟩
    exact hi rfl

private abbrev binaryCube (q : ℕ) := cubeGraph (Fin q)

private def pathEdges {V I : Type*} {m : ℕ} (p : I → Fin (m + 1) → V) :
    I × Fin m → Sym2 V :=
  fun a => s(p a.1 a.2.castSucc, p a.1 a.2.succ)

private def IsEdgePartition {V I : Type*} (G : SimpleGraph V) (e : I → Sym2 V) : Prop :=
  Injective e ∧ Set.range e = G.edgeSet

private def PathPartition {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ (k : ℕ) (p : Fin k → Fin (m + 1) → V),
    (∀ i, Injective (p i)) ∧ IsEdgePartition G (pathEdges p)

private lemma sym_eq {V : Type*} {a b c d : V} : s(a, b) = s(c, d) ↔
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  exact Sym2.eq.trans Sym2.rel_iff

private lemma IsEdgePartition.mem {V : Type*} {I : Type*} {G : SimpleGraph V}
    {e : I → Sym2 V} (h : IsEdgePartition G e) (i : I) :
    e i ∈ G.edgeSet := by
  rw [← h.2]
  exact Set.mem_range_self i

private lemma IsEdgePartition.exists {V : Type*} {I : Type*} {G : SimpleGraph V}
    {e : I → Sym2 V} (h : IsEdgePartition G e)
    {a : Sym2 V} (ha : a ∈ G.edgeSet) : ∃ i, e i = a := by
  rwa [← h.2] at ha

private lemma IsEdgePartition.reindex {V : Type*} {I : Type*} {J : Type*} {G : SimpleGraph V}
    {e : I → Sym2 V} (h : IsEdgePartition G e)
    (f : J ≃ I) : IsEdgePartition G (e ∘ f) := by
  refine ⟨h.1.comp f.injective, ?_⟩
  rw [Set.range_comp, f.range_eq_univ, Set.image_univ, h.2]

private lemma IsEdgePartition.of_bijective {V : Type*} {I : Type*} {G : SimpleGraph V}
    {e : I → Sym2 V} (he : ∀ i, e i ∈ G.edgeSet)
    (hf : Bijective (fun i => (⟨e i, he i⟩ : G.edgeSet))) : IsEdgePartition G e := by
  refine ⟨fun i j hij => hf.1 (Subtype.ext hij), ?_⟩
  ext a
  constructor
  · rintro ⟨i, rfl⟩
    exact he i
  · intro ha
    obtain ⟨i, hi⟩ := hf.2 ⟨a, ha⟩
    exact ⟨i, congrArg Subtype.val hi⟩

private lemma IsEdgePartition.bijective {V : Type*} {I : Type*} {G : SimpleGraph V}
    {e : I → Sym2 V} (h : IsEdgePartition G e) :
    Bijective (fun i => (⟨e i, IsEdgePartition.mem h i⟩ : G.edgeSet)) := by
  refine ⟨fun i j hij => h.1 (congrArg Subtype.val hij), ?_⟩
  rintro ⟨a, ha⟩
  obtain ⟨i, hi⟩ := IsEdgePartition.exists h ha
  exact ⟨i, Subtype.ext hi⟩

private lemma pathPartition_of_family {V : Type*} {I : Type*} {G : SimpleGraph V}
    {m : ℕ} [Finite I] (p : I → Fin (m + 1) → V)
    (hp : ∀ i, Injective (p i)) (he : IsEdgePartition G (pathEdges p)) :
    PathPartition G m := by
  let : Fintype I := Fintype.ofFinite I
  let f := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, fun i => p (f i), fun i => hp (f i), ?_⟩
  exact IsEdgePartition.reindex he (Equiv.prodCongr f (Equiv.refl _))

private lemma pathEdges_injective {V : Type*} {m : ℕ} (p : Fin (m + 1) → V) (hp : Injective p) :
    Injective (fun j : Fin m => s(p j.castSucc, p j.succ)) := by
  intro i j h
  rcases sym_eq.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Fin.ext (congrArg (fun x : Fin (m + 1) => x.val) (hp h1))
  · have h1 := congrArg Fin.val (hp h1)
    have h2 := congrArg Fin.val (hp h2)
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega

private lemma pathPartition_one {V : Type*} {G : SimpleGraph V} [Finite V] : PathPartition G 1 := by
  let : Fintype V := Fintype.ofFinite V
  classical
  let p (e : G.edgeSet) : Fin 2 → V := ![e.1.out.1, e.1.out.2]
  have he (e : G.edgeSet) : s(e.1.out.1, e.1.out.2) = e.1 := Quot.out_eq _
  have hne (e : G.edgeSet) : e.1.out.1 ≠ e.1.out.2 := by
    have hmem := e.2
    rw [← he e] at hmem
    exact (G.mem_edgeSet.mp hmem).ne
  have hp (e : G.edgeSet) : Injective (p e) := by
    intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hne e h).elim
    · exact (hne e h.symm).elim
    · rfl
  apply pathPartition_of_family p hp
  refine ⟨?_, ?_⟩
  · rintro ⟨e, a⟩ ⟨f, b⟩ h
    have ha : a = 0 := Subsingleton.elim _ _
    have hb : b = 0 := Subsingleton.elim _ _
    subst a
    subst b
    have hef : e = f := by
      apply Subtype.ext
      simpa [pathEdges, p, he] using h
    exact congrArg (fun a => (a, (0 : Fin 1))) hef
  · ext e
    constructor
    · rintro ⟨⟨f, a⟩, rfl⟩
      have ha : a = 0 := Subsingleton.elim _ _
      subst a
      simp [pathEdges, p, he]
    · intro h
      refine ⟨(⟨e, h⟩, 0), ?_⟩
      simpa [pathEdges, p] using he ⟨e, h⟩

private lemma IsEdgePartition.map {V : Type*} {W : Type*} {I : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {e : I → Sym2 V} (h : IsEdgePartition G e)
    (f : G ≃g H) : IsEdgePartition H (Sym2.map f ∘ e) := by
  refine ⟨(Sym2.map.injective f.injective).comp h.1, ?_⟩
  rw [Set.range_comp, h.2]
  ext a
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact f.map_mem_edgeSet_iff.mpr hb
  · intro ha
    refine ⟨Sym2.map f.symm a, f.symm.map_mem_edgeSet_iff.mpr ha, ?_⟩
    rw [Sym2.map_map]
    have heq : (f : V → W) ∘ f.symm = id := funext f.apply_symm_apply
    rw [heq, Sym2.map_id]
    rfl

private lemma PathPartition.map {V : Type*} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {m : ℕ} (h : PathPartition G m) (f : G ≃g H) :
    PathPartition H m := by
  obtain ⟨k, p, hp, he⟩ := h
  refine ⟨k, fun i => f ∘ p i, fun i => f.injective.comp (hp i), ?_⟩
  exact he.map f

private lemma IsEdgePartition.eq {V : Type*} {I : Type*} {G : SimpleGraph V}
    {e f : I → Sym2 V} (h : IsEdgePartition G e)
    (hf : ∀ i, f i = e i) : IsEdgePartition G f := by
  have : f = e := funext hf
  rw [this]
  exact h

private def EdgeDecomposition {V : Type*} {W : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (f : Fin k → W → V), (∀ i, Injective (f i)) ∧
    IsEdgePartition G (fun a : Fin k × H.edgeSet => Sym2.map (f a.1) a.2.1)

private lemma EdgeDecomposition.paths {V : Type*} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {m : ℕ} (h : EdgeDecomposition H G)
    (hp : PathPartition H m) : PathPartition G m := by
  obtain ⟨k, f, hf, he⟩ := h
  obtain ⟨l, p, hp, hpe⟩ := hp
  let ep : (Fin l × Fin m) ≃ H.edgeSet :=
    Equiv.ofBijective (fun a => ⟨pathEdges p a, hpe.mem a⟩) hpe.bijective
  let e : ((Fin k × Fin l) × Fin m) ≃ (Fin k × H.edgeSet) :=
    (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) ep)
  apply pathPartition_of_family (fun a : Fin k × Fin l => f a.1 ∘ p a.2)
    (fun a => (hf a.1).comp (hp a.2))
  exact he.reindex e

private lemma IsEdgePartition.box {V : Type*} {W : Type*} {I : Type*} {J : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W}
    {e : I → Sym2 V} {f : J → Sym2 W}
    (h : IsEdgePartition G e) (k : IsEdgePartition H f) :
    IsEdgePartition (G □ H)
      (Sum.elim (fun a : I × W => Sym2.map (fun x => (x, a.2)) (e a.1))
        (fun a : V × J => Sym2.map (fun y => (a.1, y)) (f a.2))) := by
  let E := Sum.elim (fun a : I × W => Sym2.map (fun x => (x, a.2)) (e a.1))
        (fun a : V × J => Sym2.map (fun y => (a.1, y)) (f a.2))
  have left_mem (i : I) (w : W) : E (.inl (i, w)) ∈ (G □ H).edgeSet := by
    exact (G.boxProdLeft H w).toHom.map_mem_edgeSet (h.mem i)
  have right_mem (v : V) (j : J) : E (.inr (v, j)) ∈ (G □ H).edgeSet := by
    exact (G.boxProdRight H v).toHom.map_mem_edgeSet (k.mem j)
  have hleft (i : I) (w : W) : Sym2.map Prod.fst (E (.inl (i, w))) = e i := by
    simp [E, Sym2.map_map]
  have hright (v : V) (j : J) : Sym2.map Prod.snd (E (.inr (v, j))) = f j := by
    simp [E, Sym2.map_map]
  have lc (i : I) (w : W) : Sym2.map Prod.snd (E (.inl (i, w))) = s(w, w) := by
    dsimp [E]
    induction e i using Sym2.inductionOn with | hf a b => rfl
  have rc (v : V) (j : J) : Sym2.map Prod.fst (E (.inr (v, j))) = s(v, v) := by
    dsimp [E]
    induction f j using Sym2.inductionOn with | hf a b => rfl
  refine ⟨?_, ?_⟩
  · intro a b hab
    change E a = E b at hab
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have h1 := congrArg (Sym2.map Prod.fst) hab
        have h2 := congrArg (Sym2.map Prod.snd) hab
        rw [hleft, hleft] at h1
        rw [lc, lc] at h2
        have hi := h.1 h1
        have hw : a.2 = b.2 := (sym_eq.mp h2).elim And.left And.left
        exact congrArg Sum.inl (Prod.ext hi hw)
      | inr b =>
        have h1 := congrArg (Sym2.map Prod.fst) hab
        rw [hleft, rc] at h1
        have hh := h.mem a.1
        rw [h1, SimpleGraph.mem_edgeSet] at hh
        exact (G.irrefl hh).elim
    | inr a =>
      cases b with
      | inl b =>
        have h1 := congrArg (Sym2.map Prod.fst) hab
        rw [rc, hleft] at h1
        have hh := h.mem b.1
        rw [← h1, SimpleGraph.mem_edgeSet] at hh
        exact (G.irrefl hh).elim
      | inr b =>
        have h1 := congrArg (Sym2.map Prod.snd) hab
        have h2 := congrArg (Sym2.map Prod.fst) hab
        rw [hright, hright] at h1
        rw [rc, rc] at h2
        have hi := k.1 h1
        have hw : a.1 = b.1 := (sym_eq.mp h2).elim And.left And.left
        exact congrArg Sum.inr (Prod.ext hw hi)
  · ext a
    constructor
    · rintro ⟨i, rfl⟩
      cases i with
      | inl i => exact left_mem i.1 i.2
      | inr i => exact right_mem i.1 i.2
    · intro ha
      induction a using Sym2.inductionOn with
      | hf a b =>
        rcases (G □ H).mem_edgeSet.mp ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨i, hi⟩ := h.exists (G.mem_edgeSet.mpr h1)
          refine ⟨.inl (i, a.2), ?_⟩
          simp only [Sum.elim_inl]
          rw [hi]
          apply sym_eq.mpr
          exact Or.inl ⟨rfl, Prod.ext rfl h2⟩
        · obtain ⟨i, hi⟩ := k.exists (H.mem_edgeSet.mpr h1)
          refine ⟨.inr (a.1, i), ?_⟩
          simp only [Sum.elim_inr]
          rw [hi]
          apply sym_eq.mpr
          exact Or.inl ⟨rfl, Prod.ext h2 rfl⟩

private lemma PathPartition.box {V : Type*} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {m : ℕ} [Finite V] [Finite W]
    (h : PathPartition G m) (k : PathPartition H m) : PathPartition (G □ H) m := by
  let : Fintype V := Fintype.ofFinite V
  let : Fintype W := Fintype.ofFinite W
  obtain ⟨a, p, hp, he⟩ := h
  obtain ⟨b, r, hr, hf⟩ := k
  let P : (Fin a × W) ⊕ (V × Fin b) → Fin (m + 1) → V × W :=
    Sum.elim (fun a j => (p a.1 j, a.2)) (fun a j => (a.1, r a.2 j))
  apply pathPartition_of_family P
  · intro a
    cases a with
    | inl a => exact fun x y h => hp a.1 (congrArg Prod.fst h)
    | inr a => exact fun x y h => hr a.2 (congrArg Prod.snd h)
  · let e : (((Fin a × W) ⊕ (V × Fin b)) × Fin m) ≃
        (((Fin a × Fin m) × W) ⊕ (V × (Fin b × Fin m))) :=
      (Equiv.sumProdDistrib _ _ _).trans
        (Equiv.sumCongr
          ((Equiv.prodAssoc _ _ _).trans
            ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
              (Equiv.prodAssoc _ _ _).symm)) (Equiv.prodAssoc _ _ _))
    apply ((he.box hf).reindex e).eq
    rintro ⟨a, j⟩
    cases a <;> rfl

private lemma IsEdgePartition.card {V : Type*} {I : Type*} {G : SimpleGraph V} [Fintype I] [Fintype G.edgeSet]
    {e : I → Sym2 V} (h : IsEdgePartition G e) : Fintype.card I = Fintype.card G.edgeSet :=
  Fintype.card_congr (Equiv.ofBijective _ h.bijective)

private lemma IsEdgePartition.of_cover {V : Type*} {I : Type*} {J : Type*} {G : SimpleGraph V} [Fintype I] [Fintype J]
    {e : I → Sym2 V} (h : IsEdgePartition G e) (f : J → Sym2 V)
    (hm : ∀ j, f j ∈ G.edgeSet) (hc : ∀ i, ∃ j, f j = e i)
    (hn : Fintype.card J = Fintype.card I) : IsEdgePartition G f := by
  classical
  let : Fintype G.edgeSet := Fintype.ofBijective _ h.bijective
  apply IsEdgePartition.of_bijective hm
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_, hn.trans h.card⟩
  rintro ⟨a, ha⟩
  obtain ⟨i, rfl⟩ := h.exists ha
  obtain ⟨j, hj⟩ := hc i
  exact ⟨j, Subtype.ext hj⟩

private lemma IsEdgePartition.edge_adj {V : Type*} {I : Type*} {G : SimpleGraph V} {m : ℕ} {p : I → Fin (m + 1) → V}
    (h : IsEdgePartition G (pathEdges p)) (i : I) (j : Fin m) :
    G.Adj (p i j.castSucc) (p i j.succ) :=
  G.mem_edgeSet.mp (h.mem (i, j))

private def cubeIso {A B : Type*} (f : A ≃ B) : cubeGraph A ≃g cubeGraph B where
  toEquiv := Equiv.arrowCongr f (Equiv.refl _)
  map_rel_iff' := by
    intro x y
    constructor
    · rintro ⟨b, hb, h⟩
      refine ⟨f.symm b, hb, fun a ha => ?_⟩
      simpa using h (f a) (by intro hh; exact ha (by simpa using congrArg f.symm hh))
    · rintro ⟨a, ha, h⟩
      refine ⟨f a, by simpa using ha, fun b hb => ?_⟩
      exact h (f.symm b) (by intro hh; exact hb (by simpa using congrArg f hh))

private def cubeSumIso (A B : Type*) : cubeGraph (A ⊕ B) ≃g (cubeGraph A □ cubeGraph B) where
  toFun x := (fun a => x (.inl a), fun b => x (.inr b))
  invFun x := Sum.elim x.1 x.2
  left_inv x := by ext a; cases a <;> rfl
  right_inv x := rfl
  map_rel_iff' := by
    intro x y
    constructor
    · rintro (⟨⟨a, ha, hh⟩, heq⟩ | ⟨⟨b, hb, hh⟩, heq⟩)
      · refine ⟨.inl a, ha, ?_⟩
        intro j hj
        cases j with
        | inl j => exact hh j (by simpa using hj)
        | inr j => exact congrFun heq j
      · refine ⟨.inr b, hb, ?_⟩
        intro j hj
        cases j with
        | inl j => exact congrFun heq j
        | inr j => exact hh j (by simpa using hj)
    · rintro ⟨a, ha, hh⟩
      cases a with
      | inl a =>
        exact Or.inl ⟨⟨a, ha, fun j hj => hh (.inl j) (by simpa using hj)⟩,
          funext (fun j => hh (.inr j) (by simp))⟩
      | inr b =>
        exact Or.inr ⟨⟨b, ha, fun j hj => hh (.inr j) (by simpa using hj)⟩,
          funext (fun j => hh (.inl j) (by simp))⟩

private def binaryCubeAddIso (a b : ℕ) : binaryCube (a + b) ≃g (binaryCube a □ binaryCube b) :=
  (cubeSumIso (Fin a) (Fin b)).comp (cubeIso finSumFinEquiv.symm)

private lemma PathPartition.cube_add {a b m : ℕ} (h : PathPartition (binaryCube a) m)
    (k : PathPartition (binaryCube b) m) : PathPartition (binaryCube (a + b)) m :=
  (h.box k).map (binaryCubeAddIso a b).symm

private def bitFlip {A : Type*} [DecidableEq A] (i : A) (x : A → ZMod 2) : A → ZMod 2 :=
  Function.update x i (x i + 1)

private lemma bitFlip_apply {A : Type*} [DecidableEq A] (i j : A) (x : A → ZMod 2) :
    bitFlip i x j = if j = i then x j + 1 else x j := by
  by_cases h : j = i <;> simp [bitFlip, h]

private lemma bitFlip_adj {A : Type*} [DecidableEq A] (i : A) (x : A → ZMod 2) :
    (cubeGraph A).Adj x (bitFlip i x) := by
  refine ⟨i, ?_, ?_⟩
  · simp [bitFlip]
  · intro j hj
    simp [bitFlip_apply, hj]

private lemma bitFlip_twice {A : Type*} [DecidableEq A] (i : A) (x : A → ZMod 2) :
    bitFlip i (bitFlip i x) = x := by
  ext j
  by_cases hj : j = i
  · simp [bitFlip_apply, hj, add_assoc, CharTwo.add_self_eq_zero]
  · simp [bitFlip_apply, hj]

private lemma two_bits_ne (a b : ZMod 2) : a ≠ b ↔ b = a + 1 := by
  have ha : a = 0 ∨ a = 1 := by simpa using CharTwo.natCast_cases (ZMod 2) a.val
  have hb : b = 0 ∨ b = 1 := by simpa using CharTwo.natCast_cases (ZMod 2) b.val
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp [CharTwo.add_self_eq_zero]

private lemma cube_adj_iff_flip {A : Type*} [DecidableEq A] {x y : A → ZMod 2} :
    (cubeGraph A).Adj x y ↔ ∃ i, y = bitFlip i x := by
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨i, funext (fun j => ?_)⟩
    by_cases hj : j = i
    · subst j
      simpa [bitFlip] using (two_bits_ne _ _).mp hi
    · simpa [bitFlip_apply, hj] using (h j hj).symm
  · rintro ⟨i, rfl⟩
    exact bitFlip_adj i x

private def parity {A : Type*} [Fintype A] (x : A → ZMod 2) : ZMod 2 := ∑ i, x i

private lemma parity_add {A : Type*} [Fintype A] (x y : A → ZMod 2) :
    parity (x + y) = parity x + parity y := by simp [parity, Finset.sum_add_distrib]

private lemma parity_flip {A : Type*} [Fintype A] [DecidableEq A] (i : A) (x : A → ZMod 2) :
    parity (bitFlip i x) = parity x + 1 := by
  simp only [parity, bitFlip]
  rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [Finset.sdiff_singleton_eq_erase]
  abel

private def cubePrefix (q k : ℕ) : Fin q → ZMod 2 := fun j => if j.val < k then 1 else 0

private lemma prefix_zero (q : ℕ) : cubePrefix q 0 = 0 := by ext j; simp [cubePrefix]

private lemma prefix_injective {q : ℕ} : Injective (fun k : Fin (q + 1) => cubePrefix q k) := by
  intro a b h
  apply Fin.ext
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt | hlt
  · have ha : a.val < q := by omega
    have hh := congrFun h ⟨a.val, ha⟩
    simp [cubePrefix, hlt] at hh
  · have hb : b.val < q := by omega
    have hh := congrFun h ⟨b.val, hb⟩
    simp [cubePrefix, hlt] at hh

private lemma prefix_step {q : ℕ} (j : Fin q) : cubePrefix q (j.val + 1) = bitFlip j (cubePrefix q j.val) := by
  ext i
  rw [bitFlip_apply]
  by_cases h : i = j
  · subst i
    simp [cubePrefix]
  · have hn : i.val ≠ j.val := fun hn => h (Fin.ext hn)
    simp only [h, ite_false, cubePrefix]
    have heq : (i.val < j.val + 1) = (i.val < j.val) := propext (by omega)
    simp only [heq]

private lemma cube_edge_coordinate {A : Type*} [DecidableEq A] {x y : A → ZMod 2} {i j : A}
    (h : s(x, bitFlip i x) = s(y, bitFlip j y)) : i = j := by
  rcases sym_eq.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst y
    by_contra hij
    have hh := congrFun h2 i
    simp [bitFlip_apply, hij] at hh
  · by_contra hij
    have hh1 := congrFun h1 i
    have hh2 := congrFun h2 i
    simp only [bitFlip_apply, hij, ite_false, ite_true] at hh1 hh2
    rw [hh1] at hh2
    simp at hh2

private def translatedPrefix {q : ℕ} (z : Fin q → ZMod 2) (k : Fin (q + 1)) : Fin q → ZMod 2 :=
  cubePrefix q k.val + z

private lemma translatedPrefix_injective {q : ℕ} (z : Fin q → ZMod 2) :
    Injective (translatedPrefix z) := by
  intro a b h
  apply prefix_injective
  exact add_right_cancel h

private lemma bitFlip_add {A : Type*} [DecidableEq A] (i : A) (x z : A → ZMod 2) :
    bitFlip i (x + z) = bitFlip i x + z := by
  ext j
  by_cases h : j = i
  · simp [bitFlip_apply, h]
    ring
  · simp [bitFlip_apply, h]

private lemma translatedPrefix_step {q : ℕ} (z : Fin q → ZMod 2) (j : Fin q) :
    translatedPrefix z j.succ = bitFlip j (translatedPrefix z j.castSucc) := by
  simp only [translatedPrefix, Fin.val_succ, Fin.val_castSucc, prefix_step, bitFlip_add]

private lemma translatedPrefix_partition {q : ℕ} (b : ZMod 2) :
    IsEdgePartition (binaryCube q)
      (pathEdges (fun z : {z : Fin q → ZMod 2 // parity z = b} => translatedPrefix z.val)) := by
  classical
  let P := fun z : {z : Fin q → ZMod 2 // parity z = b} => translatedPrefix z.val
  have hm (z : {z : Fin q → ZMod 2 // parity z = b}) (j : Fin q) :
      pathEdges P (z, j) = s(P z j.castSucc, bitFlip j (P z j.castSucc)) := by
    simp only [pathEdges, P, translatedPrefix_step]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, i⟩ ⟨y, j⟩ h
    change pathEdges P (x, i) = pathEdges P (y, j) at h
    rw [hm, hm] at h
    have hij := cube_edge_coordinate h
    subst j
    have hxy : x = y := by
      apply Subtype.ext
      rcases sym_eq.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact add_left_cancel h1
      · have hp := congrArg parity h1
        rw [parity_flip] at hp
        change parity (cubePrefix q i.val + x.val) = parity (cubePrefix q i.val + y.val) + 1 at hp
        rw [parity_add, parity_add, x.prop, y.prop] at hp
        simp at hp
    exact congrArg (fun z => (z, i)) hxy
  · ext e
    constructor
    · rintro ⟨⟨z, j⟩, rfl⟩
      change pathEdges P (z, j) ∈ (binaryCube q).edgeSet
      rw [hm]
      exact (binaryCube q).mem_edgeSet.mpr (bitFlip_adj j _)
    · intro he
      induction e using Sym2.inductionOn with
      | hf x y =>
        obtain ⟨j, rfl⟩ := cube_adj_iff_flip.mp ((binaryCube q).mem_edgeSet.mp he)
        let z := x - cubePrefix q j.val
        have hx : cubePrefix q j.val + z = x := by dsimp [z]; abel
        by_cases hz : parity z = b
        · refine ⟨(⟨z, hz⟩, j), ?_⟩
          rw [hm]
          change s(cubePrefix q j.val + z, bitFlip j (cubePrefix q j.val + z)) = _
          rw [hx]
        · have hz' : parity (bitFlip j z) = b := by
            rw [parity_flip]
            exact ((two_bits_ne _ _).mp hz).symm
          refine ⟨(⟨bitFlip j z, hz'⟩, j), ?_⟩
          rw [hm]
          have hzsum : cubePrefix q j.val + bitFlip j z = bitFlip j x := by
            rw [add_comm, ← bitFlip_add, add_comm z, hx]
          change s(cubePrefix q j.val + bitFlip j z,
            bitFlip j (cubePrefix q j.val + bitFlip j z)) = _
          rw [hzsum, bitFlip_twice, Sym2.eq_swap]

private lemma cube_geodesic {q : ℕ} : PathPartition (binaryCube q) q := by
  classical
  exact pathPartition_of_family _ (fun _ => translatedPrefix_injective _) (translatedPrefix_partition 0)

private def cycleEdges {V : Type*} {I : Type*} {n : ℕ} (g : I → ZMod n ≃ V) (a : I × ZMod n) : Sym2 V :=
  s(g a.1 a.2, g a.1 (a.2 + 1))

private structure CycleSystem {V : Type*} (G : SimpleGraph V) (n : ℕ) (I : Type*) where
  g : I → ZMod n ≃ V
  partition : IsEdgePartition G (cycleEdges g)

private def cycleBlock {n m : ℕ} (i : Fin (n / m)) (j : Fin (m + 1)) : ZMod n :=
  ((m * i.val + j.val : ℕ) : ZMod n)

private lemma cycleBlock_injective {n m : ℕ} (h : m < n) (i : Fin (n / m)) :
    Injective (cycleBlock (m := m) i) := by
  intro j k he
  unfold cycleBlock at he
  simp only [Nat.cast_add, Nat.cast_mul, add_right_inj] at he
  have hj : j.val < n := lt_of_le_of_lt (Nat.le_of_lt_succ j.is_lt) h
  have hk : k.val < n := lt_of_le_of_lt (Nat.le_of_lt_succ k.is_lt) h
  have := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt hj, ZMod.val_natCast_of_lt hk] at this
  exact Fin.ext this

private def ZMod.toFinEquiv (n : ℕ) [NeZero n] : ZMod n ≃ Fin n where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun x := (x.val : ZMod n)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv x := Fin.ext (ZMod.val_natCast_of_lt x.is_lt)

private lemma CycleSystem.cut {V : Type*} {I : Type*} {G : SimpleGraph V}
    [Finite I] {n m : ℕ} [NeZero n] (C : CycleSystem G n I)
    (hm : m ∣ n) (hlt : m < n) : PathPartition G m := by
  have hm0 : 0 < m := by
    by_contra h
    have : m = 0 := by omega
    subst m
    exact NeZero.ne n (by simpa using hm)
  let P (i : I × Fin (n / m)) (j : Fin (m + 1)) := C.g i.1 (cycleBlock i.2 j)
  apply pathPartition_of_family P
    (fun i => (C.g i.1).injective.comp (cycleBlock_injective hlt i.2))
  let e : ((I × Fin (n / m)) × Fin m) ≃ (I × ZMod n) :=
    (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _)
      ((finProdFinEquiv.trans (finCongr (Nat.div_mul_cancel hm))).trans
        (ZMod.toFinEquiv n).symm))
  apply (C.partition.reindex e).eq
  rintro ⟨⟨i, a⟩, j⟩
  change s(C.g i ((m * a.val + j.val : ℕ) : ZMod n),
    C.g i ((m * a.val + (j.val + 1) : ℕ) : ZMod n)) =
    s(C.g i ((j.val + m * a.val : ℕ) : ZMod n),
      C.g i (((j.val + m * a.val : ℕ) : ZMod n) + 1))
  congr 2 <;> push_cast <;> ring

private def zPair (n : ℕ) [NeZero n] : ZMod n × ZMod n ≃ ZMod (n * n) :=
  ((Equiv.prodCongr (ZMod.toFinEquiv n) (ZMod.toFinEquiv n)).trans finProdFinEquiv).trans
    (ZMod.toFinEquiv (n * n)).symm

private lemma zPair_eq {n : ℕ} [NeZero n] (u v : ZMod n) :
    zPair n (u, v) = ((v.val + n * u.val : ℕ) : ZMod (n * n)) := rfl

private lemma zmod_one_val {n : ℕ} (hn : 1 < n) : (1 : ZMod n).val = 1 := by
  simpa only [Nat.cast_one] using (ZMod.val_natCast_of_lt hn)

private lemma zmod_last {n : ℕ} [NeZero n] (x : ZMod n) : x = -1 ↔ x.val + 1 = n := by
  have hp := NeZero.pos n
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [← (ZMod.val_injective (k + 1)).eq_iff, ZMod.val_neg_one]
  omega

private lemma zmod_succ_val {n : ℕ} [NeZero n] (hn : 1 < n) {x : ZMod n} (hx : x ≠ -1) :
    (x + 1).val = x.val + 1 := by
  rw [ZMod.val_add, zmod_one_val hn]
  apply Nat.mod_eq_of_lt
  have hh := x.val_lt
  have hh' := (zmod_last x).not.mp hx
  omega

private lemma zPair_step {n : ℕ} [NeZero n] (hn : 1 < n) (u v : ZMod n) :
    zPair n (u, v) + 1 =
      if v = -1 then zPair n (u + 1, 0) else zPair n (u, v + 1) := by
  by_cases hv : v = -1
  · simp only [hv, ite_true, zPair_eq, ZMod.val_zero, zero_add]
    by_cases hu : u = -1
    · subst u
      simp only [neg_add_cancel, ZMod.val_zero, mul_zero, Nat.cast_zero]
      have hlast := (zmod_last (-1 : ZMod n)).mp rfl
      have he : ((-1 : ZMod n).val + n * (-1 : ZMod n).val) + 1 = n * n := by
        nlinarith
      calc
        _ = (((-1 : ZMod n).val + n * (-1 : ZMod n).val + 1 : ℕ) : ZMod (n * n)) := by
          push_cast
          rfl
        _ = 0 := by rw [he, ZMod.natCast_self]
    · rw [zmod_succ_val hn hu]
      have hlast := (zmod_last (-1 : ZMod n)).mp rfl
      have he : ((-1 : ZMod n).val + n * u.val) + 1 = n * (u.val + 1) := by nlinarith
      calc
        _ = (((-1 : ZMod n).val + n * u.val + 1 : ℕ) : ZMod (n * n)) := by
          push_cast
          rfl
        _ = _ := congrArg (fun a : ℕ => (a : ZMod (n * n))) he
  · simp only [hv, ite_false, zPair_eq, zmod_succ_val hn hv]
    push_cast
    ring

private def diagonalEquiv {V : Type*} {n : ℕ} (g : ZMod n ≃ V) :
    (ZMod n × ZMod n) ≃ (V × V) where
  toFun a := (g (a.2 - a.1), g a.1)
  invFun a := (g.symm a.2, g.symm a.1 + g.symm a.2)
  left_inv a := by ext <;> simp
  right_inv a := by ext <;> simp

private def productCycles {V : Type*} {I : Type*} {n : ℕ} [NeZero n] (g : I → ZMod n ≃ V) :
    I × Bool → ZMod (n * n) ≃ (V × V) :=
  fun a => ((zPair n).symm.trans (diagonalEquiv (g a.1))).trans
    (if a.2 then Equiv.prodComm _ _ else Equiv.refl _)

private lemma productCycles_false {V : Type*} {I : Type*} {n : ℕ} [NeZero n] (g : I → ZMod n ≃ V)
    (i : I) (u v : ZMod n) : productCycles g (i, false) (zPair n (u, v)) =
      (g i (v - u), g i u) := by simp [productCycles, diagonalEquiv]

private lemma productCycles_true {V : Type*} {I : Type*} {n : ℕ} [NeZero n] (g : I → ZMod n ≃ V)
    (i : I) (u v : ZMod n) : productCycles g (i, true) (zPair n (u, v)) =
      (g i u, g i (v - u)) := by simp [productCycles, diagonalEquiv]

private lemma product_cycle_horizontal {V : Type*} {I : Type*} {n : ℕ} [NeZero n] (hn : 1 < n)
    (g : I → ZMod n ≃ V) (i : I) (u v : ZMod n) (hv : v ≠ -1) :
    cycleEdges (productCycles g) ((i, false), zPair n (u, v)) =
      Sym2.map (fun x => (x, g i u)) (cycleEdges g (i, v - u)) := by
  dsimp only [cycleEdges]
  rw [zPair_step hn, ite_eq_right hv, productCycles_false, productCycles_false]
  simp only [Sym2.map_mk]
  congr 3
  ring

private lemma product_cycle_vertical {V : Type*} {I : Type*} {n : ℕ} [NeZero n] (hn : 1 < n)
    (g : I → ZMod n ≃ V) (i : I) (u : ZMod n) :
    cycleEdges (productCycles g) ((i, false), zPair n (u, -1)) =
      Sym2.map (fun x => (g i (-1 - u), x)) (cycleEdges g (i, u)) := by
  dsimp only [cycleEdges]
  rw [zPair_step hn, ite_eq_left rfl, productCycles_false, productCycles_false]
  simp only [Sym2.map_mk]
  congr 3
  ring

private lemma product_cycle_swap {V : Type*} {I : Type*} {n : ℕ} [NeZero n] (g : I → ZMod n ≃ V) (i : I)
    (w : ZMod (n * n)) : cycleEdges (productCycles g) ((i, true), w) =
      Sym2.map Prod.swap (cycleEdges (productCycles g) ((i, false), w)) := by
  simp [cycleEdges, productCycles]

private def CycleSystem.product {V : Type*} {I : Type*} {G : SimpleGraph V} [Fintype I] [Fintype V] {n : ℕ} [NeZero n]
    (C : CycleSystem G n I) (hn : 1 < n) : CycleSystem (G □ G) (n * n) (I × Bool) where
  g := productCycles C.g
  partition := by
    classical
    let h := C.partition.box C.partition
    apply h.of_cover
    · rintro ⟨⟨i, b⟩, w⟩
      obtain ⟨⟨u, v⟩, rfl⟩ := (zPair n).surjective w
      have hf : cycleEdges (productCycles C.g) ((i, false), zPair n (u, v)) ∈
          (G □ G).edgeSet := by
        by_cases hv : v = -1
        · subst v
          rw [product_cycle_vertical hn]
          exact (G.boxProdRight G _).toHom.map_mem_edgeSet (C.partition.mem (i, u))
        · rw [product_cycle_horizontal hn _ _ _ _ hv]
          exact (G.boxProdLeft G _).toHom.map_mem_edgeSet (C.partition.mem (i, v - u))
      cases b
      · exact hf
      · rw [product_cycle_swap]
        exact (G.boxProdComm G).toHom.map_mem_edgeSet hf
    · intro a
      cases a with
      | inl a =>
        rcases a with ⟨⟨i, w⟩, x⟩
        let u := (C.g i).symm x
        by_cases hv : w + u = -1
        · refine ⟨((i, true), zPair n (w, -1)), ?_⟩
          rw [product_cycle_swap, product_cycle_vertical hn, Sym2.map_map]
          have he : -1 - w = u := by rw [← hv]; ring
          simp [he, u, cycleEdges]
        · refine ⟨((i, false), zPair n (u, w + u)), ?_⟩
          rw [product_cycle_horizontal hn _ _ _ _ hv]
          simp [u]
      | inr a =>
        rcases a with ⟨x, i, w⟩
        let u := (C.g i).symm x
        by_cases hv : w + u = -1
        · refine ⟨((i, false), zPair n (w, -1)), ?_⟩
          rw [product_cycle_vertical hn]
          have he : -1 - w = u := by rw [← hv]; ring
          simp [he, u]
        · refine ⟨((i, true), zPair n (u, w + u)), ?_⟩
          rw [product_cycle_swap, product_cycle_horizontal hn _ _ _ _ hv, Sym2.map_map]
          simp [u, cycleEdges]
    · by_cases hi : Nonempty I
      · obtain ⟨i⟩ := hi
        have hc : Fintype.card V = n := (Fintype.card_congr (C.g i)).symm.trans (ZMod.card n)
        simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, ZMod.card, hc]
        ring
      · have : IsEmpty I := not_nonempty_iff.mp hi
        simp

private def squareGraph : SimpleGraph (ZMod 4) where
  Adj x y := y = x + 1 ∨ x = y + 1
  symm.symm := fun _ _ h => h.symm
  loopless.irrefl := by
    intro x h
    have hn : (1 : ZMod 4) ≠ 0 := by decide
    rcases h with h | h <;> exact hn (by simpa using h.symm)

private def squareSystem : CycleSystem squareGraph 4 Unit where
  g _ := Equiv.refl _
  partition := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, x⟩ ⟨j, y⟩ h
      have hxy : x = y := by
        rcases sym_eq.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h1
        · change x = y + 1 at h1
          change x + 1 = y at h2
          have htwo : (2 : ZMod 4) = 0 := by linear_combination -h1 + h2
          exact (by decide : (2 : ZMod 4) ≠ 0) htwo |>.elim
      exact Prod.ext (Subsingleton.elim _ _) hxy
    · ext e
      induction e using Sym2.inductionOn with
      | hf x y =>
        constructor
        · rintro ⟨⟨i, w⟩, h⟩
          rcases sym_eq.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (h | h)
          · change y = x + 1 at h
            exact ⟨((), x), sym_eq.mpr (.inl ⟨rfl, h.symm⟩)⟩
          · change x = y + 1 at h
            exact ⟨((), y), sym_eq.mpr (.inr ⟨rfl, h.symm⟩)⟩

private def grayBaseFun : ZMod 4 → Fin 2 → ZMod 2 :=
  fun w => ![if w.val = 1 ∨ w.val = 2 then 1 else 0, if 2 ≤ w.val then 1 else 0]

private def grayBaseInv (x : Fin 2 → ZMod 2) : ZMod 4 :=
  if x 1 = 0 then (if x 0 = 0 then 0 else 1) else (if x 0 = 0 then 3 else 2)

private def squareCubeIso : squareGraph ≃g binaryCube 2 where
  toFun := grayBaseFun
  invFun := grayBaseInv
  left_inv := by
    intro w
    change Fin 4 at w
    fin_cases w <;> rfl
  right_inv := by
    have hh : ∀ (a b : ZMod 2), grayBaseFun (grayBaseInv ![a, b]) = ![a, b] := by decide
    intro x
    have hx : x = ![x 0, x 1] := by ext j; fin_cases j <;> rfl
    rw [hx]
    exact hh _ _
  map_rel_iff' := by
    have hh : ∀ x y : ZMod 4,
        (∃ i : Fin 2, grayBaseFun x i ≠ grayBaseFun y i ∧
          ∀ j : Fin 2, j ≠ i → grayBaseFun x j = grayBaseFun y j) ↔
        y = x + 1 ∨ x = y + 1 := by decide
    intro x y
    exact hh x y

@[reducible] private noncomputable def RCube : ℕ → Type
  | 0 => ZMod 4
  | r + 1 => RCube r × RCube r

@[reducible] private noncomputable def RIndex : ℕ → Type
  | 0 => Unit
  | r + 1 => RIndex r × Bool

@[reducible] private noncomputable def RSize : ℕ → ℕ
  | 0 => 4
  | r + 1 => RSize r * RSize r

@[reducible] private noncomputable def RDim : ℕ → ℕ
  | 0 => 2
  | r + 1 => RDim r + RDim r

local instance rCubeFinite (r : ℕ) : Fintype (RCube r) := by
  induction r with
  | zero => exact inferInstanceAs (Fintype (ZMod 4))
  | succ r ih => exact inferInstanceAs (Fintype (RCube r × RCube r))

local instance rIndexFinite (r : ℕ) : Fintype (RIndex r) := by
  induction r with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ r ih => exact inferInstanceAs (Fintype (RIndex r × Bool))

local instance rSizeNeZero (r : ℕ) : NeZero (RSize r) := by
  induction r with
  | zero => exact ⟨by norm_num [RSize]⟩
  | succ r ih => exact ⟨Nat.mul_ne_zero (NeZero.ne (RSize r)) (NeZero.ne (RSize r))⟩

private lemma rSize_large (r : ℕ) : 4 ≤ RSize r := by
  induction r with
  | zero => rfl
  | succ r ih => dsimp [RSize]; nlinarith

@[reducible] private noncomputable def RGraph : (r : ℕ) → SimpleGraph (RCube r)
  | 0 => squareGraph
  | r + 1 => RGraph r □ RGraph r

private noncomputable def rSystem : (r : ℕ) → CycleSystem (RGraph r) (RSize r) (RIndex r)
  | 0 => squareSystem
  | r + 1 => (rSystem r).product (by have := rSize_large r; omega)

private def graphProdIso {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : G₁ ≃g H₁) (f : G₂ ≃g H₂) :
    (G₁ □ G₂) ≃g (H₁ □ H₂) where
  toEquiv := Equiv.prodCongr e.toEquiv f.toEquiv
  map_rel_iff' := by
    intro a b
    change (H₁.Adj (e a.1) (e b.1) ∧ f a.2 = f b.2 ∨
      H₂.Adj (f a.2) (f b.2) ∧ e a.1 = e b.1) ↔ _
    simp [e.map_rel_iff, f.map_rel_iff]

private noncomputable def rCubeIso : (r : ℕ) → RGraph r ≃g binaryCube (RDim r)
  | 0 => squareCubeIso
  | r + 1 => (binaryCubeAddIso _ _).symm.comp (graphProdIso (rCubeIso r) (rCubeIso r))

private lemma rSize_formula (r : ℕ) : RSize r = 2 ^ RDim r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [RSize, RDim, ih, pow_add]

private lemma rIndex_card (r : ℕ) : Fintype.card (RIndex r) * 2 = RDim r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change Fintype.card (RIndex r × Bool) * 2 = RDim r + RDim r
    rw [Fintype.card_prod, Fintype.card_bool]
    omega

private lemma zPair_reduce {n d : ℕ} [NeZero n] (hd : d ∣ n) (u v : ZMod n) :
    ZMod.castHom (dvd_mul_of_dvd_left hd n) (ZMod d) (zPair n (u, v)) =
      ZMod.castHom hd (ZMod d) v := by
  rw [zPair_eq, map_natCast, Nat.cast_add, Nat.cast_mul,
    (ZMod.natCast_eq_zero_iff n d).mpr hd, zero_mul, add_zero]
  rw [ZMod.castHom_apply, ← ZMod.natCast_val]

private lemma product_label {V : Type*} {I : Type*} {n d : ℕ} [NeZero n] (g : I → ZMod n ≃ V)
    (label : V → ZMod d) (c : I → ZMod d) (hd : d ∣ n)
    (hl : ∀ i w, label (g i w) = c i * ZMod.castHom hd (ZMod d) w)
    (i : I × Bool) (w : ZMod (n * n)) :
    (label (productCycles g i w).1 + label (productCycles g i w).2) =
      c i.1 * ZMod.castHom (dvd_mul_of_dvd_left hd n) (ZMod d) w := by
  obtain ⟨⟨u, v⟩, rfl⟩ := (zPair n).surjective w
  rw [zPair_reduce hd]
  rcases i with ⟨i, b⟩
  cases b <;> simp only [productCycles_false, productCycles_true, hl, map_sub] <;> ring

private lemma four_dvd_rSize (r : ℕ) : 4 ∣ RSize r := by
  induction r with
  | zero => exact dvd_rfl
  | succ r ih => exact dvd_mul_of_dvd_left ih _

private noncomputable def labelFour : (r : ℕ) → RCube r → ZMod 4
  | 0 => id
  | r + 1 => fun x => labelFour r x.1 + labelFour r x.2

private lemma labelFour_cycle (r : ℕ) (i : RIndex r) (w : ZMod (RSize r)) :
    labelFour r ((rSystem r).g i w) = ZMod.castHom (four_dvd_rSize r) (ZMod 4) w := by
  induction r with
  | zero =>
    change w = ZMod.castHom (dvd_refl 4) (ZMod 4) w
    rw [ZMod.castHom_self]
    rfl
  | succ r ih =>
    change labelFour r (productCycles (rSystem r).g i w).1 +
      labelFour r (productCycles (rSystem r).g i w).2 = _
    simpa only [one_mul] using product_label (rSystem r).g (labelFour r) (fun _ => 1)
      (four_dvd_rSize r) (fun i w => by simpa using ih i w) i w

private def labelEightBase (x : RCube 1) : ZMod 8 :=
  ZMod.castHom (by decide : 8 ∣ 16) (ZMod 8)
    (((rSystem 1).g ((), false)).symm x)

private lemma labelEight_base_cycle (b : Bool) (w : ZMod 16) :
    labelEightBase ((rSystem 1).g ((), b) w) =
      (if b then 5 else 1) * ZMod.castHom (by decide : 8 ∣ 16) (ZMod 8) w := by
  obtain ⟨⟨u, v⟩, rfl⟩ := (zPair 4).surjective w
  cases b
  · change ZMod.castHom _ (ZMod 8)
      (((rSystem 1).g ((), false)).symm (((rSystem 1).g ((), false)) (zPair 4 (u, v)))) = _
    rw [Equiv.symm_apply_apply]
    simp only [Bool.false_eq_true, ite_false, one_mul]
  · have hh : ∀ u v : ZMod 4,
        labelEightBase ((rSystem 1).g ((), true) (zPair 4 (u, v))) =
          5 * ZMod.castHom (by decide : 8 ∣ 16) (ZMod 8) (zPair 4 (u, v)) := by decide
    exact hh u v

private lemma eight_dvd_rSize (r : ℕ) : 8 ∣ RSize (r + 1) := by
  induction r with
  | zero => decide
  | succ r ih => exact dvd_mul_of_dvd_left ih _

private noncomputable def firstBit : (r : ℕ) → RIndex (r + 1) → Bool
  | 0 => Prod.snd
  | r + 1 => fun i => firstBit r i.1

private noncomputable def labelEight : (r : ℕ) → RCube (r + 1) → ZMod 8
  | 0 => labelEightBase
  | r + 1 => fun x => labelEight r x.1 + labelEight r x.2

private lemma labelEight_cycle (r : ℕ) (i : RIndex (r + 1)) (w : ZMod (RSize (r + 1))) :
    labelEight r ((rSystem (r + 1)).g i w) =
      (if firstBit r i then 5 else 1) * ZMod.castHom (eight_dvd_rSize r) (ZMod 8) w := by
  induction r with
  | zero => exact labelEight_base_cycle i.2 w
  | succ r ih =>
    change labelEight r (productCycles (rSystem (r + 1)).g i w).1 +
      labelEight r (productCycles (rSystem (r + 1)).g i w).2 = _
    exact product_label (rSystem (r + 1)).g (labelEight r)
      (fun i => if firstBit r i then 5 else 1) (eight_dvd_rSize r) ih i w

private structure LegSystem {V : Type*} (G : SimpleGraph V) (k m : ℕ) where
  p : V → Fin (k + 1) → V
  origin : ∀ v, p v 0 = v
  simple : ∀ v, Injective (p v)
  count : ℕ
  rest : Fin count → Fin (m + 1) → V
  rest_simple : ∀ i, Injective (rest i)
  partition : IsEdgePartition G (Sum.elim (pathEdges p) (pathEdges rest))

private noncomputable def legSystemOfFamily {V : Type*} {J : Type*} {G : SimpleGraph V} {k m : ℕ} [Fintype J]
    (p : V → Fin (k + 1) → V) (hp0 : ∀ v, p v 0 = v) (hp : ∀ v, Injective (p v))
    (r : J → Fin (m + 1) → V) (hr : ∀ j, Injective (r j))
    (he : IsEdgePartition G (Sum.elim (pathEdges p) (pathEdges r))) : LegSystem G k m where
  p := p
  origin := hp0
  simple := hp
  count := Fintype.card J
  rest i := r ((Fintype.equivFin J).symm i)
  rest_simple i := hr _
  partition := by
    apply (he.reindex (Equiv.sumCongr (Equiv.refl _)
      (Equiv.prodCongr (Fintype.equivFin J).symm (Equiv.refl _)))).eq
    intro a
    cases a <;> rfl

private noncomputable def LegSystem.zero {V : Type*} {G : SimpleGraph V}
    {m : ℕ} (h : PathPartition G m) : LegSystem G 0 m := by
  let c := h.choose
  let r := h.choose_spec.choose
  have hr := h.choose_spec.choose_spec.1
  have he := h.choose_spec.choose_spec.2
  refine ⟨fun v _ => v, fun _ => rfl, fun _ => fun i j _ => Fin.ext (by omega),
    c, r, hr, ?_⟩
  let e : ((V × Fin 0) ⊕ (Fin c × Fin m)) ≃ (Fin c × Fin m) := Equiv.emptySum _ _
  apply (he.reindex e).eq
  intro a
  cases a with
  | inl a => exact Fin.elim0 a.2
  | inr a => rfl

private def LegSystem.map {V : Type*} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {k m : ℕ} (L : LegSystem G k m) (e : G ≃g H) : LegSystem H k m where
  p v j := e (L.p (e.symm v) j)
  origin v := by rw [L.origin, e.apply_symm_apply]
  simple v := e.injective.comp (L.simple _)
  count := L.count
  rest i j := e (L.rest i j)
  rest_simple i := e.injective.comp (L.rest_simple i)
  partition := by
    apply ((L.partition.map e).reindex (Equiv.sumCongr
      (Equiv.prodCongr e.symm.toEquiv (Equiv.refl _)) (Equiv.refl _))).eq
    intro a
    cases a <;> rfl

private def cycleMove {V : Type*} {n : ℕ} (g : ZMod n ≃ V) (b : Bool) : Equiv.Perm V where
  toFun x := g (g.symm x + if b then -1 else 1)
  invFun x := g (g.symm x - if b then -1 else 1)
  left_inv x := by simp
  right_inv x := by simp

private noncomputable def permChain {V : Type*} {k : ℕ} (s : Fin k → Equiv.Perm V) : ℕ → Equiv.Perm V
  | 0 => Equiv.refl V
  | n + 1 => if h : n < k then (permChain s n).trans (s ⟨n, h⟩) else permChain s n

private def cyclePath {V : Type*} {I : Type*} {G : SimpleGraph V}
    {n k : ℕ} (C : CycleSystem G n I) (s : Fin k → I) (b : Fin k → Bool)
    (v : V) (j : Fin (k + 1)) : V :=
  permChain (fun i => cycleMove (C.g (s i)) (b i)) j.val v

private lemma cyclePath_zero {V : Type*} {I : Type*} {G : SimpleGraph V}
    {n k : ℕ} (C : CycleSystem G n I) (s : Fin k → I) (b : Fin k → Bool)
    (v : V) : cyclePath C s b v 0 = v := rfl

private lemma cyclePath_step {V : Type*} {I : Type*} {G : SimpleGraph V}
    {n k : ℕ} (C : CycleSystem G n I) (s : Fin k → I) (b : Fin k → Bool)
    (v : V) (j : Fin k) : cyclePath C s b v j.succ =
      cycleMove (C.g (s j)) (b j) (cyclePath C s b v j.castSucc) := by
  simp [cyclePath, permChain, j.is_lt]

private def cyclePosition {V : Type*} {I : Type*} {G : SimpleGraph V} {n k : ℕ} (C : CycleSystem G n I) (s : Fin k → I)
    (b : Fin k → Bool) (j : Fin k) : V ≃ ZMod n :=
  (((permChain (fun i => cycleMove (C.g (s i)) (b i)) j.val).trans
    (C.g (s j)).symm).trans
      { toFun := fun w => w + if b j then -1 else 0
        invFun := fun w => w - if b j then -1 else 0
        left_inv := fun w => add_sub_cancel_right w _
        right_inv := fun w => sub_add_cancel w _ })

private lemma cyclePath_edge {V : Type*} {I : Type*} {G : SimpleGraph V}
    {n k : ℕ} (C : CycleSystem G n I) (s : Fin k → I) (b : Fin k → Bool)
    (v : V) (j : Fin k) :
    pathEdges (cyclePath C s b) (v, j) = cycleEdges C.g (s j, cyclePosition C s b j v) := by
  dsimp only [pathEdges]
  rw [cyclePath_step]
  cases h : b j <;> simp [cyclePosition, cycleMove, cycleEdges, cyclePath, h, Sym2.eq_swap]

private lemma cyclePath_edges_injective {V : Type*} {I : Type*} {G : SimpleGraph V}
    {n k : ℕ} (C : CycleSystem G n I) (s : Fin k → I)
    (hs : Injective s) (b : Fin k → Bool) : Injective (pathEdges (cyclePath C s b)) := by
  rintro ⟨v, i⟩ ⟨w, j⟩ h
  rw [cyclePath_edge, cyclePath_edge] at h
  have hh := C.partition.1 h
  have hij := hs (congrArg Prod.fst hh)
  subst j
  exact Prod.ext ((cyclePosition C s b i).injective (congrArg Prod.snd hh)) rfl

private lemma cyclePath_label {V : Type*} {I : Type*} {G : SimpleGraph V}
    {n k d : ℕ} (C : CycleSystem G n I) (s : Fin k → I) (b : Fin k → Bool)
    (l : V → ZMod d) (c : I → ZMod d) (hd : d ∣ n)
    (hc : ∀ i w, l (C.g i w) = c i * ZMod.castHom hd (ZMod d) w)
    (f : Fin (k + 1) → ZMod d) (hf0 : f 0 = 0)
    (hf : ∀ j : Fin k, f j.succ = f j.castSucc + if b j then -c (s j) else c (s j)) :
    ∀ v j, l (cyclePath C s b v j) = l v + f j := by
  intro v j
  induction j using Fin.induction with
  | zero => rw [cyclePath_zero, hf0, add_zero]
  | succ j ih =>
    rw [cyclePath_step]
    change l (C.g (s j) ((C.g (s j)).symm (cyclePath C s b v j.castSucc) +
      if b j then -1 else 1)) = _
    rw [hc, map_add, mul_add]
    have hh := hc (s j) ((C.g (s j)).symm (cyclePath C s b v j.castSucc))
    rw [Equiv.apply_symm_apply, ih] at hh
    rw [← hh, hf]
    cases h : b j <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      map_neg, map_one, mul_one, mul_neg] <;> ring

private lemma path_simple_of_labels {V : Type*} {k d : ℕ} (p : V → Fin (k + 1) → V)
    (he : Injective (pathEdges p)) (l : V → ZMod d) (f : Fin (k + 1) → ZMod d)
    (hl : ∀ v j, l (p v j) = l v + f j)
    (hf : ∀ i j, f i = f j → i = j ∨ i.val + 2 = j.val ∨ j.val + 2 = i.val) :
    ∀ v, Injective (p v) := by
  have htwo (v : V) (i j : Fin (k + 1)) (hij : i.val + 2 = j.val) : p v i ≠ p v j := by
    intro h
    let a : Fin k := ⟨i.val, by omega⟩
    let b : Fin k := ⟨i.val + 1, by omega⟩
    have ha : a.castSucc = i := Fin.ext rfl
    have hb : b.succ = j := Fin.ext (by dsimp [b]; omega)
    have hab : a.succ = b.castSucc := Fin.ext rfl
    have hh : pathEdges p (v, a) = pathEdges p (v, b) := by
      dsimp only [pathEdges]
      rw [ha, hb, hab, h, Sym2.eq_swap]
    have hh' := congrArg (fun z : V × Fin k => z.2.val) (he hh)
    dsimp [a, b] at hh'
    omega
  intro v i j h
  have h' := congrArg l h
  rw [hl, hl] at h'
  rcases hf i j (add_left_cancel h') with hij | hij | hij
  · exact hij
  · exact (htwo v i j hij h).elim
  · exact (htwo v j i hij h.symm).elim

private noncomputable def CycleSystem.legs {V : Type*} {I : Type*} {G : SimpleGraph V}
    [Fintype I] {n k m : ℕ} [NeZero n]
    (C : CycleSystem G n I) (s : Fin k → I) (hs : Injective s) (b : Fin k → Bool)
    (hp : ∀ v, Injective (cyclePath C s b v)) (hm : m ∣ n) (hlt : m < n) :
    LegSystem G k m := by
  classical
  let J := {i : I // i ∉ Set.range s}
  let P : J × Fin (n / m) → Fin (m + 1) → V :=
    fun a j => C.g a.1.val (cycleBlock a.2 j)
  have hpn : ∀ a, Injective (P a) :=
    fun a => (C.g a.1.val).injective.comp (cycleBlock_injective hlt a.2)
  let ce : (Fin (n / m) × Fin m) ≃ ZMod n :=
    (finProdFinEquiv.trans (finCongr (Nat.div_mul_cancel hm))).trans (ZMod.toFinEquiv n).symm
  have he (a : J) (i : Fin (n / m)) (j : Fin m) :
      pathEdges P ((a, i), j) = cycleEdges C.g (a.val, ce (i, j)) := by
    change s(C.g a.val ((m * i.val + j.val : ℕ) : ZMod n),
      C.g a.val ((m * i.val + (j.val + 1) : ℕ) : ZMod n)) =
      s(C.g a.val ((j.val + m * i.val : ℕ) : ZMod n),
        C.g a.val (((j.val + m * i.val : ℕ) : ZMod n) + 1))
    congr 2 <;> push_cast <;> ring
  let F : (V × Fin k) ⊕ ((J × Fin (n / m)) × Fin m) → I × ZMod n :=
    Sum.elim (fun a => (s a.2, cyclePosition C s b a.2 a.1))
      (fun a => (a.1.1.val, ce (a.1.2, a.2)))
  have hF : Bijective F := by
    constructor
    · intro a a' hab
      cases a with
      | inl a =>
        cases a' with
        | inl a' =>
          have hj := hs (congrArg Prod.fst hab)
          rcases a with ⟨v, i⟩
          rcases a' with ⟨w, j⟩
          change i = j at hj
          subst j
          have hv := (cyclePosition C s b i).injective (congrArg Prod.snd hab)
          exact congrArg Sum.inl (Prod.ext hv rfl)
        | inr a' => exact (a'.1.1.prop ⟨a.2, congrArg Prod.fst hab⟩).elim
      | inr a =>
        cases a' with
        | inl a' => exact (a.1.1.prop ⟨a'.2, (congrArg Prod.fst hab).symm⟩).elim
        | inr a' =>
          have hi : a.1.1 = a'.1.1 := Subtype.ext (congrArg Prod.fst hab)
          have hj := ce.injective (congrArg Prod.snd hab)
          have hfirst : a.1.2 = a'.1.2 := congrArg (fun x : Fin (n / m) × Fin m => x.1) hj
          have hsecond : a.2 = a'.2 := congrArg (fun x : Fin (n / m) × Fin m => x.2) hj
          exact congrArg Sum.inr (Prod.ext (Prod.ext hi hfirst) hsecond)
    · rintro ⟨i, w⟩
      by_cases hi : i ∈ Set.range s
      · obtain ⟨j, rfl⟩ := hi
        exact ⟨.inl ((cyclePosition C s b j).symm w, j),
          Prod.ext rfl ((cyclePosition C s b j).apply_symm_apply w)⟩
      · obtain ⟨⟨j, l⟩, h⟩ := ce.surjective w
        exact ⟨.inr ((⟨i, hi⟩, j), l), Prod.ext rfl h⟩
  apply legSystemOfFamily (cyclePath C s b) (cyclePath_zero C s b) hp P hpn
  apply (C.partition.reindex (Equiv.ofBijective F hF)).eq
  intro a
  cases a with
  | inl a => exact cyclePath_edge C s b a.1 a.2
  | inr a => exact he a.1.1 a.1.2 a.2

private def fourItinerary : Fin 8 → ZMod 4 := ![0, 1, 0, 1, 2, 3, 2, 3]

private def fourReverse : Fin 7 → Bool := ![false, true, false, false, false, true, false]

private lemma fourItinerary_step : ∀ j : Fin 7,
    fourItinerary j.succ = fourItinerary j.castSucc + if fourReverse j then -1 else 1 := by
  decide

private lemma fourItinerary_repeat : ∀ i j : Fin 8, fourItinerary i = fourItinerary j →
    i = j ∨ i.val + 2 = j.val ∨ j.val + 2 = i.val := by decide

private noncomputable def fourLegs (r k m : ℕ) (hk : k ≤ 7)
    (hi : k ≤ Fintype.card (RIndex r)) (hm : m ∣ RSize r) (hl : m < RSize r) :
    LegSystem (binaryCube (RDim r)) k m := by
  let s : Fin k → RIndex r := fun j => (Fintype.equivFin (RIndex r)).symm (j.castLE hi)
  have hs : Injective s := (Fintype.equivFin (RIndex r)).symm.injective.comp (Fin.castLE_injective hi)
  let b : Fin k → Bool := fun j => fourReverse (j.castLE hk)
  let f : Fin (k + 1) → ZMod 4 := fun j => fourItinerary (j.castLE (by omega))
  have hf0 : f 0 = 0 := rfl
  have hf : ∀ j : Fin k, f j.succ = f j.castSucc + if b j then -(1 : ZMod 4) else 1 :=
    fun j => fourItinerary_step (j.castLE hk)
  have hlab := cyclePath_label (rSystem r) s b (labelFour r) (fun _ => 1)
    (four_dvd_rSize r) (fun i w => by simpa only [one_mul] using labelFour_cycle r i w) f hf0 hf
  have hp := path_simple_of_labels (cyclePath (rSystem r) s b)
    (cyclePath_edges_injective (rSystem r) s hs b) (labelFour r) f hlab
    (fun i j h => by
      rcases fourItinerary_repeat (i.castLE (by omega)) (j.castLE (by omega)) h with hh | hh | hh
      · exact Or.inl (Fin.ext (congrArg (fun a : Fin 8 => a.val) hh))
      · exact Or.inr (Or.inl hh)
      · exact Or.inr (Or.inr hh))
  exact ((rSystem r).legs s hs b hp hm hl).map (rCubeIso r)

private def eightItinerary : Fin 16 → ZMod 8 := ![0, 1, 0, 1, 2, 7, 2, 7, 4, 5, 4, 5, 6, 3, 6, 3]

private def eightReverse (j : Fin 15) : Bool := decide (j.val % 4 = 1)

private def eightSelection (j : Fin 15) : RIndex 4 :=
  (((((), decide (4 ≤ j.val % 8)), decide (8 ≤ j.val)),
    decide (2 ≤ j.val % 4)), decide (j.val % 2 = 1))

private lemma eightSelection_injective : Injective eightSelection := by decide

private lemma eightItinerary_step : ∀ j : Fin 15,
    eightItinerary j.succ = eightItinerary j.castSucc +
      if eightReverse j then -(if firstBit 3 (eightSelection j) then 5 else 1)
      else (if firstBit 3 (eightSelection j) then 5 else 1) := by decide

private lemma eightItinerary_repeat : ∀ i j : Fin 16, eightItinerary i = eightItinerary j →
    i = j ∨ i.val + 2 = j.val ∨ j.val + 2 = i.val := by decide

private noncomputable def eightLegs (k m : ℕ) (hk : k ≤ 15)
    (hm : m ∣ RSize 4) (hl : m < RSize 4) : LegSystem (binaryCube 32) k m := by
  let s : Fin k → RIndex 4 := fun j => eightSelection (j.castLE hk)
  have hs : Injective s := eightSelection_injective.comp (Fin.castLE_injective hk)
  let b : Fin k → Bool := fun j => eightReverse (j.castLE hk)
  let f : Fin (k + 1) → ZMod 8 := fun j => eightItinerary (j.castLE (by omega))
  have hlab := cyclePath_label (rSystem 4) s b (labelEight 3)
    (fun i => if firstBit 3 i then 5 else 1) (eight_dvd_rSize 3) (labelEight_cycle 3) f
    (by rfl) (fun j => eightItinerary_step (j.castLE hk))
  have hp := path_simple_of_labels (cyclePath (rSystem 4) s b)
    (cyclePath_edges_injective (rSystem 4) s hs b) (labelEight 3) f hlab
    (fun i j h => by
      rcases eightItinerary_repeat (i.castLE (by omega)) (j.castLE (by omega)) h with hh | hh | hh
      · exact Or.inl (Fin.ext (congrArg (fun a : Fin 16 => a.val) hh))
      · exact Or.inr (Or.inl hh)
      · exact Or.inr (Or.inr hh))
  exact ((rSystem 4).legs s hs b hp hm hl).map (rCubeIso 4)

private def fullCubeLeg {q : ℕ} (v : (Fin q → ZMod 2) × (Fin q → ZMod 2))
    (j : Fin (q + 1)) : (Fin q → ZMod 2) × (Fin q → ZMod 2) :=
  if parity v.1 + parity v.2 = 0 then (translatedPrefix v.1 j, v.2)
    else (v.1, translatedPrefix v.2 j)

private lemma fullCubeLeg_origin {q : ℕ} (v : (Fin q → ZMod 2) × (Fin q → ZMod 2)) :
    fullCubeLeg v 0 = v := by
  dsimp [fullCubeLeg, translatedPrefix]
  rw [prefix_zero]
  simp

private lemma fullCubeLeg_simple {q : ℕ} (v : (Fin q → ZMod 2) × (Fin q → ZMod 2)) :
    Injective (fullCubeLeg v) := by
  intro i j h
  by_cases hv : parity v.1 + parity v.2 = 0
  · simp only [fullCubeLeg, hv, ite_true] at h
    exact translatedPrefix_injective _ (congrArg Prod.fst h)
  · simp only [fullCubeLeg, hv, ite_false] at h
    exact translatedPrefix_injective _ (congrArg Prod.snd h)

private lemma fullCubeLeg_edges {q : ℕ} :
    IsEdgePartition (binaryCube q □ binaryCube q) (pathEdges (@fullCubeLeg q)) := by
  classical
  let G := binaryCube q
  have left (v : (Fin q → ZMod 2) × (Fin q → ZMod 2)) (j : Fin q)
      (hv : parity v.1 + parity v.2 = 0) :
      pathEdges fullCubeLeg (v, j) = Sym2.map (fun x => (x, v.2))
        s(translatedPrefix v.1 j.castSucc, translatedPrefix v.1 j.succ) := by
    simp [pathEdges, fullCubeLeg, hv]
  have right (v : (Fin q → ZMod 2) × (Fin q → ZMod 2)) (j : Fin q)
      (hv : parity v.1 + parity v.2 ≠ 0) :
      pathEdges fullCubeLeg (v, j) = Sym2.map (fun x => (v.1, x))
        s(translatedPrefix v.2 j.castSucc, translatedPrefix v.2 j.succ) := by
    simp [pathEdges, fullCubeLeg, hv]
  have padj (v : Fin q → ZMod 2) (j : Fin q) :
      G.Adj (translatedPrefix v j.castSucc) (translatedPrefix v j.succ) := by
    rw [translatedPrefix_step]
    exact bitFlip_adj _ _
  have inj (v w : Fin q → ZMod 2) (i j : Fin q) (hp : parity v = parity w)
      (he : s(translatedPrefix v i.castSucc, translatedPrefix v i.succ) =
        s(translatedPrefix w j.castSucc, translatedPrefix w j.succ)) : v = w ∧ i = j := by
    have hh := (translatedPrefix_partition (parity w)).1
      (show pathEdges (fun z : {z // parity z = parity w} => translatedPrefix z.val) (⟨v, hp⟩, i) =
        pathEdges (fun z : {z // parity z = parity w} => translatedPrefix z.val) (⟨w, rfl⟩, j) from he)
    exact ⟨congrArg (fun a => a.1.val) hh, congrArg Prod.snd hh⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨v, i⟩ ⟨w, j⟩ he
    by_cases hv : parity v.1 + parity v.2 = 0 <;>
      by_cases hw : parity w.1 + parity w.2 = 0
    · rw [left _ _ hv, left _ _ hw] at he
      have he1 := congrArg (Sym2.map Prod.fst) he
      have he2 := congrArg (Sym2.map Prod.snd) he
      simp only [Sym2.map_mk] at he1 he2
      have h2 : v.2 = w.2 := (sym_eq.mp he2).elim And.left And.left
      have hp : parity v.1 = parity w.1 := by rw [h2] at hv; linear_combination hv - hw
      obtain ⟨h1, hij⟩ := inj _ _ _ _ hp he1
      exact Prod.ext (Prod.ext h1 h2) hij
    · rw [left _ _ hv, right _ _ hw] at he
      have hh := congrArg (Sym2.map Prod.fst) he
      simp only [Sym2.map_mk] at hh
      have hm := G.mem_edgeSet.mpr (padj v.1 i)
      rw [hh, SimpleGraph.mem_edgeSet] at hm
      exact (G.irrefl hm).elim
    · rw [right _ _ hv, left _ _ hw] at he
      have hh := congrArg (Sym2.map Prod.snd) he
      simp only [Sym2.map_mk] at hh
      have hm := G.mem_edgeSet.mpr (padj v.2 i)
      rw [hh, SimpleGraph.mem_edgeSet] at hm
      exact (G.irrefl hm).elim
    · rw [right _ _ hv, right _ _ hw] at he
      have he1 := congrArg (Sym2.map Prod.fst) he
      have he2 := congrArg (Sym2.map Prod.snd) he
      simp only [Sym2.map_mk] at he1 he2
      have h1 : v.1 = w.1 := (sym_eq.mp he1).elim And.left And.left
      have hv' : parity v.1 + parity v.2 = 1 := ((two_bits_ne 0 _).mp (Ne.symm hv))
      have hw' : parity w.1 + parity w.2 = 1 := ((two_bits_ne 0 _).mp (Ne.symm hw))
      have hp : parity v.2 = parity w.2 := by rw [h1] at hv'; linear_combination hv' - hw'
      obtain ⟨h2, hij⟩ := inj _ _ _ _ hp he2
      exact Prod.ext (Prod.ext h1 h2) hij
  · ext e
    constructor
    · rintro ⟨⟨v, j⟩, rfl⟩
      by_cases hv : parity v.1 + parity v.2 = 0
      · rw [left _ _ hv]
        exact (G.boxProdLeft G v.2).toHom.map_mem_edgeSet (G.mem_edgeSet.mpr (padj v.1 j))
      · rw [right _ _ hv]
        exact (G.boxProdRight G v.1).toHom.map_mem_edgeSet (G.mem_edgeSet.mpr (padj v.2 j))
    · intro he
      induction e using Sym2.inductionOn with
      | hf x y =>
        rcases (G □ G).mem_edgeSet.mp he with ⟨ha, heq⟩ | ⟨ha, heq⟩
        · obtain ⟨⟨z, j⟩, hz⟩ := (translatedPrefix_partition (-parity x.2)).exists (G.mem_edgeSet.mpr ha)
          refine ⟨((z.val, x.2), j), ?_⟩
          rw [left _ _ (by simp [z.prop, CharTwo.add_self_eq_zero])]
          change Sym2.map (fun v => (v, x.2))
            s(translatedPrefix z.val j.castSucc, translatedPrefix z.val j.succ) = _
          rw [show s(translatedPrefix z.val j.castSucc, translatedPrefix z.val j.succ) = _ from hz]
          exact sym_eq.mpr (.inl ⟨rfl, Prod.ext rfl heq⟩)
        · obtain ⟨⟨z, j⟩, hz⟩ := (translatedPrefix_partition (1 - parity x.1)).exists (G.mem_edgeSet.mpr ha)
          refine ⟨((x.1, z.val), j), ?_⟩
          rw [right _ _ (by simp [z.prop])]
          change Sym2.map (fun v => (x.1, v))
            s(translatedPrefix z.val j.castSucc, translatedPrefix z.val j.succ) = _
          rw [show s(translatedPrefix z.val j.castSucc, translatedPrefix z.val j.succ) = _ from hz]
          exact sym_eq.mpr (.inl ⟨rfl, Prod.ext heq rfl⟩)

private def fullLegs (q m : ℕ) : LegSystem (binaryCube (q + q)) q m := by
  apply LegSystem.map (e := (binaryCubeAddIso q q).symm)
  refine ⟨fullCubeLeg, fullCubeLeg_origin, fullCubeLeg_simple, 0,
    (fun i => Fin.elim0 i), (fun i => Fin.elim0 i), ?_⟩
  apply (fullCubeLeg_edges.reindex
    (Equiv.sumEmpty (((Fin q → ZMod 2) × (Fin q → ZMod 2)) × Fin q) (Fin 0 × Fin m))).eq
  intro a
  cases a with
  | inl a => rfl
  | inr a => exact Fin.elim0 a.1

private def sharpGraph {V : Type*} (c : ℕ) (G : SimpleGraph V) : SimpleGraph (Fin (c + 1) × V) where
  Adj x y :=
    (x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val) ∧ x.2 = y.2 ∨
      x.1 = y.1 ∧ (x.1.val = 0 ∨ x.1.val = c) ∧ G.Adj x.2 y.2
  symm.symm := by
    intro x y h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h1 ▸ h2, h3.symm⟩
  loopless.irrefl := by
    intro x h
    rcases h with ⟨h1, _⟩ | ⟨_, _, h2⟩
    · omega
    · exact G.irrefl h2

private def sharpEnd (c : ℕ) (b : Bool) : Fin (c + 1) := if b then Fin.last c else 0

private def sharpEdges {V : Type*}
    (c : ℕ) (G : SimpleGraph V) : (V × Fin c) ⊕ (Bool × G.edgeSet) → Sym2 (Fin (c + 1) × V) :=
  Sum.elim (fun a => s((a.2.castSucc, a.1), (a.2.succ, a.1)))
    (fun a => Sym2.map (fun v => (sharpEnd c a.1, v)) a.2.val)

private lemma sharpEnd_injective {c : ℕ} (hc : 0 < c) : Injective (sharpEnd c) := by
  intro a b h
  cases a <;> cases b <;> try rfl
  all_goals have hh := congrArg Fin.val h; simp [sharpEnd] at hh; omega

private lemma sharpEdges_partition {V : Type*} {c : ℕ} (hc : 0 < c) (G : SimpleGraph V) :
    IsEdgePartition (sharpGraph c G) (sharpEdges c G) := by
  have ht (a : Bool × G.edgeSet) : sharpEdges c G (.inr a) ∈ (sharpGraph c G).edgeSet := by
    rcases a with ⟨b, e, he⟩
    induction e using Sym2.inductionOn with
    | hf x y =>
      apply (sharpGraph c G).mem_edgeSet.mpr
      refine Or.inr ⟨rfl, ?_, G.mem_edgeSet.mp he⟩
      cases b <;> simp [sharpEnd]
  refine ⟨?_, ?_⟩
  · intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        rcases sym_eq.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hi := congrArg (fun x : Fin (c + 1) × V => x.1.val) h1
          have hv := congrArg Prod.snd h1
          exact congrArg Sum.inl (Prod.ext hv (Fin.ext hi))
        · have hi := congrArg (fun x : Fin (c + 1) × V => x.1.val) h1
          have hj := congrArg (fun x : Fin (c + 1) × V => x.1.val) h2
          dsimp [sharpEdges] at hi hj
          omega
      | inr b =>
        have hh := congrArg (Sym2.map Prod.fst) h
        dsimp only [sharpEdges, Sum.elim_inl, Sum.elim_inr] at hh
        rw [Sym2.map_map] at hh
        change s(a.2.castSucc, a.2.succ) =
          Sym2.map (fun _ => sharpEnd c b.1) b.2.val at hh
        have he : Sym2.map (fun _ : V => sharpEnd c b.1) b.2.val = s(sharpEnd c b.1, sharpEnd c b.1) := by
          induction b.2.val using Sym2.inductionOn with | hf x y => rfl
        rw [he] at hh
        have hij : a.2.castSucc = a.2.succ := by
          rcases sym_eq.mp hh with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h1.trans h2.symm
        have := congrArg Fin.val hij
        simp only [Fin.val_castSucc, Fin.val_succ] at this
        omega
    | inr a =>
      cases b with
      | inl b =>
        have hh := congrArg (Sym2.map Prod.snd) h
        dsimp only [sharpEdges, Sum.elim_inl, Sum.elim_inr] at hh
        rw [Sym2.map_map] at hh
        change Sym2.map id a.2.val = s(b.1, b.1) at hh
        rw [Sym2.map_id] at hh
        change a.2.val = s(b.1, b.1) at hh
        have hm := a.2.prop
        rw [hh, SimpleGraph.mem_edgeSet] at hm
        exact (G.irrefl hm).elim
      | inr b =>
        have he := congrArg (Sym2.map Prod.snd) h
        dsimp only [sharpEdges, Sum.elim_inl, Sum.elim_inr] at he
        rw [Sym2.map_map, Sym2.map_map] at he
        change Sym2.map id a.2.val = Sym2.map id b.2.val at he
        rw [Sym2.map_id] at he
        have hab : a.2 = b.2 := Subtype.ext he
        have hf := congrArg (Sym2.map Prod.fst) h
        have hm (x : Bool × G.edgeSet) :
            Sym2.map Prod.fst (sharpEdges c G (.inr x)) = s(sharpEnd c x.1, sharpEnd c x.1) := by
          dsimp [sharpEdges]
          induction x.2.val using Sym2.inductionOn with | hf u v => rfl
        rw [hm, hm] at hf
        have hb := sharpEnd_injective hc ((sym_eq.mp hf).elim And.left And.left)
        exact congrArg Sum.inr (Prod.ext hb hab)
  · ext e
    constructor
    · rintro ⟨a, rfl⟩
      cases a with
      | inl a => exact Or.inl ⟨Or.inl rfl, rfl⟩
      | inr a => exact ht a
    · intro he
      induction e using Sym2.inductionOn with
      | hf x y =>
        rcases (sharpGraph c G).mem_edgeSet.mp he with ⟨h, heq⟩ | ⟨hi, he, ha⟩
        · rcases h with h | h
          · let j : Fin c := ⟨x.1.val, by have := y.1.is_lt; omega⟩
            refine ⟨.inl (x.2, j), sym_eq.mpr (Or.inl ?_)⟩
            exact ⟨Prod.ext (Fin.ext rfl) rfl, Prod.ext (Fin.ext h) heq⟩
          · let j : Fin c := ⟨y.1.val, by have := x.1.is_lt; omega⟩
            refine ⟨.inl (y.2, j), sym_eq.mpr (Or.inr ?_)⟩
            exact ⟨Prod.ext (Fin.ext rfl) rfl, Prod.ext (Fin.ext h) heq.symm⟩
        · obtain ⟨b, hb⟩ : ∃ b, sharpEnd c b = x.1 := by
            rcases he with he | he
            · exact ⟨false, Fin.ext he.symm⟩
            · exact ⟨true, Fin.ext he.symm⟩
          refine ⟨.inr (b, ⟨s(x.2, y.2), G.mem_edgeSet.mpr ha⟩), ?_⟩
          exact sym_eq.mpr (Or.inl ⟨Prod.ext hb rfl, Prod.ext (hb.trans hi) rfl⟩)

private def joinedPath {V : Type*} {G : SimpleGraph V} {k l m : ℕ} (L : LegSystem G k m) (R : LegSystem G l m) (c : ℕ)
    (v : V) (j : Fin (k + c + l + 1)) : Fin (c + 1) × V :=
  if h1 : j.val ≤ k then (0, L.p v ⟨k - j.val, by omega⟩)
  else if h2 : j.val ≤ k + c then (⟨j.val - k, by omega⟩, v)
  else (Fin.last c, R.p v ⟨j.val - (k + c), by omega⟩)

private lemma joinedPath_left {V : Type*} {G : SimpleGraph V} {k l m : ℕ} (L : LegSystem G k m) (R : LegSystem G l m)
    (c : ℕ) (v : V) (j : Fin (k + 1)) :
    joinedPath L R c v ⟨k - j.val, by omega⟩ = (0, L.p v j) := by
  simp only [joinedPath, dite_eq_left (show k - j.val ≤ k by omega)]
  congr 2
  apply Fin.ext
  simp
  omega

private lemma joinedPath_middle {V : Type*} {G : SimpleGraph V} {k l m : ℕ} (L : LegSystem G k m) (R : LegSystem G l m)
    (c : ℕ) (v : V) (j : Fin (c + 1)) :
    joinedPath L R c v ⟨k + j.val, by omega⟩ = (j, v) := by
  by_cases hj : j.val = 0
  · have he : j = 0 := Fin.ext hj
    subst j
    simp [joinedPath, L.origin]
  · have h1 : ¬k + j.val ≤ k := by omega
    have h2 : k + j.val ≤ k + c := by omega
    simp only [joinedPath, h1, h2, dite_false, dite_true]
    congr 1
    exact Fin.ext (by simp)

private lemma joinedPath_right {V : Type*} {G : SimpleGraph V} {k l m : ℕ} (L : LegSystem G k m) (R : LegSystem G l m)
    (c : ℕ) (hc : 0 < c) (v : V) (j : Fin (l + 1)) :
    joinedPath L R c v ⟨k + c + j.val, by omega⟩ = (Fin.last c, R.p v j) := by
  by_cases hj : j.val = 0
  · have he : j = 0 := Fin.ext hj
    subst j
    simp only [Fin.val_zero, add_zero, R.origin]
    exact joinedPath_middle L R c v (Fin.last c)
  · have h1 : ¬k + c + j.val ≤ k := by omega
    have h2 : ¬k + c + j.val ≤ k + c := by omega
    simp only [joinedPath, h1, h2, dite_false]
    congr 2
    exact Fin.ext (by dsimp; omega)

private lemma joinedPath_simple {V : Type*} {G : SimpleGraph V} {k l m : ℕ} (L : LegSystem G k m) (R : LegSystem G l m)
    (c : ℕ) (hc : 0 < c) (v : V) : Injective (joinedPath L R c v) := by
  intro i j h
  apply Fin.ext
  have hf := congrArg (fun x : Fin (c + 1) × V => x.1.val) h
  have hs := congrArg Prod.snd h
  by_cases hi : i.val ≤ k <;> by_cases hj : j.val ≤ k
  · simp only [joinedPath, hi, hj, dite_true] at hs
    have hh := congrArg Fin.val (L.simple v hs)
    dsimp at hh
    omega
  · by_cases hj' : j.val ≤ k + c
    · simp only [joinedPath, hi, hj, hj', dite_true, dite_false, Fin.val_zero] at hf
      omega
    · simp only [joinedPath, hi, hj, hj', dite_true, dite_false, Fin.val_zero, Fin.val_last] at hf
      omega
  · by_cases hi' : i.val ≤ k + c
    · simp only [joinedPath, hi, hj, hi', dite_true, dite_false, Fin.val_zero] at hf
      omega
    · simp only [joinedPath, hi, hj, hi', dite_true, dite_false, Fin.val_zero, Fin.val_last] at hf
      omega
  · by_cases hi' : i.val ≤ k + c <;> by_cases hj' : j.val ≤ k + c
    · simp only [joinedPath, hi, hj, hi', hj', dite_true, dite_false] at hf
      omega
    · simp only [joinedPath, hi, hj, hi', hj', dite_false] at hs
      have hh := congrArg Fin.val (R.simple v ((R.origin v).trans hs))
      dsimp at hh
      omega
    · simp only [joinedPath, hi, hj, hi', hj', dite_false] at hs
      have hh := congrArg Fin.val (R.simple v (hs.trans (R.origin v).symm))
      dsimp at hh
      omega
    · simp only [joinedPath, hi, hj, hi', hj', dite_false] at hs
      have hh := congrArg Fin.val (R.simple v hs)
      dsimp at hh
      omega

private lemma joinedPath_left_edge {V : Type*} {G : SimpleGraph V}
    {k l m : ℕ} (L : LegSystem G k m) (R : LegSystem G l m)
    (c : ℕ) (v : V) (j : Fin k) :
    pathEdges (joinedPath L R c) (v, ⟨k - (j.val + 1), by omega⟩) =
      Sym2.map (fun x => ((0 : Fin (c + 1)), x)) (pathEdges L.p (v, j)) := by
  dsimp only [pathEdges]
  apply sym_eq.mpr
  refine Or.inr ⟨joinedPath_left L R c v j.succ, ?_⟩
  have he : k - (j.val + 1) + 1 = k - j.val := by omega
  convert joinedPath_left L R c v j.castSucc using 2
  exact Fin.ext he

private lemma joinedPath_middle_edge {V : Type*} {G : SimpleGraph V}
    {k l m : ℕ} (L : LegSystem G k m) (R : LegSystem G l m)
    (c : ℕ) (v : V) (j : Fin c) :
    pathEdges (joinedPath L R c) (v, ⟨k + j.val, by omega⟩) =
      s((j.castSucc, v), (j.succ, v)) := by
  apply sym_eq.mpr
  refine Or.inl ⟨joinedPath_middle L R c v j.castSucc, ?_⟩
  convert joinedPath_middle L R c v j.succ using 2
  apply Fin.ext
  simp
  omega

private lemma joinedPath_right_edge {V : Type*} {G : SimpleGraph V}
    {k l m : ℕ} (L : LegSystem G k m) (R : LegSystem G l m)
    (c : ℕ) (hc : 0 < c) (v : V) (j : Fin l) :
    pathEdges (joinedPath L R c) (v, ⟨k + c + j.val, by omega⟩) =
      Sym2.map (fun x => (Fin.last c, x)) (pathEdges R.p (v, j)) := by
  apply sym_eq.mpr
  refine Or.inl ⟨joinedPath_right L R c hc v j.castSucc, ?_⟩
  convert joinedPath_right L R c hc v j.succ using 2
  apply Fin.ext
  simp
  omega

private lemma LegSystem.join {V : Type*} {G : SimpleGraph V}
    [Finite V] {k l m : ℕ} (L : LegSystem G k m) (R : LegSystem G l m)
    (c : ℕ) (hc : 0 < c) (hm : k + c + l = m) : PathPartition (sharpGraph c G) m := by
  let : Fintype V := Fintype.ofFinite V
  classical
  subst m
  let p : V ⊕ (Fin L.count ⊕ Fin R.count) → Fin (k + c + l + 1) → Fin (c + 1) × V :=
    Sum.elim (joinedPath L R c) (Sum.elim (fun i j => (0, L.rest i j))
      (fun i j => (Fin.last c, R.rest i j)))
  apply pathPartition_of_family p
  · intro i
    cases i with
    | inl v => exact joinedPath_simple L R c hc v
    | inr i =>
      cases i with
      | inl i => exact fun a b h => L.rest_simple i (congrArg Prod.snd h)
      | inr i => exact fun a b h => R.rest_simple i (congrArg Prod.snd h)
  · let S := sharpEdges_partition hc G
    apply S.of_cover
    · rintro ⟨i, j⟩
      cases i with
      | inl v =>
        by_cases hj : j.val < k
        · let a : Fin k := ⟨k - (j.val + 1), by omega⟩
          have heq : j = (⟨k - (a.val + 1), by omega⟩ : Fin (k + c + l)) := Fin.ext (by dsimp [a]; omega)
          change pathEdges (joinedPath L R c) (v, j) ∈ _
          rw [heq, joinedPath_left_edge]
          have hh := L.partition.mem (.inl (v, a))
          exact Or.inr ⟨rfl, Or.inl rfl, G.mem_edgeSet.mp hh⟩
        · by_cases hj' : j.val < k + c
          · let a : Fin c := ⟨j.val - k, by omega⟩
            have heq : j = (⟨k + a.val, by omega⟩ : Fin (k + c + l)) := Fin.ext (by dsimp [a]; omega)
            change pathEdges (joinedPath L R c) (v, j) ∈ _
            rw [heq, joinedPath_middle_edge]
            exact Or.inl ⟨Or.inl rfl, rfl⟩
          · let a : Fin l := ⟨j.val - (k + c), by omega⟩
            have heq : j = (⟨k + c + a.val, by omega⟩ : Fin (k + c + l)) := Fin.ext (by dsimp [a]; omega)
            change pathEdges (joinedPath L R c) (v, j) ∈ _
            rw [heq, joinedPath_right_edge _ _ _ hc]
            have hh := R.partition.mem (.inl (v, a))
            exact Or.inr ⟨rfl, Or.inr rfl, G.mem_edgeSet.mp hh⟩
      | inr i =>
        cases i with
        | inl i => exact Or.inr ⟨rfl, Or.inl rfl, G.mem_edgeSet.mp (L.partition.mem (.inr (i, j)))⟩
        | inr i => exact Or.inr ⟨rfl, Or.inr rfl, G.mem_edgeSet.mp (R.partition.mem (.inr (i, j)))⟩
    · intro a
      cases a with
      | inl a =>
        exact ⟨(.inl a.1, ⟨k + a.2.val, by omega⟩), joinedPath_middle_edge L R c a.1 a.2⟩
      | inr a =>
        rcases a with ⟨b, e, he⟩
        cases b
        · obtain ⟨i, hi⟩ := L.partition.exists he
          cases i with
          | inl i =>
            refine ⟨(.inl i.1, ⟨k - (i.2.val + 1), by omega⟩), ?_⟩
            change pathEdges (joinedPath L R c) (i.1, ⟨k - (i.2.val + 1), _⟩) =
              Sym2.map (fun x => ((0 : Fin (c + 1)), x)) e
            rw [joinedPath_left_edge, show pathEdges L.p i = e from hi]
          | inr i => exact ⟨(.inr (.inl i.1), i.2), congrArg (Sym2.map (fun x => (0, x))) hi⟩
        · obtain ⟨i, hi⟩ := R.partition.exists he
          cases i with
          | inl i =>
            refine ⟨(.inl i.1, ⟨k + c + i.2.val, by omega⟩), ?_⟩
            change pathEdges (joinedPath L R c) (i.1, ⟨k + c + i.2.val, _⟩) =
              Sym2.map (fun x => (Fin.last c, x)) e
            rw [joinedPath_right_edge _ _ _ hc, show pathEdges R.p i = e from hi]
          | inr i => exact ⟨(.inr (.inr i.1), i.2), congrArg (Sym2.map (fun x => (Fin.last c, x))) hi⟩
    · have hL := L.partition.card
      have hR := R.partition.card
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hL hR ⊢
      nlinarith

private lemma EdgeDecomposition.of_family {V : Type*} {W : Type*} {I : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Finite I] (f : I → W → V) (hf : ∀ i, Injective (f i))
    (he : IsEdgePartition G (fun a : I × H.edgeSet => Sym2.map (f a.1) a.2.val)) :
    EdgeDecomposition H G := by
  let : Fintype I := Fintype.ofFinite I
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, fun i => f (e i), fun i => hf _, ?_⟩
  exact he.reindex (Equiv.prodCongr e (Equiv.refl _))

private lemma sharp_embed {V : Type*} {W : Type*} {I : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Finite I] {c : ℕ} (hc : 0 < c) (p : I → Fin (c + 1) → V)
    (hp : ∀ i, Injective (p i)) (he : IsEdgePartition G (pathEdges p))
    (ht : Bijective (fun a : I × Bool => p a.1 (sharpEnd c a.2))) :
    EdgeDecomposition (sharpGraph c H) (G □ H) := by
  let T : (I × Bool) ≃ V := Equiv.ofBijective _ ht
  let idpart : IsEdgePartition H (fun e : H.edgeSet => e.val) := ⟨Subtype.val_injective, by ext e; simp⟩
  let E : (I × ((W × Fin c) ⊕ (Bool × H.edgeSet))) ≃
      (((I × Fin c) × W) ⊕ (V × H.edgeSet)) :=
    (Equiv.prodSumDistrib _ _ _).trans (Equiv.sumCongr
      ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
      ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr T (Equiv.refl _))))
  let F (i : I) (v : Fin (c + 1) × W) : V × W := (p i v.1, v.2)
  have hF : ∀ i, Injective (F i) := fun i x y h =>
    Prod.ext (hp i (congrArg (fun a : V × W => a.1) h)) (congrArg (fun a : V × W => a.2) h)
  let S : ((W × Fin c) ⊕ (Bool × H.edgeSet)) ≃ (sharpGraph c H).edgeSet :=
    Equiv.ofBijective _ (sharpEdges_partition hc H).bijective
  have hraw : IsEdgePartition (G □ H)
      (fun a : I × ((W × Fin c) ⊕ (Bool × H.edgeSet)) =>
        Sym2.map (F a.1) (sharpEdges c H a.2)) := by
    apply ((he.box idpart).reindex E).eq
    rintro ⟨i, a⟩
    cases a with
    | inl a => rfl
    | inr a =>
      change Sym2.map (F i) (Sym2.map (fun v => (sharpEnd c a.1, v)) a.2.val) = _
      rw [Sym2.map_map]
      rfl
  apply EdgeDecomposition.of_family F hF
  apply (hraw.reindex (Equiv.prodCongr (Equiv.refl _) S.symm)).eq
  rintro ⟨i, e⟩
  dsimp only [Function.comp_apply, Equiv.prodCongr_apply, Equiv.refl_apply]
  have hh : sharpEdges c H (S.symm e) = e.val := congrArg Subtype.val (S.apply_symm_apply e)
  change Sym2.map (F i) e.val = Sym2.map (F i) (sharpEdges c H (S.symm e))
  rw [hh]

private lemma prefix_last (c : ℕ) : cubePrefix c c = (fun _ => 1) := by
  ext i
  simp [cubePrefix, i.is_lt]

private lemma translated_end_parity {c : ℕ} (hc : Odd c)
    (z : {z : Fin c → ZMod 2 // parity z = 0}) (b : Bool) :
    parity (translatedPrefix z.val (sharpEnd c b)) = if b then 1 else 0 := by
  have hc' : (c : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.mpr hc
  cases b
  · simpa [translatedPrefix, sharpEnd, prefix_zero] using z.prop
  · change parity (cubePrefix c c + z.val) = 1
    rw [parity_add, z.prop, add_zero, prefix_last]
    simpa [parity] using hc'

private lemma translated_ends_bijective {c : ℕ} (hc : Odd c) :
    Bijective (fun a : {z : Fin c → ZMod 2 // parity z = 0} × Bool =>
      translatedPrefix a.1.val (sharpEnd c a.2)) := by
  constructor
  · rintro ⟨z, b⟩ ⟨z', b'⟩ he
    have hpar := congrArg parity he
    rw [translated_end_parity hc, translated_end_parity hc] at hpar
    have hb : b = b' := by cases b <;> cases b' <;> simp_all
    subst b'
    exact Prod.ext (Subtype.ext (add_left_cancel he)) rfl
  · intro x
    by_cases hx : parity x = 0
    · exact ⟨(⟨x, hx⟩, false), by simp [translatedPrefix, sharpEnd, prefix_zero]⟩
    · have hp : parity x = 1 := by simpa using (two_bits_ne 0 (parity x)).mp (Ne.symm hx)
      let z := x - cubePrefix c c
      have hz : parity z = 0 := by
        have hc' : (c : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.mpr hc
        change (∑ i, (x i - cubePrefix c c i)) = 0
        rw [Finset.sum_sub_distrib, prefix_last]
        change parity x - (∑ _ : Fin c, (1 : ZMod 2)) = 0
        simp [hp, hc']
      exact ⟨(⟨z, hz⟩, true), by dsimp [translatedPrefix, sharpEnd, z]; abel⟩

private lemma sharp_cube_decomposition {c q : ℕ} (hc : Odd c) :
    EdgeDecomposition (sharpGraph c (binaryCube q)) (binaryCube c □ binaryCube q) := by
  classical
  have hc0 : 0 < c := hc.pos
  exact sharp_embed hc0 (fun z : {z : Fin c → ZMod 2 // parity z = 0} => translatedPrefix z.val)
    (fun z => translatedPrefix_injective z.val)
    (translatedPrefix_partition 0) (translated_ends_bijective hc)

private lemma sharp_cube_paths {c q m : ℕ} (hc : Odd c) (h : PathPartition (sharpGraph c (binaryCube q)) m) :
    PathPartition (binaryCube (c + q)) m :=
  ((sharp_cube_decomposition hc).paths h).map (binaryCubeAddIso c q).symm

private lemma cube_zero_paths (m : ℕ) : PathPartition (binaryCube 0) m := by
  refine ⟨0, fun i => i.elim0, fun i => i.elim0, ?_, ?_⟩
  · rintro ⟨i, j⟩
    exact i.elim0
  · ext e
    induction e using Sym2.inductionOn with
    | hf x y =>
      constructor
      · rintro ⟨⟨i, j⟩, _⟩
        exact i.elim0
      · rintro ⟨i, _⟩
        exact i.elim0

private lemma cube_multiple_paths {a m : ℕ} (h : PathPartition (binaryCube a) m) (k : ℕ) :
    PathPartition (binaryCube (a * k)) m := by
  induction k with
  | zero => simpa using cube_zero_paths m
  | succ k ih => simpa [Nat.mul_succ] using ih.cube_add h

private lemma powers_two_odd_paths (t q : ℕ) (ht : t < 32) (hqodd : Odd q) (hq : 2 ^ t ≤ q) :
    PathPartition (binaryCube q) (2 ^ t) := by
  have core (r t : ℕ) (hr : 0 < r) (htR : t < RDim r) (hbase : RDim r ≤ 2 ^ t)
      (hleg : ∀ k, Odd k → k < RDim r / 2 → Nonempty (LegSystem (binaryCube (RDim r)) k (2 ^ t))) :
      ∀ q, Odd q → 2 ^ t ≤ q → PathPartition (binaryCube q) (2 ^ t) := by
    let a := RDim r
    have hpow : ∀ r, RDim r = 2 ^ (r + 1) := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih => simp [RDim, ih, pow_succ]; omega
    have ha4 : 4 ∣ a := by
      change 2 ^ 2 ∣ RDim r
      rw [hpow]
      exact Nat.pow_dvd_pow 2 (by omega)
    have haEven : Even a := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) ha4)
    have hhalf : Even (a / 2) := by
      obtain ⟨d, hd⟩ := ha4
      exact ⟨d, by omega⟩
    have ha2 : a / 2 + a / 2 = a := by
      have h := rIndex_card r
      change Fintype.card (RIndex r) * 2 = a at h
      omega
    have ha0 : 0 < a := by
      dsimp [a]
      rw [hpow]
      exact Nat.pow_pos (by decide)
    have ham : a ∣ 2 ^ t := by
      have he := hpow r
      change RDim r ∣ 2 ^ t
      rw [he]
      apply Nat.pow_dvd_pow
      exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (by simpa [a, he] using hbase)
    have hcycle : PathPartition (binaryCube a) (2 ^ t) := by
      apply ((rSystem r).cut (m := 2 ^ t) ?_ ?_).map (rCubeIso r)
      · rw [rSize_formula]
        exact Nat.pow_dvd_pow 2 htR.le
      · rw [rSize_formula]
        exact Nat.pow_lt_pow_right (by omega) htR
    have hodd (s : ℕ) (hs : Odd s) (hs0 : s < a) :
        PathPartition (binaryCube (2 ^ t + s)) (2 ^ t) := by
      let c := 2 ^ t + s - a
      have hc0 : 0 < c := by have := hs.pos; dsimp [c]; omega
      have hcodd : Odd c := by
        have hmEven : Even (2 ^ t) := even_iff_two_dvd.mpr (dvd_trans haEven.two_dvd ham)
        exact Nat.Odd.sub_even (by omega) (hmEven.add_odd hs) haEven
      have hsne : s ≠ a / 2 := by
        intro hh
        exact (Nat.not_even_iff_odd.mpr hs) (hh ▸ hhalf)
      by_cases hsmall : s < a / 2
      · let l := a / 2 - s
        have hl : Odd l := Nat.Even.sub_odd hsmall.le hhalf hs
        obtain ⟨R⟩ := hleg l hl (by dsimp [l]; have := hs.pos; omega)
        have L : LegSystem (binaryCube a) (a / 2) (2 ^ t) := by
          have hL := fullLegs (a / 2) (2 ^ t)
          rw [ha2] at hL
          exact hL
        have hp := sharp_cube_paths hcodd (L.join R c hc0 (by dsimp [c, l]; omega))
        have heq : c + a = 2 ^ t + s := by dsimp [c]; change a ≤ 2 ^ t at hbase; omega
        rw [heq] at hp
        exact hp
      · let l := a - s
        have hl : Odd l := Nat.Even.sub_odd hs0.le haEven hs
        obtain ⟨R⟩ := hleg l hl (by dsimp [l]; omega)
        let L := LegSystem.zero hcycle
        have hp := sharp_cube_paths hcodd (L.join R c hc0 (by dsimp [c, l]; omega))
        have heq : c + a = 2 ^ t + s := by dsimp [c]; change a ≤ 2 ^ t at hbase; omega
        rw [heq] at hp
        exact hp
    intro q hqodd hq
    let s := q % a
    have hslt : s < a := Nat.mod_lt q ha0
    by_cases heven : Even s
    · have hqeven : Even q := by
        have hmul : Even (a * (q / a)) := haEven.mul_right _
        have he := heven.add hmul
        simpa [s, Nat.mod_add_div] using he
      exact ((Nat.not_even_iff_odd.mpr hqodd) hqeven).elim
    · have hsodd : Odd s := Nat.not_even_iff_odd.mp heven
      have hsub : 2 ^ t + s ≤ q := by
        obtain ⟨b, hb⟩ := ham
        have hqeq := Nat.mod_add_div q a
        change s + a * (q / a) = q at hqeq
        have hdiv : b ≤ q / a := by
          by_contra h
          have hmul := Nat.mul_le_mul_left a (show q / a + 1 ≤ b by omega)
          rw [Nat.mul_succ] at hmul
          omega
        have hmul := Nat.mul_le_mul_left a hdiv
        omega
      have hrem : a ∣ q - (2 ^ t + s) := by
        have h1 : a ∣ q - s := ⟨q / a, by have := Nat.mod_add_div q a; dsimp [s]; omega⟩
        have h2 : q - (2 ^ t + s) = (q - s) - 2 ^ t := by omega
        rw [h2]
        exact Nat.dvd_sub h1 ham
      obtain ⟨b, hb⟩ := hrem
      have hp := (hodd s hsodd hslt).cube_add (cube_multiple_paths hcycle b)
      have hqeq : 2 ^ t + s + a * b = q := by omega
      rw [hqeq] at hp
      exact hp
  by_cases ht0 : t = 0
  · subst t
    simpa using (pathPartition_one (G := binaryCube q))
  · by_cases ht1 : t = 1
    · subst t
      let c := q - 2
      have hc : Odd c := Nat.Odd.sub_even (by simpa using hq) hqodd (by decide)
      have hc0 := hc.pos
      let L : LegSystem (binaryCube 2) 1 2 := fullLegs 1 2
      let R : LegSystem (binaryCube 2) 0 2 := LegSystem.zero (by simpa using (@cube_geodesic 2))
      by_cases hq3 : q = 3
      · subst q
        exact sharp_cube_paths (by decide : Odd 1) (L.join R 1 (by decide) (by decide))
      · have hbase : PathPartition (binaryCube 3) 2 :=
          sharp_cube_paths (by decide : Odd 1) (L.join R 1 (by decide) (by decide))
        have hrem : 2 ∣ q - 3 := (hqodd.tsub_odd (by decide : Odd 3)).two_dvd
        obtain ⟨b, hb⟩ := hrem
        have hp := hbase.cube_add (cube_multiple_paths (@cube_geodesic 2) b)
        have hdim : 3 + 2 * b = q := by have := hqodd.pos; norm_num at hq; omega
        rw [hdim] at hp
        exact hp
    · by_cases ht4 : t < 4
      · apply core 1 t (by decide) (by simpa [RDim] using ht4)
          (by change 2 ^ 2 ≤ 2 ^ t; exact Nat.pow_le_pow_right (by decide) (by omega))
          ?_ q hqodd hq
        intro k hk hklt
        exact ⟨fourLegs 1 k (2 ^ t) (by norm_num [RDim] at hklt; omega)
          (by simpa [rIndexFinite, RIndex] using hklt.le)
          (by change 2 ^ t ∣ 2 ^ 4; exact Nat.pow_dvd_pow 2 ht4.le)
          (by change 2 ^ t < 2 ^ 4; exact Nat.pow_lt_pow_right (by decide) ht4)⟩
      · by_cases ht8 : t < 8
        · apply core 2 t (by decide) (by simpa [RDim] using ht8)
            (by change 2 ^ 3 ≤ 2 ^ t; exact Nat.pow_le_pow_right (by decide) (by omega))
            ?_ q hqodd hq
          intro k hk hklt
          exact ⟨fourLegs 2 k (2 ^ t) (by norm_num [RDim] at hklt; omega)
            (by change k ≤ 4; change k < 4 at hklt; omega)
            (by change 2 ^ t ∣ 2 ^ 8; exact Nat.pow_dvd_pow 2 ht8.le)
            (by change 2 ^ t < 2 ^ 8; exact Nat.pow_lt_pow_right (by decide) ht8)⟩
        · by_cases ht16 : t < 16
          · apply core 3 t (by decide) (by simpa [RDim] using ht16)
              (by change 2 ^ 4 ≤ 2 ^ t; exact Nat.pow_le_pow_right (by decide) (by omega))
              ?_ q hqodd hq
            intro k hk hklt
            exact ⟨fourLegs 3 k (2 ^ t) (by norm_num [RDim] at hklt; omega)
              (by change k ≤ 8; change k < 8 at hklt; omega)
              (by change 2 ^ t ∣ 2 ^ 16; exact Nat.pow_dvd_pow 2 ht16.le)
              (by change 2 ^ t < 2 ^ 16; exact Nat.pow_lt_pow_right (by decide) ht16)⟩
          · apply core 4 t (by decide) (by simpa [RDim] using ht)
              (by change 2 ^ 5 ≤ 2 ^ t; exact Nat.pow_le_pow_right (by decide) (by omega))
              ?_ q hqodd hq
            intro k hk hklt
            exact ⟨eightLegs k (2 ^ t) (by norm_num [RDim] at hklt; omega)
              (by change 2 ^ t ∣ 2 ^ 32; exact Nat.pow_dvd_pow 2 ht.le)
              (by change 2 ^ t < 2 ^ 32; exact Nat.pow_lt_pow_right (by decide) ht)⟩

private noncomputable def cubeNeighborEquiv (A : Type*) [DecidableEq A] (x : A → ZMod 2) :
    A ≃ (cubeGraph A).neighborSet x where
  toFun i := ⟨bitFlip i x, bitFlip_adj i x⟩
  invFun y := (cube_adj_iff_flip.mp y.prop).choose
  left_inv i := by
    have hh := (cube_adj_iff_flip.mp (bitFlip_adj i x)).choose_spec
    exact (cube_edge_coordinate (congrArg (fun y => s(x, y)) hh)).symm
  right_inv y := by
    apply Subtype.ext
    exact (cube_adj_iff_flip.mp y.prop).choose_spec.symm

private lemma cube_degree (A : Type*) [Fintype A] (x : A → ZMod 2)
    [Fintype ((cubeGraph A).neighborSet x)] : (cubeGraph A).degree x = Fintype.card A := by
  classical
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  exact (Fintype.card_congr (cubeNeighborEquiv A x)).symm

private lemma cube_edge_count (A : Type*) [Fintype A]
    [Fintype (cubeGraph A).edgeSet] :
    2 * Fintype.card (cubeGraph A).edgeSet = Fintype.card A * 2 ^ Fintype.card A := by
  classical
  have h := (cubeGraph A).sum_degrees_eq_twice_card_edges
  simp only [cube_degree, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_fun, ZMod.card] at h
  calc
    _ = 2 * (cubeGraph A).edgeFinset.card := congrArg (2 * ·) (cubeGraph A).card_edgeSet
    _ = (2 ^ Fintype.card A) * Fintype.card A := by convert h.symm
    _ = _ := Nat.mul_comm _ _

private lemma binaryCube_edge_count (q : ℕ) (hq : 0 < q) [Fintype (binaryCube q).edgeSet] :
    Fintype.card (binaryCube q).edgeSet = q * 2 ^ (q - 1) := by
  have hh := cube_edge_count (Fin q)
  simp only [Fintype.card_fin] at hh
  have hpow : 2 ^ q = 2 * 2 ^ (q - 1) := by
    have hq' : q - 1 + 1 = q := by omega
    calc
      2 ^ q = 2 ^ (q - 1 + 1) := congrArg (fun n => 2 ^ n) hq'.symm
      _ = _ := by rw [pow_succ]; omega
  change 2 * Fintype.card (binaryCube q).edgeSet = q * 2 ^ q at hh
  rw [hpow] at hh
  nlinarith

private lemma IsEdgePartition.degree_sum {V : Type*} {I : Type*} {G : SimpleGraph V}
    [Fintype I] [DecidableEq V] {e : I → Sym2 V}
    (h : IsEdgePartition G e) (v : V) [Fintype (G.neighborSet v)] :
    G.degree v = ∑ i : I, if v ∈ e i then 1 else 0 := by
  classical
  let F : {i : I // v ∈ e i} ≃ G.incidenceSet v :=
    { toFun := fun i => ⟨e i.val, h.mem i.val, i.prop⟩
      invFun := fun a => ⟨(h.exists a.prop.1).choose, by
        rw [(h.exists a.prop.1).choose_spec]
        exact a.prop.2⟩
      left_inv := fun i => Subtype.ext (h.1 (h.exists (h.mem i.val)).choose_spec)
      right_inv := fun a => Subtype.ext (h.exists a.prop.1).choose_spec }
  rw [← G.card_incidenceSet_eq_degree, ← Fintype.card_congr F]
  rw [Fintype.card_subtype, Finset.card_filter]

private lemma path_incidence_parity {V : Type*} [DecidableEq V] {m : ℕ} (p : Fin (m + 1) → V) (hp : Injective p)
    (v : V) (h0 : p 0 ≠ v) (hm : p (Fin.last m) ≠ v) :
    Even (∑ j : Fin m, if v ∈ s(p j.castSucc, p j.succ) then 1 else 0) := by
  classical
  have he (j : Fin m) :
      (if v ∈ s(p j.castSucc, p j.succ) then 1 else 0) =
      (if p j.castSucc = v then 1 else 0) + (if p j.succ = v then 1 else 0) := by
    have hne : p j.castSucc ≠ p j.succ := by
      intro hh
      have hh' := congrArg Fin.val (hp hh)
      simp only [Fin.val_castSucc, Fin.val_succ] at hh'
      omega
    by_cases h1 : p j.castSucc = v <;> by_cases h2 : p j.succ = v <;>
      simp_all [Sym2.mem_iff, eq_comm]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  have hleft := Fin.sum_univ_castSucc (fun j : Fin (m + 1) => if p j = v then 1 else 0)
  have hright := Fin.sum_univ_succ (fun j : Fin (m + 1) => if p j = v then 1 else 0)
  simp only [h0, hm, ite_false, add_zero, zero_add] at hleft hright
  rw [← hleft, ← hright]
  exact ⟨_, rfl⟩

private lemma pathPartition_endpoints {V : Type*} {G : SimpleGraph V}
    [Fintype V] {m k : ℕ} (p : Fin k → Fin (m + 1) → V)
    (hp : ∀ i, Injective (p i)) (he : IsEdgePartition G (pathEdges p))
    [DecidableRel G.Adj] (hodd : ∀ v, Odd (G.degree v)) :
    Surjective (fun a : Fin k × Bool => p a.1 (if a.2 then Fin.last m else 0)) := by
  classical
  intro v
  by_contra h
  have hn (i : Fin k) : p i 0 ≠ v ∧ p i (Fin.last m) ≠ v := by
    constructor
    · intro hi
      exact h ⟨(i, false), hi⟩
    · intro hi
      exact h ⟨(i, true), hi⟩
  have hv := he.degree_sum v
  rw [Fintype.sum_prod_type] at hv
  have hve : Even (G.degree v) := by
    rw [hv]
    apply Finset.even_sum
    intro i _
    exact path_incidence_parity (p i) (hp i) v (hn i).1 (hn i).2
  exact (Nat.not_even_iff_odd.mpr (hodd v)) hve

private lemma cube_necessary {q m : ℕ} (hq0 : 0 < q) (hq : Odd q)
    (h : PathPartition (binaryCube q) m) : m ≤ q ∧ m ∣ q * 2 ^ (q - 1) := by
  classical
  obtain ⟨k, p, hp, he⟩ := h
  have hecard := he.card
  simp only [Fintype.card_prod, Fintype.card_fin, binaryCube_edge_count q hq0] at hecard
  have hend := pathPartition_endpoints p hp he (fun v => by
    change Odd ((cubeGraph (Fin q)).degree v)
    rw [cube_degree, Fintype.card_fin]
    exact hq)
  have hk := Fintype.card_le_of_surjective _ hend
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fun, ZMod.card] at hk
  have hpow : 2 ^ q = 2 * 2 ^ (q - 1) := by
    have hh : q - 1 + 1 = q := by have := hq.pos; omega
    conv_lhs => rw [← hh, pow_succ]
    omega
  have hpos : 0 < 2 ^ (q - 1) := Nat.pow_pos (by decide)
  constructor
  · rw [hpow] at hk
    nlinarith [Nat.mul_le_mul_right m hk]
  · exact ⟨k, by nlinarith [hecard]⟩

private abbrev SubVertex (V E : Type*) (d : ℕ) := V ⊕ (E × Fin (d - 1))

private def subPoint {V : Type*} {E : Type*} (a b : E → V) (d : ℕ) (e : E) (j : Fin (d + 1)) : SubVertex V E d :=
  if h0 : j.val = 0 then .inl (a e)
  else if hd : j.val = d then .inl (b e)
  else .inr (e, ⟨j.val - 1, by omega⟩)

private lemma subPoint_zero {V : Type*}
    {E : Type*} (a b : E → V) (d : ℕ) (e : E) : subPoint a b d e 0 = .inl (a e) := by
  simp [subPoint]

private lemma subPoint_last {V : Type*} {E : Type*} (a b : E → V) {d : ℕ} (hd : 0 < d) (e : E) :
    subPoint a b d e (Fin.last d) = .inl (b e) := by simp [subPoint, hd.ne']

private def orientedPoint {V : Type*} {E : Type*} (a b : E → V) (d : ℕ) (e : E) (rev : Bool)
    (j : Fin (d + 1)) : SubVertex V E d :=
  subPoint a b d e (if rev then j.rev else j)

private lemma subPoint_injective {V : Type*} {E : Type*} (a b : E → V) {d : ℕ} (e : E) (hab : a e ≠ b e) :
    Injective (subPoint a b d e) := by
  intro i j h
  apply Fin.ext
  dsimp only [subPoint] at h
  split_ifs at h <;> try omega
  all_goals simp only [Sum.inl.injEq, Sum.inr.injEq,
    Prod.mk.injEq, Fin.mk.injEq] at h
  all_goals first | exact (hab h).elim | exact (hab h.symm).elim | omega

private lemma orientedPoint_zero {V : Type*} {E : Type*} (a b : E → V) {d : ℕ} (hd : 0 < d) (e : E) (r : Bool) :
    orientedPoint a b d e r 0 = .inl (if r then b e else a e) := by
  cases r <;> simp [orientedPoint, subPoint_zero, subPoint_last a b hd]

private lemma orientedPoint_last {V : Type*} {E : Type*} (a b : E → V) {d : ℕ} (hd : 0 < d) (e : E) (r : Bool) :
    orientedPoint a b d e r (Fin.last d) = .inl (if r then a e else b e) := by
  cases r <;> simp [orientedPoint, subPoint_zero, subPoint_last a b hd]

private lemma orientedPoint_inner {V : Type*} {E : Type*} (a b : E → V) {d : ℕ} (e : E) (r : Bool)
    (j : Fin (d + 1)) (h0 : 0 < j.val) (hd : j.val < d) :
    ∃ t : Fin (d - 1), orientedPoint a b d e r j = .inr (e, t) := by
  cases r
  · exact ⟨⟨j.val - 1, by omega⟩, by simp [orientedPoint, subPoint, h0.ne', hd.ne]⟩
  · refine ⟨⟨d - j.val - 1, by omega⟩, ?_⟩
    simp [orientedPoint, subPoint, Fin.val_rev, show d - j.val ≠ 0 by omega,
      show d - j.val ≠ d by omega]

private lemma orientedPoint_injective {V : Type*} {E : Type*} (a b : E → V) {d : ℕ} (e : E) (hab : a e ≠ b e)
    (r : Bool) : Injective (orientedPoint a b d e r) := by
  cases r
  · exact subPoint_injective a b e hab
  · exact (subPoint_injective a b e hab).comp Fin.rev_injective

private def subdividePath {V : Type*} {E : Type*} {m d : ℕ} (p : Fin (m + 1) → V) (a b : E → V)
    (s : Fin m → E) (r : Fin m → Bool) (j : Fin (m * d + 1)) : SubVertex V E d :=
  if hj : j.val < m * d then
    orientedPoint a b d (s ⟨j.val / d, Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hj)⟩)
      (r ⟨j.val / d, Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hj)⟩)
      ⟨j.val % d, by
        have hd : 0 < d := by
          by_contra h
          have he : d = 0 := by omega
          simp [he] at hj
        exact (Nat.mod_lt j.val hd).trans_le (Nat.le_succ d)⟩
  else .inl (p (Fin.last m))

private lemma subdivide_at {V : Type*} {E : Type*} {m d : ℕ} (hd : 0 < d) (p : Fin (m + 1) → V)
    (a b : E → V) (s : Fin m → E) (r : Fin m → Bool)
    (ha : ∀ i, (if r i then b (s i) else a (s i)) = p i.castSucc)
    (hb : ∀ i, (if r i then a (s i) else b (s i)) = p i.succ)
    (i : Fin m) (t : Fin (d + 1)) :
    subdividePath p a b s r ⟨i.val * d + t.val, by
      have hi := Nat.mul_le_mul_right d i.is_lt
      have ht := t.is_lt
      simp only [Nat.succ_mul] at hi
      omega⟩ = orientedPoint a b d (s i) (r i) t := by
  have hdiv : (i.val * d + t.val) / d = i.val + t.val / d := by
    simpa [Nat.mul_comm] using Nat.mul_add_div hd i.val t.val
  have hmod : (i.val * d + t.val) % d = t.val % d := by simp
  by_cases ht : t.val < d
  · have hj : i.val * d + t.val < m * d := by nlinarith [Nat.mul_le_mul_right d i.is_lt]
    simp only [subdividePath, hj, dite_true, hdiv, Nat.div_eq_of_lt ht, add_zero, hmod, Nat.mod_eq_of_lt ht]
  · have ht' : t = Fin.last d := Fin.ext (by simp only [Fin.val_last]; omega)
    subst t
    rw [orientedPoint_last a b hd, hb]
    by_cases hi : i.val + 1 < m
    · have hj : i.val * d + d < m * d := by nlinarith
      have hdiv' : (i.val * d + d) / d = i.val + 1 := by
        simpa only [Fin.val_last, Nat.div_self hd] using hdiv
      have hmod' : (i.val * d + d) % d = 0 := by simp
      simp only [subdividePath, Fin.val_last, hj, dite_true, hdiv', hmod']
      change orientedPoint a b d (s ⟨i.val + 1, hi⟩) (r ⟨i.val + 1, hi⟩) 0 = _
      rw [orientedPoint_zero a b hd, ha]
      rfl
    · have hj : ¬i.val * d + d < m * d := by have := i.is_lt; nlinarith
      simp only [subdividePath, Fin.val_last, hj, dite_false]
      congr 2
      exact Fin.ext (by simp only [Fin.val_last, Fin.val_succ]; omega)

private lemma subdivide_simple {V : Type*} {E : Type*} {m d : ℕ} (hd : 0 < d) (p : Fin (m + 1) → V) (hp : Injective p)
    (a b : E → V) (s : Fin m → E) (hs : Injective s) (r : Fin m → Bool)
    (hab : ∀ e, a e ≠ b e)
    (ha : ∀ i, (if r i then b (s i) else a (s i)) = p i.castSucc)
    (hb : ∀ i, (if r i then a (s i) else b (s i)) = p i.succ) :
    Injective (subdividePath (d := d) p a b s r) := by
  have hv (j : Fin (m * d + 1)) :
      (∃ i : Fin (m + 1), j.val = i.val * d ∧ subdividePath p a b s r j = .inl (p i)) ∨
      (∃ (i : Fin m) (t : Fin (d + 1)), 0 < t.val ∧ t.val < d ∧
        j.val = i.val * d + t.val ∧ subdividePath p a b s r j = orientedPoint a b d (s i) (r i) t) := by
    by_cases hj : j.val < m * d
    · let i : Fin m := ⟨j.val / d, Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hj)⟩
      let t : Fin (d + 1) := ⟨j.val % d, (Nat.mod_lt _ hd).trans_le (Nat.le_succ _)⟩
      have he : j.val = i.val * d + t.val := by
        simpa only [i, t, Nat.mul_comm] using (Nat.div_add_mod j.val d).symm
      have hj' : j = ⟨i.val * d + t.val, by omega⟩ := Fin.ext he
      have hp' : subdividePath p a b s r j = orientedPoint a b d (s i) (r i) t := by
        rw [hj']; exact subdivide_at hd p a b s r ha hb i t
      by_cases ht : t.val = 0
      · refine Or.inl ⟨i.castSucc, by simp only [Fin.val_castSucc]; omega, ?_⟩
        rw [hp', show t = 0 from Fin.ext ht, orientedPoint_zero a b hd, ha]
      · exact Or.inr ⟨i, t, by omega, Nat.mod_lt _ hd, he, hp'⟩
    · refine Or.inl ⟨Fin.last m, by have := j.is_lt; simp only [Fin.val_last]; omega, ?_⟩
      simp [subdividePath, hj]
  intro i j he
  rcases hv i with ⟨u, hu, hi⟩ | ⟨u, t, ht0, htd, hu, hi⟩ <;>
    rcases hv j with ⟨v, hv, hj⟩ | ⟨v, w, hw0, hwd, hv, hj⟩
  · rw [hi, hj] at he
    have huv := hp (Sum.inl.inj he)
    subst v
    exact Fin.ext (hu.trans hv.symm)
  · obtain ⟨z, hz⟩ := orientedPoint_inner a b (s v) (r v) w hw0 hwd
    rw [hi, hj, hz] at he
    exact (Sum.inl_ne_inr he).elim
  · obtain ⟨z, hz⟩ := orientedPoint_inner a b (s u) (r u) t ht0 htd
    rw [hi, hj, hz] at he
    exact (Sum.inr_ne_inl he).elim
  · obtain ⟨z, hz⟩ := orientedPoint_inner a b (s u) (r u) t ht0 htd
    obtain ⟨z', hz'⟩ := orientedPoint_inner a b (s v) (r v) w hw0 hwd
    have hh := he
    rw [hi, hj, hz, hz'] at hh
    have huv := hs (congrArg Prod.fst (Sum.inr.inj hh))
    subst v
    rw [hi, hj] at he
    have ht := orientedPoint_injective a b (s u) (hab _) (r u) he
    subst w
    exact Fin.ext (hu.trans hv.symm)

private lemma orientedPoint_edge {V : Type*} {E : Type*} (a b : E → V) {d : ℕ} (e : E) (r : Bool) (j : Fin d) :
    s(orientedPoint a b d e r j.castSucc, orientedPoint a b d e r j.succ) =
      pathEdges (subPoint a b d) (e, if r then j.rev else j) := by
  cases r
  · rfl
  · dsimp only [orientedPoint, pathEdges, ite_true]
    apply sym_eq.mpr
    refine Or.inr ⟨?_, ?_⟩ <;> congr 1 <;> apply Fin.ext
    all_goals simp [Fin.val_rev]
    omega

private lemma subdivide_partition {V : Type*} {I : Type*}
    [Finite I] {E : Type*} {m d : ℕ} (hd : 0 < d)
    (p : I → Fin (m + 1) → V) (hp : ∀ i, Injective (p i))
    (a b : E → V) (hab : ∀ e, a e ≠ b e)
    (edge : (I × Fin m) ≃ E) (orient : I × Fin m → Bool)
    (ha : ∀ i j, (if orient (i, j) then b (edge (i, j)) else a (edge (i, j))) = p i j.castSucc)
    (hb : ∀ i j, (if orient (i, j) then a (edge (i, j)) else b (edge (i, j))) = p i j.succ)
    (G' : SimpleGraph (SubVertex V E d))
    (hedge : IsEdgePartition G' (pathEdges (subPoint a b d))) : PathPartition G' (m * d) := by
  let P i := subdividePath (d := d) (p i) a b (fun j => edge (i, j)) (fun j => orient (i, j))
  apply pathPartition_of_family P
  · intro i
    apply subdivide_simple hd (p i) (hp i) a b _ ?_ _ hab (ha i) (hb i)
    exact fun j k h => congrArg Prod.snd (edge.injective h)
  · let R (e : I × Fin m) : Equiv.Perm (Fin d) := if orient e then Fin.revPerm else Equiv.refl _
    let F : (I × Fin (m * d)) ≃ (E × Fin d) :=
      ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm).trans (Equiv.prodAssoc _ _ _).symm).trans
        ((Equiv.prodCongrRight R).trans (Equiv.prodCongr edge (Equiv.refl _)))
    apply (hedge.reindex F).eq
    rintro ⟨i, j⟩
    obtain ⟨⟨u, v⟩, rfl⟩ := finProdFinEquiv.surjective j
    have h1 := subdivide_at hd (p i) a b (fun j => edge (i, j)) (fun j => orient (i, j)) (ha i) (hb i) u v.castSucc
    have h2 := subdivide_at hd (p i) a b (fun j => edge (i, j)) (fun j => orient (i, j)) (ha i) (hb i) u v.succ
    have hmul := Nat.mul_le_mul_right d u.is_lt
    simp only [Nat.succ_mul] at hmul
    have hj1 : ((finProdFinEquiv (u, v) : Fin (m * d)).castSucc) =
        (⟨u.val * d + v.val, by omega⟩ : Fin (m * d + 1)) := by
      apply Fin.ext
      change v.val + d * u.val = u.val * d + v.val
      ring
    have hj2 : ((finProdFinEquiv (u, v) : Fin (m * d)).succ) =
        (⟨u.val * d + v.succ.val, by dsimp; omega⟩ : Fin (m * d + 1)) := by
      apply Fin.ext
      change v.val + d * u.val + 1 = u.val * d + (v.val + 1)
      ring
    change s(P i _, P i _) = _
    rw [hj1, hj2]
    change s(subdividePath _ _ _ _ _ _, subdividePath _ _ _ _ _ _) = _
    calc
      _ = s(orientedPoint a b d (edge (i, u)) (orient (i, u)) v.castSucc,
          orientedPoint a b d (edge (i, u)) (orient (i, u)) v.succ) := congrArg₂ Sym2.mk h1 h2
      _ = _ := ?_
    rw [orientedPoint_edge]
    congr 1
    change (edge (i, u), if orient (i, u) then v.rev else v) = F (i, finProdFinEquiv (u, v))
    simp [F, R]
    split <;> rfl

private abbrev EvenCube (q : ℕ) := {x : Fin q → ZMod 2 // parity x = 0}

private abbrev CubeEdge (q : ℕ) := Fin q × EvenCube q

private def cubeEdgeStart {q : ℕ} (e : CubeEdge q) : Fin q → ZMod 2 := e.2.val

private def cubeEdgeEnd {q : ℕ} (e : CubeEdge q) : Fin q → ZMod 2 := bitFlip e.1 e.2.val

private lemma cubeEdge_ne {q : ℕ} (e : CubeEdge q) : cubeEdgeStart e ≠ cubeEdgeEnd e :=
  (bitFlip_adj e.1 e.2.val).ne

private lemma cubeEdge_partition (q : ℕ) : IsEdgePartition (binaryCube q)
    (fun e : CubeEdge q => s(cubeEdgeStart e, cubeEdgeEnd e)) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ h
    have hij := cube_edge_coordinate h
    change i = j at hij
    subst j
    rcases sym_eq.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext rfl (Subtype.ext h1)
    · have hh := congrArg parity h1
      change parity x.val = parity (bitFlip i y.val) at hh
      rw [parity_flip, x.prop, y.prop] at hh
      simp at hh
  · ext e
    constructor
    · rintro ⟨a, rfl⟩
      exact (binaryCube q).mem_edgeSet.mpr (bitFlip_adj _ _)
    · intro he
      induction e using Sym2.inductionOn with
      | hf x y =>
        obtain ⟨i, rfl⟩ := cube_adj_iff_flip.mp ((binaryCube q).mem_edgeSet.mp he)
        by_cases hx : parity x = 0
        · exact ⟨(i, ⟨x, hx⟩), rfl⟩
        · have hxi : parity (bitFlip i x) = 0 := by
            rw [parity_flip]
            have hh : parity x = 1 := by simpa using (two_bits_ne 0 _).mp (Ne.symm hx)
            simp [hh, CharTwo.add_self_eq_zero]
          exact ⟨(i, ⟨bitFlip i x, hxi⟩), by simp [cubeEdgeStart, cubeEdgeEnd, bitFlip_twice, Sym2.eq_swap]⟩

private lemma evenCube_card {q : ℕ} (hq : Odd q) : Fintype.card (EvenCube q) * 2 = 2 ^ q := by
  classical
  have hh := Fintype.card_congr (Equiv.ofBijective _ (translated_ends_bijective hq))
  simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, ZMod.card, Fintype.card_fin] using hh

private def normalizeEven {A : Type*} [Fintype A] [DecidableEq A] (i : A) (x : A → ZMod 2) : A → ZMod 2 :=
  Function.update x i (x i - parity x)

private lemma normalizeEven_parity {A : Type*} [Fintype A] [DecidableEq A] (i : A) (x : A → ZMod 2) :
    parity (normalizeEven i x) = 0 := by
  dsimp [parity, normalizeEven]
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  abel

private lemma normalizeEven_away {A : Type*} [Fintype A] [DecidableEq A] (i j : A) (h : j ≠ i)
    (x : A → ZMod 2) : normalizeEven i x j = x j := by simp [normalizeEven, h]

private lemma edge_same_away {A : Type*} [DecidableEq A] (i : A) (x y : A → ZMod 2)
    (h : ∀ j, j ≠ i → x j = y j) : s(x, bitFlip i x) = s(y, bitFlip i y) := by
  by_cases hi : x i = y i
  · have he : x = y := by
      ext j
      by_cases hj : j = i
      · simpa [hj] using hi
      · exact h j hj
    rw [he]
  · have he : bitFlip i x = y := by
      ext j
      by_cases hj : j = i
      · subst j
        simpa [bitFlip] using ((two_bits_ne _ _).mp hi).symm
      · simpa [bitFlip_apply, hj] using h j hj
    rw [← he, bitFlip_twice, Sym2.eq_swap]

private def stretchPoint {q d : ℕ} (e : CubeEdge q) (t : Fin (d + 1)) : Fin q × Fin d → ZMod 2 :=
  fun x => e.2.val x.1 + if x.1 = e.1 then cubePrefix d t.val x.2 else 0

private def stretchMap {q d : ℕ} (z : Fin q → EvenCube d) :
    SubVertex (Fin q → ZMod 2) (CubeEdge q) d → (Fin q × Fin d → ZMod 2) :=
  Sum.elim (fun v x => v x.1 + (z x.1).val x.2)
    (fun v x => stretchPoint v.1 ⟨v.2.val + 1, by omega⟩ x + (z x.1).val x.2)

private lemma stretchMap_point {q d : ℕ} (hd : 0 < d) (z : Fin q → EvenCube d)
    (e : CubeEdge q) (t : Fin (d + 1)) :
    stretchMap z (subPoint cubeEdgeStart cubeEdgeEnd d e t) =
      fun x => stretchPoint e t x + (z x.1).val x.2 := by
  by_cases ht0 : t.val = 0
  · have ht : t = 0 := Fin.ext ht0
    subst t
    ext x
    simp [subPoint_zero, stretchMap, stretchPoint, cubeEdgeStart, prefix_zero]
  · by_cases ht1 : t.val = d
    · have ht : t = Fin.last d := Fin.ext ht1
      subst t
      rw [subPoint_last _ _ hd]
      ext x
      by_cases hx : x.1 = e.1 <;>
        simp [stretchMap, cubeEdgeEnd, stretchPoint, bitFlip_apply, prefix_last, hx]
    · have hti : 0 < t.val ∧ t.val < d := by omega
      simp only [subPoint, ht0, ht1, dite_false, stretchMap, Sum.elim_inr]
      ext x
      dsimp [stretchPoint]
      have hh : t.val - 1 + 1 = t.val := by omega
      rw [hh]

private lemma stretchPoint_step {q d : ℕ} (e : CubeEdge q) (j : Fin d) :
    stretchPoint e j.succ = bitFlip (e.1, j) (stretchPoint e j.castSucc) := by
  ext x
  rw [bitFlip_apply]
  simp only [stretchPoint, Fin.val_castSucc, Fin.val_succ, prefix_step]
  by_cases hi : x.1 = e.1 <;> by_cases hj : x.2 = j <;>
    simp [bitFlip_apply, hi, hj, Prod.ext_iff]
  ring

private lemma stretchMap_edge {q d : ℕ} (hd : 0 < d) (z : Fin q → EvenCube d)
    (e : CubeEdge q) (j : Fin d) :
    Sym2.map (stretchMap z) (pathEdges (subPoint cubeEdgeStart cubeEdgeEnd d) (e, j)) =
      s((fun x => stretchPoint e j.castSucc x + (z x.1).val x.2),
        bitFlip (e.1, j) (fun x => stretchPoint e j.castSucc x + (z x.1).val x.2)) := by
  dsimp only [pathEdges, Sym2.map_mk]
  rw [stretchMap_point hd, stretchMap_point hd]
  have hh : (fun x => stretchPoint e j.succ x + (z x.1).val x.2) =
      bitFlip (e.1, j) (fun x => stretchPoint e j.castSucc x + (z x.1).val x.2) := by
    change stretchPoint e j.succ + (fun x => (z x.1).val x.2) = _
    rw [stretchPoint_step]
    exact (bitFlip_add (e.1, j) (stretchPoint e j.castSucc) (fun x => (z x.1).val x.2)).symm
  rw [hh]

private lemma stretchMap_injective {q d : ℕ} (hd : 0 < d) (z : Fin q → EvenCube d) :
    Injective (stretchMap z) := by
  let last : Fin d := ⟨d - 1, by omega⟩
  let first : Fin d := ⟨0, hd⟩
  have hlast (e : CubeEdge q) (t : Fin (d - 1)) (i : Fin q) :
      stretchPoint e ⟨t.val + 1, Nat.succ_lt_succ (t.is_lt.trans_le (Nat.sub_le d 1))⟩ (i, last) = e.2.val i := by
    have ht : t.val + 1 ≤ d - 1 := Nat.succ_le_of_lt t.is_lt
    change e.2.val i + (if i = e.1 then (if d - 1 < t.val + 1 then (1 : ZMod 2) else 0) else 0) = _
    rw [ite_eq_right (not_lt_of_ge ht)]
    simp only [ite_self, add_zero]
  have hfirst (e : CubeEdge q) (t : Fin (d - 1)) (i : Fin q) :
      stretchPoint e ⟨t.val + 1, Nat.succ_lt_succ (t.is_lt.trans_le (Nat.sub_le d 1))⟩ (i, first) =
        e.2.val i + if i = e.1 then 1 else 0 := by
    change e.2.val i + (if i = e.1 then (if 0 < t.val + 1 then (1 : ZMod 2) else 0) else 0) = _
    rw [ite_eq_left (Nat.zero_lt_succ t.val)]
  intro a b he
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      apply congrArg Sum.inl
      ext i
      exact add_right_cancel (congrFun he (i, last))
    | inr b =>
      have hroot : a = b.1.2.val := by
        ext i
        have hh := congrFun he (i, last)
        change a i + (z i).val last = stretchPoint b.1 ⟨b.2.val + 1, _⟩ (i, last) + (z i).val last at hh
        rw [hlast] at hh
        exact add_right_cancel hh
      have hh := congrFun he (b.1.1, first)
      change a b.1.1 + (z b.1.1).val first = stretchPoint b.1 ⟨b.2.val + 1, _⟩ (b.1.1, first) + _ at hh
      rw [hfirst, hroot] at hh
      simp at hh
  | inr a =>
    cases b with
    | inl b =>
      have hroot : a.1.2.val = b := by
        ext i
        have hh := congrFun he (i, last)
        change stretchPoint a.1 ⟨a.2.val + 1, _⟩ (i, last) + (z i).val last = b i + _ at hh
        rw [hlast] at hh
        exact add_right_cancel hh
      have hh := congrFun he (a.1.1, first)
      change stretchPoint a.1 ⟨a.2.val + 1, _⟩ (a.1.1, first) + (z a.1.1).val first = b a.1.1 + _ at hh
      rw [hfirst, ← hroot] at hh
      simp at hh
    | inr b =>
      have hroot : a.1.2 = b.1.2 := by
        apply Subtype.ext
        ext i
        have hh := congrFun he (i, last)
        change stretchPoint a.1 ⟨a.2.val + 1, _⟩ (i, last) + (z i).val last =
          stretchPoint b.1 ⟨b.2.val + 1, _⟩ (i, last) + _ at hh
        rw [hlast, hlast] at hh
        exact add_right_cancel hh
      have hdir : a.1.1 = b.1.1 := by
        have hh := congrFun he (a.1.1, first)
        change stretchPoint a.1 ⟨a.2.val + 1, _⟩ (a.1.1, first) + (z a.1.1).val first =
          stretchPoint b.1 ⟨b.2.val + 1, _⟩ (a.1.1, first) + _ at hh
        rw [hfirst, hfirst, hroot] at hh
        by_contra hn
        simp [hn] at hh
      have hedge : a.1 = b.1 := Prod.ext hdir hroot
      have ht : a.2 = b.2 := by
        have hp : cubePrefix d (a.2.val + 1) = cubePrefix d (b.2.val + 1) := by
          ext j
          have hh := congrFun he (a.1.1, j)
          change stretchPoint a.1 ⟨a.2.val + 1, _⟩ (a.1.1, j) + (z a.1.1).val j =
            stretchPoint b.1 ⟨b.2.val + 1, _⟩ (a.1.1, j) + _ at hh
          simp only [stretchPoint, hdir, hroot, ite_true] at hh
          exact add_left_cancel (add_right_cancel hh)
        have hh := prefix_injective (a₁ := (⟨a.2.val + 1, by omega⟩ : Fin (d + 1)))
          (a₂ := ⟨b.2.val + 1, by omega⟩) hp
        apply Fin.ext
        have hh' := congrArg Fin.val hh
        dsimp at hh'
        omega
      exact congrArg Sum.inr (Prod.ext hedge ht)

private lemma parity_const {d : ℕ} (hd : Odd d) (c : ZMod 2) : parity (fun _ : Fin d => c) = c := by
  have hh : (d : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.mpr hd
  simp [parity, hh]

private lemma stretch_edge_cover {q d : ℕ} (hd : Odd d) (x : Fin q × Fin d → ZMod 2)
    (i : Fin q) (j : Fin d) :
    ∃ (z : Fin q → EvenCube d) (e : CubeEdge q),
      Sym2.map (stretchMap z) (pathEdges (subPoint cubeEdgeStart cubeEdgeEnd d) (e, j)) =
        s(x, bitFlip (i, j) x) := by
  classical
  let v : Fin q → ZMod 2 := fun a => parity (fun b : Fin d => x (a, b))
  let root := normalizeEven i v
  have hroot : parity root = 0 := normalizeEven_parity i v
  let e : CubeEdge q := (i, ⟨root, hroot⟩)
  let zf (a : Fin q) : Fin d → ZMod 2 :=
    fun b => x (a, b) - (root a + if a = i then cubePrefix d j.val b else 0)
  have hzf (a : Fin q) (ha : a ≠ i) : parity (zf a) = 0 := by
    have hv : root a = v a := normalizeEven_away i a ha v
    change (∑ b, (x (a, b) - (root a + if a = i then cubePrefix d j.val b else 0))) = 0
    simp only [ha, ite_false, add_zero, Finset.sum_sub_distrib]
    change v a - parity (fun _ : Fin d => root a) = 0
    rw [parity_const hd, hv, sub_self]
  let z : Fin q → EvenCube d := fun a =>
    if ha : a = i then ⟨normalizeEven j (zf a), normalizeEven_parity j (zf a)⟩
    else ⟨zf a, hzf a ha⟩
  refine ⟨z, e, ?_⟩
  rw [stretchMap_edge hd.pos]
  apply edge_same_away
  intro a ha
  rcases a with ⟨a, b⟩
  have hz : (z a).val b = zf a b := by
    by_cases hai : a = i
    · have hbj : b ≠ j := by intro hb; exact ha (Prod.ext hai hb)
      simp only [z, hai, dite_true]
      exact normalizeEven_away j b hbj (zf i)
    · simp [z, hai]
  change stretchPoint e j.castSucc (a, b) + (z a).val b = x (a, b)
  rw [hz]
  dsimp [stretchPoint, e, zf]
  abel

private lemma stretch_edges_partition {q d : ℕ} (hq : Odd q) (hd : Odd d) :
    IsEdgePartition (cubeGraph (Fin q × Fin d))
      (fun a : (Fin q → EvenCube d) × (CubeEdge q × Fin d) =>
        Sym2.map (stretchMap a.1) (pathEdges (subPoint cubeEdgeStart cubeEdgeEnd d) a.2)) := by
  classical
  let f := fun a : (Fin q → EvenCube d) × (CubeEdge q × Fin d) =>
        Sym2.map (stretchMap a.1) (pathEdges (subPoint cubeEdgeStart cubeEdgeEnd d) a.2)
  have hm (a) : f a ∈ (cubeGraph (Fin q × Fin d)).edgeSet := by
    rw [show f a = _ from stretchMap_edge hd.pos a.1 a.2.1 a.2.2]
    exact (cubeGraph _).mem_edgeSet.mpr (bitFlip_adj _ _)
  apply IsEdgePartition.of_bijective hm
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | hf x y =>
      obtain ⟨⟨i, j⟩, rfl⟩ := cube_adj_iff_flip.mp ((cubeGraph _).mem_edgeSet.mp he)
      obtain ⟨z, e, he⟩ := stretch_edge_cover hd x i j
      exact ⟨(z, e, j), Subtype.ext he⟩
  · have hdcard := evenCube_card hd
    have hqcard := evenCube_card hq
    have hG := cube_edge_count (Fin q × Fin d)
    simp only [Fintype.card_prod, Fintype.card_fin] at hG
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    have heq : 2 * (Fintype.card (EvenCube d) ^ q * (Fintype.card (CubeEdge q) * d)) =
        (q * d) * 2 ^ (q * d) := by
      change 2 * (Fintype.card (EvenCube d) ^ q * ((Fintype.card (Fin q × EvenCube q)) * d)) = _
      rw [Fintype.card_prod, Fintype.card_fin]
      calc
        _ = (q * d) * (Fintype.card (EvenCube d) ^ q * (Fintype.card (EvenCube q) * 2)) := by ring
        _ = (q * d) * (Fintype.card (EvenCube d) ^ q * 2 ^ q) := by rw [hqcard]
        _ = (q * d) * (Fintype.card (EvenCube d) * 2) ^ q := by rw [mul_pow]
        _ = (q * d) * 2 ^ (q * d) := by rw [hdcard, ← pow_mul, Nat.mul_comm d q]
    change 2 * (Fintype.card (EvenCube d) ^ q * (Fintype.card (Fin q × EvenCube q) * d)) = _ at heq
    rw [Fintype.card_prod, Fintype.card_fin] at heq
    nlinarith

private def stretchedCube (q d : ℕ) : SimpleGraph (SubVertex (Fin q → ZMod 2) (CubeEdge q) d) :=
  SimpleGraph.fromEdgeSet (Set.range (pathEdges (subPoint cubeEdgeStart cubeEdgeEnd d)))

private lemma stretchedCube_partition {q d : ℕ} (hq : Odd q) (hd : Odd d) :
    IsEdgePartition (stretchedCube q d) (pathEdges (subPoint cubeEdgeStart cubeEdgeEnd d)) := by
  classical
  let z : Fin q → EvenCube d := fun _ => ⟨0, by simp [parity]⟩
  have hf := stretch_edges_partition hq hd
  refine ⟨?_, ?_⟩
  · intro a b h
    have hh := hf.1 (a₁ := (z, a)) (a₂ := (z, b)) (show Sym2.map (stretchMap z) (pathEdges _ a) =
      Sym2.map (stretchMap z) (pathEdges _ b) from congrArg (Sym2.map (stretchMap z)) h)
    exact congrArg Prod.snd hh
  · ext e
    rw [stretchedCube, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨Set.mem_range_self _, ?_⟩
      change ¬Sym2.IsDiag s(subPoint cubeEdgeStart cubeEdgeEnd d a.1 a.2.castSucc,
        subPoint cubeEdgeStart cubeEdgeEnd d a.1 a.2.succ)
      rw [Sym2.mk_isDiag_iff]
      intro he
      have hh := subPoint_injective cubeEdgeStart cubeEdgeEnd a.1 (cubeEdge_ne _) he
      have hh' := congrArg Fin.val hh
      simp only [Fin.val_castSucc, Fin.val_succ] at hh'
      omega
    · exact And.left

private lemma stretchedCube_decomposition {q d : ℕ} (hq : Odd q) (hd : Odd d) :
    EdgeDecomposition (stretchedCube q d) (cubeGraph (Fin q × Fin d)) := by
  classical
  let S : (CubeEdge q × Fin d) ≃ (stretchedCube q d).edgeSet :=
    Equiv.ofBijective _ (stretchedCube_partition hq hd).bijective
  apply EdgeDecomposition.of_family stretchMap (fun z => stretchMap_injective hd.pos z)
  apply ((stretch_edges_partition hq hd).reindex (Equiv.prodCongr (Equiv.refl _) S.symm)).eq
  rintro ⟨z, e⟩
  change Sym2.map (stretchMap z) e.val = Sym2.map (stretchMap z) (pathEdges _ (S.symm e))
  exact congrArg (Sym2.map (stretchMap z)) (congrArg Subtype.val (S.apply_symm_apply e)).symm

private lemma stretch_paths {q m d : ℕ} (hq : Odd q) (hd : Odd d)
    (h : PathPartition (binaryCube q) m) : PathPartition (binaryCube (q * d)) (m * d) := by
  classical
  obtain ⟨k, p, hp, he⟩ := h
  let E : (Fin k × Fin m) ≃ (binaryCube q).edgeSet := Equiv.ofBijective _ he.bijective
  let S : CubeEdge q ≃ (binaryCube q).edgeSet := Equiv.ofBijective _ (cubeEdge_partition q).bijective
  let e := E.trans S.symm
  have hem (a : Fin k × Fin m) :
      s(cubeEdgeStart (e a), cubeEdgeEnd (e a)) = pathEdges p a :=
    congrArg Subtype.val (S.apply_symm_apply (E a))
  let r (a : Fin k × Fin m) : Bool :=
    if cubeEdgeStart (e a) ≠ p a.1 a.2.castSucc then true else false
  have hr (a : Fin k × Fin m) :
      (if r a then cubeEdgeEnd (e a) else cubeEdgeStart (e a)) = p a.1 a.2.castSucc ∧
      (if r a then cubeEdgeStart (e a) else cubeEdgeEnd (e a)) = p a.1 a.2.succ := by
    rcases sym_eq.mp (hem a) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [r, h1, h2]
    · have hn : cubeEdgeStart (e a) ≠ p a.1 a.2.castSucc := by
        rw [← h2]
        exact cubeEdge_ne _
      have hr : r a = true := by exact ite_eq_left hn
      rw [hr]
      simp only [ite_true]
      exact ⟨h2, h1⟩
  have hsub : PathPartition (stretchedCube q d) (m * d) :=
    subdivide_partition hd.pos p hp cubeEdgeStart cubeEdgeEnd cubeEdge_ne e r
      (fun i j => (hr (i, j)).1) (fun i j => (hr (i, j)).2)
      (stretchedCube q d) (stretchedCube_partition hq hd)
  exact ((stretchedCube_decomposition hq hd).paths hsub).map (cubeIso finProdFinEquiv)

private theorem binaryCube_pathPartition_iff (q m : ℕ) (hq : 0 < q) (hm : 0 < m) (hodd : Odd q)
    (hbound : q < 2 ^ 32) :
    PathPartition (binaryCube q) m ↔ m ≤ q ∧ m ∣ q * 2 ^ (q - 1) := by
  constructor
  · exact cube_necessary hq hodd
  · rintro ⟨hle, hdiv⟩
    obtain ⟨t, d, hdodd, hmd⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
    have hdm : d ∣ m := ⟨2 ^ t, by rw [hmd]; ring⟩
    have hdq : d ∣ q :=
      (hdodd.coprime_two_right.pow_right (q - 1)).dvd_of_dvd_mul_right (dvd_trans hdm hdiv)
    obtain ⟨s, hqs⟩ := hdq
    have hsodd : Odd s := (Nat.odd_mul.mp (hqs ▸ hodd)).2
    have hdpos : 0 < d := hdodd.pos
    have hspos : 0 < s := hsodd.pos
    have hts : 2 ^ t ≤ s := by
      rw [hmd, hqs] at hle
      nlinarith
    have htq : 2 ^ t ≤ q := by
      have hsle : s ≤ q := by rw [hqs]; nlinarith
      exact hts.trans hsle
    have ht : t < 32 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (htq.trans_lt hbound)
    have hp := stretch_paths hsodd hdodd (powers_two_odd_paths t s ht hsodd hts)
    rw [Nat.mul_comm s d, ← hqs, ← hmd] at hp
    exact hp

/-- A finite edge partition of `G` into simple paths of `m` edges. Each path is a copy of
`pathGraph (m + 1)` and may have chords in `G`. The paths may share vertices. Every
unordered edge of `G` occurs exactly once among the copies' edge images. -/
@[expose] public def HasPathEdgePartition {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ (k : ℕ) (p : Fin k → (SimpleGraph.pathGraph (m + 1)).Copy G),
    Bijective (fun a : Fin k × (SimpleGraph.pathGraph (m + 1)).edgeSet =>
      (p a.1).mapEdgeSet a.2)

private lemma pathGraph_edgePartition (m : ℕ) :
    IsEdgePartition (SimpleGraph.pathGraph (m + 1))
      (fun j : Fin m => s(j.castSucc, j.succ)) := by
  refine ⟨pathEdges_injective id injective_id, ?_⟩
  ext e
  constructor
  · rintro ⟨j, rfl⟩
    exact SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
  · intro he
    induction e using Sym2.inductionOn with
    | hf a b =>
      rcases SimpleGraph.pathGraph_adj.mp
          ((SimpleGraph.pathGraph (m + 1)).mem_edgeSet.mp he) with hab | hab
      · let j : Fin m := ⟨a.val, by have := b.is_lt; omega⟩
        exact ⟨j, sym_eq.mpr (Or.inl ⟨Fin.ext rfl, Fin.ext hab⟩)⟩
      · let j : Fin m := ⟨b.val, by have := a.is_lt; omega⟩
        exact ⟨j, sym_eq.mpr (Or.inr ⟨Fin.ext rfl, Fin.ext hab⟩)⟩

private noncomputable def pathEdgeEquiv (m : ℕ) : Fin m ≃ (SimpleGraph.pathGraph (m + 1)).edgeSet :=
  Equiv.ofBijective _ (pathGraph_edgePartition m).bijective

private lemma pathPartition_iff_copies {V : Type*} {G : SimpleGraph V} {m : ℕ} :
    PathPartition G m ↔ HasPathEdgePartition G m := by
  constructor
  · rintro ⟨k, p, hp, he⟩
    let P (i : Fin k) : (SimpleGraph.pathGraph (m + 1)).Copy G :=
      { toHom :=
          { toFun := p i
            map_rel' := by
              intro a b hab
              rcases SimpleGraph.pathGraph_adj.mp hab with hab | hab
              · let j : Fin m := ⟨a.val, by omega⟩
                have ha : j.castSucc = a := Fin.ext rfl
                have hb : j.succ = b := Fin.ext hab
                simpa only [ha, hb] using he.edge_adj i j
              · let j : Fin m := ⟨b.val, by omega⟩
                have hb : j.castSucc = b := Fin.ext rfl
                have ha : j.succ = a := Fin.ext hab
                exact (show G.Adj (p i b) (p i a) by
                  simpa only [ha, hb] using he.edge_adj i j).symm }
        injective' := hp i }
    refine ⟨k, P, ?_⟩
    let E := pathEdgeEquiv m
    let f := (Equiv.prodCongr (Equiv.refl (Fin k)) E).symm
    have h := he.bijective.comp f.bijective
    convert h using 1
    funext a
    apply Subtype.ext
    change Sym2.map (p a.1) a.2.val =
      s(p a.1 (E.symm a.2).castSucc, p a.1 (E.symm a.2).succ)
    have hE : s((E.symm a.2).castSucc, (E.symm a.2).succ) = a.2.val :=
      congrArg Subtype.val (E.apply_symm_apply a.2)
    exact (congrArg (Sym2.map (p a.1)) hE).symm
  · rintro ⟨k, P, hP⟩
    let p (i : Fin k) (j : Fin (m + 1)) := P i j
    refine ⟨k, p, fun i => (P i).injective, ?_⟩
    have hm (a : Fin k × Fin m) : pathEdges p a ∈ G.edgeSet :=
      ((P a.1).mapEdgeSet (pathEdgeEquiv m a.2)).prop
    apply IsEdgePartition.of_bijective hm
    exact hP.comp (Equiv.prodCongr (Equiv.refl (Fin k)) (pathEdgeEquiv m)).bijective

/-- A path edge partition is equivalently a finite family of injective vertex sequences.
Their consecutive unordered edge occurrences are distinct and cover `G.edgeSet`. -/
public theorem hasPathEdgePartition_iff_vertexSequences {V : Type*} (G : SimpleGraph V) (m : ℕ) :
    HasPathEdgePartition G m ↔
      ∃ (k : ℕ) (p : Fin k → Fin (m + 1) → V),
        (∀ i, Injective (p i)) ∧
        Injective (fun a : Fin k × Fin m => s(p a.1 a.2.castSucc, p a.1 a.2.succ)) ∧
        Set.range (fun a : Fin k × Fin m => s(p a.1 a.2.castSucc, p a.1 a.2.succ)) =
          G.edgeSet := by
  exact pathPartition_iff_copies.symm

/-- A graph isomorphism transports a path edge partition. -/
public theorem HasPathEdgePartition.map {V : Type*} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {m : ℕ} (h : G.HasPathEdgePartition m) (e : G ≃g H) : H.HasPathEdgePartition m :=
  pathPartition_iff_copies.mp ((pathPartition_iff_copies.mpr h).map e)

/-- Isomorphic graphs admit path edge partitions of the same lengths. -/
public theorem Iso.hasPathEdgePartition_iff {V : Type*} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {m : ℕ} : G.HasPathEdgePartition m ↔ H.HasPathEdgePartition m :=
  ⟨fun h => h.map e, fun h => h.map e.symm⟩

/-- The empty family partitions the edgeless graph for any path length. -/
public theorem hasPathEdgePartition_bot {V : Type*} (m : ℕ) :
    (⊥ : SimpleGraph V).HasPathEdgePartition m := by
  rw [hasPathEdgePartition_iff_vertexSequences]
  refine ⟨0, fun i => i.elim0, fun i => i.elim0, fun ⟨i, _⟩ => i.elim0, ?_⟩
  ext e
  simp

/-- Paths of length zero partition the edges exactly when the graph is edgeless. -/
public theorem hasPathEdgePartition_zero_iff {V : Type*} {G : SimpleGraph V} :
    G.HasPathEdgePartition 0 ↔ G = ⊥ := by
  constructor
  · intro h
    obtain ⟨k, p, _, _, hrange⟩ := (hasPathEdgePartition_iff_vertexSequences G 0).mp h
    apply edgeSet_eq_empty.mp
    rw [← hrange]
    ext e
    simp
  · rintro rfl
    exact hasPathEdgePartition_bot 0

/-- In a finite graph, each edge can be its own path of length one. -/
public theorem hasPathEdgePartition_one {V : Type*} (G : SimpleGraph V) [Finite V] :
    G.HasPathEdgePartition 1 :=
  pathPartition_iff_copies.mp pathPartition_one

/-- Path edge partitions of a common length give a partition of the Cartesian product
of the two finite graphs. -/
public theorem HasPathEdgePartition.boxProd {V : Type*} {W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {m : ℕ} [Finite V] [Finite W]
    (hG : G.HasPathEdgePartition m) (hH : H.HasPathEdgePartition m) :
    (G □ H).HasPathEdgePartition m :=
  pathPartition_iff_copies.mp ((pathPartition_iff_copies.mpr hG).box (pathPartition_iff_copies.mpr hH))

/-- The path length divides the number of edges whenever a path edge partition exists. -/
public theorem HasPathEdgePartition.dvd_edgeSet_ncard {V : Type*} {G : SimpleGraph V}
    {m : ℕ} (h : G.HasPathEdgePartition m) : m ∣ G.edgeSet.ncard := by
  obtain ⟨k, p, _, he⟩ := pathPartition_iff_copies.mpr h
  refine ⟨k, ?_⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective _ he.bijective), Nat.card_prod]
  simp [Nat.mul_comm]

private def cubeBoolIso (q : ℕ) : binaryCube q ≃g SimpleGraph.hypercubeGraph q where
  toFun x i := finTwoEquiv (x i)
  invFun x i := finTwoEquiv.symm (x i)
  left_inv x := by funext i; exact finTwoEquiv.symm_apply_apply (x i)
  right_inv x := by funext i; exact finTwoEquiv.apply_symm_apply (x i)
  map_rel_iff' := by
    intro x y
    rw [SimpleGraph.hypercubeGraph_adj]
    constructor
    · rintro ⟨i, hi, hu⟩
      refine ⟨i, fun h => hi (congrArg finTwoEquiv h), fun j hj => ?_⟩
      apply finTwoEquiv.injective
      by_contra hn
      exact hj (hu j hn)
    · rintro ⟨i, hi, h⟩
      refine ⟨i, fun he => hi (finTwoEquiv.injective he), ?_⟩
      intro j hj
      by_contra hji
      exact hj (congrArg finTwoEquiv (h j hji))

/-- In every odd-dimensional hypercube, a path edge partition forces the path length
to be at most the dimension and to divide the number of edges. -/
public theorem HasPathEdgePartition.hypercubeGraph_necessary {q m : ℕ} (hodd : Odd q)
    (h : (hypercubeGraph q).HasPathEdgePartition m) : m ≤ q ∧ m ∣ q * 2 ^ (q - 1) :=
  cube_necessary hodd.pos hodd ((pathPartition_iff_copies.mpr h).map (cubeBoolIso q).symm)

/-- An odd-dimensional hypercube with `q < 2 ^ 32` admits a path edge partition of
length `m` exactly when `m ≤ q` and `m ∣ q * 2 ^ (q - 1)`. The cutoff belongs to
the copied construction and ensures that the exponent of 2 in a positive admissible
`m` is less than 32. Necessity holds for all odd `q` by
`HasPathEdgePartition.hypercubeGraph_necessary`. Erde proved the full criterion for
all odd `q` in *Decomposing the cube into paths* (arXiv:1310.6776,
Discrete Math. 336 (2014), 41–45). -/
public theorem hasPathEdgePartition_hypercubeGraph_iff (q m : ℕ) (hodd : Odd q)
    (hbound : q < 2 ^ 32) :
    HasPathEdgePartition (hypercubeGraph q) m ↔ m ≤ q ∧ m ∣ q * 2 ^ (q - 1) := by
  refine ⟨HasPathEdgePartition.hypercubeGraph_necessary hodd, fun h => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ((Nat.mul_pos hodd.pos (Nat.pow_pos (by decide))).ne' (zero_dvd_iff.mp h.2)).elim
  · exact pathPartition_iff_copies.mp
      (((binaryCube_pathPartition_iff q m hodd.pos hm hodd hbound).mpr h).map (cubeBoolIso q))

end -- noncomputable section
end SimpleGraph

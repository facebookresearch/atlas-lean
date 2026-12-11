/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourColor.Graph.EdgeContraction
public import MathlibExt.Combinatorics.FourColor.Graph.RotationCount

/-!
# Lifting the darts of a contraction

The darts of `G / xy` lift injectively to darts of `G`: a dart at the merged vertex lifts to the
dart at `x` when its other end is a neighbour of `x`, and to the dart at `y` otherwise. The darts
of `G` that are not lifts are `x → y`, `y → x` and, for every common neighbour `w` of `x` and
`y`, the darts `y → w` and `w → y`. Lifting transports a rotation system of `G / xy` to a pair of
permutations of the darts of `G` whose hypermap is isomorphic to the hypermap of the rotation
system plus fixed darts.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open SimpleGraph Equiv Equiv.Perm Function

variable {V : Type} {G : SimpleGraph V} {x y : V}

open Classical in
/-- The lift of the end `a` of a dart `a → b` of `G / xy`: `a` itself, unless `a` is the merged
vertex, which lifts to `x` if `b` is a neighbour of `x` and to `y` otherwise. -/
noncomputable def liftVertex (G : SimpleGraph V) (x y : V) (a b : {v // v ≠ y}) : V :=
  if (a : V) = x then (if G.Adj x b then x else y) else a

/-- An end $a$ other than the merged vertex lifts to itself. -/
theorem liftVertex_of_ne {a b : {v // v ≠ y}} (ha : (a : V) ≠ x) : liftVertex G x y a b = a := by
  classical
  simp [liftVertex, ha]

/-- The merged end $a$ of $a \to b$ lifts to $x$ when $b$ is a neighbour of $x$. -/
theorem liftVertex_of_eq_of_adj {a b : {v // v ≠ y}} (ha : (a : V) = x) (h : G.Adj x b) :
    liftVertex G x y a b = x := by
  classical
  simp [liftVertex, ha, h]

/-- The merged end $a$ of $a \to b$ lifts to $y$ when $b$ is not a neighbour of $x$. -/
theorem liftVertex_of_eq_of_not_adj {a b : {v // v ≠ y}} (ha : (a : V) = x) (h : ¬ G.Adj x b) :
    liftVertex G x y a b = y := by
  classical
  simp [liftVertex, ha, h]

/-- The lift of an end contracts back to it. -/
theorem contractMap_liftVertex (hxy : x ≠ y) (a b : {v // v ≠ y}) :
    contractMap hxy (liftVertex G x y a b) = a := by
  by_cases ha : (a : V) = x
  · by_cases h : G.Adj x b
    · rw [liftVertex_of_eq_of_adj ha h, contractMap_of_ne hxy hxy]
      exact Subtype.ext ha.symm
    · rw [liftVertex_of_eq_of_not_adj ha h, contractMap_y]
      exact Subtype.ext ha.symm
  · rw [liftVertex_of_ne ha, contractMap_of_ne hxy a.2]

/-- The lifts $\hat a, \hat b$ of the ends of a dart $a \to b$ of $G / xy$ are adjacent in $G$. -/
theorem liftVertex_adj (hxy : G.Adj x y) (t : (contractEdge G x y).Dart) :
    G.Adj (liftVertex G x y t.fst t.snd) (liftVertex G x y t.snd t.fst) := by
  have hne := G.ne_of_adj hxy
  have h := t.adj
  by_cases hu : (t.fst : V) = x
  · have hfst : t.fst = ⟨x, hne⟩ := Subtype.ext hu
    rw [hfst] at h
    obtain ⟨hv, hor⟩ := (contractEdge_adj_merged hne).mp h
    rw [liftVertex_of_ne (a := t.snd) hv]
    by_cases ha : G.Adj x t.snd
    · rw [liftVertex_of_eq_of_adj hu ha]
      exact ha
    · rw [liftVertex_of_eq_of_not_adj hu ha]
      exact hor.resolve_left ha
  · by_cases hv : (t.snd : V) = x
    · have hsnd : t.snd = ⟨x, hne⟩ := Subtype.ext hv
      have h' := h.symm
      rw [hsnd] at h'
      obtain ⟨_, hor⟩ := (contractEdge_adj_merged hne).mp h'
      rw [liftVertex_of_ne (a := t.fst) hu]
      by_cases ha : G.Adj x t.fst
      · rw [liftVertex_of_eq_of_adj hv ha]
        exact ha.symm
      · rw [liftVertex_of_eq_of_not_adj hv ha]
        exact (hor.resolve_left ha).symm
    · rw [liftVertex_of_ne hu, liftVertex_of_ne hv]
      exact (contractEdge_adj_of_ne hu hv).mp h

/-- **Lift of a dart of the contraction.** The dart $\hat a \to \hat b$ of $G$ over a dart
$a \to b$ of $G / xy$, where $\hat a$ is $a$ unless $a$ is the merged vertex, in which case
$\hat a = x$ if $b$ is a neighbour of $x$ and $\hat a = y$ otherwise. -/
noncomputable def liftDart (hxy : G.Adj x y) (t : (contractEdge G x y).Dart) : G.Dart :=
  ⟨(liftVertex G x y t.fst t.snd, liftVertex G x y t.snd t.fst), liftVertex_adj hxy t⟩

variable (hxy : G.Adj x y)

/-- The tail of the lift of $a \to b$ is $\hat a$. -/
theorem liftDart_fst (t : (contractEdge G x y).Dart) :
    (liftDart hxy t).fst = liftVertex G x y t.fst t.snd := rfl

/-- The head of the lift of $a \to b$ is $\hat b$. -/
theorem liftDart_snd (t : (contractEdge G x y).Dart) :
    (liftDart hxy t).snd = liftVertex G x y t.snd t.fst := rfl

/-- Lifting commutes with reversal: $\widehat{\bar t} = \overline{\hat t}$. -/
theorem liftDart_symm (t : (contractEdge G x y).Dart) :
    liftDart hxy t.symm = (liftDart hxy t).symm := rfl

/-- Contracting the tail of the lift of $t$ gives the tail of $t$: $\pi(\hat t_0) = t_0$. -/
theorem contractMap_liftDart_fst (t : (contractEdge G x y).Dart) :
    contractMap (G.ne_of_adj hxy) (liftDart hxy t).fst = t.fst :=
  contractMap_liftVertex _ _ _

/-- Lifting darts of $G / xy$ to darts of $G$ is injective. -/
theorem liftDart_injective : Injective (liftDart hxy) := by
  intro t t' h
  have h1 := congrArg (fun d : G.Dart => contractMap (G.ne_of_adj hxy) d.fst) h
  have h2 := congrArg (fun d : G.Dart => contractMap (G.ne_of_adj hxy) d.snd) h
  simp only [liftDart_fst, liftDart_snd, contractMap_liftVertex] at h1 h2
  exact Dart.ext _ _ (Prod.ext h1 h2)

/-- The dart `x → y`. -/
def dartXY : G.Dart := ⟨(x, y), hxy⟩

/-- The dart `y → x`. -/
def dartYX : G.Dart := ⟨(y, x), hxy.symm⟩

/-- **Darts that are not lifts.** Every dart of $G$ is a lift, or $x \to y$, or $y \to x$, or
leaves $y$ towards a neighbour of $x$, or enters $y$ from a neighbour of $x$. -/
theorem mem_range_liftDart_or (δ : G.Dart) :
    δ ∈ Set.range (liftDart hxy) ∨ δ = dartXY hxy ∨ δ = dartYX hxy ∨
      (δ.fst = y ∧ G.Adj x δ.snd) ∨ (δ.snd = y ∧ G.Adj δ.fst x) := by
  have hne := G.ne_of_adj hxy
  obtain ⟨⟨u, v⟩, huv⟩ := δ
  simp only at huv
  have hmk : ∀ (a b : {w // w ≠ y}) (hab : (contractEdge G x y).Adj a b),
      liftVertex G x y a b = u → liftVertex G x y b a = v →
      (⟨(u, v), huv⟩ : G.Dart) ∈ Set.range (liftDart hxy) := by
    intro a b hab h1 h2
    refine ⟨⟨(a, b), hab⟩, Dart.ext _ _ (Prod.ext ?_ ?_)⟩
    · exact h1
    · exact h2
  by_cases hu : u = y
  · subst hu
    by_cases hv : v = x
    · subst hv
      exact Or.inr (Or.inr (Or.inl rfl))
    by_cases hxv : G.Adj x v
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hxv⟩)))
    · left
      have hvy : v ≠ u := G.ne_of_adj huv |>.symm
      refine hmk ⟨x, hne⟩ ⟨v, hvy⟩ ((contractEdge_adj_merged hne).mpr ⟨hv, Or.inr huv⟩) ?_ ?_
      · exact liftVertex_of_eq_of_not_adj rfl hxv
      · exact liftVertex_of_ne (a := ⟨v, hvy⟩) hv
  by_cases hv : v = y
  · subst hv
    by_cases hu' : u = x
    · subst hu'
      exact Or.inr (Or.inl rfl)
    by_cases hxu : G.Adj u x
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hxu⟩)))
    · left
      refine hmk ⟨u, hu⟩ ⟨x, hne⟩
        ((contractEdge_adj_merged hne).mpr ⟨hu', Or.inr huv.symm⟩).symm ?_ ?_
      · exact liftVertex_of_ne (a := ⟨u, hu⟩) hu'
      · exact liftVertex_of_eq_of_not_adj rfl (fun h => hxu h.symm)
  left
  by_cases hux : u = x
  · subst hux
    refine hmk ⟨u, hu⟩ ⟨v, hv⟩ ((contractEdge_adj_merged hne).mpr
      ⟨(G.ne_of_adj huv).symm, Or.inl huv⟩) ?_ ?_
    · exact liftVertex_of_eq_of_adj rfl huv
    · exact liftVertex_of_ne (a := ⟨v, hv⟩) (G.ne_of_adj huv).symm
  by_cases hvx : v = x
  · subst hvx
    refine hmk ⟨u, hu⟩ ⟨v, hv⟩ ((contractEdge_adj_merged hne).mpr
      ⟨hux, Or.inl huv.symm⟩).symm ?_ ?_
    · exact liftVertex_of_ne (a := ⟨u, hu⟩) hux
    · exact liftVertex_of_eq_of_adj rfl huv.symm
  refine hmk ⟨u, hu⟩ ⟨v, hv⟩ ((contractEdge_adj_of_ne hux hvx).mpr huv) ?_ ?_
  · exact liftVertex_of_ne (a := ⟨u, hu⟩) hux
  · exact liftVertex_of_ne (a := ⟨v, hv⟩) hvx

/-- A lift never ends at `y` when it starts at a neighbour of `x`, and never starts at `y` when it
ends at a neighbour of `x`; in particular `x → y` and `y → x` are not lifts. -/
theorem liftDart_fst_eq_y {t : (contractEdge G x y).Dart} (h : (liftDart hxy t).fst = y) :
    ¬ G.Adj x (liftDart hxy t).snd ∧ (liftDart hxy t).snd ≠ x := by
  rw [liftDart_fst] at h
  by_cases hu : (t.fst : V) = x
  · by_cases ha : G.Adj x t.snd
    · rw [liftVertex_of_eq_of_adj hu ha] at h
      exact absurd h (G.ne_of_adj hxy)
    · have hv : (t.snd : V) ≠ x := fun hv => by
        have := t.adj
        rw [show t.fst = t.snd from Subtype.ext (hu.trans hv.symm)] at this
        exact (contractEdge G x y).irrefl this
      rw [liftDart_snd, liftVertex_of_ne hv]
      exact ⟨ha, hv⟩
  · rw [liftVertex_of_ne hu] at h
    exact absurd h t.fst.2

/-- A lift ending at $y$ starts at a vertex other than $x$ that is not a neighbour of $x$. -/
theorem liftDart_snd_eq_y {t : (contractEdge G x y).Dart} (h : (liftDart hxy t).snd = y) :
    ¬ G.Adj (liftDart hxy t).fst x ∧ (liftDart hxy t).fst ≠ x := by
  have := liftDart_fst_eq_y hxy (t := t.symm) (by rw [liftDart_symm]; exact h)
  rw [liftDart_symm] at this
  exact ⟨fun h' => this.1 h'.symm, this.2⟩

/-- The dart $x \to y$ is not a lift. -/
theorem dartXY_notMem_range : dartXY hxy ∉ Set.range (liftDart hxy) := by
  rintro ⟨t, ht⟩
  have h := liftDart_snd_eq_y hxy (t := t) (by rw [ht]; rfl)
  rw [ht] at h
  exact h.2 rfl

/-- The dart $y \to x$ is not a lift. -/
theorem dartYX_notMem_range : dartYX hxy ∉ Set.range (liftDart hxy) := by
  rintro ⟨t, ht⟩
  have h := liftDart_fst_eq_y hxy (t := t) (by rw [ht]; rfl)
  rw [ht] at h
  exact h.2 rfl

/-- A dart $y \to w$ with $w$ a neighbour of $x$ is not a lift. -/
theorem notMem_range_of_fst_eq_y {δ : G.Dart} (hδ : δ.fst = y) (h : G.Adj x δ.snd) :
    δ ∉ Set.range (liftDart hxy) := by
  rintro ⟨t, rfl⟩
  exact (liftDart_fst_eq_y hxy hδ).1 h

/-- A dart $w \to y$ with $w$ a neighbour of $x$ is not a lift. -/
theorem notMem_range_of_snd_eq_y {δ : G.Dart} (hδ : δ.snd = y) (h : G.Adj δ.fst x) :
    δ ∉ Set.range (liftDart hxy) := by
  rintro ⟨t, rfl⟩
  exact (liftDart_snd_eq_y hxy hδ).1 h

end MetaMathlibExt.FourColor

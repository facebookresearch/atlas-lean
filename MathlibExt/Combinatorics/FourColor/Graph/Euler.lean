/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourColor.Hypermap

/-!
# Euler counts of hypermaps given by two permutations

A pair of permutations `e`, `n` of a finite type defines the hypermap `Hypermap.ofPerms e n`
with `edge = e`, `node = n` and `face = n⁻¹ ∘ e⁻¹`, whose face orbits are the orbits of `e * n`.
We bound how the right-hand side `eulerRhs` of the Euler formula changes under three local
operations, each a product with a few transpositions:

* `eulerRhs_addEdge`: joining two corners of one face by a new edge made of two darts that were
  fixed by both permutations lowers `eulerRhs` by at most `4`;
* `eulerRhs_expand`: splitting a node cycle into two and joining the two parts by a new edge
  (the inverse of an edge contraction) lowers `eulerRhs` by at most `4`;
* `eulerRhs_split`: splitting a node cycle at two darts of one face raises `eulerRhs` by `2`.

Together with the Euler inequality `even_genus`, the first two show that these operations keep
a hypermap planar, and the third detects cut vertices of planar maps.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open Equiv Equiv.Perm

variable {α : Type} [Fintype α] [DecidableEq α]

/-- **The hypermap of two permutations.** For permutations $e, n$ of a finite type, the hypermap
with `edge` $= e$, `node` $= n$ and `face` $= n^{-1} \circ e^{-1}$. -/
def Hypermap.ofPerms (e n : Perm α) : Hypermap where
  Dart := α
  edge := e
  node := n
  face x := n.symm (e.symm x)
  node_face_edge x := by simp

namespace Hypermap

variable (e n : Perm α)

/-- The edge permutation of $\mathrm{ofPerms}(e, n)$ is $e$. -/
theorem ofPerms_edgePerm : (ofPerms e n).edgePerm = e := by
  ext
  rfl

/-- The node permutation of $\mathrm{ofPerms}(e, n)$ is $n$. -/
theorem ofPerms_nodePerm : (ofPerms e n).nodePerm = n := by
  ext
  rfl

/-- The face permutation of $\mathrm{ofPerms}(e, n)$ is $(e n)^{-1}$. -/
theorem ofPerms_facePerm : (ofPerms e n).facePerm = (e * n)⁻¹ := by
  ext
  rfl

/-- The Euler right-hand side of $\mathrm{ofPerms}(e, n)$ is $\#e + \#n + \#(e n)$, where $\#$
counts cycles. -/
theorem eulerRhs_ofPerms :
    (ofPerms e n).eulerRhs = numOrbits e + numOrbits n + numOrbits (e * n) := by
  rw [eulerRhs, ofPerms_edgePerm, ofPerms_nodePerm, ofPerms_facePerm]
  change numOrbits e + numOrbits n + numOrbits ((e * n)⁻¹ : Perm α) = _
  rw [numOrbits_inv]

/-- The Euler left-hand side of $\mathrm{ofPerms}(e, n)$ is $2c + \#\alpha$, where $c$ is the number
of components. -/
theorem eulerLhs_ofPerms :
    (ofPerms e n).eulerLhs = 2 * (ofPerms e n).numComponents + Fintype.card α :=
  rfl

/-- A hypermap all of whose darts are linked to one dart has at most one component. -/
theorem numComponents_le_one_of_forall (G : Hypermap) (x₀ : G.Dart)
    (h : ∀ x, Relation.EqvGen G.glink x x₀) : G.numComponents ≤ 1 := by
  unfold numComponents
  refine Finite.card_le_one_iff_subsingleton.mpr ⟨fun q₁ q₂ => ?_⟩
  induction q₁ using Quotient.inductionOn with
  | h x =>
    induction q₂ using Quotient.inductionOn with
    | h y => exact Quotient.sound ((h x).trans _ _ _ (h y).symm)

/-- A hypermap with at least one dart has at least one component. -/
theorem one_le_numComponents (G : Hypermap) (x₀ : G.Dart) : 1 ≤ G.numComponents := by
  unfold numComponents
  have : Nonempty (Quotient (Relation.EqvGen.setoid G.glink)) := ⟨⟦x₀⟧⟩
  exact Nat.card_pos

end Hypermap

section Transpositions

variable {α : Type*} [DecidableEq α] [Finite α]

/-! ### Transpositions -/

/-- Composing with a transposition lowers the number of orbits by at most one. -/
theorem numOrbits_le_mul_swap (σ : Perm α) (a b : α) :
    numOrbits σ ≤ numOrbits (σ * swap a b) + 1 := by
  by_cases h : σ.SameCycle a b
  · by_cases hab : a = b
    · subst hab
      rw [swap_self, ← Equiv.Perm.one_def, mul_one]
      omega
    · rw [numOrbits_mul_swap_of_sameCycle h hab]
      omega
  · have := numOrbits_mul_swap_of_not_sameCycle h
    omega

/-- Merging two cycles keeps the points of each old cycle together. -/
theorem sameCycle_mul_swap_of_not_sameCycle {σ : Perm α} {a b : α} (h : ¬ σ.SameCycle a b)
    {x y : α} (hxy : σ.SameCycle x y) : (σ * swap a b).SameCycle x y := by
  rw [mul_swap_eq_swap_mul]
  exact (sameCycle_swap_mul_iff (fun h' => h h'.of_apply_left.of_apply_right) x y).mpr
    (Or.inl hxy)

/-- Merging the cycles of `a` and `b` puts `a` and `b` in one cycle. -/
theorem sameCycle_mul_swap_self {σ : Perm α} {a b : α} (h : ¬ σ.SameCycle a b) :
    (σ * swap a b).SameCycle a b := by
  rw [mul_swap_eq_swap_mul]
  exact (sameCycle_swap_mul_iff (fun h' => h h'.of_apply_left.of_apply_right) a b).mpr
    (Or.inr ⟨Or.inl (SameCycle.refl σ a).apply_right, Or.inr (SameCycle.refl σ b).apply_right⟩)

omit [DecidableEq α] [Finite α] in
/-- A fixed point lies in a cycle of its own. -/
theorem not_sameCycle_of_fixed {σ : Perm α} {p x : α} (hp : σ p = p) (hx : x ≠ p) :
    ¬ σ.SameCycle p x := fun h => hx (h.eq_of_left hp).symm

omit [DecidableEq α] in
/-- If `σ` swaps `p` and `q`, the cycle of `p` is `{p, q}`. -/
theorem eq_or_eq_of_sameCycle_of_swap {σ : Perm α} {p q x : α} (hp : σ p = q) (hq : σ q = p)
    (h : σ.SameCycle p x) : x = p ∨ x = q := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    rcases ih with h | h <;> rw [h]
    · exact Or.inr hp
    · exact Or.inl hq

omit [Finite α] in
/-- A transposition of two fixed points commutes with the permutation. -/
theorem swap_mul_eq_mul_swap_of_fixed (σ : Perm α) {p q : α} (hp : σ p = p) (hq : σ q = q) :
    swap p q * σ = σ * swap p q := by
  rw [mul_swap_eq_swap_mul, hp, hq]

/-! ### Euler counts under local operations -/

/-- **Adding an edge inside a face.** Let $p \ne q$ be fixed by $e$ and $n$, and let $a, b$ be
other darts in one orbit of $e n$. Joining $p, q$ by $e$ and inserting $p$ after $a$ and $q$
after $b$ in their $n$-cycles lowers the Euler sum $\#e + \#n + \#(e n)$ by at most $4$. -/
theorem eulerRhs_addEdge (e n : Perm α) {p q a b : α} (hep : e p = p) (hnp : n p = p)
    (heq : e q = q) (hnq : n q = q) (hpq : p ≠ q) (hap : a ≠ p) (haq : a ≠ q) (hbq : b ≠ q)
    (hab : (e * n).SameCycle a b) :
    numOrbits e + numOrbits n + numOrbits (e * n) ≤
      numOrbits (e * swap p q) + numOrbits (n * swap a p * swap b q) +
        numOrbits ((e * swap p q) * (n * swap a p * swap b q)) + 4 := by
  have he := numOrbits_le_mul_swap e p q
  have hn₁ := numOrbits_le_mul_swap n a p
  have hn₂ := numOrbits_le_mul_swap (n * swap a p) b q
  set π := e * n with hπ
  have hface : (e * swap p q) * (n * swap a p * swap b q) =
      π * swap p q * swap a p * swap b q := by
    have hcomm := swap_mul_eq_mul_swap_of_fixed n hnp hnq
    calc (e * swap p q) * (n * swap a p * swap b q) = e * (swap p q * n) * swap a p * swap b q := by
          simp only [mul_assoc]
      _ = π * swap p q * swap a p * swap b q := by rw [hcomm, hπ]; simp only [mul_assoc]
  rw [hface]
  have hπp : π p = p := by simp [hπ, hnp, hep]
  have hπq : π q = q := by simp [hπ, hnq, heq]
  set π₁ := π * swap p q with hπ₁
  have h₁ : numOrbits π ≤ numOrbits π₁ + 1 := numOrbits_le_mul_swap π p q
  have hnpq : ¬ π.SameCycle p q := not_sameCycle_of_fixed hπp hpq.symm
  have hπ₁p : π₁ p = q := by simp [hπ₁, hπq]
  have hπ₁q : π₁ q = p := by simp [hπ₁, hπp]
  have hπ₁ab : π₁.SameCycle a b := sameCycle_mul_swap_of_not_sameCycle hnpq hab
  have hπ₁pq : π₁.SameCycle p q := sameCycle_mul_swap_self hnpq
  set π₂ := π₁ * swap a p with hπ₂
  have h₂ : numOrbits π₁ ≤ numOrbits π₂ + 1 := numOrbits_le_mul_swap π₁ a p
  have hnap : ¬ π₁.SameCycle a p := by
    intro h
    rcases eq_or_eq_of_sameCycle_of_swap hπ₁p hπ₁q h.symm with h | h
    exacts [hap h, haq h]
  have hπ₂bq : π₂.SameCycle b q :=
    ((sameCycle_mul_swap_of_not_sameCycle hnap hπ₁ab).symm.trans
      (sameCycle_mul_swap_self hnap)).trans (sameCycle_mul_swap_of_not_sameCycle hnap hπ₁pq)
  have h₃ : numOrbits (π₂ * swap b q) = numOrbits π₂ + 1 :=
    numOrbits_mul_swap_of_sameCycle hπ₂bq hbq
  omega

/-- **Expanding a node into an edge.** Let $d \ne d'$ be fixed by $e$ and $n$, and let $a, b$ be
darts in one $n$-cycle with $a \ne d$, $a \ne d'$ and $b \ne d'$. Joining $d, d'$ by $e$,
inserting $d$ after $a$ and $d'$ after $b$, and then exchanging $d$ and $d'$ (which splits the
cycle into the part from $n(b)$ to $a$, closed by $d$, and the part from $n(a)$ to $b$, closed by
$d'$) lowers the Euler sum $\#e + \#n + \#(e n)$ by at most $4$. -/
theorem eulerRhs_expand (e n : Perm α) {d d' a b : α} (hed : e d = d) (hnd : n d = d)
    (hed' : e d' = d') (hnd' : n d' = d') (hdd' : d ≠ d') (had : a ≠ d) (had' : a ≠ d')
    (hbd' : b ≠ d') (hab : n.SameCycle a b) :
    numOrbits e + numOrbits n + numOrbits (e * n) ≤
      numOrbits (e * swap d d') + numOrbits (n * swap a d * swap b d' * swap d d') +
        numOrbits ((e * swap d d') * (n * swap a d * swap b d' * swap d d')) + 4 := by
  have he := numOrbits_le_mul_swap e d d'
  -- the node permutation
  have hn₁ : numOrbits n ≤ numOrbits (n * swap a d) + 1 := numOrbits_le_mul_swap n a d
  have hnad : ¬ n.SameCycle a d := fun h => had (not_sameCycle_of_fixed hnd had |>.elim h.symm)
  set n₁ := n * swap a d with hn₁def
  have hn₁ad : n₁.SameCycle a d := sameCycle_mul_swap_self hnad
  have hn₁ab : n₁.SameCycle a b := sameCycle_mul_swap_of_not_sameCycle hnad hab
  have hn₁d' : n₁ d' = d' := by
    simp only [hn₁def, Perm.mul_apply, swap_apply_of_ne_of_ne had'.symm hdd'.symm, hnd']
  have hn₂ : numOrbits n₁ ≤ numOrbits (n₁ * swap b d') + 1 := numOrbits_le_mul_swap n₁ b d'
  have hnbd' : ¬ n₁.SameCycle b d' := fun h =>
    not_sameCycle_of_fixed hn₁d' hbd' h.symm
  set n₂ := n₁ * swap b d' with hn₂def
  have hn₂dd' : n₂.SameCycle d d' :=
    ((sameCycle_mul_swap_of_not_sameCycle hnbd' (hn₁ad.symm.trans hn₁ab)).trans
      (sameCycle_mul_swap_self hnbd'))
  have hn₃ : numOrbits (n₂ * swap d d') = numOrbits n₂ + 1 :=
    numOrbits_mul_swap_of_sameCycle hn₂dd' hdd'
  -- the face permutation
  set π := e * n with hπ
  have hface : (e * swap d d') * (n₂ * swap d d') =
      π * swap d d' * swap a d * swap b d' * swap d d' := by
    have hcomm := swap_mul_eq_mul_swap_of_fixed n hnd hnd'
    calc (e * swap d d') * (n₂ * swap d d') =
        e * (swap d d' * n) * swap a d * swap b d' * swap d d' := by
          simp only [hn₂def, hn₁def, mul_assoc]
      _ = π * swap d d' * swap a d * swap b d' * swap d d' := by
          rw [hcomm, hπ]; simp only [mul_assoc]
  rw [hface]
  have hπd : π d = d := by simp [hπ, hnd, hed]
  have hπd' : π d' = d' := by simp [hπ, hnd', hed']
  set π₁ := π * swap d d' with hπ₁
  have h₁ : numOrbits π ≤ numOrbits π₁ + 1 := numOrbits_le_mul_swap π d d'
  have hndd' : ¬ π.SameCycle d d' := not_sameCycle_of_fixed hπd hdd'.symm
  have hπ₁d : π₁ d = d' := by simp [hπ₁, hπd']
  have hπ₁d' : π₁ d' = d := by simp [hπ₁, hπd]
  have hπ₁dd' : π₁.SameCycle d d' := sameCycle_mul_swap_self hndd'
  set π₂ := π₁ * swap a d with hπ₂
  have h₂ : numOrbits π₁ ≤ numOrbits π₂ + 1 := numOrbits_le_mul_swap π₁ a d
  have hnad₁ : ¬ π₁.SameCycle a d := by
    intro h
    rcases eq_or_eq_of_sameCycle_of_swap hπ₁d hπ₁d' h.symm with h | h
    exacts [had h, had' h]
  have hπ₂dd' : π₂.SameCycle d d' := sameCycle_mul_swap_of_not_sameCycle hnad₁ hπ₁dd'
  set π₃ := π₂ * swap b d' with hπ₃
  by_cases hbd'₂ : π₂.SameCycle b d'
  · have h₃ : numOrbits π₃ = numOrbits π₂ + 1 := numOrbits_mul_swap_of_sameCycle hbd'₂ hbd'
    have h₄ : numOrbits π₃ ≤ numOrbits (π₃ * swap d d') + 1 := numOrbits_le_mul_swap π₃ d d'
    omega
  · have h₃ : numOrbits π₃ + 1 = numOrbits π₂ := numOrbits_mul_swap_of_not_sameCycle hbd'₂
    have hπ₃dd' : π₃.SameCycle d d' := sameCycle_mul_swap_of_not_sameCycle hbd'₂ hπ₂dd'
    have h₄ : numOrbits (π₃ * swap d d') = numOrbits π₃ + 1 :=
      numOrbits_mul_swap_of_sameCycle hπ₃dd' hdd'
    omega

/-- The node count of the expansion in `eulerRhs_expand`: one cycle fewer than `n`, the two new
fixed points `d, d'` being absorbed. -/
theorem numOrbits_expand (n : Perm α) {d d' a b : α} (hnd : n d = d) (hnd' : n d' = d')
    (hdd' : d ≠ d') (had : a ≠ d) (had' : a ≠ d') (hbd' : b ≠ d') (hab : n.SameCycle a b) :
    numOrbits (n * swap a d * swap b d' * swap d d') + 1 = numOrbits n := by
  have hnad : ¬ n.SameCycle a d := fun h => had (not_sameCycle_of_fixed hnd had |>.elim h.symm)
  have h₁ : numOrbits (n * swap a d) + 1 = numOrbits n := numOrbits_mul_swap_of_not_sameCycle hnad
  have hn₁ad : (n * swap a d).SameCycle a d := sameCycle_mul_swap_self hnad
  have hn₁ab : (n * swap a d).SameCycle a b := sameCycle_mul_swap_of_not_sameCycle hnad hab
  have hn₁d' : (n * swap a d) d' = d' := by
    simp only [Perm.mul_apply, swap_apply_of_ne_of_ne had'.symm hdd'.symm, hnd']
  have hnbd' : ¬ (n * swap a d).SameCycle b d' := fun h =>
    not_sameCycle_of_fixed hn₁d' hbd' h.symm
  have h₂ : numOrbits (n * swap a d * swap b d') + 1 = numOrbits (n * swap a d) :=
    numOrbits_mul_swap_of_not_sameCycle hnbd'
  have hn₂dd' : (n * swap a d * swap b d').SameCycle d d' :=
    ((sameCycle_mul_swap_of_not_sameCycle hnbd' (hn₁ad.symm.trans hn₁ab)).trans
      (sameCycle_mul_swap_self hnbd'))
  have h₃ : numOrbits (n * swap a d * swap b d' * swap d d') =
      numOrbits (n * swap a d * swap b d') + 1 := numOrbits_mul_swap_of_sameCycle hn₂dd' hdd'
  omega

/-- **Splitting a node at two darts of one face.** If $a \ne b$ lie in one $n$-cycle and in one
orbit of $e n$, then replacing $n$ by $n \cdot (a\ b)$ raises the Euler sum by $2$. -/
theorem eulerRhs_split (e n : Perm α) {a b : α} (hab : a ≠ b) (hn : n.SameCycle a b)
    (hf : (e * n).SameCycle a b) :
    numOrbits e + numOrbits (n * swap a b) + numOrbits (e * (n * swap a b)) =
      numOrbits e + numOrbits n + numOrbits (e * n) + 2 := by
  rw [← mul_assoc, numOrbits_mul_swap_of_sameCycle hn hab, numOrbits_mul_swap_of_sameCycle hf hab]
  omega

end Transpositions

end MetaMathlibExt.FourColor

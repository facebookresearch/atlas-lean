/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.Nilpotent.LowerCentralSeries
public import MathlibExt.GroupTheory.UpperCompositionFactorsKourovka11Problem57
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.LinearCombination
import Mathlib.GroupTheory.Nilpotent


/-!
# Automorphism groups of class-two groups of prime exponent (Kourovka 4.38)

Kourovka Notebook Problem 4.38 (V. D. Mazurov) asks for the composition factors of the automorphism
groups of finite groups of prime exponent and nilpotency class `2`. The main result,
`everySimpleGroupCompositionFactorOfAutClassTwo_holds`, says that every finite simple group `S`
occurs: there are a prime `p` and a finite group `G` of exponent `p` and class exactly `2` such that
`S` is a composition factor of `Aut(G)`. Here `p = 3` for every `S`, and `Aut(G)` maps onto `S`,
so `S` is a homomorphic image of the subnormal subgroup `⊤`.

## Proof outline

The construction is explicit and does not use the classification of finite simple groups.

* For a relation `Γ` on a finite set `X` ("does not commute"), `HG Γ` is
  `(X → ZMod 3) × (X → X → ZMod 3)` with `(v, w) * (v', w') = (v + v', w + w' + β v v')`, where
  `β v v' a b = v a * v' b` if `Γ a b` and `0` otherwise. It has exponent `3`, and `(v, w)`
  commutes with `(v', w')` if and only if `v a * v' b = v' a * v b` whenever `Γ a b`. The elements
  with `v = 0` are central, so the class is at most `2`.
* Suppose `Γ` is symmetric and irreflexive, every vertex has a `Γ`-neighbour, and the graph `K`
  of distinct vertices not related by `Γ` has no triangles and no `4`-cycles (`Rigid`). The
  centralizer of the generator `xs u` (with `v = e_u`, `w = 0`) has `3 ^ ν u * |W|` elements,
  where `ν u` is the size of the closed `K`-neighbourhood of `u` and `W = X → X → ZMod 3`, while
  an element whose `v` has two nonzero coordinates has at most `9 * |W|`. So an automorphism `φ`
  maps `xs u` with `ν u > 2` to an element whose `v` is a nonzero multiple of a basis vector
  `e_(σ u)` with `ν (σ u) = ν u`; the map `σ` preserves `K`-adjacency and satisfies
  `σ_(φ₁ * φ₂) u = σ_φ₁ (σ_φ₂ u)`.
* The graph `KX` built from `S` has vertices `main g`, `tail g s` and `mid g s` for `g s : S`,
  the paths `main g — tail g s — mid g s — main (g * s)` for `s ≠ 1`, and pendant leaves: one at
  each `main g` and `3 |S| + 3 i(s)` at `tail g s`, where `i` enumerates `S` (the unused leaf
  slots are isolated vertices). It has no triangles and no `4`-cycles, and the closed
  neighbourhood sizes single out the `main` vertices, the `tail` vertices with a given label `s`
  and the `mid` vertices with `s ≠ 1`. A map preserving these sizes and adjacency acts on the
  `main` vertices as a left multiplication `main g ↦ main (h * g)`.
* The element `h` defines a homomorphism `Aut (HG ΓX) →* S`. It is onto: left multiplication by
  any `s₀` permutes the vertices preserving `KX`, and so induces an automorphism with `h = s₀`.

## References

* E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
  Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 4.38
  (V. D. Mazurov); resolution: P. M. Beletskiĭ, The automorphism groups of finite class-two
  nilpotent groups with prime exponent, Russian Math. Surveys 35 (1980), no. 6, 85-86,
  https://doi.org/10.1070/RM1980v035n06ABEH001977.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AutomorphismGroupCompositionFactorsKourovka4Problem38Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 4.38 (V. D.
Mazurov). UnsolvedMath record UM-00700246 (`KOU-4.38`), dataset ulamai/UnsolvedMath v1.8.0.

The answer recorded in the Archive, "any finite simple group can be such a composition factor", is
stated: every finite simple group `S` is a composition factor of `Aut(G)` for some finite group `G`
of prime exponent `p` (`g^p = 1`) and nilpotency class exactly `2` (`γ₃(G) = 1 ≠ γ₂(G)`, Mathlib's
`lowerCentralSeries` indexed from `γ₁ = ⊤`). A composition factor of a finite group `Q` is a simple
homomorphic image of a subnormal subgroup of `Q` (`IsCompositionFactor` of the Kourovka 11.57 entry,
reused here); the prime may depend on `S`.
-/

open MathlibExt.GroupTheory.UpperCompositionFactorsKourovka11Problem57Wanted

/-- Kourovka 4.38 (V. D. Mazurov), the answer to "classify the composition factors of the
automorphism groups of finite groups of prime exponent and nilpotency class `2`": every finite
simple group `S` is a composition factor of `Aut(G)` for some finite group `G` of prime exponent
`p` and nilpotency class exactly `2` (`γ₃(G) = 1 ≠ γ₂(G)`). -/
def everySimpleGroupCompositionFactorOfAutClassTwo : Prop :=
  ∀ (S : Type) [Group S] [Finite S], IsSimpleGroup S →
    ∃ (p : ℕ) (G : Type) (_ : Group G) (_ : Finite G), p.Prime ∧ (∀ g : G, g ^ p = 1) ∧
      (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥ ∧ (⊤ : Subgroup G).lowerCentralSeries 1 ≠ ⊥ ∧
      IsCompositionFactor S (MulAut G)

section HeisenbergLike

variable {X : Type} (Γ : X → X → Prop)

/-- Elements of the class-two group attached to a relation `Γ`. -/
@[ext]
private structure HG (Γ : X → X → Prop) where
  v : X → ZMod 3
  w : X → X → ZMod 3

open scoped Classical in
private noncomputable def bf (v v' : X → ZMod 3) : X → X → ZMod 3 :=
  fun a b => if Γ a b then v a * v' b else 0

private lemma bf_add_left (v v' v'' : X → ZMod 3) :
    bf Γ (v + v') v'' = bf Γ v v'' + bf Γ v' v'' := by
  funext a b
  simp only [bf, Pi.add_apply]
  split_ifs <;> ring

private lemma bf_add_right (v v' v'' : X → ZMod 3) :
    bf Γ v (v' + v'') = bf Γ v v' + bf Γ v v'' := by
  funext a b
  simp only [bf, Pi.add_apply]
  split_ifs <;> ring

private lemma bf_neg_left (v v' : X → ZMod 3) : bf Γ (-v) v' = -bf Γ v v' := by
  funext a b
  simp only [bf, Pi.neg_apply]
  split_ifs <;> ring

private noncomputable instance : Group (HG Γ) where
  mul x y := ⟨x.v + y.v, x.w + y.w + bf Γ x.v y.v⟩
  mul_assoc x y z := by
    ext1
    · exact add_assoc _ _ _
    · change x.w + y.w + bf Γ x.v y.v + z.w + bf Γ (x.v + y.v) z.v =
        x.w + (y.w + z.w + bf Γ y.v z.v) + bf Γ x.v (y.v + z.v)
      rw [bf_add_left, bf_add_right]
      abel
  one := ⟨0, 0⟩
  one_mul x := by
    ext1
    · exact zero_add _
    · change 0 + x.w + bf Γ 0 x.v = x.w
      funext a b
      simp [bf]
  mul_one x := by
    ext1
    · exact add_zero _
    · change x.w + 0 + bf Γ x.v 0 = x.w
      funext a b
      simp [bf]
  inv x := ⟨-x.v, -x.w + bf Γ x.v x.v⟩
  inv_mul_cancel x := by
    ext1
    · exact neg_add_cancel _
    · change -x.w + bf Γ x.v x.v + x.w + bf Γ (-x.v) x.v = 0
      rw [bf_neg_left]
      abel

private lemma mul_v (x y : HG Γ) : (x * y).v = x.v + y.v := rfl

private lemma mul_w (x y : HG Γ) : (x * y).w = x.w + y.w + bf Γ x.v y.v := rfl

private lemma inv_v (x : HG Γ) : x⁻¹.v = -x.v := rfl

private lemma one_v : (1 : HG Γ).v = 0 := rfl

private lemma pow_v (x : HG Γ) (n : ℕ) : (x ^ n).v = n • x.v := by
  induction n with
  | zero => simp [one_v]
  | succ n ih => rw [pow_succ, mul_v, ih, succ_nsmul]

private lemma pow_three (x : HG Γ) : x ^ 3 = 1 := by
  have h3 : (3 : ZMod 3) = 0 := rfl
  rw [show 3 = 1 + 1 + 1 from rfl, pow_succ, pow_succ, pow_one]
  ext1
  · funext a
    simp only [mul_v, Pi.add_apply, one_v, Pi.zero_apply]
    linear_combination x.v a * h3
  · funext a b
    simp only [mul_w, mul_v, bf, Pi.add_apply]
    change _ = (0 : ZMod 3)
    split_ifs
    · linear_combination (x.w a b + x.v a * x.v b) * h3
    · linear_combination x.w a b * h3

private instance [Finite X] : Finite (HG Γ) :=
  Finite.of_injective (fun x : HG Γ => (x.v, x.w)) (fun x y h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact HG.ext h1 h2)

/-- `v` commutes with `c` with respect to the relation `Γ`. -/
private def commv (v c : X → ZMod 3) : Prop := ∀ a b, Γ a b → v a * c b = c a * v b

private lemma mul_comm_iff (x y : HG Γ) : x * y = y * x ↔ commv Γ x.v y.v := by
  constructor
  · intro h a b hab
    have h1 := congrFun (congrFun (congrArg HG.w h) a) b
    simp only [mul_w, bf, Pi.add_apply, hab, ↓reduceIte] at h1
    linear_combination h1
  · intro h
    ext1
    · exact add_comm _ _
    · funext a b
      simp only [mul_w, bf, Pi.add_apply]
      split_ifs with hab
      · rw [h a b hab]; ring
      · ring

private lemma commv_sub {v c c' : X → ZMod 3} (hc : commv Γ v c) (hc' : commv Γ v c') :
    commv Γ v (c - c') := by
  intro a b hab
  simp only [Pi.sub_apply]
  linear_combination hc a b hab - hc' a b hab

private lemma card_centralizer (x : HG Γ) :
    Nat.card {y : HG Γ // x * y = y * x} =
      Nat.card {c // commv Γ x.v c} * Nat.card (X → X → ZMod 3) := by
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun y => (⟨y.1.v, (mul_comm_iff Γ x y.1).1 y.2⟩, y.1.w)
      invFun := fun p => ⟨⟨p.1.1, p.2⟩, (mul_comm_iff Γ x _).2 p.1.2⟩
      left_inv := fun y => rfl
      right_inv := fun p => rfl }

private lemma card_commv_map (φ : MulAut (HG Γ)) (x : HG Γ) [Finite X] :
    Nat.card {c // commv Γ (φ x).v c} = Nat.card {c // commv Γ x.v c} := by
  have h : Nat.card {y : HG Γ // φ x * y = y * φ x} = Nat.card {y : HG Γ // x * y = y * x} :=
    (Nat.card_congr (φ.toEquiv.subtypeEquiv fun y => by
      change x * y = y * x ↔ φ x * φ y = φ y * φ x
      rw [← map_mul, ← map_mul, φ.injective.eq_iff])).symm
  rw [card_centralizer, card_centralizer] at h
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h

end HeisenbergLike

section Special

variable {X : Type} [DecidableEq X] (Γ : X → X → Prop)

/-- Distinct vertices `a` and `b` with `¬Γ a b` (adjacent in the commuting graph `K`). -/
private def Kr (a b : X) : Prop := a ≠ b ∧ ¬Γ a b

/-- The hypotheses on the non-commuting relation used for the rigidity argument. -/
private structure Rigid : Prop where
  irr : ∀ a, ¬Γ a a
  symm : ∀ a b, Γ a b → Γ b a
  nb : ∀ a, ∃ b, Γ a b
  tri : ∀ a b c, Kr Γ a b → Kr Γ b c → Kr Γ a c → False
  c4 : ∀ a b x y, a ≠ b → Kr Γ a x → Kr Γ b x → Kr Γ a y → Kr Γ b y → x = y

variable {Γ}

private lemma commv_single_iff (hΓ : Rigid Γ) (u : X) {k : ZMod 3} (hk : k ≠ 0)
    (c : X → ZMod 3) : commv Γ (Pi.single u k) c ↔ ∀ b, Γ u b → c b = 0 := by
  constructor
  · intro h b hb
    have hub : b ≠ u := fun e => hΓ.irr u (e ▸ hb)
    have := h u b hb
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hub, mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_left hk
  · intro h a b hab
    by_cases ha : a = u
    · subst ha
      have hba : b ≠ a := fun e => hΓ.irr a (e ▸ hab)
      rw [h b hab, Pi.single_eq_of_ne hba]
      ring
    · rw [Pi.single_eq_of_ne ha, zero_mul]
      by_cases hb : b = u
      · subst hb
        rw [h a (hΓ.symm _ _ hab), zero_mul]
      · rw [Pi.single_eq_of_ne hb, mul_zero]

/-- For a `Rigid` relation `Γ` and `k ≠ 0`, the set of `c : X → ZMod 3` with
`commv Γ (Pi.single u k) c` (the `v`-components of the centralizer of an element with `v`-part
`k • e_u`) has `3 ^ ν u` elements, where `ν u` counts the vertices not related to `u` by `Γ` (`u`
itself among them, as `Γ` is irreflexive). -/
private lemma card_commv_single [Finite X] (hΓ : Rigid Γ) (u : X) {k : ZMod 3} (hk : k ≠ 0) :
    Nat.card {c // commv Γ (Pi.single u k) c} = 3 ^ Nat.card {b // ¬Γ u b} := by
  classical
  rw [show 3 ^ Nat.card {b // ¬Γ u b} = Nat.card ({b // ¬Γ u b} → ZMod 3) by
    rw [Nat.card_fun, Nat.card_zmod]]
  exact Nat.card_congr
    { toFun := fun c b => c.1 b.1
      invFun := fun f => ⟨fun b => if h : Γ u b then 0 else f ⟨b, h⟩,
        (commv_single_iff hΓ u hk _).2 fun b hb => by simp [hb]⟩
      left_inv := fun c => Subtype.ext (funext fun b => by
        by_cases hb : Γ u b
        · simp [hb, (commv_single_iff hΓ u hk _).1 c.2 b hb]
        · simp [hb])
      right_inv := fun f => funext fun b => by simp [b.2] }

omit [DecidableEq X] in
private lemma eq_zero_of_commv {v c : X → ZMod 3} (h : commv Γ v c) {a b : X} (ha : v a ≠ 0)
    (hca : c a = 0) (hab : Γ a b) : c b = 0 := by
  have := h a b hab
  rw [hca, zero_mul] at this
  exact (mul_eq_zero.1 this).resolve_left ha

omit [DecidableEq X] in
/-- If `Γ` is `Rigid` and `v` has two nonzero coordinates, the set of `c : X → ZMod 3` with
`commv Γ v c` (the `v`-components of the centralizer of an element with `v`-part `v`) has at most
`9` elements: such a `c` is determined by two of its coordinates. -/
private lemma card_commv_le [Finite X] (hΓ : Rigid Γ) (v : X → ZMod 3) {u₁ u₂ : X}
    (h12 : u₁ ≠ u₂) (h1 : v u₁ ≠ 0) (h2 : v u₂ ≠ 0) : Nat.card {c // commv Γ v c} ≤ 9 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j : X, ∀ c, commv Γ v c → c u₁ = 0 → c j = 0 → c = 0 := by
    by_cases hΓ12 : Γ u₁ u₂
    · by_cases hz : ∃ z, Kr Γ u₁ z ∧ Kr Γ u₂ z
      · obtain ⟨z, hz1, hz2⟩ := hz
        refine ⟨z, fun c hc hc1 hcz => funext fun b => ?_⟩
        have hc2 : c u₂ = 0 := eq_zero_of_commv hc h1 hc1 hΓ12
        by_cases hb1 : Γ u₁ b
        · exact eq_zero_of_commv hc h1 hc1 hb1
        by_cases hb2 : Γ u₂ b
        · exact eq_zero_of_commv hc h2 hc2 hb2
        by_cases e1 : u₁ = b
        · rw [← e1]; exact hc1
        by_cases e2 : u₂ = b
        · rw [← e2]; exact hc2
        rw [hΓ.c4 u₁ u₂ b z h12 ⟨e1, hb1⟩ ⟨e2, hb2⟩ hz1 hz2]
        exact hcz
      · refine ⟨u₁, fun c hc hc1 _ => funext fun b => ?_⟩
        have hc2 : c u₂ = 0 := eq_zero_of_commv hc h1 hc1 hΓ12
        by_cases hb1 : Γ u₁ b
        · exact eq_zero_of_commv hc h1 hc1 hb1
        by_cases hb2 : Γ u₂ b
        · exact eq_zero_of_commv hc h2 hc2 hb2
        by_cases e1 : u₁ = b
        · rw [← e1]; exact hc1
        by_cases e2 : u₂ = b
        · rw [← e2]; exact hc2
        exact (hz ⟨b, ⟨e1, hb1⟩, ⟨e2, hb2⟩⟩).elim
    · refine ⟨u₂, fun c hc hc1 hc2 => funext fun b => ?_⟩
      by_cases hb1 : Γ u₁ b
      · exact eq_zero_of_commv hc h1 hc1 hb1
      by_cases hb2 : Γ u₂ b
      · exact eq_zero_of_commv hc h2 hc2 hb2
      by_cases e1 : u₁ = b
      · rw [← e1]; exact hc1
      by_cases e2 : u₂ = b
      · rw [← e2]; exact hc2
      exact (hΓ.tri u₁ u₂ b ⟨h12, hΓ12⟩ ⟨e2, hb2⟩ ⟨e1, hb1⟩).elim
  have hinj : Function.Injective (fun c : {c // commv Γ v c} => (c.1 u₁, c.1 j)) := by
    intro c c' h
    obtain ⟨h1', h2'⟩ := Prod.mk.inj h
    have := hj (c.1 - c'.1) (commv_sub Γ c.2 c'.2) (by simp [h1']) (by simp [h2'])
    exact Subtype.ext (sub_eq_zero.1 this)
  calc _ ≤ Nat.card (ZMod 3 × ZMod 3) := Nat.card_le_card_of_injective _ hinj
    _ = 9 := by simp

private lemma eq_single_of_card [Finite X] (hΓ : Rigid Γ) (v : X → ZMod 3) (hv : v ≠ 0)
    (hcard : 9 < Nat.card {c // commv Γ v c}) : ∃ w k, k ≠ 0 ∧ v = Pi.single w k := by
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hv
  refine ⟨w, v w, hw, funext fun b => ?_⟩
  by_cases hb : b = w
  · subst hb
    simp
  · rw [Pi.single_eq_of_ne hb]
    by_contra h
    exact absurd (card_commv_le hΓ v hb h hw) (not_le.2 hcard)

private lemma eq_of_single_eq {w w' : X} {k k' : ZMod 3} (hk : k ≠ 0)
    (h : (Pi.single w k : X → ZMod 3) = Pi.single w' k') : w = w' := by
  by_contra hne
  have := congrFun h w
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
  exact hk this

variable (Γ) in
/-- The generator attached to a vertex. -/
private def xs (u : X) : HG Γ := ⟨Pi.single u 1, 0⟩

omit [DecidableEq X] in
private lemma central_iff (hΓ : Rigid Γ) (x : HG Γ) : (∀ y, x * y = y * x) ↔ x.v = 0 := by
  classical
  constructor
  · intro h
    funext a
    by_contra ha
    obtain ⟨b, hab⟩ := hΓ.nb a
    have hba : b ≠ a := fun e => hΓ.irr a (e ▸ hab)
    have := (mul_comm_iff Γ x (xs Γ b)).1 (h _) a b hab
    simp only [xs, Pi.single_eq_same, Pi.single_eq_of_ne hba.symm, mul_one, zero_mul] at this
    exact ha this
  · intro h y
    rw [mul_comm_iff, h]
    intro a b _
    simp

omit [DecidableEq X] in
private lemma central_map (φ : MulAut (HG Γ)) {x : HG Γ} (hx : ∀ y, x * y = y * x) :
    ∀ y, φ x * y = y * φ x := by
  intro y
  obtain ⟨y', rfl⟩ := φ.surjective y
  rw [← map_mul, ← map_mul, hx]

/-- For a `Rigid` relation `Γ`, an automorphism maps a generator `xs u` with `ν u > 2` to an
element whose `v` is a nonzero multiple of a basis vector `e_w`, with `ν w = ν u`. -/
private lemma aut_xs [Finite X] (hΓ : Rigid Γ) (φ : MulAut (HG Γ)) (u : X)
    (hu : 2 < Nat.card {b // ¬Γ u b}) :
    ∃ w k, k ≠ 0 ∧ (φ (xs Γ u)).v = Pi.single w k ∧
      Nat.card {b // ¬Γ w b} = Nat.card {b // ¬Γ u b} := by
  have hc : Nat.card {c // commv Γ (φ (xs Γ u)).v c} = 3 ^ Nat.card {b // ¬Γ u b} := by
    rw [card_commv_map]
    exact card_commv_single hΓ u one_ne_zero
  have hv : (φ (xs Γ u)).v ≠ 0 := by
    intro h0
    have h1 := central_map φ⁻¹ ((central_iff hΓ _).2 h0)
    rw [MulAut.inv_apply, MulEquiv.symm_apply_apply] at h1
    have h2 := congrFun ((central_iff hΓ _).1 h1) u
    simp [xs] at h2
  obtain ⟨w, k, hk, hw⟩ := eq_single_of_card hΓ _ hv (by
    rw [hc]
    calc 9 < 3 ^ 3 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hu)
  refine ⟨w, k, hk, hw, ?_⟩
  have := card_commv_single hΓ w hk
  rw [← hw, hc] at this
  exact (Nat.pow_right_injective (by norm_num : 2 ≤ 3) this).symm

private lemma xs_comm (hΓ : Rigid Γ) {u u' : X} (h : ¬Γ u u') :
    xs Γ u * xs Γ u' = xs Γ u' * xs Γ u := by
  rw [mul_comm_iff]
  refine (commv_single_iff hΓ u one_ne_zero _).2 fun b hb => ?_
  have : b ≠ u' := fun e => h (e ▸ hb)
  exact Pi.single_eq_of_ne this _

/-- An automorphism of `HG Γ` induced by a permutation of the vertices preserving `Γ`. -/
private noncomputable def permAut (π : X ≃ X) (hπ : ∀ a b, Γ (π a) (π b) ↔ Γ a b) :
    MulAut (HG Γ) where
  toFun x := ⟨fun a => x.v (π.symm a), fun a b => x.w (π.symm a) (π.symm b)⟩
  invFun x := ⟨fun a => x.v (π a), fun a b => x.w (π a) (π b)⟩
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_mul' x y := by
    ext1
    · rfl
    · funext a b
      have hπ' : Γ (π.symm a) (π.symm b) ↔ Γ a b := by
        rw [← hπ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      by_cases h : Γ a b
      · simp [mul_w, bf, h, hπ'.2 h]
      · simp [mul_w, bf, h, mt hπ'.1 h]

private lemma permAut_xs (π : X ≃ X) (hπ : ∀ a b, Γ (π a) (π b) ↔ Γ a b) (u : X) :
    (permAut π hπ (xs Γ u)).v = Pi.single (π u) 1 := by
  funext a
  simp only [permAut, xs, MulEquiv.coe_mk, Equiv.coe_fn_mk, Pi.single_apply,
    Equiv.symm_apply_eq]

end Special

section Sigma

variable {X : Type} [DecidableEq X] [Finite X] {Γ : X → X → Prop}

open scoped Classical in
/-- For a `Rigid` relation `Γ`, the vertex map induced by an automorphism on the vertices `u` with
`ν u > 2`. -/
private noncomputable def σ' (hΓ : Rigid Γ) (φ : MulAut (HG Γ)) (u : X) : X :=
  if hu : 2 < Nat.card {b // ¬Γ u b} then (aut_xs hΓ φ u hu).choose else u

private lemma σ'_spec (hΓ : Rigid Γ) (φ : MulAut (HG Γ)) {u : X}
    (hu : 2 < Nat.card {b // ¬Γ u b}) :
    ∃ k, k ≠ 0 ∧ (φ (xs Γ u)).v = Pi.single (σ' hΓ φ u) k ∧
      Nat.card {b // ¬Γ (σ' hΓ φ u) b} = Nat.card {b // ¬Γ u b} := by
  simp only [σ', hu, ↓reduceDIte]
  exact (aut_xs hΓ φ u hu).choose_spec

private lemma σ'_eq (hΓ : Rigid Γ) (φ : MulAut (HG Γ)) {u : X}
    (hu : 2 < Nat.card {b // ¬Γ u b}) {w : X} {k : ZMod 3}
    (h : (φ (xs Γ u)).v = Pi.single w k) : σ' hΓ φ u = w := by
  obtain ⟨k', hk', h', -⟩ := σ'_spec hΓ φ hu
  exact eq_of_single_eq hk' (h'.symm.trans h)

/-- For a `Rigid` relation `Γ`, the vertex map of an automorphism preserves commuting of vertices
with `ν > 2`. -/
private lemma σ'_adj (hΓ : Rigid Γ) (φ : MulAut (HG Γ)) {u u' : X}
    (hu : 2 < Nat.card {b // ¬Γ u b}) (hu' : 2 < Nat.card {b // ¬Γ u' b}) (h : ¬Γ u u') :
    ¬Γ (σ' hΓ φ u) (σ' hΓ φ u') := by
  obtain ⟨k, hk, hv, -⟩ := σ'_spec hΓ φ hu
  obtain ⟨k', hk', hv', -⟩ := σ'_spec hΓ φ hu'
  have hc := congrArg φ (xs_comm hΓ h)
  rw [map_mul, map_mul, mul_comm_iff, hv, hv', commv_single_iff hΓ _ hk] at hc
  intro hΓ'
  have := hc _ hΓ'
  rw [Pi.single_eq_same] at this
  exact hk' this

/-- For a `Rigid` relation `Γ`, the vertex map of a product of automorphisms is the composite of
their vertex maps on vertices with `ν > 2`. -/
private lemma σ'_mul (hΓ : Rigid Γ) (φ₁ φ₂ : MulAut (HG Γ)) {u : X}
    (hu : 2 < Nat.card {b // ¬Γ u b}) : σ' hΓ (φ₁ * φ₂) u = σ' hΓ φ₁ (σ' hΓ φ₂ u) := by
  obtain ⟨k₂, hk₂, hv₂, hc₂⟩ := σ'_spec hΓ φ₂ hu
  have hu₂ : 2 < Nat.card {b // ¬Γ (σ' hΓ φ₂ u) b} := hc₂ ▸ hu
  obtain ⟨k₁, hk₁, hv₁, -⟩ := σ'_spec hΓ φ₁ hu₂
  have hz : ((xs Γ (σ' hΓ φ₂ u) ^ k₂.val)⁻¹ * φ₂ (xs Γ u)).v = 0 := by
    rw [mul_v, inv_v, pow_v, hv₂]
    change -(k₂.val • (Pi.single (σ' hΓ φ₂ u) 1 : X → ZMod 3)) + _ = 0
    rw [← AddMonoidHom.single_apply, ← map_nsmul, AddMonoidHom.single_apply, nsmul_eq_mul, mul_one,
      ZMod.natCast_zmod_val, neg_add_cancel]
  have hz' := (central_iff hΓ _).1 (central_map φ₁ ((central_iff hΓ _).2 hz))
  rw [map_mul, map_inv, mul_v, inv_v, map_pow, pow_v, hv₁, neg_add_eq_zero] at hz'
  refine σ'_eq hΓ (φ₁ * φ₂) hu (k := k₂.val • k₁) ?_
  rw [MulAut.mul_apply, ← hz']
  exact (map_nsmul (AddMonoidHom.single (fun _ : X => ZMod 3) _) _ _).symm

end Sigma

section Graph

variable (S : Type)

/-- Core vertices of the graph: one vertex `main g` per group element and two vertices `tail g s`,
`mid g s` per pair `(g, s)`; for `s ≠ 1` these lie on the arc `g → g * s`. -/
private inductive Core where
  | main (g : S)
  | tail (g s : S)
  | mid (g s : S)
  deriving DecidableEq, Fintype

variable {S} [Group S]

/-- Adjacency between core vertices: the arc `g → g * s` is the path
`main g — tail g s — mid g s — main (g * s)`, present for `s ≠ 1`. -/
private def Kc : Core S → Core S → Prop
  | .main g, .tail g' s => g' = g ∧ s ≠ 1
  | .tail g s, .main g' => g' = g ∧ s ≠ 1
  | .tail g s, .mid g' s' => g' = g ∧ s' = s ∧ s ≠ 1
  | .mid g' s', .tail g s => g' = g ∧ s' = s ∧ s ≠ 1
  | .mid g s, .main g' => g' = g * s ∧ s ≠ 1
  | .main g', .mid g s => g' = g * s ∧ s ≠ 1
  | _, _ => False

private lemma Kc_symm {a b : Core S} (h : Kc a b) : Kc b a := by
  cases a <;> cases b <;> simp_all [Kc]

private lemma Kc_irrefl (a : Core S) : ¬Kc a a := by
  cases a <;> simp [Kc]

private lemma Kc_tri {a b c : Core S} (hab : Kc a b) (hbc : Kc b c) (hac : Kc a c) : False := by
  cases a <;> cases b <;> cases c <;> simp_all [Kc]

private lemma Kc_c4 {a b x y : Core S} (hab : a ≠ b) (hax : Kc a x) (hbx : Kc b x) (hay : Kc a y)
    (hby : Kc b y) : x = y := by
  cases a <;> cases b <;> cases x <;> cases y <;> simp_all [Kc]

variable [Fintype S]

/-- Number of pendant leaves attached to a core vertex. The leaves at `tail g s` encode `s`. -/
private noncomputable def Lf : Core S → ℕ
  | .main _ => 1
  | .tail _ s => 3 * Fintype.card S + 3 * (Fintype.equivFin S s : ℕ)
  | .mid _ _ => 0

variable (S) in
/-- All vertices: core vertices and (potential) leaves. -/
private abbrev Vx := Core S ⊕ (Core S × Fin (6 * Fintype.card S + 1))

/-- Adjacency of the graph. -/
private def KX : Vx S → Vx S → Prop
  | .inl a, .inl b => Kc a b
  | .inl a, .inr (c, j) => c = a ∧ (j : ℕ) < Lf a
  | .inr (c, j), .inl a => c = a ∧ (j : ℕ) < Lf a
  | .inr _, .inr _ => False

/-- Non-commuting relation: distinct and non-adjacent. -/
private def ΓX (a b : Vx S) : Prop := a ≠ b ∧ ¬KX a b

private lemma KX_symm {a b : Vx S} (h : KX a b) : KX b a := by
  rcases a with a | ⟨a, i⟩ <;> rcases b with b | ⟨b, j⟩
  · exact Kc_symm h
  all_goals simp_all [KX]

private lemma KX_tri {a b c : Vx S} (hab : KX a b) (hbc : KX b c) (hac : KX a c) : False := by
  rcases a with a | ⟨a, i⟩ <;> rcases b with b | ⟨b, j⟩ <;> rcases c with c | ⟨c, k⟩ <;>
    simp only [KX] at hab hbc hac
  · exact Kc_tri hab hbc hac
  all_goals simp_all [Kc_irrefl]

private lemma KX_c4 {a b x y : Vx S} (hab : a ≠ b) (hax : KX a x) (hbx : KX b x) (hay : KX a y)
    (hby : KX b y) : x = y := by
  rcases a with a | ⟨a, i⟩ <;> rcases b with b | ⟨b, j⟩ <;> rcases x with x | ⟨x, k⟩ <;>
    rcases y with y | ⟨y, l⟩ <;> simp only [KX] at hax hbx hay hby
  · exact congrArg Sum.inl (Kc_c4 (fun e => hab (congrArg Sum.inl e)) hax hbx hay hby)
  all_goals simp_all

private lemma KX_of_Kr {a b : Vx S} (h : Kr ΓX a b) : KX a b := by
  by_contra h'
  exact h.2 ⟨h.1, h'⟩

private lemma not_ΓX_of_KX {a b : Vx S} (h : KX a b) : ¬ΓX a b := fun h' => h'.2 h

private lemma not_ΓX_self (a : Vx S) : ¬ΓX a a := fun h => h.1 rfl

private lemma eq_or_KX {a b : Vx S} (h : ¬ΓX a b) : a = b ∨ KX a b := by
  by_cases e : a = b
  · exact Or.inl e
  · exact Or.inr (by by_contra h'; exact h ⟨e, h'⟩)

private lemma main_unique {a : Vx S} {g g' : S} (h : a = .inl (.main g) ∨ KX a (.inl (.main g)))
    (h' : a = .inl (.main g') ∨ KX a (.inl (.main g'))) : g = g' := by
  rcases a with (a | ⟨a, s⟩ | ⟨a, s⟩) | ⟨c, j⟩ <;> simp_all [KX, Kc]

private lemma exists_ΓX [Nontrivial S] (a : Vx S) : ∃ b, ΓX a b := by
  obtain ⟨g₁, g₂, h12⟩ := exists_pair_ne S
  by_contra hcon
  have key : ∀ g, a = .inl (.main g) ∨ KX a (.inl (.main g)) := fun g =>
    eq_or_KX (not_exists.1 hcon (.inl (.main g)))
  exact h12 (main_unique (key g₁) (key g₂))

private lemma rigid [Nontrivial S] : Rigid (ΓX (S := S)) where
  irr a := not_ΓX_self a
  symm _ _ h := ⟨fun e => h.1 e.symm, fun h' => h.2 (KX_symm h')⟩
  nb := exists_ΓX
  tri _ _ _ hab hbc hac := KX_tri (KX_of_Kr hab) (KX_of_Kr hbc) (KX_of_Kr hac)
  c4 _ _ _ _ hab hax hbx hay hby :=
    KX_c4 hab (KX_of_Kr hax) (KX_of_Kr hbx) (KX_of_Kr hay) (KX_of_Kr hby)

private lemma card_le_of_mem {u : Vx S} (F : Finset (Vx S)) (h : ∀ b, ¬ΓX u b → b ∈ F) :
    Nat.card {b // ¬ΓX u b} ≤ F.card :=
  calc Nat.card {b // ¬ΓX u b} ≤ Nat.card F :=
        Nat.card_le_card_of_injective (fun b => ⟨b.1, h b.1 b.2⟩)
          (fun _ _ e => Subtype.ext (by simpa using e))
    _ = F.card := Nat.card_eq_fintype_card.trans (Fintype.card_coe F)

private lemma le_card_of_mem {u : Vx S} (F : Finset (Vx S)) (h : ∀ b ∈ F, ¬ΓX u b) :
    F.card ≤ Nat.card {b // ¬ΓX u b} :=
  calc F.card = Nat.card F := (Nat.card_eq_fintype_card.trans (Fintype.card_coe F)).symm
    _ ≤ _ := Nat.card_le_card_of_injective (fun b => ⟨b.1, h b.1 b.2⟩)
          (fun _ _ e => Subtype.ext (by simpa using e))

omit [Group S] in
private lemma Lf_tail_lt (g s : S) : Lf (.tail g s : Core S) < 6 * Fintype.card S + 1 := by
  have := (Fintype.equivFin S s).isLt
  simp only [Lf]
  omega

private lemma card_main_le (g : S) :
    Nat.card {b // ¬ΓX (.inl (.main g) : Vx S) b} ≤ 2 * Fintype.card S + 2 := by
  classical
  let A : Finset (Vx S) := Finset.univ.image fun s => .inl (.tail g s)
  let B : Finset (Vx S) := Finset.univ.image fun s => .inl (.mid (g * s⁻¹) s)
  refine (card_le_of_mem (insert (.inl (.main g)) (insert (.inr (.main g, ⟨0, by omega⟩))
    (A ∪ B))) fun b hb => ?_).trans ?_
  · rcases eq_or_KX hb with e | hk
    · simp [← e]
    rcases b with (b | ⟨b, s⟩ | ⟨b, s⟩) | ⟨c, j⟩ <;> simp only [KX, Kc] at hk
    · obtain ⟨rfl, -⟩ := hk
      simp [A]
    · obtain ⟨rfl, -⟩ := hk
      simp [B]
    · obtain ⟨rfl, hj⟩ := hk
      simp only [Lf] at hj
      have : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.1 hj)
      simp [this]
  · have h1 := Finset.card_insert_le (Sum.inl (Core.main g) : Vx S)
      (insert (.inr (.main g, ⟨0, by omega⟩)) (A ∪ B))
    have h2 := Finset.card_insert_le (Sum.inr (Core.main g, ⟨0, by omega⟩) : Vx S) (A ∪ B)
    have h3 := Finset.card_union_le A B
    have h4 : A.card ≤ Fintype.card S := Finset.card_image_le.trans (by simp)
    have h5 : B.card ≤ Fintype.card S := Finset.card_image_le.trans (by simp)
    omega

private lemma card_main_ge [Nontrivial S] (g : S) :
    4 ≤ Nat.card {b // ¬ΓX (.inl (.main g) : Vx S) b} := by
  classical
  obtain ⟨s, hs⟩ := exists_ne (1 : S)
  refine le_trans (le_of_eq ?_) (le_card_of_mem ({.inl (.main g), .inr (.main g, ⟨0, by omega⟩),
    .inl (.tail g s), .inl (.mid (g * s⁻¹) s)} : Finset (Vx S)) fun b hb => ?_)
  · simp
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact not_ΓX_self _
    all_goals exact not_ΓX_of_KX (by simp [KX, Kc, Lf, hs])

private lemma card_tail_le (g s : S) :
    Nat.card {b // ¬ΓX (.inl (.tail g s) : Vx S) b} ≤ Lf (.tail g s : Core S) + 3 := by
  classical
  let B : Finset (Vx S) := (Finset.univ : Finset (Fin (Lf (.tail g s : Core S)))).image
    fun j => .inr (.tail g s, Fin.castLE (Lf_tail_lt g s).le j)
  refine (card_le_of_mem ({.inl (.tail g s), .inl (.main g), .inl (.mid g s)} ∪ B)
    fun b hb => ?_).trans ?_
  · rcases eq_or_KX hb with e | hk
    · simp [← e]
    rcases b with (b | ⟨b, s'⟩ | ⟨b, s'⟩) | ⟨c, j⟩ <;> simp only [KX, Kc] at hk
    · obtain ⟨rfl, -⟩ := hk
      simp
    · obtain ⟨rfl, rfl, -⟩ := hk
      simp
    · obtain ⟨rfl, hj⟩ := hk
      simp only [Finset.mem_union, B, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr ⟨⟨j, hj⟩, rfl⟩
  · have h1 := Finset.card_union_le ({.inl (.tail g s), .inl (.main g), .inl (.mid g s)} :
      Finset (Vx S)) B
    have h2 : ({.inl (.tail g s), .inl (.main g), .inl (.mid g s)} : Finset (Vx S)).card ≤ 3 :=
      Finset.card_le_three
    have h3 : B.card ≤ Lf (.tail g s : Core S) := Finset.card_image_le.trans (by simp)
    omega

private lemma card_tail_ge (g s : S) :
    Lf (.tail g s : Core S) + 1 ≤ Nat.card {b // ¬ΓX (.inl (.tail g s) : Vx S) b} := by
  classical
  let B : Finset (Vx S) := (Finset.univ : Finset (Fin (Lf (.tail g s : Core S)))).image
    fun j => .inr (.tail g s, Fin.castLE (Lf_tail_lt g s).le j)
  refine le_trans (le_of_eq ?_) (le_card_of_mem (insert (.inl (.tail g s)) B) fun b hb => ?_)
  · rw [Finset.card_insert_of_notMem (by simp [B]), Finset.card_image_of_injective _
      (fun j j' e => by simpa [Fin.ext_iff] using e)]
    simp
  · rcases Finset.mem_insert.1 hb with rfl | hb
    · exact not_ΓX_self _
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
      exact not_ΓX_of_KX (by simp [KX])

private lemma card_mid_le (g s : S) :
    Nat.card {b // ¬ΓX (.inl (.mid g s) : Vx S) b} ≤ 3 := by
  classical
  refine (card_le_of_mem ({.inl (.mid g s), .inl (.tail g s), .inl (.main (g * s))} :
    Finset (Vx S)) fun b hb => ?_).trans Finset.card_le_three
  rcases eq_or_KX hb with e | hk
  · simp [← e]
  rcases b with (b | ⟨b, s'⟩ | ⟨b, s'⟩) | ⟨c, j⟩ <;> simp only [KX, Kc, Lf] at hk
  · obtain ⟨rfl, -⟩ := hk
    simp
  · obtain ⟨rfl, rfl, -⟩ := hk
    simp
  · omega

private lemma card_mid_one (g : S) :
    Nat.card {b // ¬ΓX (.inl (.mid g 1) : Vx S) b} ≤ 1 := by
  classical
  refine (card_le_of_mem ({.inl (.mid g 1)} : Finset (Vx S)) fun b hb => ?_).trans (by simp)
  rcases eq_or_KX hb with e | hk
  · simp [← e]
  rcases b with (b | ⟨b, s'⟩ | ⟨b, s'⟩) | ⟨c, j⟩ <;>
    simp only [KX, Kc, Lf, ne_eq, not_true_eq_false, and_false, Nat.not_lt_zero] at hk
  exact absurd hk.2.1.symm hk.2.2

private lemma card_mid_eq (g s : S) (hs : s ≠ 1) :
    Nat.card {b // ¬ΓX (.inl (.mid g s) : Vx S) b} = 3 := by
  classical
  refine le_antisymm (card_mid_le g s) (le_trans (le_of_eq ?_) (le_card_of_mem
    ({.inl (.mid g s), .inl (.tail g s), .inl (.main (g * s))} : Finset (Vx S)) fun b hb => ?_))
  · simp
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · exact not_ΓX_self _
    all_goals exact not_ΓX_of_KX (by simp [KX, Kc, hs])

private lemma card_leaf_le (c : Core S) (j : Fin (6 * Fintype.card S + 1)) :
    Nat.card {b // ¬ΓX (.inr (c, j) : Vx S) b} ≤ 2 := by
  classical
  refine (card_le_of_mem ({.inr (c, j), .inl c} : Finset (Vx S)) fun b hb => ?_).trans
    Finset.card_le_two
  rcases eq_or_KX hb with e | hk
  · simp [← e]
  rcases b with b | ⟨b, k⟩ <;> simp only [KX] at hk
  · obtain ⟨rfl, -⟩ := hk
    simp

/-- The size of the closed neighbourhood of a vertex. -/
local notation "ν " u:max => Nat.card {b // ¬ΓX u b}

omit [Group S] in
private lemma two_le_card [Nontrivial S] : 2 ≤ Fintype.card S := Fintype.one_lt_card

private lemma class_main [Nontrivial S] {w : Vx S} (h1 : 4 ≤ ν w)
    (h2 : ν w ≤ 2 * Fintype.card S + 2) : ∃ g, w = .inl (.main g) := by
  have := two_le_card (S := S)
  rcases w with (g | ⟨g, s⟩ | ⟨g, s⟩) | ⟨c, j⟩
  · exact ⟨g, rfl⟩
  · have := card_tail_ge g s
    simp only [Lf] at this
    omega
  · have := card_mid_le g s
    omega
  · have := card_leaf_le c j
    omega

private lemma class_tail [Nontrivial S] {w : Vx S} {g₀ s : S}
    (h1 : Lf (.tail g₀ s : Core S) + 1 ≤ ν w) (h2 : ν w ≤ Lf (.tail g₀ s : Core S) + 3) :
    ∃ g, w = .inl (.tail g s) := by
  have := two_le_card (S := S)
  rcases w with (g | ⟨g, s'⟩ | ⟨g, s'⟩) | ⟨c, j⟩
  · have := card_main_le g
    simp only [Lf] at h1
    omega
  · have h3 := card_tail_ge g s'
    have h4 := card_tail_le g s'
    simp only [Lf] at h1 h2 h3 h4
    have : (Fintype.equivFin S s' : ℕ) = Fintype.equivFin S s := by omega
    obtain rfl := (Fintype.equivFin S).injective (Fin.ext this)
    exact ⟨g, rfl⟩
  · have := card_mid_le g s'
    simp only [Lf] at h1
    omega
  · have := card_leaf_le c j
    simp only [Lf] at h1
    omega

private lemma class_mid [Nontrivial S] {w : Vx S} (h : ν w = 3) :
    ∃ g s, s ≠ 1 ∧ w = .inl (.mid g s) := by
  have := two_le_card (S := S)
  rcases w with (g | ⟨g, s⟩ | ⟨g, s⟩) | ⟨c, j⟩
  · have := card_main_ge g
    omega
  · have := card_tail_ge g s
    simp only [Lf] at this
    omega
  · refine ⟨g, s, fun hs => ?_, rfl⟩
    subst hs
    have := card_mid_one g
    omega
  · have := card_leaf_le c j
    omega

/-- **Rigidity of the graph.** Let a map on vertices preserve the closed neighbourhood size `ν u`
of every vertex with `ν u > 2`, and map two such vertices that are equal or adjacent to vertices
that are equal or adjacent. If it maps `main g` to `main h`, then it maps `main (g * s)` to
`main (h * s)` for `s ≠ 1`, following the path `main g — tail g s — mid g s — main (g * s)`. -/
private lemma chain [Nontrivial S] (σ : Vx S → Vx S) (hν : ∀ u, 2 < ν u → ν (σ u) = ν u)
    (hadj : ∀ u u', 2 < ν u → 2 < ν u' → ¬ΓX u u' → ¬ΓX (σ u) (σ u')) {g h s : S}
    (hg : σ (.inl (.main g)) = .inl (.main h)) (hs : s ≠ 1) :
    σ (.inl (.main (g * s))) = .inl (.main (h * s)) := by
  have hn := two_le_card (S := S)
  have hM1 : 2 < ν (.inl (.main g) : Vx S) := by have := card_main_ge (S := S) g; omega
  have hM2 : 2 < ν (.inl (.main (g * s)) : Vx S) := by
    have := card_main_ge (S := S) (g * s); omega
  have ht1 := card_tail_ge g s
  have ht2 := card_tail_le g s
  have ht : 2 < ν (.inl (.tail g s) : Vx S) := by simp only [Lf] at ht1; omega
  have hm : ν (.inl (.mid g s) : Vx S) = 3 := card_mid_eq g s hs
  obtain ⟨g', hg'⟩ := class_tail (w := σ (.inl (.tail g s))) (g₀ := g) (s := s)
    (by rw [hν _ ht]; exact ht1) (by rw [hν _ ht]; exact ht2)
  have e1 := hadj (.inl (.main g)) (.inl (.tail g s)) hM1 ht
    (not_ΓX_of_KX (by simp [KX, Kc, hs]))
  rw [hg, hg'] at e1
  rcases eq_or_KX e1 with e1 | e1
  · simp at e1
  simp only [KX, Kc] at e1
  obtain ⟨rfl, -⟩ := e1
  obtain ⟨g₁, s₁, hs₁, hm'⟩ := class_mid (w := σ (.inl (.mid g s)))
    (by rw [hν _ (by omega), hm])
  have e2 := hadj (.inl (.tail g s)) (.inl (.mid g s)) ht (by omega)
    (not_ΓX_of_KX (by simp [KX, Kc, hs]))
  rw [hg', hm'] at e2
  rcases eq_or_KX e2 with e2 | e2
  · simp at e2
  simp only [KX, Kc] at e2
  obtain ⟨rfl, hs1, -⟩ := e2
  rw [hs1] at hm'
  obtain ⟨h₂, hh₂⟩ := class_main (w := σ (.inl (.main (g * s))))
    (by rw [hν _ hM2]; exact card_main_ge _) (by rw [hν _ hM2]; exact card_main_le _)
  have e3 := hadj (.inl (.mid g s)) (.inl (.main (g * s))) (by omega) hM2
    (not_ΓX_of_KX (by simp [KX, Kc, hs]))
  rw [hm', hh₂] at e3
  rcases eq_or_KX e3 with e3 | e3
  · simp at e3
  simp only [KX, Kc] at e3
  rw [hh₂, e3.1]

/-- A map as in `chain` acts on the vertices `main g` as a left multiplication. -/
private lemma chain_all [Nontrivial S] (σ : Vx S → Vx S) (hν : ∀ u, 2 < ν u → ν (σ u) = ν u)
    (hadj : ∀ u u', 2 < ν u → 2 < ν u' → ¬ΓX u u' → ¬ΓX (σ u) (σ u')) :
    ∃ h : S, ∀ g, σ (.inl (.main g)) = .inl (.main (h * g)) := by
  have hn := two_le_card (S := S)
  have hM1 : 2 < ν (.inl (.main 1) : Vx S) := by have := card_main_ge (S := S) 1; omega
  obtain ⟨h, hh⟩ := class_main (w := σ (.inl (.main 1)))
    (by rw [hν _ hM1]; exact card_main_ge _) (by rw [hν _ hM1]; exact card_main_le _)
  refine ⟨h, fun g => ?_⟩
  by_cases hg : g = 1
  · rw [hg, hh, mul_one]
  · simpa using chain σ hν hadj hh hg

/-- Left multiplication on core vertices. -/
private def coreMul (s₀ : S) : Core S → Core S
  | .main g => .main (s₀ * g)
  | .tail g s => .tail (s₀ * g) s
  | .mid g s => .mid (s₀ * g) s

/-- Left multiplication on all vertices. -/
private def vxMul (s₀ : S) : Vx S → Vx S
  | .inl c => .inl (coreMul s₀ c)
  | .inr (c, j) => .inr (coreMul s₀ c, j)

private lemma vxMul_vxMul (s₀ s₁ : S) (a : Vx S) : vxMul s₀ (vxMul s₁ a) = vxMul (s₀ * s₁) a := by
  rcases a with (g | ⟨g, s⟩ | ⟨g, s⟩) | ⟨(g | ⟨g, s⟩ | ⟨g, s⟩), j⟩ <;>
    simp [vxMul, coreMul, mul_assoc]

private lemma vxMul_one (a : Vx S) : vxMul 1 a = a := by
  rcases a with (g | ⟨g, s⟩ | ⟨g, s⟩) | ⟨(g | ⟨g, s⟩ | ⟨g, s⟩), j⟩ <;> simp [vxMul, coreMul]

/-- Left multiplication on vertices, as a permutation. -/
private def vxPerm (s₀ : S) : Vx S ≃ Vx S where
  toFun := vxMul s₀
  invFun := vxMul s₀⁻¹
  left_inv a := by simp [vxMul_vxMul, vxMul_one]
  right_inv a := by simp [vxMul_vxMul, vxMul_one]

omit [Fintype S] in
private lemma coreMul_inj (s₀ : S) {a b : Core S} : coreMul s₀ a = coreMul s₀ b ↔ a = b := by
  cases a <;> cases b <;> simp [coreMul]

omit [Fintype S] in
private lemma Kc_coreMul (s₀ : S) (a b : Core S) :
    Kc (coreMul s₀ a) (coreMul s₀ b) ↔ Kc a b := by
  cases a <;> cases b <;> simp [Kc, coreMul, mul_assoc]

private lemma Lf_coreMul (s₀ : S) (a : Core S) : Lf (coreMul s₀ a) = Lf a := by
  cases a <;> rfl

private lemma KX_vxMul (s₀ : S) (a b : Vx S) : KX (vxMul s₀ a) (vxMul s₀ b) ↔ KX a b := by
  rcases a with a | ⟨a, i⟩ <;> rcases b with b | ⟨b, j⟩ <;>
    simp [KX, vxMul, Kc_coreMul, coreMul_inj, Lf_coreMul]

private lemma ΓX_vxPerm (s₀ : S) (a b : Vx S) :
    ΓX (vxPerm s₀ a) (vxPerm s₀ b) ↔ ΓX a b := by
  unfold ΓX
  rw [(vxPerm s₀).injective.ne_iff]
  exact and_congr_right fun _ => not_congr (KX_vxMul s₀ a b)

end Graph

section Main

variable {S : Type} [Group S] [Fintype S] [Nontrivial S]

/-- **The automorphism group maps onto `S`.** Every automorphism of `HG ΓX` moves the generators
`xs (main g)` to multiples of `xs (main (h * g))` modulo the centre for a unique `h`, and `h`
depends multiplicatively on the automorphism; left multiplications of the graph realise every `h`.
-/
private lemma exists_hom : ∃ Ψ : MulAut (HG (ΓX (S := S))) →* S, Function.Surjective Ψ := by
  classical
  have hΓ : Rigid (ΓX (S := S)) := rigid
  have key : ∀ φ : MulAut (HG (ΓX (S := S))), ∃ h : S,
      ∀ g, σ' hΓ φ (.inl (.main g)) = .inl (.main (h * g)) := fun φ =>
    chain_all (σ' hΓ φ) (fun u hu => (σ'_spec hΓ φ hu).choose_spec.2.2)
      (fun u u' hu hu' h => σ'_adj hΓ φ hu hu' h)
  choose Ψ hΨ using key
  have hM1 : 2 < Nat.card {b // ¬ΓX (.inl (.main 1) : Vx S) b} := by
    have := card_main_ge (S := S) 1
    omega
  refine ⟨MonoidHom.mk' Ψ fun φ₁ φ₂ => ?_, fun s₀ => ?_⟩
  · have h1 := hΨ (φ₁ * φ₂) 1
    rw [σ'_mul hΓ φ₁ φ₂ hM1, hΨ φ₂ 1, mul_one, hΨ φ₁, mul_one] at h1
    simpa using h1.symm
  · refine ⟨permAut (vxPerm s₀) (ΓX_vxPerm s₀), ?_⟩
    have h1 := hΨ (permAut (vxPerm s₀) (ΓX_vxPerm s₀)) 1
    rw [σ'_eq hΓ _ hM1 (permAut_xs _ _ _)] at h1
    simpa [vxPerm, vxMul, coreMul] using h1.symm

end Main

open scoped commutatorElement in
/--
Resolved true: Beletskiĭ shows that every finite simple group is a composition factor of the
automorphism group of some finite nilpotent group of class `2` and prime exponent; the Kourovka
Archive answers 4.38 "Any finite simple group can be such a composition factor". Source: E. I.
Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st
issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 4.38 (V. D. Mazurov);
resolution: P. M. Beletskiĭ, The automorphism groups of finite class-two nilpotent groups with prime
exponent, Russian Math. Surveys 35 (1980), no. 6, 85-86, Kourovka Archive of Solved Problems,
Problem 4.38: Any finite simple group can be such a composition factor,
https://doi.org/10.1070/RM1980v035n06ABEH001977.
-/
public theorem everySimpleGroupCompositionFactorOfAutClassTwo_holds :
    everySimpleGroupCompositionFactorOfAutClassTwo := by
  intro S _ _ hS
  classical
  have : Fintype S := Fintype.ofFinite S
  have hΓ : Rigid (ΓX (S := S)) := rigid
  obtain ⟨Ψ, hΨ⟩ := exists_hom (S := S)
  refine ⟨3, HG (ΓX (S := S)), inferInstance, inferInstance, Nat.prime_three, pow_three _, ?_, ?_,
    ⊤, (inferInstance : (⊤ : Subgroup (MulAut (HG (ΓX (S := S))))).Normal).isSubnormal,
    Ψ.comp (⊤ : Subgroup (MulAut (HG (ΓX (S := S))))).subtype, fun s => ?_⟩
  · refine Subgroup.lowerCentralSeries_succ_eq_bot (G := HG (ΓX (S := S))) (H := ⊤) (n := 1) ?_
    change ⁅(⊤ : Subgroup (HG (ΓX (S := S)))), ⊤⁆ ≤ _
    refine Subgroup.commutator_le.2 fun g₁ _ g₂ _ => Subgroup.mem_center_iff.2 fun y => ?_
    have hv : (⁅g₁, g₂⁆).v = 0 := by
      rw [commutatorElement_def, mul_v, mul_v, mul_v, inv_v, inv_v]
      abel
    exact ((central_iff hΓ _).2 hv y).symm
  · intro h
    obtain ⟨b, hab⟩ := hΓ.nb (.inl (.main 1))
    have hm : ⁅xs (ΓX (S := S)) (.inl (.main 1)), xs (ΓX (S := S)) b⁆ ∈
        (⊤ : Subgroup (HG (ΓX (S := S)))).lowerCentralSeries 1 :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm, mul_comm_iff] at hm
    have hne : b ≠ .inl (.main 1) := fun e => hΓ.irr _ (e ▸ hab)
    have := hm _ _ hab
    simp only [xs, Pi.single_eq_same, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm,
      mul_one, mul_zero] at this
    exact one_ne_zero this
  · obtain ⟨φ, rfl⟩ := hΨ s
    exact ⟨⟨φ, Subgroup.mem_top φ⟩, rfl⟩

end MathlibExt.GroupTheory.AutomorphismGroupCompositionFactorsKourovka4Problem38Wanted

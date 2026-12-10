/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Basic.Real.Basic
import MathlibExt.Analysis.Convex.KKM
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith

/-!
# Connected EF1 allocations on a path

Let the goods lie on a path and let the agents have monotone valuations of sets of goods. Then the
path can be cut into intervals, one per agent, so that the allocation is EF1 for connected bundles:
every agent's envy of another bundle disappears after the removal of a good at an end of that
bundle (`exists_connected_ef1`). In particular there is such an allocation for at most four agents,
and one that is EF2 for connected bundles for any number of agents
(`exists_connected_ef1_of_card_le_four_and_ef2`).

## Main results

* `exists_connected_ef1`: connected EF1 allocations on a path exist, for any number of agents.
* `exists_connected_ef1_of_card_le_four_and_ef2`: connected EF1 allocations for at most four agents
  and connected EF2 allocations for any number of agents.

## Implementation notes

The proof follows Igarashi's, with a correction. With `n = k + 1` agents and `m ≥ 1` goods, a
vertex is a vector of `k + 2` knife positions in half steps, from `0` to `2 * m`; item `g` sits at
`2 * g + 1`, and a knife at an odd position hides a good.

* **Kuhn chains from the KKM lemma** (`exists_chain`). For any labelling of the vertices by bundles
  between distinct knives, some `k + 1` vertices, each one half step from the previous one in one
  knife, carry all the labels. Instead of Sperner's lemma on Kuhn's triangulation, this uses
  `MathlibExt.Analysis.Convex.KKM.kkm_lemma` for the sets where a label maximizes the sum of the
  piecewise linear hat functions `max 0 (1 - osc (x - V))` of its vertices. At a common point all
  labels have positive weight; the vertices of positive weight are comparable and differ by at most
  one in each knife, so they form such a chain.
* **The owner** of a vertex is the agent of the sum of its positions modulo `n`, distinct along a
  chain; the owner labels a vertex with a bundle between distinct knives of largest virtual value.
* **The rounding** (`cut`) gives the good hidden by knife `l` to the bundle on its left when the
  knife's base position is odd, or when the good is also hidden by the previous knife, or when the
  previous knife's good went left unless the previous knife moved first from the right of its good
  to the left of this one. This is Igarashi's Algorithm 1.
* **The rounding lemma** (`round_bundle`): at every vertex of the chain, every agent's virtual value
  of a bundle lies between the values of its rounded bundle before and after the removal of the
  worse end good. The cases reduce to inclusions of intervals and parities of positions.

**The correction.** Igarashi's virtual values give an inner bundle with no visible good the value
`0`, and her colours are the nonempty bundles of a vertex. Then her Lemma 1 fails when the two
knives of an inner bundle hide two adjacent goods (her case 6(c)): Algorithm 1 may give both to the
bundle, worth more than `0` after the removal of either. For example, take three agents with
additive values `(6, 8, 9, 6)`, `(2, 5, 6, 4)` and `(6, 0, 7, 6)` for four goods, and in her
coordinates the elementary simplex with vertices `(3/2, 3)`, `(2, 3)` and `(2, 7/2)`, owned by the
third, first and second agent. With her colours it is fully coloured, and Algorithm 1 rounds it to
the bundles `{1}`, `{2, 3}` and `{4}`. No assignment of these bundles is EF1: the first and the
second agent each value `{2, 3}` after the removal of either good (at least `8` and `5`) more than
either other bundle (`6` and `6`, and `2` and `4`). Here an inner bundle whose knives hide its two
end goods is valued as those goods and the visible ones after the removal of the worse end good,
and the colours are the bundles between distinct knives; then the rounding lemma holds.

## References

* A. Igarashi, *How to cut a discrete cake fairly*, AAAI 2023; numbering of arXiv:2209.01348v2
  (the version read): §3, Theorem 2, Algorithm 1 and Lemma 1.
* V. Bilò, I. Caragiannis, M. Flammini, A. Igarashi, G. Monaco, D. Peters, C. Vinci and
  W. S. Zwicker, *Almost envy-free allocations with connected bundles*, Games and Economic
  Behavior 131 (2022); numbering of arXiv:1808.09406v2 (the version read): Proposition 3.2 and
  Theorems 4.3, 5.4 and 6.2.
-/

set_option autoImplicit false

namespace MathlibExt.GameTheory.FairDivision.ConnectedEF1Path

open Finset

/-! ### Kuhn chains from the KKM lemma -/

section Kuhn

variable {k : ℕ}

-- Knife positions in half steps: `V l` for the knives `l : Fin (k + 2)`, with the outer knives at
-- `0` and `2 * m`.
private def Valid (m : ℕ) (V : Fin (k + 2) → ℕ) : Prop :=
  V 0 = 0 ∧ V (Fin.last (k + 1)) = 2 * m ∧ Monotone V

-- The spread of a real vector.
private noncomputable def osc (z : Fin (k + 2) → ℝ) : ℝ :=
  univ.sup' univ_nonempty z - univ.inf' univ_nonempty z

-- The piecewise linear hat function of Kuhn's triangulation at the vertex `V`.
private noncomputable def hat (x : Fin (k + 2) → ℝ) (V : Fin (k + 2) → ℕ) : ℝ :=
  max 0 (1 - osc fun l => x l - V l)

private theorem continuous_hat (V : Fin (k + 2) → ℕ) :
    Continuous fun x : Fin (k + 2) → ℝ => hat x V := by
  unfold hat osc
  have h1 : Continuous fun x : Fin (k + 2) → ℝ =>
      univ.sup' univ_nonempty (fun l => x l - (V l : ℝ)) :=
    Continuous.finset_sup'_apply _ fun l _ => (continuous_apply l).sub continuous_const
  have h2 : Continuous fun x : Fin (k + 2) → ℝ =>
      univ.inf' univ_nonempty (fun l => x l - (V l : ℝ)) :=
    Continuous.finset_inf'_apply _ fun l _ => (continuous_apply l).sub continuous_const
  exact continuous_const.max (continuous_const.sub (h1.sub h2))

-- Positive weight: all differences `x l - V l` lie in an open interval of length `1`.
private def Pos (x : Fin (k + 2) → ℝ) (V : Fin (k + 2) → ℕ) : Prop :=
  ∀ a b, (x a - V a) - (x b - V b) < 1

private theorem pos_of_hat_pos {x : Fin (k + 2) → ℝ} {V : Fin (k + 2) → ℕ} (h : 0 < hat x V) :
    Pos x V := by
  intro a b
  have h1 : (x a - V a) ≤ univ.sup' univ_nonempty (fun l => x l - (V l : ℝ)) :=
    le_sup' (fun l => x l - (V l : ℝ)) (mem_univ a)
  have h2 : univ.inf' univ_nonempty (fun l => x l - (V l : ℝ)) ≤ (x b - V b) :=
    inf'_le (fun l => x l - (V l : ℝ)) (mem_univ b)
  have h3 : 0 < 1 - osc (fun l => x l - (V l : ℝ)) := by
    unfold hat at h
    rcases lt_max_iff.1 h with h | h
    · exact absurd h (lt_irrefl 0)
    · exact h
  unfold osc at h3
  linarith

private theorem hat_pos_of_pos {x : Fin (k + 2) → ℝ} {V : Fin (k + 2) → ℕ} (h : Pos x V) :
    0 < hat x V := by
  obtain ⟨a, -, ha⟩ := exists_mem_eq_sup' (univ_nonempty (α := Fin (k + 2)))
    (fun l => x l - (V l : ℝ))
  obtain ⟨b, -, hb⟩ := exists_mem_eq_inf' (univ_nonempty (α := Fin (k + 2)))
    (fun l => x l - (V l : ℝ))
  have := h a b
  unfold hat osc
  rw [ha, hb]
  exact lt_max_of_lt_right (by linarith)

private theorem hat_nonneg (x : Fin (k + 2) → ℝ) (V : Fin (k + 2) → ℕ) : 0 ≤ hat x V :=
  le_max_left _ _

-- Two vertices of positive weight are comparable.
private theorem le_or_le_of_pos {x : Fin (k + 2) → ℝ} {V W : Fin (k + 2) → ℕ} (hV : Pos x V)
    (hW : Pos x W) : (∀ l, V l ≤ W l) ∨ (∀ l, W l ≤ V l) := by
  by_contra h
  push Not at h
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  have h1 := hV b a
  have h2 := hW a b
  have ha' : (W a : ℝ) + 1 ≤ V a := by exact_mod_cast ha
  have hb' : (V b : ℝ) + 1 ≤ W b := by exact_mod_cast hb
  linarith

-- Two vertices of positive weight, both at `0` on the knife `0`, differ by at most one.
private theorem le_add_one_of_pos {x : Fin (k + 2) → ℝ} {V W : Fin (k + 2) → ℕ} (hV : Pos x V)
    (hW : Pos x W) (hV0 : V 0 = 0) (hW0 : W 0 = 0) (l : Fin (k + 2)) : V l ≤ W l + 1 := by
  have h1 := hV 0 l
  have h2 := hW l 0
  rw [hV0] at h1
  rw [hW0] at h2
  have : (V l : ℝ) < W l + 2 := by push_cast at h1 h2; linarith
  have : V l < W l + 2 := by exact_mod_cast this
  omega

private theorem eq_of_pos {x : Fin (k + 2) → ℝ} {V : Fin (k + 2) → ℕ} (hV : Pos x V)
    {a b : Fin (k + 2)} (h : x a = x b) : V a = V b := by
  have h1 := hV a b
  have h2 := hV b a
  rw [h] at h1 h2
  have h3 : (V b : ℝ) < V a + 1 := by linarith
  have h4 : (V a : ℝ) < V b + 1 := by linarith
  have : V b < V a + 1 := by exact_mod_cast h3
  have : V a < V b + 1 := by exact_mod_cast h4
  omega

private theorem le_of_pos {x : Fin (k + 2) → ℝ} {V : Fin (k + 2) → ℕ} (hV : Pos x V)
    {a b : Fin (k + 2)} (h : x a ≤ x b) : V a ≤ V b := by
  have h1 := hV b a
  have : (V a : ℝ) < V b + 1 := by linarith
  have : V a < V b + 1 := by exact_mod_cast this
  omega

-- The knife positions of a point of the standard simplex: the cut after the bundles `j < l`.
private noncomputable def knife (m : ℕ) (t : Convexity.StdSimplex ℝ (Fin (k + 1)))
    (l : Fin (k + 2)) : ℝ :=
  2 * m * ∑ j : Fin (k + 1), if (j : ℕ) < l then t.weights j else 0

private theorem weights_nonneg (t : Convexity.StdSimplex ℝ (Fin (k + 1))) (j : Fin (k + 1)) :
    0 ≤ t.weights j :=
  t.nonneg j

private theorem sum_weights (t : Convexity.StdSimplex ℝ (Fin (k + 1))) :
    ∑ j, t.weights j = 1 := by
  have := t.total
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

private theorem knife_zero (m : ℕ) (t : Convexity.StdSimplex ℝ (Fin (k + 1))) :
    knife m t 0 = 0 := by
  simp [knife]

private theorem knife_last (m : ℕ) (t : Convexity.StdSimplex ℝ (Fin (k + 1))) :
    knife m t (Fin.last (k + 1)) = 2 * m := by
  have h : ∀ j : Fin (k + 1), (j : ℕ) < ((Fin.last (k + 1) : Fin (k + 2)) : ℕ) := fun j => by
    simp only [Fin.val_last]
    exact j.2
  simp only [knife, h, ↓reduceIte, sum_weights, mul_one]

private theorem knife_mono (m : ℕ) (t : Convexity.StdSimplex ℝ (Fin (k + 1))) :
    Monotone (knife m t) := by
  intro a b hab
  unfold knife
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by positivity)
  have hab' : (a : ℕ) ≤ b := hab
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact weights_nonneg t j
  · exact le_rfl

private theorem knife_nonneg (m : ℕ) (t : Convexity.StdSimplex ℝ (Fin (k + 1)))
    (l : Fin (k + 2)) : 0 ≤ knife m t l := by
  rw [← knife_zero m t]
  exact knife_mono m t (Fin.zero_le l)

private theorem knife_succ_sub (m : ℕ) (t : Convexity.StdSimplex ℝ (Fin (k + 1)))
    (j : Fin (k + 1)) : knife m t j.succ - knife m t j.castSucc = 2 * m * t.weights j := by
  unfold knife
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  rw [sum_eq_single j]
  · simp
  · intro b _ hb
    simp only [Fin.val_succ, Fin.val_castSucc]
    have : (b : ℕ) ≠ j := fun h => hb (Fin.ext h)
    split_ifs <;> first | (exfalso; omega) | simp
  · simp

private theorem continuous_knife (m : ℕ) (l : Fin (k + 2)) :
    Continuous fun t : Convexity.StdSimplex ℝ (Fin (k + 1)) => knife m t l := by
  have hw : ∀ j : Fin (k + 1),
      Continuous fun t : Convexity.StdSimplex ℝ (Fin (k + 1)) => t.weights j := fun j =>
    (continuous_apply j).comp
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (k + 1))).continuous
  unfold knife
  refine continuous_const.mul (continuous_finsetSum _ fun j _ => ?_)
  split_ifs
  · exact hw j
  · exact continuous_const

-- A vertex of positive weight at a knife point is a valid vertex.
private theorem valid_of_pos {m : ℕ} {t : Convexity.StdSimplex ℝ (Fin (k + 1))}
    {V : Fin (k + 2) → ℕ} (hV : Pos (knife m t) V) (hV0 : V 0 = 0) : Valid m V := by
  refine ⟨hV0, ?_, fun a b hab => le_of_pos hV (knife_mono m t hab)⟩
  have h1 := hV (Fin.last (k + 1)) 0
  have h2 := hV 0 (Fin.last (k + 1))
  rw [knife_last, knife_zero, hV0] at h1 h2
  have h3 : (V (Fin.last (k + 1)) : ℝ) < 2 * m + 1 := by push_cast at h1 h2; linarith
  have h4 : (2 * m : ℝ) < V (Fin.last (k + 1)) + 1 := by push_cast at h1 h2; linarith
  have : V (Fin.last (k + 1)) < 2 * m + 1 := by exact_mod_cast h3
  have : 2 * m < V (Fin.last (k + 1)) + 1 := by exact_mod_cast h4
  omega

-- The vertex below a knife point.
private noncomputable def floorV (m : ℕ) (t : Convexity.StdSimplex ℝ (Fin (k + 1))) :
    Fin (k + 2) → ℕ :=
  fun l => ⌊knife m t l⌋₊

private theorem pos_floorV (m : ℕ) (t : Convexity.StdSimplex ℝ (Fin (k + 1))) :
    Pos (knife m t) (floorV m t) := by
  intro a b
  have ha := Nat.floor_le (knife_nonneg m t a)
  have hb := Nat.lt_floor_add_one (knife m t b)
  have ha' := Nat.lt_floor_add_one (knife m t a)
  have hb' := Nat.floor_le (knife_nonneg m t b)
  simp only [floorV]
  linarith

private theorem floorV_zero (m : ℕ) (t : Convexity.StdSimplex ℝ (Fin (k + 1))) :
    floorV m t 0 = 0 := by
  simp [floorV, knife_zero]

-- Every vertex of positive weight lies above the vertex below the point.
private theorem floorV_le {m : ℕ} {t : Convexity.StdSimplex ℝ (Fin (k + 1))}
    {V : Fin (k + 2) → ℕ} (hV : Pos (knife m t) V) (hV0 : V 0 = 0) (l : Fin (k + 2)) :
    floorV m t l ≤ V l := by
  by_contra h
  push Not at h
  have h1 := hV l 0
  rw [knife_zero, hV0] at h1
  have h2 : (V l : ℝ) + 1 ≤ floorV m t l := by exact_mod_cast h
  have h3 := Nat.floor_le (knife_nonneg m t l)
  simp only [floorV] at h2
  push_cast at h1
  linarith

/-- The Kuhn chain: for any labelling of the valid vertices by bundles between distinct knives,
some `k + 1` valid vertices, increasing by one half step at a time, carry all the labels. -/
private theorem exists_chain (m : ℕ) (L : (Fin (k + 2) → ℕ) → Fin (k + 1))
    (hL : ∀ V, Valid m V → V (L V).castSucc < V (L V).succ) :
    ∃ Y : Fin (k + 1) → Fin (k + 2) → ℕ,
      (∀ r, Valid m (Y r)) ∧ (∀ r r', r ≤ r' → ∀ l, Y r l ≤ Y r' l) ∧
      (∀ r r' l, Y r' l ≤ Y r l + 1) ∧ (∀ r, ∑ l, Y r l = ∑ l, Y 0 l + r) ∧
      Function.Injective fun r => L (Y r) := by
  classical
  set verts : Finset (Fin (k + 2) → ℕ) :=
    (Fintype.piFinset fun _ => range (2 * m + 1)).filter (Valid m) with hverts
  have mem_verts : ∀ V, Valid m V → V ∈ verts := by
    intro V hV
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun l => mem_range.2 ?_, hV⟩
    have := hV.2.2 (Fin.le_last l)
    rw [hV.2.1] at this
    omega
  let ψ : Fin (k + 1) → Convexity.StdSimplex ℝ (Fin (k + 1)) → ℝ := fun c t =>
    ∑ V ∈ verts.filter (fun V => L V = c), hat (knife m t) V
  have hψcont : ∀ c, Continuous (ψ c) := fun c =>
    continuous_finsetSum _ fun V _ =>
      (continuous_hat V).comp (continuous_pi fun l => continuous_knife m l)
  -- Some label has positive weight at every point.
  have hpos : ∀ t, 0 < ψ (L (floorV m t)) t := by
    intro t
    have hv := valid_of_pos (pos_floorV m t) (floorV_zero m t)
    refine lt_of_lt_of_le (hat_pos_of_pos (pos_floorV m t)) ?_
    exact single_le_sum (f := fun V => hat (knife m t) V) (fun V _ => hat_nonneg _ _)
      (mem_filter.2 ⟨mem_verts _ hv, rfl⟩)
  -- A label of positive weight is a bundle between distinct knives.
  have hlab : ∀ t c, 0 < ψ c t → ∃ V, Valid m V ∧ L V = c ∧ Pos (knife m t) V := by
    intro t c h
    obtain ⟨V, hV, hVpos⟩ := exists_lt_of_sum_lt (s := verts.filter fun V => L V = c)
      (f := fun _ => (0 : ℝ)) (g := fun V => hat (knife m t) V) (by simpa using h)
    obtain ⟨hVv, hVc⟩ := mem_filter.1 hV
    exact ⟨V, (mem_filter.1 hVv).2, hVc, pos_of_hat_pos hVpos⟩
  set F : Fin (k + 1) → Set (Convexity.StdSimplex ℝ (Fin (k + 1))) :=
    fun c => {t | ∀ c', ψ c' t ≤ ψ c t}
  have hFclosed : ∀ c, IsClosed (F c) := by
    intro c
    have : F c = ⋂ c', {t | ψ c' t ≤ ψ c t} := by
      ext t
      simp [F]
    rw [this]
    exact isClosed_iInter fun c' => isClosed_le (hψcont c') (hψcont c)
  have hFcover : ∀ t, ∃ c, 0 < t.weights c ∧ t ∈ F c := by
    intro t
    obtain ⟨c, -, hc⟩ := exists_max_image univ (fun c => ψ c t) univ_nonempty
    refine ⟨c, ?_, fun c' => hc c' (mem_univ _)⟩
    have hcpos : 0 < ψ c t := lt_of_lt_of_le (hpos t) (hc _ (mem_univ _))
    obtain ⟨V, hVv, hVc, hVpos⟩ := hlab t c hcpos
    have hlt := hL V hVv
    rw [hVc] at hlt
    have hne : knife m t c.castSucc ≠ knife m t c.succ := fun h =>
      (lt_irrefl _) (lt_of_lt_of_eq hlt (eq_of_pos hVpos h).symm)
    have hsub := knife_succ_sub m t c
    rcases (weights_nonneg t c).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hne
      rw [← h] at hsub
      linarith
  obtain ⟨t, ht⟩ := MathlibExt.Analysis.Convex.KKM.kkm_lemma F hFclosed hFcover
  -- At the KKM point every label has positive weight.
  have hall : ∀ c, 0 < ψ c t := by
    intro c
    have h1 := ht c (L (floorV m t))
    exact lt_of_lt_of_le (hpos t) h1
  choose f hfv hfc hfpos using fun c => hlab t c (hall c)
  have hf0 : ∀ c, f c 0 = 0 := fun c => (hfv c).1
  have hfinj : Function.Injective f := fun c c' h => by
    rw [← hfc c, ← hfc c', h]
  -- The sums of the chain's vertices are distinct and lie in a range of `k + 1` values.
  set S : (Fin (k + 2) → ℕ) → ℕ := fun V => ∑ l, V l with hS
  set V0 := floorV m t
  have hV0le : ∀ c l, V0 l ≤ f c l := fun c l => floorV_le (hfpos c) (hf0 c) l
  have hV0f : ∀ c l, f c l ≤ V0 l + 1 := fun c l =>
    le_add_one_of_pos (hfpos c) (pos_floorV m t) (hf0 c) (floorV_zero m t) l
  have hV00 : V0 0 = 0 := floorV_zero m t
  have hfirst : ∀ c, f c 0 = V0 0 := fun c => by rw [hf0 c, hV00]
  have hlast : ∀ c, f c (Fin.last (k + 1)) = V0 (Fin.last (k + 1)) := fun c => by
    have h1 := (hfv c).2.1
    have h2 : V0 (Fin.last (k + 1)) = 2 * m :=
      (valid_of_pos (pos_floorV m t) (floorV_zero m t)).2.1
    exact h1.trans h2.symm
  have hSle : ∀ c, S V0 ≤ S (f c) := fun c => sum_le_sum fun l _ => hV0le c l
  have hsplit : ∀ V : Fin (k + 2) → ℕ, S V =
      V 0 + ∑ i : Fin k, V i.castSucc.succ + V (Fin.last (k + 1)) := by
    intro V
    simp only [hS]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.succ_last]
    ring
  have hSsub : ∀ c, S (f c) ≤ S V0 + k := by
    intro c
    rw [hsplit (f c), hsplit V0, hfirst c, hlast c]
    have : ∑ i : Fin k, f c i.castSucc.succ ≤ ∑ i : Fin k, (V0 i.castSucc.succ + 1) :=
      sum_le_sum fun i _ => hV0f c _
    rw [sum_add_distrib] at this
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
    omega
  have hcmp : ∀ c c', (∀ l, f c l ≤ f c' l) ∨ (∀ l, f c' l ≤ f c l) := fun c c' =>
    le_or_le_of_pos (hfpos c) (hfpos c')
  have heq_of_S : ∀ c c', S (f c) = S (f c') → c = c' := by
    intro c c' h
    apply hfinj
    funext l
    rcases hcmp c c' with h1 | h1
    · exact (sum_eq_sum_iff_of_le fun l _ => h1 l).1 h l (mem_univ l)
    · exact ((sum_eq_sum_iff_of_le fun l _ => h1 l).1 h.symm l (mem_univ l)).symm
  -- Order the vertices by their sums.
  let δ : Fin (k + 1) → Fin (k + 1) := fun c =>
    ⟨S (f c) - S V0, by have := hSle c; have := hSsub c; omega⟩
  have hδinj : Function.Injective δ := by
    intro c c' h
    have h' : S (f c) - S V0 = S (f c') - S V0 := congrArg Fin.val h
    have := hSle c
    have := hSle c'
    exact heq_of_S c c' (by omega)
  have hδbij : Function.Bijective δ := Finite.injective_iff_bijective.1 hδinj
  set e := Equiv.ofBijective δ hδbij
  have hSY : ∀ r, S (f (e.symm r)) = S V0 + r := by
    intro r
    have h1 : δ (e.symm r) = r := e.apply_symm_apply r
    have h2 : ((δ (e.symm r)) : ℕ) = S (f (e.symm r)) - S V0 := rfl
    have := hSle (e.symm r)
    rw [h1] at h2
    omega
  refine ⟨fun r => f (e.symm r), fun r => hfv _, fun r r' hrr l => ?_, fun r r' l =>
    le_add_one_of_pos (hfpos _) (hfpos _) (hf0 _) (hf0 _) l, fun r => ?_, fun r r' h => ?_⟩
  · rcases hcmp (e.symm r) (e.symm r') with h1 | h1
    · exact h1 l
    · have h2 : S (f (e.symm r')) ≤ S (f (e.symm r)) := sum_le_sum fun l _ => h1 l
      rw [hSY, hSY] at h2
      have h3 : r = r' := le_antisymm hrr (Fin.le_iff_val_le_val.2 (by omega))
      rw [h3]
  · have h1 := hSY r
    have h2 := hSY 0
    simp only [Fin.val_zero, add_zero] at h2
    change S (f (e.symm r)) = S (f (e.symm 0)) + r
    omega
  · simp only at h
    rw [hfc, hfc] at h
    exact e.symm.injective h

end Kuhn

/-! ### The rounding lemma -/

section Rounding

-- Values of the intervals `[a, b)` of the path, monotone under inclusion, with every empty interval
-- worth at most every interval.
private def IMono (w : ℕ → ℕ → ℝ) : Prop :=
  (∀ a b a' b', a' ≤ a → b ≤ b' → w a b ≤ w a' b') ∧ ∀ a b a' b', b ≤ a → w a b ≤ w a' b'

-- The value after the removal of the worse end good.
private noncomputable def vm (w : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ :=
  if a < b then min (w (a + 1) b) (w a (b - 1)) else w a b

-- The corrected virtual value of an interior or right bundle between knives at `a` and `b`.
private noncomputable def vhatI (w : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ :=
  if b % 2 = 0 ∧ a + 2 ≤ b then w (a / 2 + 1) (b / 2) else vm w (a / 2) ((b + 1) / 2)

private theorem w_le {w : ℕ → ℕ → ℝ} (hw : IMono w) {a b c d : ℕ}
    (h : (c ≤ a ∧ b ≤ d) ∨ b ≤ a) : w a b ≤ w c d := by
  rcases h with ⟨h1, h2⟩ | h
  · exact hw.1 a b c d h1 h2
  · exact hw.2 a b c d h

private theorem vm_le {w : ℕ → ℕ → ℝ} (hw : IMono w) {a b c d : ℕ}
    (h : b ≤ a + 1 ∨ (c ≤ a + 1 ∧ b ≤ d) ∨ (c ≤ a ∧ b ≤ d + 1)) : vm w a b ≤ w c d := by
  unfold vm
  split_ifs with hab
  · rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (min_le_left _ _).trans (hw.2 _ _ _ _ (by omega))
    · exact (min_le_left _ _).trans (hw.1 _ _ _ _ h1 h2)
    · exact (min_le_right _ _).trans (hw.1 _ _ _ _ h1 (by omega))
  · exact hw.2 _ _ _ _ (by omega)

-- An empty or one-good interval is worth, after a removal, at most any interval.
private theorem vm_le_of_small {w : ℕ → ℕ → ℝ} (hw : IMono w) {a b : ℕ} (h : b ≤ a + 1)
    (c d : ℕ) : vm w a b ≤ w c d :=
  vm_le hw (Or.inl h)

private theorem vm_le_vm {w : ℕ → ℕ → ℝ} (hw : IMono w) {a b c d : ℕ}
    (h : b ≤ a + 1 ∨ (c < d ∧ ((c + 1 ≤ a + 1 ∧ b ≤ d) ∨ (c + 1 ≤ a ∧ b ≤ d + 1)) ∧
      ((c ≤ a + 1 ∧ b ≤ d - 1) ∨ (c ≤ a ∧ b ≤ d - 1 + 1)))) : vm w a b ≤ vm w c d := by
  rcases h with h | ⟨hcd, h1, h2⟩
  · conv_rhs => unfold vm
    split_ifs
    · exact le_min (vm_le_of_small hw h _ _) (vm_le_of_small hw h _ _)
    · exact vm_le_of_small hw h _ _
  · conv_rhs => unfold vm
    simp only [hcd, ↓reduceIte]
    exact le_min (vm_le hw (Or.inr h1)) (vm_le hw (Or.inr h2))

-- The rounding lemma for an interior bundle, between the knives at `p + sa` and `q + sb` of a
-- vertex whose base positions are `p` and `q`.
private theorem round_interior {w : ℕ → ℕ → ℝ} (hw : IMono w) (p q sa sb : ℕ) (o gl gl' : Prop)
    [Decidable gl] [Decidable gl'] (hsa : sa ≤ 1) (hsb : sb ≤ 1)
    (h10 : sa = 1 → sb = 0 → o) (h01 : sa = 0 → sb = 1 → ¬ o) (hpq : p ≤ q)
    (ho : o → p + 1 ≤ q) (hgl : p % 2 = 1 → gl)
    (hgl2 : gl' ↔ p / 2 = q / 2 ∨ q % 2 = 1 ∨ (gl ∧ ¬(p % 2 = 1 ∧ q % 2 = 0 ∧ o))) :
    vm w (p / 2 + if gl then 1 else 0) (q / 2 + if gl' then 1 else 0)
      ≤ vhatI w (p + sa) (q + sb) ∧
    vhatI w (p + sa) (q + sb) ≤ w (p / 2 + if gl then 1 else 0) (q / 2 + if gl' then 1 else 0) := by
  classical
  unfold vhatI
  have hsa2 : sa = 0 ∨ sa = 1 := by omega
  have hsb2 : sb = 0 ∨ sb = 1 := by omega
  by_cases hgl' : gl <;> by_cases ho' : o <;> by_cases hg2 : gl' <;>
    simp only [hgl', ho', hg2, ite_true, ite_false, true_and, and_true, false_and, and_false,
      or_false, or_true, not_true_eq_false, not_false_eq_true, true_implies, implies_true,
      imp_false, true_iff, false_iff, not_or] at h10 h01 ho hgl hgl2 ⊢ <;>
    split_ifs <;>
    first
    | (constructor
       · first
         | exact vm_le hw (by omega)
         | exact vm_le_vm hw (by omega)
       · first
         | exact w_le hw (by omega)
         | exact vm_le hw (by omega))

-- The rounding lemma for the left bundle, whose right knife is at `q + sb`.
private theorem round_first {w : ℕ → ℕ → ℝ} (hw : IMono w) (q sb : ℕ) (gl : Prop) [Decidable gl]
    (hsb : sb ≤ 1) (hgl : gl ↔ q % 2 = 1) :
    vm w 0 (q / 2 + if gl then 1 else 0) ≤ w 0 ((q + sb) / 2) ∧
    w 0 ((q + sb) / 2) ≤ w 0 (q / 2 + if gl then 1 else 0) := by
  by_cases hg : gl <;> simp only [hg, ite_true, ite_false, true_iff, false_iff] at hgl ⊢ <;>
    exact ⟨vm_le hw (by omega), w_le hw (by omega)⟩

-- The rounding lemma for the right bundle, whose left knife is at `p + sa`.
private theorem round_last {w : ℕ → ℕ → ℝ} (hw : IMono w) (m p sa : ℕ) (gl : Prop) [Decidable gl]
    (hsa : sa ≤ 1) (hp : p + 1 ≤ 2 * m) (hgl : p % 2 = 1 → gl) :
    vm w (p / 2 + if gl then 1 else 0) m ≤ vhatI w (p + sa) (2 * m) ∧
    vhatI w (p + sa) (2 * m) ≤ w (p / 2 + if gl then 1 else 0) m := by
  unfold vhatI
  have hsa2 : sa = 0 ∨ sa = 1 := by omega
  have h2m : (2 * m) % 2 = 0 := by omega
  have h2m' : 2 * m / 2 = m := by omega
  have h2m'' : (2 * m + 1) / 2 = m := by omega
  rw [h2m', h2m'']
  by_cases hgl' : gl <;> simp only [hgl', ite_true, ite_false, imp_false] at hgl ⊢ <;>
    split_ifs <;>
    first
    | exact ⟨vm_le hw (by omega), w_le hw (by omega)⟩
    | exact ⟨vm_le_vm hw (by omega), vm_le hw (by omega)⟩

end Rounding

/-! ### Intervals of the path -/

section Intervals

-- The goods `a, a + 1, …, b - 1` of the path `0, 1, …, m - 1`.
private def itv (m a b : ℕ) : Finset (Fin m) :=
  univ.filter fun g : Fin m => a ≤ (g : ℕ) ∧ (g : ℕ) < b

private theorem mem_itv {m a b : ℕ} {g : Fin m} : g ∈ itv m a b ↔ a ≤ (g : ℕ) ∧ (g : ℕ) < b := by
  simp [itv]

private theorem itv_subset {m a b a' b' : ℕ} (h1 : a' ≤ a) (h2 : b ≤ b') :
    itv m a b ⊆ itv m a' b' := fun g hg => by
  rw [mem_itv] at hg ⊢
  omega

private theorem itv_eq_empty {m a b : ℕ} (h : b ≤ a) : itv m a b = ∅ := by
  ext g
  simp only [mem_itv, notMem_empty, iff_false]
  omega

private theorem iMono_of_monotone {m : ℕ} {v : Finset (Fin m) → ℝ} (hv : Monotone v) :
    IMono fun a b => v (itv m a b) :=
  ⟨fun _ _ _ _ h1 h2 => hv (itv_subset h1 h2), fun _ _ _ _ h => by
    simp only
    rw [itv_eq_empty h]
    exact hv (empty_subset _)⟩

-- Removing an end good of a nonempty interval leaves an interval, worth `vm` at most.
private theorem exists_erase_of_vm_le {m a b : ℕ} (hb : b ≤ m) {v : Finset (Fin m) → ℝ}
    {x : ℝ} (h : vm (fun a b => v (itv m a b)) a b ≤ x) :
    itv m a b = ∅ ∨ ∃ g ∈ itv m a b,
      (∃ a' b' : ℕ, ∀ h : Fin m, h ∈ (itv m a b).erase g ↔ a' ≤ (h : ℕ) ∧ (h : ℕ) < b') ∧
        v ((itv m a b).erase g) ≤ x := by
  by_cases hab : a < b
  · right
    unfold vm at h
    simp only [hab, ↓reduceIte] at h
    rcases min_le_iff.1 h with h | h
    · refine ⟨⟨a, by omega⟩, mem_itv.2 ⟨le_rfl, hab⟩, ⟨a + 1, b, fun g => ?_⟩, ?_⟩
      · simp only [mem_erase, mem_itv, ne_eq, Fin.ext_iff]
        omega
      · have : (itv m a b).erase ⟨a, by omega⟩ = itv m (a + 1) b := by
          ext g
          simp only [mem_erase, mem_itv, ne_eq, Fin.ext_iff]
          omega
        rw [this]
        exact h
    · refine ⟨⟨b - 1, by omega⟩, mem_itv.2 ⟨by simp; omega, by simp; omega⟩,
        ⟨a, b - 1, fun g => ?_⟩, ?_⟩
      · simp only [mem_erase, mem_itv, ne_eq, Fin.ext_iff]
        omega
      · have : (itv m a b).erase ⟨b - 1, by omega⟩ = itv m a (b - 1) := by
          ext g
          simp only [mem_erase, mem_itv, ne_eq, Fin.ext_iff]
          omega
        rw [this]
        exact h
  · exact Or.inl (itv_eq_empty (by omega))

end Intervals

/-! ### Virtual values and labels -/

section Labels

variable {k : ℕ}

-- The corrected virtual value of bundle `j` at the knife positions `V`.
private noncomputable def vhat (w : ℕ → ℕ → ℝ) (V : Fin (k + 2) → ℕ) (j : Fin (k + 1)) : ℝ :=
  if (j : ℕ) = 0 then w 0 (V j.succ / 2) else vhatI w (V j.castSucc) (V j.succ)

-- A number below the value of every interval is below every virtual value.
private theorem le_vhat {w : ℕ → ℕ → ℝ} {x : ℝ} (hx : ∀ c d, x ≤ w c d) (V : Fin (k + 2) → ℕ)
    (j : Fin (k + 1)) : x ≤ vhat w V j := by
  unfold vhat vhatI vm
  split_ifs
  all_goals first | exact hx _ _ | exact le_min (hx _ _) (hx _ _)

-- A bundle between two knives at the same place has the least virtual value.
private theorem vhat_le_of_eq {w : ℕ → ℕ → ℝ} (hw : IMono w) {V : Fin (k + 2) → ℕ} (hV0 : V 0 = 0)
    {b : Fin (k + 1)} (hb : V b.castSucc = V b.succ) (b' : Fin (k + 1)) :
    vhat w V b ≤ vhat w V b' := by
  have hsmall : vhat w V b = w 0 (V b.succ / 2) ∧ V b.succ = 0 ∨
      vhat w V b = vm w (V b.castSucc / 2) ((V b.succ + 1) / 2) := by
    unfold vhat vhatI
    split_ifs with h1 h2
    · left
      refine ⟨rfl, ?_⟩
      have : b.castSucc = 0 := Fin.ext (by simp [h1])
      rw [← hb, this, hV0]
    · omega
    · right
      rfl
  rcases hsmall with ⟨h, h0⟩ | h
  · rw [h, h0]
    exact le_vhat (fun c d => hw.2 _ _ _ _ (by omega)) V b'
  · rw [h]
    exact le_vhat (fun c d => vm_le_of_small hw (by omega) c d) V b'

variable {ι : Type*}

-- The owner of a vertex: the agent of the residue of its sum.
private noncomputable def owner (e : Fin (k + 1) ≃ ι) (V : Fin (k + 2) → ℕ) : ι :=
  e ⟨(∑ l, V l) % (k + 1), Nat.mod_lt _ (by omega)⟩

open Classical in
-- The label of a vertex: a bundle between distinct knives that its owner values most.
private noncomputable def lab (e : Fin (k + 1) ≃ ι) (w : ι → ℕ → ℕ → ℝ)
    (V : Fin (k + 2) → ℕ) : Fin (k + 1) :=
  if h : (univ.filter fun j : Fin (k + 1) => V j.castSucc < V j.succ).Nonempty then
    Classical.choose (exists_max_image _ (fun j => vhat (w (owner e V)) V j) h)
  else 0

private theorem exists_lt_of_valid {m : ℕ} (hm : 0 < m) {V : Fin (k + 2) → ℕ} (hV : Valid m V) :
    ∃ j : Fin (k + 1), V j.castSucc < V j.succ := by
  by_contra h
  push Not at h
  have : ∀ j : Fin (k + 2), V j = 0 := by
    intro j
    induction j using Fin.induction with
    | zero => exact hV.1
    | succ j ih =>
      have := h j
      have := hV.2.2 (Fin.castSucc_le_succ j)
      omega
  have := this (Fin.last (k + 1))
  rw [hV.2.1] at this
  omega

private theorem lab_spec {m : ℕ} (hm : 0 < m) (e : Fin (k + 1) ≃ ι) (w : ι → ℕ → ℕ → ℝ)
    {V : Fin (k + 2) → ℕ} (hV : Valid m V) :
    V (lab e w V).castSucc < V (lab e w V).succ ∧
      ∀ j, V j.castSucc < V j.succ → vhat (w (owner e V)) V j ≤
        vhat (w (owner e V)) V (lab e w V) := by
  classical
  have hne : (univ.filter fun j : Fin (k + 1) => V j.castSucc < V j.succ).Nonempty := by
    obtain ⟨j, hj⟩ := exists_lt_of_valid hm hV
    exact ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩⟩
  have hspec := Classical.choose_spec
    (exists_max_image _ (fun j => vhat (w (owner e V)) V j) hne)
  have hlab : lab e w V = Classical.choose
      (exists_max_image _ (fun j => vhat (w (owner e V)) V j) hne) := by
    unfold lab
    simp only [hne, ↓reduceDIte]
  rw [hlab]
  exact ⟨(mem_filter.1 hspec.1).2, fun j hj => hspec.2 j (mem_filter.2 ⟨mem_univ _, hj⟩)⟩

end Labels

/-! ### Rounding a Kuhn chain -/

section Chain

variable {k m : ℕ}

-- A Kuhn chain of `k + 1` valid vertices.
private structure IsChain (k m : ℕ) (Y : Fin (k + 1) → Fin (k + 2) → ℕ) : Prop where
  valid : ∀ r, Valid m (Y r)
  mono : ∀ r r', r ≤ r' → ∀ l, Y r l ≤ Y r' l
  near : ∀ r r' l, Y r' l ≤ Y r l + 1
  sum : ∀ r, ∑ l, Y r l = ∑ l, Y 0 l + r

-- Every inner knife moves along the chain.
private theorem IsChain.moves {Y : Fin (k + 1) → Fin (k + 2) → ℕ} (hY : IsChain k m Y)
    (l : Fin (k + 2)) (h0 : 0 < (l : ℕ)) (hl : (l : ℕ) < k + 1) :
    Y (Fin.last k) l = Y 0 l + 1 := by
  set d : Fin (k + 2) → ℕ := fun l => Y (Fin.last k) l - Y 0 l
  have hd1 : ∀ l, d l ≤ 1 := fun l => by
    have := hY.near 0 (Fin.last k) l
    simp only [d]
    omega
  have hle : ∀ l, Y 0 l ≤ Y (Fin.last k) l := hY.mono 0 _ (Fin.zero_le _)
  have hsum : ∑ l, d l = k := by
    have h1 := hY.sum (Fin.last k)
    have h2 : ∑ l, Y (Fin.last k) l = ∑ l, (Y 0 l + d l) :=
      sum_congr rfl fun l _ => by have := hle l; simp only [d]; omega
    rw [h2, sum_add_distrib] at h1
    simp only [Fin.val_last] at h1
    omega
  have hd0 : d 0 = 0 := by
    have := (hY.valid (Fin.last k)).1
    have := (hY.valid 0).1
    simp only [d]
    omega
  have hdl : d (Fin.last (k + 1)) = 0 := by
    have := (hY.valid (Fin.last k)).2.1
    have := (hY.valid 0).2.1
    simp only [d]
    omega
  by_contra hne
  have hdl0 : d l = 0 := by
    have h1 := hle l
    have h2 := hd1 l
    simp only [d] at h2 ⊢
    omega
  -- The sum of `d` over all knives is at most the number `k - 1` of other inner knives.
  have hsub : ∑ l', d l' ≤ ∑ l' ∈ (univ.erase 0).erase (Fin.last (k + 1)) |>.erase l, 1 := by
    rw [← sum_erase_add _ _ (mem_univ (0 : Fin (k + 2))), hd0, add_zero]
    have hlast : Fin.last (k + 1) ∈ univ.erase (0 : Fin (k + 2)) :=
      mem_erase.2 ⟨fun h => by simp [Fin.ext_iff] at h, mem_univ _⟩
    rw [← sum_erase_add _ _ hlast, hdl, add_zero]
    have hlm : l ∈ (univ.erase (0 : Fin (k + 2))).erase (Fin.last (k + 1)) :=
      mem_erase.2 ⟨fun h => by simp [h] at hl, mem_erase.2 ⟨fun h => by simp [h] at h0,
        mem_univ _⟩⟩
    rw [← sum_erase_add _ _ hlm, hdl0, add_zero]
    exact sum_le_sum fun l' _ => hd1 l'
  rw [sum_const, smul_eq_mul, mul_one] at hsub
  have hcard :
      (((univ.erase (0 : Fin (k + 2))).erase (Fin.last (k + 1))).erase l).card = k - 1 := by
    rw [card_erase_of_mem, card_erase_of_mem, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin]
    · omega
    · exact mem_erase.2 ⟨fun h => by simp [Fin.ext_iff] at h, mem_univ _⟩
    · exact mem_erase.2 ⟨fun h => by simp [h] at hl, mem_erase.2 ⟨fun h => by simp [h] at h0,
        mem_univ _⟩⟩
  omega

end Chain

section Round

variable {k m : ℕ}

-- Knife positions indexed by natural numbers.
private def kn (V : Fin (k + 2) → ℕ) (l : ℕ) : ℕ := if h : l < k + 2 then V ⟨l, h⟩ else 0

private theorem kn_of_lt (V : Fin (k + 2) → ℕ) {l : ℕ} (h : l < k + 2) : kn V l = V ⟨l, h⟩ := by
  simp [kn, h]

-- Knife `l` moves before knife `l + 1` along the chain.
private def MovesFirst (Y : Fin (k + 1) → Fin (k + 2) → ℕ) (l : ℕ) : Prop :=
  ∃ r, kn (Y r) l = kn (Y 0) l + 1 ∧ kn (Y r) (l + 1) = kn (Y 0) (l + 1)

-- The good hidden by knife `l` goes to the bundle on the left of the knife.
private def GoesLeft (P : ℕ → ℕ) (o : ℕ → Prop) : ℕ → Prop
  | 0 => False
  | 1 => P 1 % 2 = 1
  | l + 2 => P (l + 1) / 2 = P (l + 2) / 2 ∨ P (l + 2) % 2 = 1 ∨
      (GoesLeft P o (l + 1) ∧ ¬(P (l + 1) % 2 = 1 ∧ P (l + 2) % 2 = 0 ∧ o (l + 1)))

private theorem goesLeft_of_odd (P : ℕ → ℕ) (o : ℕ → Prop) {l : ℕ} (hl : 0 < l)
    (h : P l % 2 = 1) : GoesLeft P o l := by
  match l, hl with
  | 1, _ => exact h
  | l + 2, _ => exact Or.inr (Or.inl h)

open Classical in
-- The cuts of the rounded division: bundle `j` is the interval `[cut j, cut (j + 1))`.
private noncomputable def cut (k m : ℕ) (P : ℕ → ℕ) (o : ℕ → Prop) (l : ℕ) : ℕ :=
  if l = 0 then 0 else if l = k + 1 then m else P l / 2 + if GoesLeft P o l then 1 else 0

-- The corrected rounding lemma: at every vertex of the chain, every agent's virtual value of a
-- bundle lies between the values of its rounded bundle before and after the removal of an end good.
private theorem round_bundle {Y : Fin (k + 1) → Fin (k + 2) → ℕ} (hY : IsChain k m Y)
    {w : ℕ → ℕ → ℝ} (hw : IMono w) (r j : Fin (k + 1)) :
    vm w (cut k m (kn (Y 0)) (MovesFirst Y) j) (cut k m (kn (Y 0)) (MovesFirst Y) (j + 1)) ≤
        vhat w (Y r) j ∧
      vhat w (Y r) j ≤
        w (cut k m (kn (Y 0)) (MovesFirst Y) j) (cut k m (kn (Y 0)) (MovesFirst Y) (j + 1)) := by
  classical
  set P := kn (Y 0) with hP
  set o := MovesFirst Y with ho
  have hstep : ∀ l, Y 0 l ≤ Y r l ∧ Y r l ≤ Y 0 l + 1 := fun l =>
    ⟨hY.mono 0 r (Fin.zero_le _) l, hY.near 0 r l⟩
  have hvr := hY.valid r
  have hv0 := hY.valid 0
  obtain ⟨j, hj⟩ := j
  have hjc : (Fin.castSucc ⟨j, hj⟩ : Fin (k + 2)) = ⟨j, by omega⟩ := rfl
  have hjs : (Fin.succ ⟨j, hj⟩ : Fin (k + 2)) = ⟨j + 1, by omega⟩ := rfl
  have hPj : P j = Y 0 ⟨j, by omega⟩ := kn_of_lt _ _
  have hPj1 : P (j + 1) = Y 0 ⟨j + 1, by omega⟩ := kn_of_lt _ _
  -- The last knife sits at `2 * m`.
  have hlast : ∀ r', Y r' ⟨k + 1, by omega⟩ = 2 * m := fun r' => (hY.valid r').2.1
  by_cases hj0 : j = 0
  · subst hj0
    have hv : vhat w (Y r) ⟨0, hj⟩ = w 0 (Y r ⟨1, by omega⟩ / 2) := by
      simp [vhat]
    rw [hv]
    by_cases hk : k = 0
    · subst hk
      have h1 : Y r ⟨1, by omega⟩ = 2 * m := hlast r
      have hc0 : cut 0 m P o 0 = 0 := by simp [cut]
      have hc1 : cut 0 m P o (0 + 1) = m := by simp [cut]
      simp only at *
      rw [h1, hc0, hc1, show 2 * m / 2 = m by omega]
      exact ⟨vm_le hw (by omega), le_rfl⟩
    · have hc0 : cut k m P o 0 = 0 := by simp [cut]
      have hc1 : cut k m P o (0 + 1) = P 1 / 2 + if GoesLeft P o 1 then 1 else 0 := by
        have : (1 : ℕ) ≠ k + 1 := by omega
        simp only [cut, zero_add, one_ne_zero, this, ↓reduceIte]
      simp only
      rw [hc0, hc1]
      have hP1 : P 1 = Y 0 ⟨1, by omega⟩ := kn_of_lt _ _
      have h := hstep ⟨1, by omega⟩
      have := round_first hw (P 1) (Y r ⟨1, by omega⟩ - P 1) (GoesLeft P o 1) (by omega)
        Iff.rfl
      rwa [show P 1 + (Y r ⟨1, by omega⟩ - P 1) = Y r ⟨1, by omega⟩ by omega] at this
  · have hv : vhat w (Y r) ⟨j, hj⟩ = vhatI w (Y r ⟨j, by omega⟩) (Y r ⟨j + 1, by omega⟩) := by
      simp only [vhat, hj0, ↓reduceIte]
      rfl
    simp only
    rw [hv]
    have hcj : cut k m P o j = P j / 2 + if GoesLeft P o j then 1 else 0 := by
      have : j ≠ k + 1 := by omega
      simp only [cut, hj0, this, ↓reduceIte]
    have hsa := hstep ⟨j, by omega⟩
    have hgl : P j % 2 = 1 → GoesLeft P o j := goesLeft_of_odd P o (by omega)
    by_cases hjk : j = k
    · -- The right bundle.
      subst hjk
      have hc : cut j m P o (j + 1) = m := by simp [cut]
      rw [hcj, hc, hlast r]
      have hmv := hY.moves ⟨j, by omega⟩ (by simp only; omega) (by simp only; omega)
      have hle := (hY.valid (Fin.last j)).2.2
        (show (⟨j, by omega⟩ : Fin (j + 2)) ≤ ⟨j + 1, by omega⟩ from
          Fin.le_iff_val_le_val.2 (by simp only; omega))
      have hl2 := hlast (Fin.last j)
      have := round_last hw m (P j) (Y r ⟨j, by omega⟩ - P j) (GoesLeft P o j) (by omega)
        (by omega) hgl
      rwa [show P j + (Y r ⟨j, by omega⟩ - P j) = Y r ⟨j, by omega⟩ by omega] at this
    · -- An inner bundle.
      have hc : cut k m P o (j + 1) = P (j + 1) / 2 + if GoesLeft P o (j + 1) then 1 else 0 := by
        have h1 : j + 1 ≠ 0 := by omega
        have h2 : j + 1 ≠ k + 1 := by omega
        simp only [cut, h1, h2, ↓reduceIte]
      rw [hcj, hc]
      have hsb := hstep ⟨j + 1, by omega⟩
      have hmono0 := hv0.2.2 (show (⟨j, by omega⟩ : Fin (k + 2)) ≤ ⟨j + 1, by omega⟩ from
        Fin.le_iff_val_le_val.2 (by simp only; omega))
      have hkn : ∀ r' : Fin (k + 1), kn (Y r') j = Y r' ⟨j, by omega⟩ ∧
          kn (Y r') (j + 1) = Y r' ⟨j + 1, by omega⟩ := fun r' => ⟨kn_of_lt _ _, kn_of_lt _ _⟩
      have h10 : Y r ⟨j, by omega⟩ - P j = 1 → Y r ⟨j + 1, by omega⟩ - P (j + 1) = 0 → o j := by
        intro h1 h2
        refine ⟨r, ?_, ?_⟩
        · rw [(hkn r).1, (hkn 0).1]
          omega
        · rw [(hkn r).2, (hkn 0).2]
          omega
      have h01 : Y r ⟨j, by omega⟩ - P j = 0 → Y r ⟨j + 1, by omega⟩ - P (j + 1) = 1 → ¬ o j := by
        rintro h1 h2 ⟨r', h3, h4⟩
        rw [(hkn r').1, (hkn 0).1] at h3
        rw [(hkn r').2, (hkn 0).2] at h4
        rcases le_total r r' with h | h
        · have := hY.mono r r' h ⟨j + 1, by omega⟩
          omega
        · have := hY.mono r' r h ⟨j, by omega⟩
          omega
      have ho : o j → P j + 1 ≤ P (j + 1) := by
        rintro ⟨r', h3, h4⟩
        rw [(hkn r').1, (hkn 0).1] at h3
        rw [(hkn r').2, (hkn 0).2] at h4
        have := (hY.valid r').2.2 (show (⟨j, by omega⟩ : Fin (k + 2)) ≤ ⟨j + 1, by omega⟩ from
          Fin.le_iff_val_le_val.2 (by simp only; omega))
        omega
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have := round_interior hw (P (j' + 1)) (P (j' + 1 + 1)) (Y r ⟨j' + 1, by omega⟩ - P (j' + 1))
        (Y r ⟨j' + 1 + 1, by omega⟩ - P (j' + 1 + 1)) (o (j' + 1)) (GoesLeft P o (j' + 1))
        (GoesLeft P o (j' + 1 + 1)) (by omega) (by omega) h10 h01 (by omega) ho hgl Iff.rfl
      rwa [show P (j' + 1) + (Y r ⟨j' + 1, by omega⟩ - P (j' + 1)) = Y r ⟨j' + 1, by omega⟩ by
          omega,
        show P (j' + 1 + 1) + (Y r ⟨j' + 1 + 1, by omega⟩ - P (j' + 1 + 1)) =
          Y r ⟨j' + 1 + 1, by omega⟩ by omega] at this

private theorem cut_le_succ {Y : Fin (k + 1) → Fin (k + 2) → ℕ} (hY : IsChain k m Y) {j : ℕ}
    (hj : j < k + 1) :
    cut k m (kn (Y 0)) (MovesFirst Y) j ≤ cut k m (kn (Y 0)) (MovesFirst Y) (j + 1) := by
  classical
  set P := kn (Y 0)
  set o := MovesFirst Y
  by_cases hj0 : j = 0
  · subst hj0
    simp [cut]
  have hcj : cut k m P o j = P j / 2 + if GoesLeft P o j then 1 else 0 := by
    have : j ≠ k + 1 := by omega
    simp only [cut, hj0, this, ↓reduceIte]
  rw [hcj]
  by_cases hjk : j = k
  · subst hjk
    have hc : cut j m P o (j + 1) = m := by simp [cut]
    rw [hc]
    have hmv := hY.moves ⟨j, by omega⟩ (by simp only; omega) (by simp only; omega)
    have hle := (hY.valid (Fin.last j)).2.2
      (show (⟨j, by omega⟩ : Fin (j + 2)) ≤ ⟨j + 1, by omega⟩ from
        Fin.le_iff_val_le_val.2 (by simp only; omega))
    have hl2 : Y (Fin.last j) ⟨j + 1, by omega⟩ = 2 * m := (hY.valid _).2.1
    have hPj : P j = Y 0 ⟨j, by omega⟩ := kn_of_lt _ _
    split_ifs <;> omega
  · have hc : cut k m P o (j + 1) = P (j + 1) / 2 + if GoesLeft P o (j + 1) then 1 else 0 := by
      have h1 : j + 1 ≠ 0 := by omega
      have h2 : j + 1 ≠ k + 1 := by omega
      simp only [cut, h1, h2, ↓reduceIte]
    rw [hc]
    have hPj : P j = Y 0 ⟨j, by omega⟩ := kn_of_lt _ _
    have hPj1 : P (j + 1) = Y 0 ⟨j + 1, by omega⟩ := kn_of_lt _ _
    have hmono := (hY.valid 0).2.2 (show (⟨j, by omega⟩ : Fin (k + 2)) ≤ ⟨j + 1, by omega⟩ from
      Fin.le_iff_val_le_val.2 (by simp only; omega))
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    by_cases h : P (j' + 1) / 2 = P (j' + 1 + 1) / 2
    · have : GoesLeft P o (j' + 1 + 1) := Or.inl h
      simp only [this, ↓reduceIte]
      split_ifs <;> omega
    · split_ifs <;> omega

private theorem cut_le {Y : Fin (k + 1) → Fin (k + 2) → ℕ} (hY : IsChain k m Y) {j j' : ℕ}
    (h : j ≤ j') (hj' : j' ≤ k + 1) :
    cut k m (kn (Y 0)) (MovesFirst Y) j ≤ cut k m (kn (Y 0)) (MovesFirst Y) j' := by
  induction j', h using Nat.le_induction with
  | base => exact le_rfl
  | succ j' hjj' ih => exact (ih (by omega)).trans (cut_le_succ hY (by omega))

private theorem cut_last (P : ℕ → ℕ) (o : ℕ → Prop) : cut k m P o (k + 1) = m := by
  simp [cut]

private theorem cut_zero (P : ℕ → ℕ) (o : ℕ → Prop) : cut k m P o 0 = 0 := by
  simp [cut]

end Round

/-! ### Connected EF1 allocations -/

open Classical in
/-- **Connected EF1 allocations on a path exist.** Let the goods `0, 1, …, m - 1` lie on a path,
and let finitely many agents, at least one, have monotone valuations $v_i$ of sets of goods. Then
the goods can be divided into intervals, one per agent, so that the allocation is EF1 for
connected bundles: for all agents $i$ and $j$, the bundle $A_j$ is empty or has a good $g$ such
that $A_j \setminus \{g\}$ is an interval and $v_i(A_j \setminus \{g\}) \le v_i(A_i)$.

Here an interval is a set `{g | a ≤ g < b}` of consecutive goods, possibly empty, and the bundles
partition the goods: every good lies in exactly one bundle. Only the values of intervals matter.

Source's version: Igarashi states this for valuations of the connected bundles with
$v_i(\emptyset) = 0$, and proves it by rounding a fully coloured simplex of Kuhn's triangulation of
the knife positions; her virtual values give an empty interior bundle the value $0$, and her
colours are the nonempty bundles. With these, her rounding lemma fails, so a corrected version
is derived here: an empty interior bundle between two hidden goods is valued as those goods after
the removal of the worse one, and the colours are the bundles between distinct knives.

Source: A. Igarashi, *How to cut a discrete cake fairly*, Proceedings of the AAAI Conference on
Artificial Intelligence 37(5) (2023), 5681–5688; numbering of arXiv:2209.01348v2 (the version
read), <https://arxiv.org/abs/2209.01348>: Theorem 2, Algorithm 1 and Lemma 1 (pp. 7–16). -/
public theorem exists_connected_ef1 {ι : Type*} [Finite ι] [Nonempty ι] (m : ℕ)
    (v : ι → Finset (Fin m) → ℝ) (hv : ∀ i, Monotone (v i)) :
    ∃ A : ι → Finset (Fin m), (∀ g, ∃! i, g ∈ A i) ∧
      (∀ i, ∃ a b : ℕ, ∀ g : Fin m, g ∈ A i ↔ a ≤ (g : ℕ) ∧ (g : ℕ) < b) ∧
      ∀ i j, A j = ∅ ∨ ∃ g ∈ A j,
        (∃ a b : ℕ, ∀ h : Fin m, h ∈ (A j).erase g ↔ a ≤ (h : ℕ) ∧ (h : ℕ) < b) ∧
          v i ((A j).erase g) ≤ v i (A i) := by
  have := Fintype.ofFinite ι
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨fun _ => ∅, fun g => g.elim0, fun _ => ⟨0, 0, fun g => g.elim0⟩,
      fun _ _ => Or.inl rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι = k + 1 :=
    ⟨Fintype.card ι - 1, by have := Fintype.card_pos (α := ι); omega⟩
  set e : Fin (k + 1) ≃ ι := (Fintype.equivFinOfCardEq hk).symm
  set w : ι → ℕ → ℕ → ℝ := fun i a b => v i (itv m a b)
  have hw : ∀ i, IMono (w i) := fun i => iMono_of_monotone (hv i)
  obtain ⟨Y, hYv, hYmono, hYnear, hYsum, hYinj⟩ :=
    exists_chain m (lab e w) fun V hV => (lab_spec hm e w hV).1
  have hY : IsChain k m Y := ⟨hYv, hYmono, hYnear, hYsum⟩
  set c : ℕ → ℕ := cut k m (kn (Y 0)) (MovesFirst Y)
  -- The owners of the chain's vertices are distinct.
  set own : Fin (k + 1) → ι := fun r => owner e (Y r)
  have hown : Function.Injective own := by
    intro r r' h
    have h0 := e.injective h
    have h1 := congrArg Fin.val h0
    simp only at h1
    rw [hYsum r, hYsum r'] at h1
    have h2 : (r : ℕ) % (k + 1) = r' % (k + 1) := Nat.ModEq.add_left_cancel' _ h1
    rwa [Nat.mod_eq_of_lt r.2, Nat.mod_eq_of_lt r'.2, Fin.val_inj] at h2
  set ρ := Equiv.ofBijective own
    ((Fintype.bijective_iff_injective_and_card own).2 ⟨hown, by simp [hk]⟩)
  -- Agent `i` owns the vertex `ρ.symm i` and gets the bundle of its label there.
  set σ : ι → Fin (k + 1) := fun i => lab e w (Y (ρ.symm i))
  have hσ : Function.Bijective σ :=
    (Fintype.bijective_iff_injective_and_card σ).2
      ⟨fun i i' h => ρ.symm.injective (hYinj h), by simp [hk]⟩
  have hcm : ∀ j : Fin (k + 1), c (j + 1) ≤ m := fun j => by
    have := cut_le hY (show (j : ℕ) + 1 ≤ k + 1 by omega) le_rfl
    rwa [cut_last] at this
  refine ⟨fun i => itv m (c (σ i)) (c ((σ i : ℕ) + 1)), fun g => ?_,
    fun i => ⟨_, _, fun g => mem_itv⟩, fun i i' => ?_⟩
  · -- Every good lies in exactly one bundle.
    have hex : ∃ b : Fin (k + 1), c b ≤ g ∧ (g : ℕ) < c ((b : ℕ) + 1) := by
      set S := univ.filter fun b : Fin (k + 1) => c b ≤ g
      have hS : S.Nonempty := ⟨0, mem_filter.2 ⟨mem_univ _, by simp [c, cut_zero]⟩⟩
      refine ⟨S.max' hS, (mem_filter.1 (S.max'_mem hS)).2, ?_⟩
      by_contra hlt
      push Not at hlt
      by_cases hb : (S.max' hS : ℕ) + 1 < k + 1
      · have hmem : (⟨(S.max' hS : ℕ) + 1, hb⟩ : Fin (k + 1)) ∈ S :=
          mem_filter.2 ⟨mem_univ _, hlt⟩
        have := S.le_max' _ hmem
        rw [Fin.le_iff_val_le_val] at this
        simp only at this
        omega
      · have : (S.max' hS : ℕ) + 1 = k + 1 := by omega
        have hcl : c (k + 1) = m := cut_last _ _
        rw [this, hcl] at hlt
        exact absurd g.2 (not_lt.2 hlt)
    obtain ⟨b, hb1, hb2⟩ := hex
    obtain ⟨i, hi⟩ := hσ.2 b
    refine ⟨i, ?_, fun i' hi' => ?_⟩
    · change g ∈ itv m (c (σ i)) (c ((σ i : ℕ) + 1))
      rw [hi]
      exact mem_itv.2 ⟨hb1, hb2⟩
    have hi'' : g ∈ itv m (c (σ i')) (c ((σ i' : ℕ) + 1)) := hi'
    rw [mem_itv] at hi''
    apply hσ.1
    rw [hi]
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : c ((σ i' : ℕ) + 1) ≤ c b := cut_le hY (show (σ i' : ℕ) + 1 ≤ b by exact h) (by omega)
      omega
    · have : c ((b : ℕ) + 1) ≤ c (σ i') := cut_le hY (show (b : ℕ) + 1 ≤ σ i' by exact h) (by omega)
      omega
  · -- EF1.
    set r := ρ.symm i
    have hri : own r = i := ρ.apply_symm_apply i
    have hspec := lab_spec hm e w (hYv r)
    have hown_r : owner e (Y r) = i := hri
    rw [hown_r] at hspec
    have hup := (round_bundle hY (hw i) r (σ i)).2
    have hlow := (round_bundle hY (hw i) r (σ i')).1
    have hmax : vhat (w i) (Y r) (σ i') ≤ vhat (w i) (Y r) (σ i) := by
      by_cases hlt : Y r (σ i').castSucc < Y r (σ i').succ
      · exact hspec.2 _ hlt
      · exact vhat_le_of_eq (hw i) (hYv r).1
          (le_antisymm ((hYv r).2.2 (Fin.castSucc_le_succ _)) (not_lt.1 hlt)) _
    have := hlow.trans (hmax.trans hup)
    exact exists_erase_of_vm_le (hcm (σ i')) this

-- EF1 for connected bundles gives EF2 for connected bundles.
private theorem ef2_of_ef1 {m : ℕ} {v : Finset (Fin m) → ℝ} (hv : Monotone v) {A B : Finset (Fin m)}
    (h : B = ∅ ∨ ∃ g ∈ B,
      (∃ a b : ℕ, ∀ x : Fin m, x ∈ B.erase g ↔ a ≤ (x : ℕ) ∧ (x : ℕ) < b) ∧
        v (B.erase g) ≤ v A) :
    B.card ≤ 1 ∨ ∃ g ∈ B, ∃ g' ∈ B, g ≠ g' ∧
      (∃ a b : ℕ, ∀ x : Fin m, x ∈ B \ {g, g'} ↔ a ≤ (x : ℕ) ∧ (x : ℕ) < b) ∧
        v (B \ {g, g'}) ≤ v A := by
  rcases h with rfl | ⟨g, hg, ⟨a, b, hab⟩, hle⟩
  · simp
  by_cases hcard : B.card ≤ 1
  · exact Or.inl hcard
  right
  have hne : (B.erase g).Nonempty := by
    rw [← card_pos, card_erase_of_mem hg]
    omega
  obtain ⟨x, hx⟩ := hne
  have hax : a < b := by have := (hab x).1 hx; omega
  have ha : a < m := by have := (hab x).1 hx; have := x.2; omega
  set g' : Fin m := ⟨a, ha⟩
  have hg' : g' ∈ B.erase g := (hab g').2 ⟨le_rfl, hax⟩
  refine ⟨g, hg, g', (mem_erase.1 hg').2, fun h => (mem_erase.1 hg').1 h.symm, ⟨a + 1, b, ?_⟩, ?_⟩
  · intro y
    have := hab y
    simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase] at this ⊢
    constructor
    · rintro ⟨hy, hyg⟩
      push Not at hyg
      have h1 := this.1 ⟨hyg.1, hy⟩
      have : (y : ℕ) ≠ a := fun h => hyg.2 (Fin.ext h)
      omega
    · intro hy
      have h1 := this.2 ⟨by omega, hy.2⟩
      refine ⟨h1.2, fun h => ?_⟩
      rcases h with rfl | rfl
      · exact h1.1 rfl
      · simp [g'] at hy
  · refine le_trans (hv fun y hy => ?_) hle
    simp only [mem_sdiff, mem_insert, mem_singleton] at hy
    push Not at hy
    exact mem_erase.2 ⟨hy.2.1, hy.1⟩

/-- **EF1 allocations with connected bundles on a path for up to four agents.** Let the goods
`0, 1, …, m - 1` lie on a path, and let finitely many agents, at least one, have monotone valuations
$v_i$ of sets of goods. An allocation is connected if every bundle is an interval of consecutive
goods.
* If there are at most four agents, there is a connected allocation that is EF1 for connected
  bundles: for all agents $i$ and $j$, the bundle $A_j$ is empty or has a good $g$ such that
  $A_j \setminus \{g\}$ is an interval and $v_i(A_j \setminus \{g\}) \le v_i(A_i)$.
* For every number of agents, there is a connected allocation that is EF2 for connected bundles:
  for all agents $i$ and $j$, the bundle $A_j$ has at most one good, or has two goods $g \ne g'$
  such that $A_j \setminus \{g, g'\}$ is an interval and
  $v_i(A_j \setminus \{g, g'\}) \le v_i(A_i)$.

Here an interval is a set `{g | a ≤ g < b}` of consecutive goods, possibly empty, and the bundles
partition the goods: every good lies in exactly one bundle.

Source's version: Bilò, Caragiannis, Flammini, Igarashi, Monaco, Peters, Vinci and Zwicker state
these for valuations of the connected bundles; they prove the case of two agents by a discrete
cut-and-choose, of three agents by a discrete moving knife, and of four agents and EF2 by Sperner's
lemma on Kuhn's triangulation of the knife positions. Here both parts follow from the existence of
connected EF1 allocations for any number of agents (Igarashi, AAAI 2023, with a correction derived
here), EF2 by the removal of one more end good.

Source: V. Bilò, I. Caragiannis, M. Flammini, A. Igarashi, G. Monaco, D. Peters, C. Vinci and
W. S. Zwicker, *Almost envy-free allocations with connected bundles*, Games and Economic Behavior
131 (2022), 197–221; numbering of arXiv:1808.09406v2 (the version read),
<https://arxiv.org/abs/1808.09406>: Definitions 2.1 and 5.1, Proposition 3.2 and Theorems 4.3,
5.4 and 6.2 (pp. 4–19). A. Igarashi, *How to cut a discrete cake fairly*, Proceedings of the AAAI
Conference on Artificial Intelligence 37(5) (2023), 5681–5688; numbering of arXiv:2209.01348v2
(the version read), <https://arxiv.org/abs/2209.01348>: Theorem 2, Algorithm 1 and Lemma 1
(pp. 7–16). -/
public theorem exists_connected_ef1_of_card_le_four_and_ef2 {ι : Type*} [Fintype ι] [Nonempty ι]
    (m : ℕ) (v : ι → Finset (Fin m) → ℝ) (hv : ∀ i, Monotone (v i)) :
    (Fintype.card ι ≤ 4 → ∃ A : ι → Finset (Fin m), (∀ g, ∃! i, g ∈ A i) ∧
      (∀ i, ∃ a b : ℕ, ∀ g : Fin m, g ∈ A i ↔ a ≤ (g : ℕ) ∧ (g : ℕ) < b) ∧
      ∀ i j, A j = ∅ ∨ ∃ g ∈ A j,
        (∃ a b : ℕ, ∀ h : Fin m, h ∈ (A j).erase g ↔ a ≤ (h : ℕ) ∧ (h : ℕ) < b) ∧
          v i ((A j).erase g) ≤ v i (A i)) ∧
    ∃ A : ι → Finset (Fin m), (∀ g, ∃! i, g ∈ A i) ∧
      (∀ i, ∃ a b : ℕ, ∀ g : Fin m, g ∈ A i ↔ a ≤ (g : ℕ) ∧ (g : ℕ) < b) ∧
      ∀ i j, (A j).card ≤ 1 ∨ ∃ g ∈ A j, ∃ g' ∈ A j, g ≠ g' ∧
        (∃ a b : ℕ, ∀ h : Fin m, h ∈ A j \ {g, g'} ↔ a ≤ (h : ℕ) ∧ (h : ℕ) < b) ∧
          v i (A j \ {g, g'}) ≤ v i (A i) := by
  obtain ⟨A, hA1, hA2, hA3⟩ := exists_connected_ef1 m v hv
  exact ⟨fun _ => ⟨A, hA1, hA2, hA3⟩, A, hA1, hA2, fun i j => ef2_of_ef1 (hv i) (hA3 i j)⟩

end MathlibExt.GameTheory.FairDivision.ConnectedEF1Path

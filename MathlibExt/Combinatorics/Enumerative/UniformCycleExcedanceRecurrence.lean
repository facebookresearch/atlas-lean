/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
-- Reuse the order-preserving disjoint-block construction and its inverse on permutations.
import all MathlibExt.Combinatorics.AssociatedStirlingEulerian

/-! # Excedances of permutations with a prescribed common cycle length -/

namespace MetaMathlibExt

open Equiv

private lemma uniform_iff {r n : ℕ} (σ : Perm (Fin n)) :
    IsRCyclePerm r n σ ↔ ∀ x, (orbitFinset σ x).card = r := by
  unfold IsRCyclePerm orbitFinset; congr!

-- The marked cycle has all j+1 points of its block. Every other orbit is transported
-- unchanged from the complement, so it is enough to check the indicated two conditions.
private lemma uniform_join_iff {r n j : ℕ} (t : BlockChoice n j) (p : Perm (Fin (j + 1)))
    (q : Perm (Fin (n - j))) (hp : ∀ x y, p.SameCycle x y) :
    IsRCyclePerm r (n + 1) (joinChoice t p q) ↔ j + 1 = r ∧ IsRCyclePerm r (n - j) q := by
  rw [uniform_iff, uniform_iff]
  let s := markedBlock t.val
  have ha : s.card = j + 1 := blockChoice_left_card t
  have hb : sᶜ.card = n - j := blockChoice_right_card t
  have left (x : Fin (j + 1)) :
      (orbitFinset (joinChoice t p q) (s.orderEmbOfFin ha x)).card = j + 1 := by
    have hall : orbitFinset p x = Finset.univ :=
      Finset.eq_univ_of_forall (fun y ↦ mem_orbitFinset.mpr (hp x y))
    have h := congrArg Finset.card (spliceBlocks_orbit_left s ha hb p q x)
    simpa only [joinChoice, s, Finset.card_map, hall, Finset.card_univ, Fintype.card_fin]
      using h.symm
  have right (x : Fin (n - j)) :
      (orbitFinset (joinChoice t p q) (sᶜ.orderEmbOfFin hb x)).card = (orbitFinset q x).card := by
    simpa only [joinChoice, s, Finset.card_map] using
      (congrArg Finset.card (spliceBlocks_orbit_right s ha hb p q x)).symm
  constructor
  · intro h; exact ⟨(left 0).symm.trans (h _), fun x ↦ (right x).symm.trans (h _)⟩
  · rintro ⟨hr, hq⟩ x
    by_cases hx : x ∈ s
    · obtain ⟨y, rfl⟩ : x ∈ Set.range (s.orderEmbOfFin ha) := by simpa using hx
      exact (left y).trans hr
    · obtain ⟨y, rfl⟩ : x ∈ Set.range (sᶜ.orderEmbOfFin hb) := by simpa using hx
      exact (right y).trans (hq y)

private abbrev Uniform (r n m : ℕ) :=
  {p : Perm (Fin n) // IsRCyclePerm r n p ∧ excedanceCount n p = m}

-- Write the cycle length as s+1 to avoid transporting permutations across subtractions.
private abbrev Choices (s n m : ℕ) :=
  BlockChoice n s × (Σ i : ↥(Finset.Icc 1 m),
    CircularWithExcedances (s + 1) i × Uniform (s + 1) (n - s) (m - i.val))

private noncomputable def assemble {s n m : ℕ} : Choices s n m → Uniform (s + 1) (n + 1) m :=
  fun ⟨t, i, p, q⟩ ↦ ⟨joinChoice t p.val q.val,
    (uniform_join_iff t p.val q.val p.property.1.2).mpr ⟨rfl, q.property.1⟩, by
      rw [joinChoice_excedances, p.property.2, q.property.2]
      exact Nat.add_sub_of_le (Finset.mem_Icc.mp i.property).2⟩

private lemma assemble_injective (s n m : ℕ) : Function.Injective (@assemble s n m) := by
  rintro ⟨t, i, p, q⟩ ⟨u, k, p', q'⟩ h
  have eqn : joinChoice t p.val q.val = joinChoice u p'.val q'.val := congrArg Subtype.val h
  have ht : t = u := Subtype.ext <|
    joinChoice_label_injective t u _ _ _ _ p.property.1.2 p'.property.1.2 eqn
  subst u
  have pair := joinChoice_injective t _ _ _ _ eqn
  have ep := congrArg Prod.fst pair
  have ei : i = k := Subtype.ext <| p.property.2.symm.trans
    ((congrArg (excedanceCount (s + 1)) ep).trans p'.property.2)
  subst k
  have hp : p = p' := Subtype.ext ep
  have hq : q = q' := Subtype.ext (congrArg Prod.snd pair)
  subst p'; subst q'; rfl

private lemma assemble_surjective {s n m : ℕ} (hs : 1 ≤ s) :
    Function.Surjective (@assemble s n m) := by
  rintro ⟨σ, hσ, hm⟩
  have hl : IsRAssociatedCyclePerm s (n + 1) σ := (associated_iff_orbitFinset _ _ _).mpr
    (fun x ↦ by rw [(uniform_iff σ).mp hσ x]; omega)
  obtain ⟨⟨⟨j, hj⟩, t, i, p, q⟩, eqn⟩ :=
    joinCase_surjective (n := n) (m := m) hs ⟨σ, hl, hm⟩
  have heq : joinChoice t p.val q.val = σ := congrArg Subtype.val eqn
  have hu := (uniform_join_iff t p.val q.val p.property.1.2).mp (heq.symm ▸ hσ)
  have hjs : j = s := Nat.succ.inj hu.1
  subst j
  exact ⟨⟨t, i, p, ⟨q.val, hu.2, q.property.2⟩⟩, Subtype.ext heq⟩

open scoped Classical in
private lemma card_uniform (r n m : ℕ) : Fintype.card (Uniform r n m) =
    rCycleStirlingEulerian r n m := by
  unfold rCycleStirlingEulerian
  apply Fintype.card_of_subtype; simp

-- The bijection also works beyond the stated range of excedance counts (both sides vanish), so
-- the recurrence holds without the bound `m ≤ n`.
private theorem succ_all (r n m : ℕ) (hr : 2 ≤ r) :
    rCycleStirlingEulerian r (n + 1) m =
      n.choose (r - 1) * ∑ k ∈ Finset.Icc 1 m,
        circularEulerian r k * rCycleStirlingEulerian r (n - (r - 1)) (m - k) := by
  classical
  cases r with
  | zero => omega
  | succ s =>
    simp only [Nat.add_one_sub_one]
    let e := Equiv.ofBijective (@assemble s n m) ⟨assemble_injective s n m,
      assemble_surjective (by omega)⟩
    rw [← card_uniform, ← Fintype.card_congr e]
    simp only [Choices, Fintype.card_prod, Fintype.card_sigma, BlockChoice, Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, card_circularWithExcedances,
      card_uniform]
    rw [Finset.sum_coe_sort (Finset.Icc 1 m) (fun k ↦
      circularEulerian (s + 1) k * rCycleStirlingEulerian (s + 1) (n - s) (m - k))]

/-- **Recurrence for $r$-cycle Stirling Eulerian numbers.** An excedance of a permutation
$\sigma$ of $\{0, \dots, N-1\}$ is an index $i$ with $\sigma(i) > i$. Let $A^{(r)}_{N,M}$ be the
number of permutations of $\{0, \dots, N-1\}$ with exactly $M$ excedances all of whose cycles,
fixed points included, have exactly $r$ elements, and let $C_{r,k}$ be the number of permutations
of $\{0, \dots, r-1\}$ with exactly $k$ excedances that consist of a single cycle through all $r$
points. Then for all natural numbers $r$, $n$, $m$ with $r \ge 2$ and $m \le n$,
$$A^{(r)}_{n+1,m} = \binom{n}{r-1} \sum_{k=1}^{m} C_{r,k}\, A^{(r)}_{n-(r-1),\,m-k},$$
where $n - (r-1)$ is truncated subtraction, equal to $0$ when $n < r - 1$ (harmless, since then
$\binom{n}{r-1} = 0$). The identity also holds without the bound $m \le n$; the bound is kept so
that the statement matches Theorem 20 of the source.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, [Theorem 20, (23), p. 12](https://cs.uwaterloo.ca/journals/JIS/VOL28/Rakotoson/rakoto12.pdf#page=12). -/
public theorem rCycleStirlingEulerian_succ (r n m : ℕ) (hr : 2 ≤ r) (_hm : m ≤ n) :
    rCycleStirlingEulerian r (n + 1) m =
      n.choose (r - 1) * ∑ k ∈ Finset.Icc 1 m,
        circularEulerian r k * rCycleStirlingEulerian r (n - (r - 1)) (m - k) :=
  succ_all r n m hr

end MetaMathlibExt

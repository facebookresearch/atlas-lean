/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PebblingCompleteThree
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases

/-!
# Winning from a large pile in triangle pebbling

At total `6 * k - 1`, a pile of size at least `4 * k + 1` permits a winning move to the
smallest pile, except for the known P-position with two piles of size `k - 1`. The proof
uses two invariants for the resulting even position. When the original middle pile can donate, the
sum of their excesses above `k` bounds the number of required reverse replies. If the
middle pile already has at most `k` pebbles, it suffices to track the boosted pile's excess.
In both cases, a move that does not require a reverse reply is covered by the bounded-pile
winning criterion.

## References

* Barker, DeStefano, Fiorini, Gohn, Miller, Roeder, and Wong,
  [*Generalized Impartial Two-player Pebbling Games on K₃ and C₄*](https://cs.uwaterloo.ca/journals/JIS/VOL27/Wong/wong43.pdf),
  Journal of Integer Sequences 27 (2024), Article 24.5.8, Lemma 12, pp. 6–8.
  The reply bounds use Lemma 9 (p. 6).
-/

namespace MetaMathlibExt

open SpragueGrundy

private theorem pebblingStep_comp_perm (k : ℕ) (a : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3))
    (i j : Fin 3) :
    pebblingStep k (a ∘ σ) (σ.symm i) (σ.symm j) = pebblingStep k a i j ∘ σ := by
  funext v
  have h (i : Fin 3) : v = σ.symm i ↔ σ v = i :=
    ⟨fun hv => hv ▸ σ.apply_symm_apply i,
      fun hv => σ.injective (hv.trans (σ.apply_symm_apply i).symm)⟩
  simp [pebblingStep, Function.update, h i, h j]

private theorem odd_reply_isN (k e u v w : ℕ) (hk : 0 < k) (he : e + 1 ≤ k)
    (hsum : u + v + w + 2 * e + 1 = 6 * k)
    (hu : u ≤ 4 * k - e) (hv : v ≤ 4 * k - e) (hw : w ≤ 4 * k - e)
    (hsmall : v ≤ 2 * k - (e + 1) ∨ w ≤ 2 * k - (e + 1))
    (σ : Equiv.Perm (Fin 3)) :
    ¬ IsP (pebblingGame (⊤ : SimpleGraph (Fin 3)) k) (![u, v, w] ∘ σ) := by
  apply pebbling_completeThree_isN_of_le k (e + 1) hk (by omega) (by omega)
  · simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ]
    simp [Fin.sum_univ_three]
    omega
  · intro i
    obtain ⟨t, rfl⟩ := σ.symm.surjective i
    fin_cases t <;> simp <;> omega
  · rcases hsmall with h | h
    · exact ⟨σ.symm 1, by simpa [Function.comp_def] using h⟩
    · exact ⟨σ.symm 2, by simpa [Function.comp_def] using h⟩

private theorem highMiddle_transport (k : ℕ) {a b : Fin 3 → ℕ} (h : a = b)
    (ha : IsP (pebblingGame (⊤ : SimpleGraph (Fin 3)) k) a) :
    IsP (pebblingGame (⊤ : SimpleGraph (Fin 3)) k) b := by
  subst b
  exact ha

/-- On the triangle, the stated side-excess bound guarantees a P-position. -/
private theorem pebbling_completeThree_isP_highMiddle (k e x u v : ℕ) (hk : 0 < k)
    (hsum : x + u + v + 2 * e = 6 * k) (hx : x + e ≤ 4 * k)
    (hp : e + (u - k) + (v - k) + 1 ≤ k) (σ : Equiv.Perm (Fin 3)) :
    IsP (pebblingGame (⊤ : SimpleGraph (Fin 3)) k) (![x, u, v] ∘ σ) := by
  have huCap : u + e + 1 ≤ 2 * k := by omega
  have hvCap : v + e + 1 ≤ 2 * k := by omega
  have hxPos : 0 < x := by omega
  refine (isP_iff _ _).2 fun b hb hPb => ?_
  obtain ⟨i, j, hadj, hi, rfl⟩ := (mem_pebblingMoves _ k _ b).1 hb
  have hij := hadj.ne
  clear hadj
  obtain ⟨i, rfl⟩ := σ.symm.surjective i
  obtain ⟨j, rfl⟩ := σ.symm.surjective j
  rw [pebblingStep_comp_perm] at hPb
  fin_cases i <;> fin_cases j <;>
    simp [Function.comp_apply, σ.symm.injective.eq_iff] at hi hij
  · -- First move: x to u.
    have h : pebblingStep k ![x, u, v] 0 1 = ![x - (k + 1), u + k, v] := by
      funext z
      fin_cases z <;> simp [pebblingStep]
    have hPb := highMiddle_transport k (congrArg (fun p : Fin 3 → ℕ => p ∘ σ) h) hPb
    exact odd_reply_isN k e _ _ _ hk (by omega) (by omega)
      (by omega) (by omega) (by omega) (Or.inr (by omega)) σ hPb
  · -- First move: x to v.
    have h : pebblingStep k ![x, u, v] 0 2 = ![x - (k + 1), u, v + k] := by
      funext z
      fin_cases z <;> simp [pebblingStep]
    have hPb := highMiddle_transport k (congrArg (fun p : Fin 3 → ℕ => p ∘ σ) h) hPb
    exact odd_reply_isN k e _ _ _ hk (by omega) (by omega)
      (by omega) (by omega) (by omega) (Or.inl (by omega)) σ hPb
  · -- First move: u to x. Echo to u.
    have h : pebblingStep k ![x, u, v] 1 0 = ![x + k, u - (k + 1), v] := by
      funext z
      fin_cases z <;> simp [pebblingStep]
    have hPb := highMiddle_transport k (congrArg (fun p : Fin 3 → ℕ => p ∘ σ) h) hPb
    apply (isP_iff _ _).1 hPb (![x - 1, u - 1, v] ∘ σ)
    · refine (mem_pebblingMoves _ _ _ _).2 ⟨σ.symm 0, σ.symm 1, ?_, ?_, ?_⟩
      · exact σ.symm.injective.ne (by decide)
      · simp [Function.comp_apply]
        omega
      · rw [pebblingStep_comp_perm]
        congr 1
        funext z
        fin_cases z <;> simp [pebblingStep] <;> omega
    · exact pebbling_completeThree_isP_highMiddle k (e + 1) (x - 1) (u - 1) v hk
        (by omega) (by omega) (by omega) σ
  · -- First move: u to v.
    have h : pebblingStep k ![x, u, v] 1 2 = ![x, u - (k + 1), v + k] := by
      funext z
      fin_cases z <;> simp [pebblingStep]
    have hPb := highMiddle_transport k (congrArg (fun p : Fin 3 → ℕ => p ∘ σ) h) hPb
    exact odd_reply_isN k e _ _ _ hk (by omega) (by omega)
      (by omega) (by omega) (by omega) (Or.inl (by omega)) σ hPb
  · -- First move: v to x. Echo to v.
    have h : pebblingStep k ![x, u, v] 2 0 = ![x + k, u, v - (k + 1)] := by
      funext z
      fin_cases z <;> simp [pebblingStep]
    have hPb := highMiddle_transport k (congrArg (fun p : Fin 3 → ℕ => p ∘ σ) h) hPb
    apply (isP_iff _ _).1 hPb (![x - 1, u, v - 1] ∘ σ)
    · refine (mem_pebblingMoves _ _ _ _).2 ⟨σ.symm 0, σ.symm 2, ?_, ?_, ?_⟩
      · exact σ.symm.injective.ne (by decide)
      · simp [Function.comp_apply]
        omega
      · rw [pebblingStep_comp_perm]
        congr 1
        funext z
        fin_cases z <;> simp [pebblingStep] <;> omega
    · exact pebbling_completeThree_isP_highMiddle k (e + 1) (x - 1) u (v - 1) hk
        (by omega) (by omega) (by omega) σ
  · -- First move: v to u.
    have h : pebblingStep k ![x, u, v] 2 1 = ![x, u + k, v - (k + 1)] := by
      funext z
      fin_cases z <;> simp [pebblingStep]
    have hPb := highMiddle_transport k (congrArg (fun p : Fin 3 → ℕ => p ∘ σ) h) hPb
    exact odd_reply_isN k e _ _ _ hk (by omega) (by omega)
      (by omega) (by omega) (by omega) (Or.inr (by omega)) σ hPb
termination_by x
decreasing_by all_goals exact Nat.sub_lt hxPos (by decide)

local macro "small_middle_tuple_step" : tactic => `(tactic|
  (rw [pebblingStep_comp_perm]
   apply congrArg (fun f : Fin 3 → ℕ => f ∘ _)
   funext v
   fin_cases v <;> simp [pebblingStep] <;> omega))

/-- The small-middle invariant for the triangle, in any ordering of the three vertices. -/
private theorem pebbling_completeThree_isP_smallMiddle (k e x y d : ℕ) (hk : 0 < k)
    (hsum : x + y + (k + d) + 2 * e = 6 * k) (hdy : d ≤ y) (hyk : y ≤ k)
    (hb : e + d + 1 ≤ k) (σ : Equiv.Perm (Fin 3)) :
    IsP (pebblingGame (⊤ : SimpleGraph (Fin 3)) k) (![x, y, k + d] ∘ σ) := by
  have cover : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
  refine (isP_iff _ _).2 fun b hmove hPb => ?_
  obtain ⟨i, j, hadj, hi, rfl⟩ := (mem_pebblingMoves _ k _ b).1 hmove
  have hne := hadj.ne
  obtain ⟨u, rfl⟩ := σ.symm.surjective i
  obtain ⟨v, rfl⟩ := σ.symm.surjective j
  rcases cover u with rfl | rfl | rfl
  · rcases cover v with rfl | rfl | rfl
    · exact (hne rfl).elim
    · -- x moves to y: the boosted pile supplies the small coordinate.
      have hstep : pebblingStep k (![x, y, k + d] ∘ σ) (σ.symm 0) (σ.symm 1) =
          (![x - (k + 1), y + k, k + d] ∘ σ) := by small_middle_tuple_step
      rw [hstep] at hPb
      have hcut : k + 1 ≤ x := by simpa [Function.comp_def] using hi
      exact odd_reply_isN k e _ _ _ hk (by omega) (by omega)
        (by omega) (by omega) (by omega) (Or.inr (by omega)) σ hPb
    · -- x moves to the boosted pile: y supplies the small coordinate.
      have hstep : pebblingStep k (![x, y, k + d] ∘ σ) (σ.symm 0) (σ.symm 2) =
          (![x - (k + 1), y, k + d + k] ∘ σ) := by small_middle_tuple_step
      rw [hstep] at hPb
      have hcut : k + 1 ≤ x := by simpa [Function.comp_def] using hi
      exact odd_reply_isN k e _ _ _ hk (by omega) (by omega)
        (by omega) (by omega) (by omega) (Or.inl (by omega)) σ hPb
  · have hcut : k + 1 ≤ y := by simpa [Function.comp_def] using hi
    omega
  · have hcut : k + 1 ≤ k + d := by simpa [Function.comp_def] using hi
    have hd : 0 < d := by omega
    rcases cover v with rfl | rfl | rfl
    · -- Echo the move to x, reducing x and d by one.
      have hx : 0 < x := by omega
      have hstep : pebblingStep k (![x, y, k + d] ∘ σ) (σ.symm 2) (σ.symm 0) =
          (![x + k, y, d - 1] ∘ σ) := by small_middle_tuple_step
      rw [hstep] at hPb
      let b' : Fin 3 → ℕ := ![x + k, y, d - 1] ∘ σ
      let c : Fin 3 → ℕ := ![x - 1, y, k + (d - 1)] ∘ σ
      have hreply : c ∈ pebblingMoves (⊤ : SimpleGraph (Fin 3)) k b' := by
        refine (mem_pebblingMoves _ k b' c).2 ⟨σ.symm 0, σ.symm 2, hne.symm, ?_, ?_⟩
        · simp [b', Function.comp_def]
          omega
        · dsimp only [b', c]
          small_middle_tuple_step
      apply (isP_iff _ _).1 hPb c hreply
      exact pebbling_completeThree_isP_smallMiddle k (e + 1) (x - 1) y (d - 1) hk
        (by omega) (by omega) hyk (by omega) σ
    · -- Echo the move to y, reducing y and d by one.
      have hy : 0 < y := by omega
      have hstep : pebblingStep k (![x, y, k + d] ∘ σ) (σ.symm 2) (σ.symm 1) =
          (![x, y + k, d - 1] ∘ σ) := by small_middle_tuple_step
      rw [hstep] at hPb
      let b' : Fin 3 → ℕ := ![x, y + k, d - 1] ∘ σ
      let c : Fin 3 → ℕ := ![x, y - 1, k + (d - 1)] ∘ σ
      have hreply : c ∈ pebblingMoves (⊤ : SimpleGraph (Fin 3)) k b' := by
        refine (mem_pebblingMoves _ k b' c).2 ⟨σ.symm 1, σ.symm 2, hne.symm, ?_, ?_⟩
        · simp [b', Function.comp_def]
          omega
        · dsimp only [b', c]
          small_middle_tuple_step
      apply (isP_iff _ _).1 hPb c hreply
      exact pebbling_completeThree_isP_smallMiddle k (e + 1) x (y - 1) (d - 1) hk
        (by omega) (by omega) (by omega) (by omega) σ
    · exact (hne rfl).elim
termination_by d
decreasing_by all_goals omega

/-- **Pebbling on the triangle: total 6k-1 with a pile of at least 4k+1.** Let $k$ be a positive
integer and consider the $(k+1:k)$-pebbling game on the complete graph $K_3$, where a move removes
$k+1$ pebbles from one vertex and adds $k$ pebbles to another. Every position with $6k - 1$
pebbles in total in which some pile is at least $4k + 1$, other than the positions whose three
piles are $4k + 1$, $k - 1$ and $k - 1$ in some order, is an N-position, that is, not a
P-position.

Source: Barker, DeStefano, Fiorini, Gohn, Miller, Roeder, and Wong, *Generalized Impartial
Two-player Pebbling Games on `K_3` and `C_4`*, Journal of Integer Sequences 27 (2024),
Article 24.5.8, Lemma 12. -/
public theorem pebbling_completeThree_isN_of_ge_fourKAddOne (k : ℕ) (hk : 0 < k)
    (a : Fin 3 → ℕ) (hsum : ∑ i, a i = 6 * k - 1) (hbig : ∃ i, 4 * k + 1 ≤ a i)
    (hne : ∀ σ : Equiv.Perm (Fin 3), a ≠ ![4 * k + 1, k - 1, k - 1] ∘ σ) :
    ¬ IsP (pebblingGame (⊤ : SimpleGraph (Fin 3)) k) a := by
  let τ := Tuple.sort a
  let π := (Equiv.swap (0 : Fin 3) 2).trans τ
  let σ := π.symm
  let x := a (τ 2)
  let y := a (τ 1)
  let z := a (τ 0)
  have hzy : z ≤ y := Tuple.monotone_sort a (by decide : (0 : Fin 3) ≤ 1)
  have hx : 4 * k + 1 ≤ x := by
    obtain ⟨i, hi⟩ := hbig
    obtain ⟨j, rfl⟩ := τ.surjective i
    exact hi.trans (Tuple.monotone_sort a (show j ≤ (2 : Fin 3) from Fin.le_last j))
  have ht : x + y + z = 6 * k - 1 := by
    have h := (Equiv.sum_comp τ a).trans hsum
    simp only [Fin.sum_univ_three] at h
    dsimp [x, y, z]
    omega
  have ha : a = ![x, y, z] ∘ σ := by
    funext i
    obtain ⟨j, rfl⟩ := π.surjective i
    simp only [Function.comp_apply, σ, Equiv.symm_apply_apply]
    fin_cases j <;> simp [π, x, y, z, Equiv.swap_apply_def]
  have hz : z + 2 ≤ k := by
    by_contra! h
    have hx' : x = 4 * k + 1 := by omega
    have hy' : y = k - 1 := by omega
    have hz' : z = k - 1 := by omega
    exact hne σ (by rw [ha, hx', hy', hz'])
  have hdonor : k + 1 ≤ x := by omega
  let b : Fin 3 → ℕ := ![x - (k + 1), y, z + k] ∘ σ
  have hb : b ∈ pebblingMoves (⊤ : SimpleGraph (Fin 3)) k a := by
    rw [ha]
    refine (mem_pebblingMoves _ _ _ _).2 ⟨σ.symm 0, σ.symm 2,
      σ.symm.injective.ne (by decide), ?_, ?_⟩
    · simpa using hdonor
    · funext i
      obtain ⟨j, rfl⟩ := σ.symm.surjective i
      fin_cases j <;> simp [b, pebblingStep, σ.symm.injective.eq_iff]
  intro hPa
  apply (isP_iff _ _).1 hPa b hb
  by_cases hy : y ≤ k
  · change IsP (pebblingGame (⊤ : SimpleGraph (Fin 3)) k)
      (![x - (k + 1), y, z + k] ∘ σ)
    rw [Nat.add_comm z k]
    exact pebbling_completeThree_isP_smallMiddle k 1 (x - (k + 1)) y z hk
      (by omega) hzy hy (by omega) σ
  · exact pebbling_completeThree_isP_highMiddle k 1 (x - (k + 1)) y (z + k) hk
      (by omega) (by omega) (by omega) σ

end MetaMathlibExt

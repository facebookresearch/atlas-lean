/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
import MathlibExt.Combinatorics.SimpleGraph.GoodmanTriangleBound
import MathlibExt.Combinatorics.SimpleGraph.ErdosGallai
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Goodman's exact two-color Ramsey multiplicity of a triangle

A nonmonochromatic ordered triple has exactly one cyclic transition from red to blue. Counting
these transitions gives the degree formula. The product of the two color degrees is largest
when they differ by at most one; a single parity correction is forced by handshaking.
-/

namespace SimpleGraph

open Finset
open MathlibExt.Combinatorics.SimpleGraph.GoodmanTriangleBound

variable {V : Type*} [Fintype V]

private def triples (f : V → V → V → ℕ) := ∑ x, ∑ y, ∑ z, f x y z

private lemma rotate (f : V → V → V → ℕ) : triples (fun x y z => f y z x) = triples f := by
  unfold triples; rw [sum_comm]; apply sum_congr rfl; intro _ _; exact sum_comm

private lemma mono_count (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V] :
    triples (fun x y z => if G.Adj x y ∧ G.Adj y z ∧ G.Adj x z then 1 else 0) =
      6 * (G.cliqueFinset 3).card := by
  rw [← card_orderedTriangles_eq_six_mul, orderedTriangles, card_filter, ← univ_product_univ,
    sum_product]; simp only [← univ_product_univ (α := V) (β := V), sum_product]; rfl

private lemma top_count [DecidableEq V] : ((⊤ : SimpleGraph V).cliqueFinset 3).card =
    (Fintype.card V).choose 3 := by
  have eq : (⊤ : SimpleGraph V).cliqueFinset 3 = (univ : Finset V).powersetCard 3 := by
    ext S; simp [mem_cliqueFinset_iff, isNClique_iff]
  rw [eq, card_powersetCard, card_univ]

private lemma wedges (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V] :
    triples (fun x y z => if G.Adj x y ∧ Gᶜ.Adj x z then 1 else 0) =
      ∑ x, G.degree x * Gᶜ.degree x := by
  unfold triples; apply sum_congr rfl; intro x _
  have row (y : V) : (∑ z, if G.Adj x y ∧ Gᶜ.Adj x z then 1 else 0) =
      if G.Adj x y then Gᶜ.degree x else 0 := by
    by_cases h : G.Adj x y
    · simp only [h, true_and, ite_true, sum_boole, ← neighborFinset_eq_filter,
        card_neighborFinset_eq_degree]; rfl
    · simp [h]
  simp_rw [row]; rw [← sum_filter, sum_const, ← neighborFinset_eq_filter, smul_eq_mul,
    card_neighborFinset_eq_degree]

/-- **Degree identity for monochromatic triangles.** On $n$ vertices let $G$ be the red graph
and its complement the blue graph. Twice the number of monochromatic triangles plus the sum,
over all vertices, of red degree times blue degree equals $2\binom n3$. Triangles are unordered.

Sources:
- Y. Wigderson, *Ramsey multiplicity constants*,
  [Theorem 1.1, p. 1](https://ywigderson.math.ethz.ch/math/static/RamseyMultiplicity-Stanford.pdf#page=1),
  attributes the equivalent degree-sequence formula, counting same-color wedges, to Goodman and
  Lorden.
- E. W. Dijkstra, *Once more bichrome triangles in complete graphs*,
  [EWD1302, opening paragraph](https://www.cs.utexas.edu/~EWD/transcriptions/EWD13xx/EWD1302.html),
  gives the mixed-wedge count used here: each nonmonochromatic triangle contributes two mixed
  wedges and each monochromatic triangle contributes none. -/
public theorem monochromaticTriangle_degree_identity (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] : 2 * ((G.cliqueFinset 3).card + (Gᶜ.cliqueFinset 3).card) +
      ∑ x, G.degree x * Gᶜ.degree x = 2 * (Fintype.card V).choose 3 := by
  let M (H : SimpleGraph V) [DecidableRel H.Adj] (x y z : V) :=
    if H.Adj x y ∧ H.Adj y z ∧ H.Adj x z then 1 else 0
  let W (x y z : V) := if G.Adj x y ∧ Gᶜ.Adj x z then 1 else 0
  have local_id (x y z) : M ⊤ x y z = M G x y z + M Gᶜ x y z + W x y z + W y z x + W z x y := by
    by_cases xy : x = y
    · subst y; simp [M, W, compl_adj, G.adj_comm]; tauto
    by_cases yz : y = z
    · subst z; simp [M, W, compl_adj, G.adj_comm]; tauto
    by_cases xz : x = z
    · subst z; simp [M, W, compl_adj, G.adj_comm]; tauto
    by_cases a : G.Adj x y <;> by_cases b : G.Adj y z <;> by_cases c : G.Adj x z <;>
      simp [M, W, compl_adj, xy, yz, xz, Ne.symm xy, Ne.symm yz, a, b, c,
        G.adj_comm y x, G.adj_comm z y, G.adj_comm z x]
  have count : triples (M ⊤) = triples (M G) + triples (M Gᶜ) + triples W +
      triples (fun x y z => W y z x) + triples (fun x y z => W z x y) := by
    unfold triples; simp_rw [local_id, sum_add_distrib]
  rw [rotate W, rotate (fun x y z => W y z x), rotate W] at count
  simp only [M, mono_count, top_count, W, wedges] at count
  omega

private lemma almost_regular {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n) (d : Fin n → ℕ)
    (hd : ∀ i, k - 1 ≤ d i ∧ d i ≤ k) (even : Even (∑ i, d i)) :
    ∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj, ∀ v, G.degree v = d v := by
  apply (MathlibExt.Combinatorics.SimpleGraph.ErdosGallaiWanted.erdos_gallai d).mpr
  refine ⟨even, fun S => ?_⟩
  have small : ∑ i ∈ S, d i ≤ S.card * k := by
    simpa using sum_le_sum (s := S) (g := fun _ => k) fun i _ => (hd i).2
  let s := S.card
  have compl : (univ \ S).card = n - s := by simp [s, card_sdiff_of_subset]
  have hs : s ≤ n := by simpa [s] using card_le_univ S
  rcases lt_trichotomy s k with lt | eq | gt
  · have rhs : ∑ i ∈ univ \ S, min (d i) S.card = (n - s) * s := by
      rw [sum_congr rfl (g := fun _ => s) (fun i _ => min_eq_right (by have := (hd i).1; omega))]
      simp [compl]
    rw [rhs]; apply small.trans
    have aux := Nat.mul_le_mul_left s (by omega : k ≤ n - s)
    nlinarith [Nat.mul_comm s (n - s)]
  · have rhs : (n - s) * (k - 1) ≤ ∑ i ∈ univ \ S, min (d i) S.card := by
      calc _ = ∑ _i ∈ univ \ S, (k - 1) := by simp [compl]
           _ ≤ _ := sum_le_sum fun i _ => le_min (hd i).1 (by change k - 1 ≤ s; omega)
    apply small.trans
    change s * k ≤ s * (s - 1) + _
    have aux := Nat.mul_le_mul (by omega : k ≤ n - s) (by omega : 1 ≤ k - 1)
    rw [eq] at *; have hpred : k - 1 + 1 = k := by omega
    nlinarith [congrArg (k * ·) hpred]
  · exact small.trans (Nat.le_add_right_of_le (Nat.mul_le_mul_left _ (by change k ≤ s - 1; omega)))

private lemma balanced_floor (n : ℕ) : (n - 1) ^ 2 / 4 = (n - 1) / 2 * (n / 2) := by
  let k := (n - 1) / 2
  change _ = k * _
  rcases (show n = 0 ∨ n = 2 * k + 1 ∨ n = 2 * k + 2 by dsimp [k]; omega) with hz | h | h
  · simp [hz]
  · rw [show n - 1 = 2 * k by omega, show n / 2 = k by omega]
    have eq : (2 * k)^2 = 4 * (k * k) := by ring
    rw [eq]; omega
  · rw [show n - 1 = 2 * k + 1 by omega, show n / 2 = k + 1 by omega]
    have eq : (2 * k + 1)^2 = 4 * (k * (k + 1)) + 1 := by ring
    rw [eq]; omega

private lemma prod_bound {n d : ℕ} (hd : d ≤ n - 1) :
    d * (n - 1 - d) ≤ ((n - 1) / 2) * (n / 2) := by
  rw [← balanced_floor, Nat.le_div_iff_mul_le (by decide : 0 < 4)]
  have h := four_mul_le_sq_add d (n - 1 - d)
  rw [show d + (n - 1 - d) = n - 1 by omega] at h
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

-- Every vertex except possibly one has the smaller of the two balanced color degrees.
-- The exceptional vertex corrects the parity of the prescribed degree sum.
private lemma extremizer (n : ℕ) : ∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj,
    (∑ v, G.degree v * Gᶜ.degree v) / 2 = n * ((n - 1) / 2 * (n / 2)) / 2 := by
  by_cases small : n < 5
  · refine ⟨pathGraph n, inferInstance, ?_⟩
    simp only [degree_compl, Fintype.card_fin]
    interval_cases n <;> decide +kernel
  let k := (n - 1) / 2
  let l := n / 2
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hl : k + l = n - 1 := by dsimp [k, l]; omega
  let v : Fin n := ⟨0, by omega⟩
  let e := (n * k) % 2
  let d (i : Fin n) := if i = v then k - e else k
  have one : e ≤ 1 := by dsimp [e]; omega
  have sum (f : ℕ → ℕ) : ∑ i, f (d i) = (n - 1) * f k + f (k - e) := by
    rw [← sum_erase_add univ _ (mem_univ v)]
    simp only [d, ite_true]
    rw [sum_congr rfl (g := fun _ => f k) (fun i hi => by rw [ite_eq_right (ne_of_mem_erase hi)])]
    simp
  have heven : Even (∑ i, d i) := by
    have eq := sum id
    simp only [id_eq] at eq
    have hn : n - 1 + 1 = n := by omega
    have mul := congrArg (· * k) hn
    simp only [Nat.add_mul, one_mul] at mul
    rw [Nat.even_iff]; dsimp [e] at eq; omega
  obtain ⟨G, dec, hdeg⟩ := almost_regular (n := n) hk (by dsimp [k]; omega) d
    (fun i => by dsimp [d]; split <;> omega) heven
  let := dec
  refine ⟨G, dec, ?_⟩
  simp only [degree_compl, Fintype.card_fin, hdeg]
  rw [sum (fun x => x * (n - 1 - x))]
  change ((n - 1) * (k * (n - 1 - k)) + (k - e) * (n - 1 - (k - e))) / 2 = n * (k * l) / 2
  rw [show n - 1 - k = l by omega]
  have hn : n - 1 + 1 = n := by omega
  have tot := congrArg (· * (k * l)) hn
  simp only [Nat.add_mul, one_mul] at tot
  rcases (show e = 0 ∨ e = 1 by omega) with hz | ho
  · simp only [hz, Nat.sub_zero, show n - 1 - k = l by omega]; omega
  · have hp : n % 2 = 1 ∧ k % 2 = 1 := by
      dsimp [e] at ho; rw [Nat.mul_mod] at ho
      rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h <;>
        rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with g | g <;> simp_all
    have kl : l = k := by dsimp [l, k]; omega
    have oddprod : n * (k * l) % 2 = 1 := by
      rw [Nat.mul_mod, Nat.mul_mod k l, kl, hp.1, hp.2]
    have sub : k - 1 + 1 = k := by omega
    have corr : (k - 1) * (l + 1) + 1 = k * l := by nlinarith [congrArg (· * l) sub]
    rw [ho, show n - 1 - (k - 1) = l + 1 by omega]; omega

/-- **Goodman's exact minimum of monochromatic triangles.** In a red–blue edge coloring of
$K_n$, the least possible total number of red and blue triangles is
$\binom n3-\lfloor n\lfloor(n-1)^2/4\rfloor/2\rfloor$. Each triangle is counted once.

Sources:
- J. Cummings, D. Král’, F. Pfender, K. Sperfeld, A. Treglown and M. Young,
  *Monochromatic triangles in three-coloured graphs*,
  [Theorem 1, p. 1](https://arxiv.org/pdf/1206.1987v1#page=1), for Goodman's two-color minimum.
- M. Pawliuk and M. A. Waddell, *Using Ramsey Theory to Measure Unavoidable Spurious Correlations
  in Big Data*, [proof of Corollary 5, p. 6](https://arxiv.org/pdf/1712.09471v2#page=6),
  attributing the equivalent floor form to A. J. Schwenk. -/
public theorem goodman_monochromaticTriangle_min (n : ℕ) : IsLeast
    (Set.range fun G : SimpleGraph (Fin n) => (G.cliqueSet 3).ncard + (Gᶜ.cliqueSet 3).ncard)
    (n.choose 3 - n * ((n - 1) ^ 2 / 4) / 2) := by
  rw [balanced_floor]
  have value (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
      (G.cliqueSet 3).ncard + (Gᶜ.cliqueSet 3).ncard =
        n.choose 3 - (∑ i, G.degree i * Gᶜ.degree i) / 2 := by
    have h := G.monochromaticTriangle_degree_identity
    simp only [Fintype.card_fin, ← Set.ncard_coe_finset (G.cliqueFinset 3),
      ← Set.ncard_coe_finset (Gᶜ.cliqueFinset 3), coe_cliqueFinset] at h
    omega
  obtain ⟨G, inst, he⟩ := extremizer n
  let := inst
  refine ⟨⟨G, (value G).trans (by rw [he])⟩, ?_⟩
  classical
  rintro _ ⟨H, rfl⟩
  have bound (v : Fin n) : H.degree v * Hᶜ.degree v ≤ (n - 1) / 2 * (n / 2) := by
    rw [degree_compl, Fintype.card_fin]
    have := H.degree_lt_card_verts v; simp only [Fintype.card_fin] at this
    exact prod_bound (by omega)
  have all := sum_le_sum (s := univ) (fun i _ => bound i)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at all
  change _ ≤ (H.cliqueSet 3).ncard + (Hᶜ.cliqueSet 3).ncard
  rw [value H]; omega

private lemma choose3 (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  calc 6 * n.choose 3 = n.descFactorial 3 := (Nat.descFactorial_eq_factorial_mul_choose n 3).symm
       _ = _ := by simp [Nat.descFactorial, Nat.mul_comm]

private lemma floor_to_cases (n : ℕ) :
    n.choose 3 - n * ((n - 1) / 2 * (n / 2)) / 2 =
      (if n % 2 = 0 then n * (n - 2) * (n - 4) else if n % 4 = 1 then n * (n - 1) * (n - 5)
       else (n + 1) * (n - 3) * (n - 4)) / 24 := by
  by_cases small : n < 5
  · interval_cases n <;> decide
  let q := n * ((n - 1) / 2 * (n / 2))
  obtain ⟨G, dec, he⟩ := extremizer n
  let := dec
  have id := G.monochromaticTriangle_degree_identity
  simp only [Fintype.card_fin] at id
  change _ = q / 2 at he
  have le : q / 2 ≤ n.choose 3 := by omega
  let m := n.choose 3 - q / 2
  have core : 24 * m + 12 * q = 4 * (n * (n - 1) * (n - 2)) + 12 * (q % 2) := by
    dsimp [m]; have h := choose3 n; omega
  let t := (n - 5) / 4
  have res : n = 4 * t + 5 ∨ n = 4 * t + 6 ∨ n = 4 * t + 7 ∨ n = 4 * t + 8 := by
    dsimp [t]; omega
  change m = _ / 24
  suffices h : (if n % 2 = 0 then n * (n - 2) * (n - 4) else if n % 4 = 1 then
      n * (n - 1) * (n - 5) else (n + 1) * (n - 3) * (n - 4)) = 24 * m by rw [h]; simp
  have shift (a b : ℕ) (hab : b ≤ a) : 4 * t + a - b = 4 * t + (a - b) := by omega
  have half (a : ℕ) : (4 * t + a) / 2 = 2 * t + a / 2 := by omega
  have parity (a b c : ℕ) :
      ((4 * t + a) * ((2 * t + b) * (2 * t + c))) % 2 = (a * (b * c)) % 2 := by
    rw [Nat.mul_mod, Nat.mul_mod (2 * t + b) (2 * t + c), Nat.mul_mod a, Nat.mul_mod b c]
    rw [show (4 * t + a) % 2 = a % 2 by omega, show (2 * t + b) % 2 = b % 2 by omega,
      show (2 * t + c) % 2 = c % 2 by omega]
  rcases res with h | h | h | h
  all_goals
    simp only [q, h] at core
    rw [h]
    simp (disch := decide) only [shift, half, parity, Nat.reduceDiv, Nat.reduceSub, Nat.reduceMod,
      Nat.reduceMul] at core
    first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega), ite_eq_left (by omega)] |
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp (disch := decide) only [shift, Nat.reduceSub]
    nlinarith only [core]

/-- **Goodman's triangle multiplicity by congruence class.** For red–blue edge colorings of
$K_n$, the minimum number of monochromatic triangles is $n(n-2)(n-4)/24$ for even $n$,
$n(n-1)(n-5)/24$ for $n\equiv1\pmod4$, and $(n+1)(n-3)(n-4)/24$ for $n\equiv3\pmod4$.

Source: A. W. Goodman, as stated in J. Cummings et al., *Monochromatic triangles in
three-coloured graphs*, [Theorem 1, p. 1](https://arxiv.org/pdf/1206.1987v1#page=1). -/
public theorem goodman_monochromaticTriangle_cases (n : ℕ) : IsLeast
    (Set.range fun G : SimpleGraph (Fin n) => (G.cliqueSet 3).ncard + (Gᶜ.cliqueSet 3).ncard)
    ((if n % 2 = 0 then n * (n - 2) * (n - 4) else if n % 4 = 1 then n * (n - 1) * (n - 5)
      else (n + 1) * (n - 3) * (n - 4)) / 24) :=
  by simpa only [balanced_floor, floor_to_cases] using goodman_monochromaticTriangle_min n

end SimpleGraph

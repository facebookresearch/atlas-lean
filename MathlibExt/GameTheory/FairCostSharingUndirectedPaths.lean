/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PotentialGame
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import MathlibExt.NumberTheory.Harmonic.Real
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Price of stability for undirected fair cost-sharing path games

For every positive `ε` and every sufficiently large number `n` of players, some pure Nash
equilibrium of the fair cost-sharing game on an undirected graph costs at most
`(Real.harmonicNumber (n / 2) + ε)` times the cost of any feasible profile, assuming
every player has a path between its prescribed endpoints.

The argument is promoted from the Formal-Math repository's FormalizedPapers formalization of Mamageishvili,
Mihalák and Montemezzani, *An H(n/2) Upper Bound on the Price of Stability of Undirected Network
Design Games* (arXiv:1406.3597, Theorem 3.1).
-/

open MathlibExt.GameTheory.PotentialGame
open scoped BigOperators symmDiff NNReal
open Filter Topology

namespace SimpleGraph

/-- Fair cost sharing on an undirected graph, where each player may choose any simple path
between its prescribed endpoints and pays an equal share of the cost of every edge it uses. -/
@[expose] public def fairCostSharing {ι V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (source target : ι → V) (c : Sym2 V → ℝ≥0) :
    FairCostSharing ι (Sym2 V) (fun i => G.Path (source i) (target i)) where
  uses _ p := p.val.edges.toFinset
  edgeCost e := c e
  edgeCost_nonneg e := (c e).coe_nonneg

/-- The resources used by a strategy are its undirected edges. -/
@[simp] public theorem fairCostSharing_uses {ι V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (source target : ι → V) (c : Sym2 V → ℝ≥0) (i : ι) (p : G.Path (source i) (target i)) :
    (G.fairCostSharing source target c).uses i p = p.val.edges.toFinset := rfl

/-- A resource in the path game has the prescribed cost of its undirected edge. -/
@[simp] public theorem fairCostSharing_edgeCost {ι V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (source target : ι → V) (c : Sym2 V → ℝ≥0) (e : Sym2 V) :
    (G.fairCostSharing source target c).edgeCost e = (c e : ℝ) := rfl

end SimpleGraph

namespace MathlibExt.GameTheory.PotentialGame.FairCostSharing

private noncomputable def H (n : ℕ) : ℝ := harmonic n

private lemma H_zero : H 0 = 0 := by simp [H]

private lemma H_succ (n : ℕ) : H (n + 1) = H n + 1 / (n + 1 : ℝ) := by
  simp [H, harmonic_succ, one_div]

private lemma H_one : H 1 = 1 := by rw [H_succ, H_zero]; norm_num

private lemma H_nonneg (n : ℕ) : 0 ≤ H n := by
  induction n with
  | zero => rw [H_zero]
  | succ n ih => rw [H_succ]; positivity

private lemma H_mono : Monotone H := by
  apply monotone_nat_of_le_succ
  intro n
  rw [H_succ]
  exact le_add_of_nonneg_right (by positivity)

private lemma cut_sum {V : Type*} {G : SimpleGraph V}
    (f : V → ZMod 2) {u v : V} (w : G.Walk u v) :
    (w.edges.map (Sym2.lift ⟨fun a b => f a + f b, fun _ _ => add_comm _ _⟩)).sum =
      f u + f v := by
  have hd (x : ZMod 2) : x + x = 0 := by
    have h : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
    calc x + x = (2 : ZMod 2) * x := by ring
         _ = 0 := by rw [h, zero_mul]
  induction w with
  | @nil x => simpa using (hd (f x)).symm
  | @cons u v t h w ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons, Sym2.lift_mk, ih]
    calc (f u + f v) + (f v + f t) = f u + (f v + f v) + f t := by ring
         _ = f u + f t := by rw [hd, add_zero]

private lemma path_cut_sum {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (f : V → ZMod 2) {u v : V} (w : G.Walk u v) (hw : w.IsPath) :
    ∑ e ∈ w.edges.toFinset,
      Sym2.lift ⟨fun a b => f a + f b, fun _ _ => add_comm _ _⟩ e = f u + f v := by
  rw [List.sum_toFinset _ hw.isTrail.edges_nodup]
  exact cut_sum f w

private lemma replacement_path {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b u v : V} (p r : G.Walk a b) (q : G.Walk u v)
    (hp : p.IsPath) (hr : r.IsPath) (hq : q.IsPath) :
    ∃ w : G.Walk u v, w.IsPath ∧
      w.edges.toFinset ⊆ r.edges.toFinset ∪ (p.edges.toFinset ∆ q.edges.toFinset) := by
  classical
  let S := r.edges.toFinset ∪ (p.edges.toFinset ∆ q.edges.toFinset)
  let K := SimpleGraph.fromEdgeSet (S : Set (Sym2 V))
  have hSG : ∀ e ∈ S, e ∈ G.edgeSet := by
    intro e hm
    simp only [S, Finset.mem_union, Finset.mem_symmDiff, List.mem_toFinset] at hm
    rcases hm with h | ⟨h, _⟩ | ⟨h, _⟩
    · exact r.edges_subset_edgeSet h
    · exact p.edges_subset_edgeSet h
    · exact q.edges_subset_edgeSet h
  have hKG : K ≤ G := by
    intro x y hxy
    exact G.mem_edgeSet.mp (hSG _ hxy.1)
  have hreach : K.Reachable u v := by
    by_contra hn
    let f : V → ZMod 2 := fun x => if K.Reachable u x then 0 else 1
    let d : Sym2 V → ZMod 2 :=
      Sym2.lift ⟨fun a b => f a + f b, fun _ _ => add_comm _ _⟩
    have hd : ∀ e ∈ S, d e = 0 := by
      intro e he
      induction e using Sym2.inductionOn with
      | hf x y =>
        have hxy : K.Adj x y := ⟨he, (G.mem_edgeSet.mp (hSG _ he)).ne⟩
        have heq : K.Reachable u x ↔ K.Reachable u y :=
          ⟨fun h => h.trans hxy.reachable, fun h => h.trans hxy.symm.reachable⟩
        dsimp [d, f]
        simp only [heq]
        split_ifs <;> simp only [ZModModule.add_self]
    have hsame : (∑ e ∈ p.edges.toFinset, d e) = ∑ e ∈ q.edges.toFinset, d e := by
      calc
        _ = ∑ e ∈ p.edges.toFinset ∪ q.edges.toFinset, d e := by
          apply Finset.sum_subset Finset.subset_union_left
          intro e he hn
          exact hd e (Finset.mem_union_right _ (Finset.mem_symmDiff.mpr
            (Or.inr ⟨(Finset.mem_union.mp he).resolve_left hn, hn⟩)))
        _ = _ := by
          symm
          apply Finset.sum_subset Finset.subset_union_right
          intro e he hn
          exact hd e (Finset.mem_union_right _ (Finset.mem_symmDiff.mpr
            (Or.inl ⟨(Finset.mem_union.mp he).resolve_right hn, hn⟩)))
    have hrzero : (∑ e ∈ r.edges.toFinset, d e) = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      exact hd e (Finset.mem_union_left _ he)
    rw [path_cut_sum f r hr] at hrzero
    rw [path_cut_sum f p hp, path_cut_sum f q hq] at hsame
    have hu : f u = 0 := by simp [f, SimpleGraph.Reachable.rfl]
    have hv : f v = 1 := by simp [f, hn]
    rw [hrzero, hu, hv, zero_add] at hsame
    exact zero_ne_one hsame
  obtain ⟨w, hw⟩ := hreach.exists_isPath
  refine ⟨w.mapLe hKG, hw.mapLe hKG, ?_⟩
  intro e he
  have hmem : e ∈ K.edgeSet := w.edges_subset_edgeSet
    (by simpa only [List.mem_toFinset, SimpleGraph.Walk.edges_mapLe_eq_edges] using he)
  rw [SimpleGraph.edgeSet_fromEdgeSet] at hmem
  exact hmem.1

private lemma load_le_card {ι E : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq E]
    (game : CongestionGame ι E S) (s : ∀ i, S i) (e : E) :
    game.load s e ≤ Fintype.card ι :=
  Finset.card_le_univ _

private lemma exists_comparison {ι V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {src dst : ι → V} {N O : ∀ i, G.Path (src i) (dst i)} (i : ι) :
    ∃ T : ∀ i, G.Path (src i) (dst i), ∀ j,
      (T j).val.edges.toFinset ⊆ (N i).val.edges.toFinset ∪
        ((O i).val.edges.toFinset ∆ (O j).val.edges.toFinset) := by
  have hx (j : ι) : ∃ p : G.Path (src j) (dst j),
      p.val.edges.toFinset ⊆ (N i).val.edges.toFinset ∪
        ((O i).val.edges.toFinset ∆ (O j).val.edges.toFinset) := by
    obtain ⟨w, hw, hs⟩ := replacement_path (O i).val (N i).val (O j).val
      (O i).property (N i).property (O j).property
    exact ⟨⟨w, hw⟩, hs⟩
  choose T hT using hx
  exact ⟨T, hT⟩

private lemma comparison_load {ι E : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq E]
    (game : CongestionGame ι E S) {N O T : ∀ i, S i} (i : ι)
    (hT : ∀ j, game.uses j (T j) ⊆ game.uses i (N i) ∪ (game.uses i (O i) ∆ game.uses j (O j)))
    {e : E} (he : e ∉ game.uses i (N i)) :
    game.load T e ≤
      if e ∈ game.uses i (O i) then Fintype.card ι - game.load O e else game.load O e := by
  by_cases hi : e ∈ game.uses i (O i)
  · rw [ite_eq_left hi]
    have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
      (p := fun j => e ∈ game.uses j (O j))
    have hs : (Finset.univ.filter fun j => e ∈ game.uses j (T j)) ⊆
        (Finset.univ.filter fun j => e ∉ game.uses j (O j)) := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [he, hi, Finset.mem_symmDiff] using hT j (Finset.mem_filter.mp hj).2
    have hb := Finset.card_le_card hs
    rw [Finset.card_univ] at hc
    change game.load O e + _ = Fintype.card ι at hc
    change game.load T e ≤ _ at hb
    omega
  · rw [ite_eq_right hi]
    apply Finset.card_le_card
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa [he, hi, Finset.mem_symmDiff] using hT j (Finset.mem_filter.mp hj).2

private lemma potential_eq_sum {ι E : Type*} {S : ι → Type*}
    [Fintype ι] [Fintype E] [DecidableEq E]
    (game : FairCostSharing ι E S) (s : ∀ i, S i) :
    game.toCongestionGame.potential s =
      ∑ e, H (game.toCongestionGame.load s e) * game.edgeCost e := by
  rw [potential_eq]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma comparison_bound {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {src dst : ι → V} {c : Sym2 V → ℝ≥0}
    {N O : ∀ i, G.Path (src i) (dst i)} (i : ι) :
    let game := G.fairCostSharing src dst c
    (∀ P, game.toCongestionGame.potential N ≤ game.toCongestionGame.potential P) →
    game.toCongestionGame.potential N ≤
      ∑ e, ((if e ∈ game.uses i (N i) then H (Fintype.card ι) else 0) +
        (if e ∈ game.uses i (O i) then H (Fintype.card ι - game.toCongestionGame.load O e)
          else H (game.toCongestionGame.load O e))) * (c e : ℝ) := by
  intro game hmin
  obtain ⟨T, hs⟩ := exists_comparison (N := N) (O := O) i
  apply (hmin T).trans
  rw [potential_eq_sum]
  apply Finset.sum_le_sum
  intro e _
  apply mul_le_mul_of_nonneg_right _ (c e).coe_nonneg
  by_cases hi : e ∈ game.uses i (N i)
  · rw [ite_eq_left hi]
    apply (H_mono (load_le_card game.toCongestionGame T e)).trans
    exact le_add_of_nonneg_right (by split_ifs <;> apply H_nonneg)
  · rw [ite_eq_right hi, zero_add]
    have hh := H_mono (comparison_load game.toCongestionGame i hs hi)
    change H (game.toCongestionGame.load T e) ≤
      if e ∈ game.toCongestionGame.uses i (O i) then
        H (Fintype.card ι - game.toCongestionGame.load O e)
      else H (game.toCongestionGame.load O e)
    split_ifs at hh ⊢ <;> exact hh

private lemma sum_ite_membership {ι E : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq E]
    (game : CongestionGame ι E S) (P : ∀ i, S i) (e : E)
    (a b : ℝ) : (∑ i, if e ∈ game.uses i (P i) then a else b) =
      (game.load P e : ℝ) * a + (Fintype.card ι - game.load P e : ℝ) * b := by
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    (p := fun j => e ∈ game.uses j (P j))
  rw [Finset.card_univ] at hc
  change game.load P e + _ = Fintype.card ι at hc
  have hcr : (((Finset.univ.filter fun j => e ∉ game.uses j (P j)).card : ℕ) : ℝ) =
      Fintype.card ι - game.load P e := by
    have hh := congrArg (fun k : ℕ => (k : ℝ)) hc
    push_cast at hh
    linarith
  rw [Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul, hcr]
  rfl

private lemma summed_comparison {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {src dst : ι → V} {c : Sym2 V → ℝ≥0}
    {N O : ∀ i, G.Path (src i) (dst i)} :
    let game := G.fairCostSharing src dst c
    let n := Fintype.card ι
    (∀ P, game.toCongestionGame.potential N ≤ game.toCongestionGame.potential P) →
    (n : ℝ) * game.toCongestionGame.potential N ≤
      ∑ e, ((game.toCongestionGame.load N e : ℝ) * H n +
        (game.toCongestionGame.load O e : ℝ) * H (n - game.toCongestionGame.load O e) +
        (n - game.toCongestionGame.load O e : ℝ) * H (game.toCongestionGame.load O e)) *
          (c e : ℝ) := by
  intro game n hmin
  have h := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
    comparison_bound (O := O) i hmin
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  apply h.trans_eq
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_mul, Finset.sum_add_distrib]
  congr 1
  change (∑ i, if e ∈ game.toCongestionGame.uses i (N i) then H n else 0) +
    (∑ i, if e ∈ game.toCongestionGame.uses i (O i) then
      H (n - game.toCongestionGame.load O e) else H (game.toCongestionGame.load O e)) = _
  rw [sum_ite_membership, sum_ite_membership]
  ring

private lemma H_lower_linear {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    1 + (a - 1 : ℝ) / b ≤ H a := by
  have hb : (0 : ℝ) < b := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < a) hab)
  induction a, ha using Nat.le_induction with
  | base => simp [H_one]
  | succ a ha ih =>
    have hab' : a ≤ b := by omega
    have ih' := ih hab'
    have hinv : 1 / (b : ℝ) ≤ 1 / (a + 1 : ℝ) := by
      apply one_div_le_one_div_of_le
      · positivity
      · exact_mod_cast hab
    rw [H_succ]
    have hid : (a + 1 - 1 : ℝ) / b = (a - 1 : ℝ) / b + 1 / b := by ring
    push_cast
    rw [hid]
    linarith

private lemma H_chord {l n : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) :
    (l - 1 : ℝ) * (H n - 1) ≤ (n - 1 : ℝ) * (H l - 1) := by
  induction n, hln using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hlow := H_lower_linear hl (show l ≤ n + 1 by omega)
    have hp : (0 : ℝ) < n + 1 := by positivity
    have hlower : (l - 1 : ℝ) / (n + 1) ≤ H l - 1 := by
      simpa only [Nat.cast_add, Nat.cast_one] using (le_sub_iff_add_le.mpr (by linarith :
        (l - 1 : ℝ) / (n + 1 : ℕ) + 1 ≤ H l))
    rw [H_succ]
    push_cast
    calc
      (l - 1 : ℝ) * (H n + 1 / (n + 1) - 1) =
          (l - 1 : ℝ) * (H n - 1) + (l - 1 : ℝ) / (n + 1) := by ring
      _ ≤ (n - 1 : ℝ) * (H l - 1) + (H l - 1) := add_le_add ih hlower
      _ = (n + 1 - 1 : ℝ) * (H l - 1) := by ring

private lemma H_increment (a k : ℕ) : H (a + k) ≤ H a + (k : ℝ) / (a + 1 : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, H_succ]
    have hi : 1 / (a + k + 1 : ℝ) ≤ 1 / (a + 1 : ℝ) := by
      apply one_div_le_one_div_of_le
      · positivity
      · have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
    push_cast at *
    calc
      H (a + k) + 1 / (a + k + 1 : ℝ) ≤
          H a + (k : ℝ) / (a + 1) + 1 / (a + 1) := add_le_add ih hi
      _ = H a + (k + 1 : ℝ) / (a + 1) := by ring

private lemma H_symmetric (a d : ℕ) : H a + H (a + 2 * d) ≤ 2 * H (a + d) := by
  induction d generalizing a with
  | zero => simp; ring_nf; rfl
  | succ d ih =>
    have hh := ih (a + 1)
    have hi : 1 / (a + 1 + 2 * d + 1 : ℝ) ≤ 1 / (a + 1 : ℝ) := by
      apply one_div_le_one_div_of_le
      · positivity
      · have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        linarith
    have he : a + 2 * (d + 1) = (a + 1 + 2 * d) + 1 := by omega
    have he' : a + (d + 1) = (a + 1) + d := by omega
    rw [he, he', H_succ]
    rw [H_succ] at hh
    push_cast
    linarith

private lemma H_pair {a b r : ℕ} (h : a + b = 2 * r) : H a + H b ≤ 2 * H r := by
  wlog hab : a ≤ b generalizing a b
  · simpa only [add_comm] using this (by omega : b + a = 2 * r) (by omega : b ≤ a)
  have har : a ≤ r := by omega
  have hb : a + 2 * (r - a) = b := by omega
  have hr : a + (r - a) = r := by omega
  simpa only [hb, hr] using H_symmetric a (r - a)

private lemma theta_bound {a b r : ℕ} (h : a + b = 2 * r) :
    (a : ℝ) * H b + (b : ℝ) * H a ≤ (2 * r : ℝ) * H r := by
  have he : (a : ℝ) + b = 2 * r := by exact_mod_cast h
  have hp := H_pair h
  have hs : 0 ≤ (b - a : ℝ) * (H b - H a) := by
    rcases le_total a b with hab | hba
    · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hab)) (sub_nonneg.mpr (H_mono hab))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hba))
        (sub_nonpos.mpr (H_mono hba))
  have hp' := mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ r by positivity)
  have he' := congrArg (fun x : ℝ => x * (H a + H b)) he
  nlinarith only [hs, hp', he']

private lemma alpha_bound {n l : ℕ} {M : ℝ} (hn : 2 ≤ n) (hl : 1 ≤ l) (hln : l ≤ n)
    (hM : 0 ≤ M) (hend : (n - 1 : ℝ) * H n ≤ M * (H n - 1)) :
    M - H n ≤ M * H l - (l : ℝ) * H n := by
  have hc := H_chord hl hln
  have hc' := mul_le_mul_of_nonneg_left hc hM
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have he' := mul_le_mul_of_nonneg_left hend (show (0 : ℝ) ≤ l - 1 by linarith)
  have hn' : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hprod : 0 ≤ (n - 1 : ℝ) * (M * H l - (l : ℝ) * H n - (M - H n)) := by
    nlinarith
  have := (mul_nonneg_iff_of_pos_left hn').mp hprod
  linarith

private lemma beta_bound {n l r : ℕ} (hln : l ≤ n) (hnr : n ≤ 2 * r) :
    (l : ℝ) * H (n - l) + (2 * r - l : ℝ) * H l ≤ (2 * r : ℝ) * H r := by
  have hln' : l ≤ 2 * r := hln.trans hnr
  have ht := theta_bound (a := l) (b := 2 * r - l) (r := r) (by omega)
  rw [Nat.cast_sub hln', Nat.cast_mul, Nat.cast_ofNat] at ht
  apply le_trans _ ht
  exact add_le_add (mul_le_mul_of_nonneg_left
    (H_mono (Nat.sub_le_sub_right hnr l)) (Nat.cast_nonneg l)) le_rfl

private lemma weighted_bound {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {src dst : ι → V} {c : Sym2 V → ℝ≥0}
    {r : ℕ} {N O : ∀ i, G.Path (src i) (dst i)} :
    let game := G.fairCostSharing src dst c
    let n := Fintype.card ι
    (∀ P, game.toCongestionGame.potential N ≤ game.toCongestionGame.potential P) →
    2 ≤ n → n ≤ 2 * r →
    (n - 1 : ℝ) * H n ≤ (2 * r : ℝ) * (H n - 1) →
    (2 * r - H n : ℝ) * game.networkCost N ≤
      (2 * r : ℝ) * H r * game.networkCost O := by
  intro game n hmin hn hnr hend
  have hx : 0 ≤ (2 * r - n : ℝ) := by
    have hh : (n : ℝ) ≤ 2 * r := by exact_mod_cast hnr
    linarith
  have hs := summed_comparison (O := O) hmin
  have hm := mul_le_mul_of_nonneg_left (hmin O) hx
  have hcombined :
      (∑ e, ((2 * r : ℝ) * H (game.toCongestionGame.load N e) - (game.toCongestionGame.load N e : ℝ) * H n) *
        (c e : ℝ)) ≤
      ∑ e, ((game.toCongestionGame.load O e : ℝ) * H (n - game.toCongestionGame.load O e) +
        (2 * r - game.toCongestionGame.load O e : ℝ) * H (game.toCongestionGame.load O e)) * (c e : ℝ) := by
    have hh := add_le_add hs hm
    simp only [potential_eq_sum, Finset.mul_sum] at hh
    have hcost (e : Sym2 V) : game.edgeCost e = (c e : ℝ) := rfl
    simp only [hcost] at hh
    have heq :
        (∑ e, (n : ℝ) * (H (game.toCongestionGame.load N e) * (c e : ℝ))) +
          (∑ e, (2 * r - n : ℝ) * (H (game.toCongestionGame.load N e) * (c e : ℝ))) -
          ((∑ e, ((game.toCongestionGame.load N e : ℝ) * H n +
            (game.toCongestionGame.load O e : ℝ) * H (n - game.toCongestionGame.load O e) +
            (n - game.toCongestionGame.load O e : ℝ) * H (game.toCongestionGame.load O e)) * (c e : ℝ)) +
          (∑ e, (2 * r - n : ℝ) * (H (game.toCongestionGame.load O e) * (c e : ℝ)))) =
        (∑ e, ((2 * r : ℝ) * H (game.toCongestionGame.load N e) - (game.toCongestionGame.load N e : ℝ) * H n) *
          (c e : ℝ)) -
        ∑ e, ((game.toCongestionGame.load O e : ℝ) * H (n - game.toCongestionGame.load O e) +
          (2 * r - game.toCongestionGame.load O e : ℝ) * H (game.toCongestionGame.load O e)) * (c e : ℝ) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro e he
      ring
    exact sub_nonpos.mp (heq ▸ sub_nonpos.mpr hh)
  calc
    _ ≤ ∑ e, ((2 * r : ℝ) * H (game.toCongestionGame.load N e) - (game.toCongestionGame.load N e : ℝ) * H n) *
        (c e : ℝ) := by
      rw [networkCost, Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e he
      by_cases hu : 0 < game.toCongestionGame.load N e
      · rw [ite_eq_left hu]
        exact mul_le_mul_of_nonneg_right
          (alpha_bound hn hu (load_le_card game.toCongestionGame N e) (by positivity) hend) (c e).coe_nonneg
      · have hz : game.toCongestionGame.load N e = 0 := by omega
        simp [hz, H_zero]
    _ ≤ _ := hcombined
    _ ≤ _ := by
      rw [networkCost, Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e he
      by_cases hu : 0 < game.toCongestionGame.load O e
      · rw [ite_eq_left hu]
        exact mul_le_mul_of_nonneg_right (beta_bound (load_le_card game.toCongestionGame O e) hnr) (c e).coe_nonneg
      · have hz : game.toCongestionGame.load O e = 0 := by omega
        simp [hz, H_zero]

private noncomputable def roundingIndex (n : ℕ) : ℕ :=
  ⌈((n : ℝ) + (n : ℝ) / (H n - 1)) / 2⌉₊

private noncomputable def factor (n : ℕ) : ℝ :=
  (2 * roundingIndex n : ℝ) / (2 * roundingIndex n - H n : ℝ)

private lemma H_gt_one {n : ℕ} (hn : 2 ≤ n) : 1 < H n := by
  have h := H_mono hn
  have htwo : H 2 = 3 / 2 := by rw [H_succ 1, H_one]; norm_num
  rw [htwo] at h
  linarith

private lemma H_le_nat (n : ℕ) : H n ≤ n := by
  induction n with
  | zero => simp [H_zero]
  | succ n ih =>
    rw [H_succ]
    have hh : 1 / (n + 1 : ℝ) ≤ 1 := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)).mpr
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    push_cast
    linarith

private lemma rounding_properties {n : ℕ} (hn : 2 ≤ n) :
    n ≤ 2 * roundingIndex n ∧
    (n - 1 : ℝ) * H n ≤ (2 * roundingIndex n : ℝ) * (H n - 1) ∧
    0 < (2 * roundingIndex n - H n : ℝ) := by
  have hh := H_gt_one hn
  have hd : 0 < H n - 1 := sub_pos.mpr hh
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc := Nat.le_ceil (((n : ℝ) + (n : ℝ) / (H n - 1)) / 2)
  change ((n : ℝ) + (n : ℝ) / (H n - 1)) / 2 ≤ (roundingIndex n : ℝ) at hc
  have hb : (n : ℝ) + (n : ℝ) / (H n - 1) ≤ 2 * roundingIndex n := by linarith
  have hdpos : 0 < (n : ℝ) / (H n - 1) := div_pos hn' hd
  have hbig : (n : ℝ) < 2 * roundingIndex n := by linarith
  refine ⟨by exact_mod_cast hbig.le, ?_, ?_⟩
  · have hm := mul_le_mul_of_nonneg_right hb hd.le
    have hdiv : ((n : ℝ) / (H n - 1)) * (H n - 1) = n := div_mul_cancel₀ _ hd.ne'
    have hh0 := H_nonneg n
    nlinarith
  · have hle := H_le_nat n
    linarith

private lemma networkCost_nonneg {ι E : Type*} {S : ι → Type*}
    [Fintype ι] [Fintype E] [DecidableEq E] (game : FairCostSharing ι E S) (t : ∀ i, S i) :
    0 ≤ game.networkCost t := by
  unfold networkCost
  exact Finset.sum_nonneg fun e _ => game.edgeCost_nonneg e

private lemma game_bound {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {src dst : ι → V} {c : Sym2 V → ℝ≥0}
    (hpaths : ∀ i, G.Reachable (src i) (dst i)) (hn : 2 ≤ Fintype.card ι) :
    let game := G.fairCostSharing src dst c
    ∃ s, IsPureNash game.toCongestionGame.cost s ∧
      ∀ t, game.networkCost s ≤ factor (Fintype.card ι) * H (roundingIndex (Fintype.card ι)) *
        game.networkCost t := by
  intro game
  let : DecidableRel G.Adj := Classical.decRel _
  have (i : ι) : Nonempty (G.Path (src i) (dst i)) := by
    obtain ⟨w, hw⟩ := (hpaths i).exists_isPath
    exact ⟨⟨w, hw⟩⟩
  obtain ⟨s, hs⟩ := Finite.exists_min game.toCongestionGame.potential
  refine ⟨s, game.toCongestionGame.isExactPotential_potential.isPureNash_of_forall_le hs, fun t => ?_⟩
  obtain ⟨hnr, hend, hden⟩ := rounding_properties hn
  have hw := weighted_bound (O := t) hs hn hnr hend
  rw [factor, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hden]
  simpa only [mul_comm (game.networkCost s)] using hw

private lemma harmonic_floor_le_real {x : ℝ} (hx : 0 ≤ x) : H ⌊x⌋₊ ≤ Real.harmonicNumber x := by
  have h := Real.monotoneOn_harmonicNumber (Nat.cast_nonneg ⌊x⌋₊) hx (Nat.floor_le hx)
  simpa only [Real.harmonicNumber_natCast, H] using h

private lemma H_tendsto_atTop : Tendsto H atTop atTop := by
  have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_atTop_mono (fun n => ?_) ht
  apply le_trans _ (log_add_one_le_harmonic n)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · apply Real.log_le_log (by exact_mod_cast hn)
    push_cast
    linarith

private lemma H_sub_one_tendsto : Tendsto (fun n => H n - 1) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [(tendsto_atTop.1 H_tendsto_atTop) (b + 1)] with n hn
  linarith

private lemma H_div_tendsto : Tendsto (fun n : ℕ => H n / (n : ℝ)) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
  have hu := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).add hl
  simp only [zero_add] at hu
  apply squeeze_zero (fun n => div_nonneg (H_nonneg n) (Nat.cast_nonneg n)) _ hu
  intro n
  rw [← add_div]
  exact div_le_div_of_nonneg_right (harmonic_le_one_add_log n) (Nat.cast_nonneg n)

private lemma H_sq_div_tendsto : Tendsto (fun n : ℕ => (H n) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
  have hl1 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
  have hl2 : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => (1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    have hh := ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).add (hl1.const_mul 2)).add hl2
    convert hh using 1
    · ext n
      ring
    · norm_num
  apply squeeze_zero (fun n => div_nonneg (sq_nonneg _) (Nat.cast_nonneg n)) _ hu
  intro n
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  have hh := harmonic_le_one_add_log n
  have h0 := H_nonneg n
  change H n ≤ 1 + Real.log (n : ℝ) at hh
  nlinarith

private lemma rounding_ratio_tendsto :
    Tendsto (fun n : ℕ => (roundingIndex n : ℝ) / n) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hi : Tendsto (fun n : ℕ => (H n - 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp H_sub_one_tendsto
  have hu : Tendsto (fun n : ℕ => (1 + (H n - 1)⁻¹) / 2 + 1 / (n : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    convert ((tendsto_const_nhds.add hi).div_const 2).add
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)) using 1
    norm_num
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hr := (rounding_properties hn).1
    have hr' : (n : ℝ) ≤ 2 * roundingIndex n := by exact_mod_cast hr
    apply (le_div_iff₀ hp).mpr
    linarith
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hd : 0 < H n - 1 := sub_pos.mpr (H_gt_one hn)
    have hc := Nat.ceil_lt_add_one
      (show (0 : ℝ) ≤ ((n : ℝ) + (n : ℝ) / (H n - 1)) / 2 by positivity)
    change (roundingIndex n : ℝ) < ((n : ℝ) + (n : ℝ) / (H n - 1)) / 2 + 1 at hc
    apply (div_le_iff₀ hp).mpr
    calc
      (roundingIndex n : ℝ) ≤ ((n : ℝ) + (n : ℝ) / (H n - 1)) / 2 + 1 := hc.le
      _ = ((1 + (H n - 1)⁻¹) / 2 + 1 / (n : ℝ)) * n := by
        field_simp

private lemma floor_half_ratio_tendsto :
    Tendsto (fun n : ℕ => (⌊(n : ℝ) / 2⌋₊ : ℝ) / n) atTop (𝓝 (1 / 2 : ℝ)) := by
  simpa only [Function.comp_def, one_div_mul_eq_div] using
    (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := 1 / 2) (by norm_num)).comp
      tendsto_natCast_atTop_atTop

private lemma denominator_ratio_tendsto :
    Tendsto (fun n : ℕ => (2 * roundingIndex n - H n : ℝ) / n) atTop (𝓝 1) := by
  have hh := (rounding_ratio_tendsto.const_mul 2).sub H_div_tendsto
  convert hh using 1
  · ext n
    ring
  · norm_num

private lemma factor_tendsto : Tendsto factor atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => (2 * roundingIndex n : ℝ) / n) atTop (𝓝 1) := by
    convert rounding_ratio_tendsto.const_mul 2 using 1
    · ext n
      ring
    · norm_num
  have hd := ht.div denominator_ratio_tendsto one_ne_zero
  simp only [div_self one_ne_zero] at hd
  apply hd.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  unfold factor
  exact div_div_div_cancel_right₀ (by exact_mod_cast (show n ≠ 0 by omega)) _ _

private noncomputable def harmonicGap (n : ℕ) : ℝ :=
  ((roundingIndex n : ℝ) - ⌊(n : ℝ) / 2⌋₊) / ((⌊(n : ℝ) / 2⌋₊ : ℝ) + 1)

private lemma harmonicGap_tendsto : Tendsto harmonicGap atTop (𝓝 0) := by
  have ht := rounding_ratio_tendsto.sub floor_half_ratio_tendsto
  have hb := floor_half_ratio_tendsto.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have hh := ht.div hb (by norm_num : (1 / 2 : ℝ) + 0 ≠ 0)
  simp only [sub_self, add_zero, zero_div] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  unfold harmonicGap
  dsimp only [Pi.div_apply]
  rw [← sub_div, ← add_div]
  exact div_div_div_cancel_right₀ (by exact_mod_cast (show n ≠ 0 by omega)) _ _

private lemma floor_half_le_rounding {n : ℕ} (hn : 2 ≤ n) :
    ⌊(n : ℝ) / 2⌋₊ ≤ roundingIndex n := by
  have hf := Nat.floor_le (show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity)
  have hr := (rounding_properties hn).1
  have hr' : (n : ℝ) ≤ 2 * roundingIndex n := by exact_mod_cast hr
  apply (Nat.cast_le (α := ℝ)).mp
  linarith

private lemma rounding_harmonic_gap {n : ℕ} (hn : 2 ≤ n) :
    H (roundingIndex n) ≤ H ⌊(n : ℝ) / 2⌋₊ + harmonicGap n := by
  have hl := floor_half_le_rounding hn
  have hh := H_increment ⌊(n : ℝ) / 2⌋₊ (roundingIndex n - ⌊(n : ℝ) / 2⌋₊)
  rw [Nat.add_sub_of_le hl, Nat.cast_sub hl] at hh
  exact hh

private lemma factor_error_tendsto :
    Tendsto (fun n : ℕ => (factor n - 1) * H ⌊(n : ℝ) / 2⌋₊) atTop (𝓝 0) := by
  have hu : Tendsto (fun n : ℕ => H n ^ 2 / (2 * roundingIndex n - H n : ℝ))
      atTop (𝓝 0) := by
    have hh := H_sq_div_tendsto.div denominator_ratio_tendsto one_ne_zero
    simp only [zero_div] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact div_div_div_cancel_right₀ (by exact_mod_cast (show n ≠ 0 by omega)) _ _
  have hfactor {n : ℕ} (hn : 2 ≤ n) :
      factor n - 1 = H n / (2 * roundingIndex n - H n : ℝ) := by
    unfold factor
    have hd := (rounding_properties hn).2.2.ne'
    field_simp
    ring
  apply squeeze_zero' _ _ hu
  · filter_upwards [eventually_ge_atTop 2] with n hn
    rw [hfactor hn]
    exact mul_nonneg (div_nonneg (H_nonneg n) (rounding_properties hn).2.2.le) (H_nonneg _)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    rw [hfactor hn, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (rounding_properties hn).2.2.le
    have hf : ⌊(n : ℝ) / 2⌋₊ ≤ n := by
      apply Nat.floor_le_of_le
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    simpa only [pow_two] using mul_le_mul_of_nonneg_left (H_mono hf) (H_nonneg n)

private noncomputable def errorTerm (n : ℕ) : ℝ :=
  (factor n - 1) * H ⌊(n : ℝ) / 2⌋₊ + factor n * harmonicGap n

private lemma errorTerm_tendsto : Tendsto errorTerm atTop (𝓝 0) := by
  have hh := factor_error_tendsto.add (factor_tendsto.mul harmonicGap_tendsto)
  simp only [mul_zero, add_zero] at hh
  exact hh.congr (fun n => rfl)

private lemma numerical_bound {n : ℕ} (hn : 2 ≤ n) :
    factor n * H (roundingIndex n) ≤ Real.harmonicNumber ((n : ℝ) / 2) + errorTerm n := by
  have hf : 0 ≤ factor n :=
    div_nonneg (by positivity) (rounding_properties hn).2.2.le
  have hg := mul_le_mul_of_nonneg_left (rounding_harmonic_gap hn) hf
  have hfloor := harmonic_floor_le_real (x := (n : ℝ) / 2) (by positivity)
  unfold errorTerm
  nlinarith only [hg, hfloor]

universe u v

/-- For any positive `ε`, all sufficiently large undirected fair cost-sharing path games
with finite sets of players and vertices admit a pure Nash equilibrium whose network
cost is at most `H(n/2) + ε` times the network cost of every profile, where `n` is the
number of players. Each player must have a path between its prescribed endpoints. -/
public theorem exists_isPureNash_networkCost_le_harmonicNumber_half_add {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ {ι : Type u} {V : Type v} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V],
        n₀ ≤ Fintype.card ι →
        ∀ (G : SimpleGraph V) (source target : ι → V) (c : Sym2 V → ℝ≥0),
          (∀ i, G.Reachable (source i) (target i)) →
          let game := G.fairCostSharing source target c
          ∃ s, IsPureNash game.toCongestionGame.cost s ∧
            ∀ t, game.networkCost s ≤
              (Real.harmonicNumber ((Fintype.card ι : ℝ) / 2) + ε) * game.networkCost t := by
  have he := errorTerm_tendsto.eventually_le_const hε
  obtain ⟨m, hm⟩ := eventually_atTop.1 he
  refine ⟨max 2 m, le_max_left _ _, ?_⟩
  intro ι V _ _ _ _ hn G source target c hpaths
  have hn2 : 2 ≤ Fintype.card ι := (le_max_left 2 m).trans hn
  have hnm : m ≤ Fintype.card ι := (le_max_right 2 m).trans hn
  obtain ⟨s, hs, hcost⟩ := game_bound (c := c) hpaths hn2
  refine ⟨s, hs, fun t => (hcost t).trans ?_⟩
  exact mul_le_mul_of_nonneg_right ((numerical_bound hn2).trans
    (add_le_add le_rfl (hm _ hnm))) (networkCost_nonneg (G.fairCostSharing source target c) t)

end MathlibExt.GameTheory.PotentialGame.FairCostSharing

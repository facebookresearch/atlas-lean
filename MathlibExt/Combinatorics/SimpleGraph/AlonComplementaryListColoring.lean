/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Combinatorics.SimpleGraph.ListColoring
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Alon's upper bound for complementary choice numbers

For each integer $n \ge 2$ there is a simple graph on `Fin n` whose choice number plus
that of its complement is at most $10\sqrt{n\log n}$. The graph has consecutive parts of size
at most $\lceil\sqrt{n\log n}\rceil$. Counting assignments of colors to parts gives a list
coloring of the multipartite graph, and Hall's marriage theorem colors the complement's
cliques independently.

## References

- Noga Alon, *Choice Numbers of Graphs: a Probabilistic Approach*, Combinatorics, Probability
  and Computing 1 (1992), 107–114, Corollary 1.2 and the first case of Proposition 2.1.
  https://www.tau.ac.il/~nogaa/PDFS/choice.pdf
- Matteo Del Vecchio and Aristotle (Harmonic), prior Lean formalization of Erdős Problem 753
  using the equipartite construction and an analogous counting argument:
  https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos753.lean
-/

@[expose] public section

open Real SimpleGraph

namespace MathlibExt.GraphTheory.ErdosProblem753Wanted

/-- **List chromatic number.** The natural-number infimum of the bounds `k` for which `G` is
`k`-list-colorable. If there is such a bound, this is the least one. For an arbitrary vertex type
there need not be a feasible bound; in that case the infimum in `ℕ` is `0`. -/
noncomputable def listChromaticNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | G.IsListColorable k}

/-- **A least list-coloring bound gives the list chromatic number.** If `G` is `k`-list-colorable
but is not `j`-list-colorable for any `j < k`, its list chromatic number is `k`. -/
theorem listChromaticNumber_eq_of_isListColorable {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : G.IsListColorable k) (hmin : ∀ j < k, ¬ G.IsListColorable j) :
    listChromaticNumber G = k := by
  apply le_antisymm (Nat.sInf_le hk)
  have hne : {j : ℕ | G.IsListColorable j}.Nonempty := ⟨k, hk⟩
  exact le_of_not_gt fun h ↦ hmin _ h (Nat.sInf_mem hne)

/-- **List chromatic number with no finite bound.** If `G` is not `k`-list-colorable for any
natural number `k`, its list chromatic number in `ℕ` is `0`. -/
theorem listChromaticNumber_eq_zero_of_not_isListColorable {V : Type*} {G : SimpleGraph V}
    (h : ∀ k, ¬ G.IsListColorable k) : listChromaticNumber G = 0 := by
  have hempty : {k : ℕ | G.IsListColorable k} = ∅ := Set.eq_empty_iff_forall_notMem.mpr h
  rw [listChromaticNumber, hempty, Nat.sInf_empty]

/-- **Edgeless graphs are one-list-colorable.** Any nonempty list at each vertex suffices,
since an edgeless graph has no adjacency condition on the choices. -/
theorem _root_.SimpleGraph.isListColorable_bot_one {V : Type*} :
    (⊥ : SimpleGraph V).IsListColorable 1 := by
  intro C _ lists hlists
  have h (v : V) : (lists v).Nonempty := Finset.card_pos.mp (hlists v)
  choose c hc using h
  exact ⟨Coloring.mk c (by simp), hc⟩

/-- Alon's `(n log n)^{1/2}` upper bound (established). -/
def alonUpperBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∃ G : SimpleGraph (Fin n),
    (listChromaticNumber G : ℝ) + (listChromaticNumber Gᶜ : ℝ) ≤
      C * ((n : ℝ) * log (n : ℝ)) ^ ((1 : ℝ) / 2)

open Finset in
private theorem card_avoiding {P : Type*} [Fintype P] [DecidableEq P] {r : ℕ}
    (T : Finset P) (i : Fin r) :
    (univ.filter (fun f : P → Fin r => ∀ c ∈ T, f c ≠ i)).card =
      (r - 1) ^ T.card * r ^ (Fintype.card P - T.card) := by
  classical
  -- Restrict an assignment to the list and to its complement.
  let e : {f : P → Fin r // ∀ c ∈ T, f c ≠ i} ≃
      (T → {j : Fin r // j ≠ i}) × ({c : P // c ∉ T} → Fin r) :=
    { toFun := fun f => (fun c => ⟨f.1 c, f.2 c c.2⟩, fun c => f.1 c)
      invFun := fun gh => ⟨fun c => if hc : c ∈ T then (gh.1 ⟨c, hc⟩).1 else gh.2 ⟨c, hc⟩,
        fun c hc => by simpa only [dite_eq_left hc] using (gh.1 ⟨c, hc⟩).2⟩
      left_inv := fun f => Subtype.ext (funext fun c => by
        by_cases hc : c ∈ T
        · exact dite_eq_left hc
        · exact dite_eq_right hc)
      right_inv := fun gh => Prod.ext
        (funext fun c => Subtype.ext (dite_eq_left c.2)) (funext fun c => dite_eq_right c.2) }
  calc
    _ = Fintype.card {f : P → Fin r // ∀ c ∈ T, f c ≠ i} := by
      rw [Fintype.card_subtype]
    _ = _ := by
      rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_subtype_compl (· = i), Fintype.card_subtype_compl (· ∈ T),
        Fintype.card_subtype_eq, Fintype.card_coe, Fintype.card_fin]

open Finset in
private theorem exists_palette_assignment {V P : Type*} [Fintype V] [Finite P] {r k : ℕ}
    (hr : 0 < r) (part : V → Fin r) (lists : V → Finset P)
    (hlists : ∀ v, (lists v).card = k)
    (hsmall : (Fintype.card V : ℝ) * (1 - 1 / (r : ℝ)) ^ k < 1) :
    ∃ f : P → Fin r, ∀ v, ∃ c ∈ lists v, f c = part v := by
  classical
  let _ := Fintype.ofFinite P
  let bad (v : V) := (univ : Finset (P → Fin r)).filter fun f =>
    ∀ c ∈ lists v, f c ≠ part v
  let total : ℝ := (r : ℝ) ^ Fintype.card P
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have htotal : 0 < total := pow_pos hr' _
  have hbad (v : V) : ((bad v).card : ℝ) = total * (1 - 1 / (r : ℝ)) ^ k := by
    have hk : k ≤ Fintype.card P := hlists v ▸ card_le_univ (lists v)
    dsimp only [bad]
    rw [card_avoiding, hlists v, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_sub (show 1 ≤ r from hr), Nat.cast_one]
    have hratio : (1 - 1 / (r : ℝ)) = ((r : ℝ) - 1) / r := by
      rw [sub_div, div_self hr'.ne']
    have hsplit : total = (r : ℝ) ^ (Fintype.card P - k) * (r : ℝ) ^ k := by
      simp only [total, ← pow_add, Nat.sub_add_cancel hk]
    rw [hratio, div_pow, hsplit]
    field_simp
  by_contra! h
  have hcover : (univ : Finset (P → Fin r)) ⊆ univ.biUnion bad := by
    intro f _
    obtain ⟨v, hv⟩ := h f
    exact mem_biUnion.mpr ⟨v, mem_univ _, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
  have hle : (univ : Finset (P → Fin r)).card ≤ ∑ v : V, (bad v).card :=
    (card_le_card hcover).trans (card_biUnion_le)
  have h := calc
    total = ((univ : Finset (P → Fin r)).card : ℝ) := by
      simp [total]
    _ ≤ ((∑ v : V, (bad v).card : ℕ) : ℝ) := by exact_mod_cast hle
    _ = total * ((Fintype.card V : ℝ) * (1 - 1 / (r : ℝ)) ^ k) := by
      rw [Nat.cast_sum]
      simp_rw [hbad]
      rw [sum_const, card_univ, nsmul_eq_mul]
      ring
    _ < total := by simpa only [mul_one] using mul_lt_mul_of_pos_left hsmall htotal
  exact (lt_irrefl total) h

private theorem multipartite_listColorable {V : Type*} [Fintype V] {r k : ℕ}
    (part : V → Fin r) (hr : 0 < r)
    (hsmall : (Fintype.card V : ℝ) * (1 - 1 / (r : ℝ)) ^ k < 1) :
    ((⊤ : SimpleGraph (Fin r)).comap part).IsListColorable k := by
  classical
  intro C _ lists hlists
  choose T hsubset hcard using fun v => Finset.exists_subset_card_eq (hlists v)
  let palette : Finset C := Finset.univ.biUnion T
  have hpalette (v) : T v ⊆ palette := Finset.subset_biUnion_of_mem T (Finset.mem_univ v)
  let lifted (v) := (T v).subtype (· ∈ palette)
  have hlifted (v) : (lifted v).card = k := by
    dsimp only [lifted]
    rw [Finset.card_subtype, Finset.filter_true_of_mem (fun _ hc => hpalette v hc), hcard]
  obtain ⟨f, hf⟩ := exists_palette_assignment hr part lifted hlifted hsmall
  choose color hmem hpart using hf
  refine ⟨Coloring.mk (fun v => (color v : C)) (fun {u v} huv h => ?_), fun v => ?_⟩
  · exact (show part u ≠ part v from huv)
      ((hpart u).symm.trans ((congrArg f (Subtype.ext h)).trans (hpart v)))
  · exact hsubset v (Finset.mem_subtype.mp (hmem v))

private theorem compl_multipartite_listColorable {V : Type*} [Fintype V] {r q : ℕ}
    (part : V → Fin r) (hsize : ∀ i, Fintype.card {v // part v = i} ≤ q) :
    ((⊤ : SimpleGraph (Fin r)).comap part)ᶜ.IsListColorable q := by
  classical
  intro C _ lists hlists
  have hHall (i : Fin r) : ∃ f : {v // part v = i} → C,
      Function.Injective f ∧ ∀ v, f v ∈ lists v.1 := by
    apply (Finset.all_card_le_biUnion_card_iff_exists_injective _).mp
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simp
    exact (Finset.card_le_univ s).trans <| (hsize i).trans <| (hlists v.1).trans <|
      Finset.card_le_card (Finset.subset_biUnion_of_mem (fun x => lists x.1) hv)
  choose pick hinj hmem using hHall
  refine ⟨Coloring.mk (fun v => pick (part v) ⟨v, rfl⟩) (fun {u v} huv h => ?_),
    fun v => hmem (part v) ⟨v, rfl⟩⟩
  have hblock : part u = part v := not_ne_iff.mp huv.2
  have same (i : Fin r) (hi : part v = i) : pick (part v) ⟨v, rfl⟩ = pick i ⟨v, hi⟩ := by
    subst i
    rfl
  exact huv.1 (congrArg Subtype.val (hinj (part u) (h.trans (same (part u) hblock.symm))))

private theorem union_bound_condition {n r k : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hk : log (n : ℝ) < (k : ℝ) / r) : (n : ℝ) * (1 - 1 / (r : ℝ)) ^ k < 1 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hbase : 0 ≤ 1 - 1 / (r : ℝ) := by
    rw [sub_nonneg, div_le_iff₀ hr', one_mul]
    exact_mod_cast hr
  have hexp : 1 - 1 / (r : ℝ) ≤ exp (-(1 / (r : ℝ))) := by
    simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(1 / (r : ℝ)))
  calc
    _ ≤ (n : ℝ) * exp (-(1 / (r : ℝ))) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase hexp _) hn'.le
    _ = exp (log (n : ℝ) - (k : ℝ) / r) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hn', ← Real.exp_nat_mul,
        show (k : ℝ) * -(1 / (r : ℝ)) = -((k : ℝ) / r) by ring]
    _ < 1 := Real.exp_lt_one_iff.mpr (sub_neg.mpr hk)

/-- **Alon's upper bound for complementary choice numbers.** For every natural number `n ≥ 2`
there is a graph on `n` vertices whose list chromatic number and that of its complement sum to
at most an absolute constant times $\sqrt{n \log n}$. See Alon, Corollary 1.2. -/
theorem alonUpperBound_holds : alonUpperBound := by
  refine ⟨10, by norm_num, fun n hn => ?_⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by positivity
  have hlog : 0 < log (n : ℝ) := Real.log_pos (by linarith)
  let x := Real.sqrt ((n : ℝ) * log (n : ℝ))
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hsq : x ^ 2 = (n : ℝ) * log (n : ℝ) := Real.sq_sqrt (by positivity)
  have hlog_le : log (n : ℝ) ≤ x := by
    apply (sq_le_sq₀ hlog.le hx).mp
    rw [hsq, sq]
    exact mul_le_mul_of_nonneg_right
      ((Real.log_le_sub_one_of_pos hnpos).trans (by linarith)) hlog.le
  have hxone : 1 ≤ x := by
    apply (sq_le_sq₀ zero_le_one hx).mp
    have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hnpos) hnpos.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ hnpos.ne'] at h
    rw [hsq, one_pow]
    linarith
  let q := ⌈x⌉₊
  have hq : x ≤ q := Nat.le_ceil x
  have hqpos : (0 : ℝ) < q := by linarith
  have hqnat : 0 < q := by exact_mod_cast hqpos
  let r := n / q + 1
  have hr : 0 < r := Nat.succ_pos _
  let part (v : Fin n) : Fin r :=
    ⟨v.val / q, Nat.lt_succ_of_le (Nat.div_le_div_right v.isLt.le)⟩
  let G := (⊤ : SimpleGraph (Fin r)).comap part
  refine ⟨G, ?_⟩
  have hdiv : (r : ℝ) ≤ (n : ℝ) / q + 1 := by
    have hd : ((n / q : ℕ) : ℝ) * (q : ℝ) ≤ n := by exact_mod_cast Nat.div_mul_le_self n q
    dsimp only [r]
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add ((le_div_iff₀ hqpos).mpr hd) le_rfl
  have hrl : (r : ℝ) * log (n : ℝ) ≤ 2 * (q : ℝ) := by
    calc
      _ ≤ ((n : ℝ) / q + 1) * log (n : ℝ) := mul_le_mul_of_nonneg_right hdiv hlog.le
      _ = x ^ 2 / q + log (n : ℝ) := by rw [hsq]; ring
      _ ≤ (q : ℝ) + q := by
        apply add_le_add _ (hlog_le.trans hq)
        rw [div_le_iff₀ hqpos, ← sq]
        exact (sq_le_sq₀ hx hqpos.le).mpr hq
      _ = _ := (two_mul _).symm
  have hg : G.IsListColorable (4 * q) := by
    apply multipartite_listColorable part hr
    rw [Fintype.card_fin]
    apply union_bound_condition (by omega) hr
    rw [lt_div_iff₀ (show (0 : ℝ) < r by exact_mod_cast hr), Nat.cast_mul, Nat.cast_ofNat,
      mul_comm (log (n : ℝ))]
    linarith
  have hgc : Gᶜ.IsListColorable q := by
    apply compl_multipartite_listColorable part
    intro i
    rw [← Fintype.card_fin q]
    refine Fintype.card_le_of_injective (fun v : {v // part v = i} =>
      (⟨v.1.val % q, Nat.mod_lt _ hqnat⟩ : Fin q)) ?_
    intro u v huv
    have hmod : u.1.val % q = v.1.val % q := congrArg Fin.val huv
    have hdiv := congrArg Fin.val (u.2.trans v.2.symm)
    change u.1.val / q = v.1.val / q at hdiv
    apply Subtype.ext (Fin.ext ?_)
    calc
      u.1.val = u.1.val % q + q * (u.1.val / q) := (Nat.mod_add_div _ _).symm
      _ = v.1.val % q + q * (v.1.val / q) := by rw [hmod, hdiv]
      _ = v.1.val := Nat.mod_add_div _ _
  have hG : (listChromaticNumber G : ℝ) ≤ (4 : ℝ) * q := by
    exact_mod_cast (Nat.sInf_le hg : listChromaticNumber G ≤ 4 * q)
  have hGc : (listChromaticNumber Gᶜ : ℝ) ≤ q := by
    exact_mod_cast (Nat.sInf_le hgc : listChromaticNumber Gᶜ ≤ q)
  have hceil : (q : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  rw [← Real.sqrt_eq_rpow]
  change (listChromaticNumber G : ℝ) + (listChromaticNumber Gᶜ : ℝ) ≤ 10 * x
  linarith

end MathlibExt.GraphTheory.ErdosProblem753Wanted

end

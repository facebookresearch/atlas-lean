/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Blum
import Mathlib.Data.Finset.Lattice.Fold

/-!
# The McCreight–Meyer union theorem

For a Blum measure and a uniformly computable, pointwise nondecreasing family of total
bounds, the union of the eventual Blum classes is the class of a total computable bound.
A finite cost-graph scan advances a counter for each program when its current bound fails.
Taking finite minima gives a bound that eventually dominates every row; any program
bounded by it eventually stops advancing its counter and belongs to one of the row classes.

## References

* McCreight and Meyer, Classes of computable functions defined by bounds on computation,
  Proceedings of the ACM Symposium on Theory of Computing (1969), 79–88.
* Blum, A machine-independent theory of the complexity of recursive functions,
  Journal of the ACM 14 (1967), 322–336.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.BlumUnionWanted

private def costScan (d : ℕ × ℕ × ℕ → Bool) (e n : ℕ) : ℕ → Bool :=
  Nat.rec false (fun m acc => acc || d (e, n, m))

private theorem costScan_iff (d : ℕ × ℕ × ℕ → Bool) (e n k : ℕ) :
    costScan d e n k = true ↔ ∃ m < k, d (e, n, m) = true := by
  induction k with
  | zero => simp [costScan]
  | succ k ih =>
    simp only [costScan, Bool.or_eq_true] at ih ⊢
    rw [ih]
    constructor
    · rintro (⟨m, hm, hd⟩ | hd)
      · exact ⟨m, by omega, hd⟩
      · exact ⟨k, by omega, hd⟩
    · rintro ⟨m, hm, hd⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
      · exact Or.inl ⟨m, hm, hd⟩
      · exact Or.inr hd

private theorem computable_costScan (d : ℕ × ℕ × ℕ → Bool) (hd : Computable d) :
    Computable (fun p : (ℕ × ℕ) × ℕ => costScan d p.1.1 p.1.2 p.2) := by
  have he : Computable (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × Bool) => p.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hn : Computable (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × Bool) => p.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hm : Computable (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × Bool) => p.2.1) :=
    Computable.fst.comp Computable.snd
  have ha : Computable (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × Bool) => p.2.2) :=
    Computable.snd.comp Computable.snd
  exact Computable.nat_rec Computable.snd (Computable.const false)
    ((Primrec.or.to_comp.comp ha (hd.comp (he.pair (hn.pair hm)))).to₂)

private def within (d : ℕ × ℕ × ℕ → Bool) (e n b : ℕ) : Bool :=
  costScan d e n (b + 1)

private theorem computable_within (d : ℕ × ℕ × ℕ → Bool) (hd : Computable d) :
    Computable (fun p : ℕ × ℕ × ℕ => within d p.1 p.2.1 p.2.2) :=
  (computable_costScan d hd).comp
    ((Computable.fst.pair (Computable.fst.comp Computable.snd)).pair
      (Computable.succ.comp (Computable.snd.comp Computable.snd)))

private def counter (d : ℕ × ℕ × ℕ → Bool) (t : ℕ → ℕ → ℕ) (e : ℕ) : ℕ → ℕ :=
  Nat.rec e (fun n r => if within d e n (t r n) then r else r + 1)

private theorem computable_counter (d : ℕ × ℕ × ℕ → Bool) (hd : Computable d)
    (t : ℕ → ℕ → ℕ) (ht : Computable₂ t) : Computable₂ (counter d t) := by
  have he : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1) :=
    Computable.fst.comp Computable.fst
  have hn : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.1) :=
    Computable.fst.comp Computable.snd
  have hr : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) :=
    Computable.snd.comp Computable.snd
  have hb := (computable_within d hd).comp (he.pair (hn.pair (ht.comp hr hn)))
  have hs : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
      if within d p.1.1 p.2.1 (t p.2.2 p.2.1) then p.2.2 else p.2.2 + 1) :=
    (Computable.cond hb hr (Computable.succ.comp hr)).of_eq fun p => by
      cases within d p.1.1 p.2.1 (t p.2.2 p.2.1) <;> rfl
  exact Computable.nat_rec Computable.snd Computable.fst hs.to₂

private theorem counter_mono (d : ℕ × ℕ × ℕ → Bool) (t : ℕ → ℕ → ℕ) (e : ℕ) :
    Monotone (counter d t e) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [counter]
  split <;> omega

private theorem le_counter (d : ℕ × ℕ × ℕ → Bool) (t : ℕ → ℕ → ℕ) (e n : ℕ) :
    e ≤ counter d t e n :=
  counter_mono d t e (Nat.zero_le n)

private theorem counter_eventual (d : ℕ × ℕ × ℕ → Bool) (t : ℕ → ℕ → ℕ) (e i : ℕ) :
    ∃ N, ∀ n, N ≤ n → within d e n (t (counter d t e n) n) = false →
      i ≤ counter d t e n := by
  classical
  induction i with
  | zero => exact ⟨0, fun _ _ _ => Nat.zero_le _⟩
  | succ i ih =>
    by_cases h : ∃ N, i + 1 ≤ counter d t e N
    · obtain ⟨N, hN⟩ := h
      exact ⟨N, fun n hn _ => le_trans hN (counter_mono d t e hn)⟩
    · obtain ⟨N, hN⟩ := ih
      refine ⟨N, fun n hn hf => ?_⟩
      have hi := hN n hn hf
      have hs : counter d t e (n + 1) = counter d t e n + 1 := by
        change (if within d e n (t (counter d t e n) n) then counter d t e n
          else counter d t e n + 1) = counter d t e n + 1
        simp [hf]
      exact False.elim (h ⟨n + 1, by omega⟩)

private def boundScan (d : ℕ × ℕ × ℕ → Bool) (t : ℕ → ℕ → ℕ) (n : ℕ) : ℕ → ℕ :=
  Nat.rec (t n n) (fun e acc =>
    if within d e n (t (counter d t e n) n) then acc
    else min acc (t (counter d t e n) n))

private theorem computable_boundScan (d : ℕ × ℕ × ℕ → Bool) (hd : Computable d)
    (t : ℕ → ℕ → ℕ) (ht : Computable₂ t) : Computable₂ (boundScan d t) := by
  have hn : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1) :=
    Computable.fst.comp Computable.fst
  have he : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.1) :=
    Computable.fst.comp Computable.snd
  have ha : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) :=
    Computable.snd.comp Computable.snd
  have hb := ht.comp ((computable_counter d hd t ht).comp he hn) hn
  have hw := (computable_within d hd).comp (he.pair (hn.pair hb))
  have hs : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
      if within d p.2.1 p.1.1 (t (counter d t p.2.1 p.1.1) p.1.1) then p.2.2
      else min p.2.2 (t (counter d t p.2.1 p.1.1) p.1.1)) :=
    (Computable.cond hw ha (Primrec.nat_min.to_comp.comp ha hb)).of_eq fun p => by
      cases within d p.2.1 p.1.1 (t (counter d t p.2.1 p.1.1) p.1.1) <;> rfl
  exact Computable.nat_rec Computable.snd (ht.comp Computable.fst Computable.fst) hs.to₂

private theorem boundScan_le (d : ℕ × ℕ × ℕ → Bool) (t : ℕ → ℕ → ℕ) (n k e : ℕ)
    (he : e < k) (hf : within d e n (t (counter d t e n) n) = false) :
    boundScan d t n k ≤ t (counter d t e n) n := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [boundScan]
    by_cases hek : e < k
    · have hi := ih hek
      split
      · exact hi
      · exact le_trans (min_le_left _ _) hi
    · have hke : k = e := by omega
      subst k
      simp [hf]

private theorem row_mono (t : ℕ → ℕ → ℕ) (hm : ∀ i n, t i n ≤ t (i + 1) n)
    (n : ℕ) : Monotone (fun i => t i n) :=
  monotone_nat_of_le_succ (fun i => hm i n)

private theorem le_boundScan (d : ℕ × ℕ × ℕ → Bool) (t : ℕ → ℕ → ℕ)
    (hm : ∀ i n, t i n ≤ t (i + 1) n) (i n k : ℕ) (hin : i ≤ n)
    (h : ∀ e < k, within d e n (t (counter d t e n) n) = false →
      i ≤ counter d t e n) : t i n ≤ boundScan d t n k := by
  induction k with
  | zero => exact row_mono t hm n hin
  | succ k ih =>
    have hi := ih (fun e he => h e (by omega))
    simp only [boundScan]
    split
    · exact hi
    · rename_i hw
      apply le_min hi
      exact row_mono t hm n (h k (by omega) (by simpa using hw))

private theorem bound_eventual (d : ℕ × ℕ × ℕ → Bool) (t : ℕ → ℕ → ℕ)
    (hm : ∀ i n, t i n ≤ t (i + 1) n) (i : ℕ) :
    ∀ᶠ n in Filter.atTop, t i n ≤ boundScan d t n (n + 1) := by
  classical
  let N : ℕ → ℕ := fun e => (counter_eventual d t e i).choose
  refine Filter.eventually_atTop.2 ⟨max i ((Finset.range i).sup N), ?_⟩
  intro n hn
  apply le_boundScan d t hm i n (n + 1) (by omega)
  intro e _ hf
  by_cases hei : e < i
  · apply (counter_eventual d t e i).choose_spec n _ hf
    exact le_trans (Finset.le_sup (f := N) (Finset.mem_range.mpr hei)) (by omega)
  · exact le_trans (by omega) (le_counter d t e n)

/-- **Blum's union theorem**: for every Blum measure and every uniformly
computable (`Computable₂ t`, i.e. computable as a function on pairs, not
merely pointwise per row) nondecreasing sequence of total bounds, the union
of the Blum
classes is itself a Blum class. Source: Blum, "A machine-independent theory
of the complexity of recursive functions", *Journal of the ACM* 14 (1967),
322–336, Theorem 3; McCreight–Meyer, "Classes of computable functions
defined by bounds on computation", *Proceedings of the ACM Symposium on
Theory of Computing* (1969), 79–88. Here `BlumClass` is the eventual class
(`Blum.lean`): the cost bound holds for all but finitely many inputs, as in
Blum's Definition 2. -/
public theorem blum_union :
  ∀ (Φ : Cslib.Decidability.BlumMeasure) (t : ℕ → ℕ → ℕ),
    Computable₂ t → (∀ i n, t i n ≤ t (i + 1) n) →
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ f : ℕ →. ℕ,
      (∃ i, Cslib.Decidability.BlumClass Φ (t i) f) ↔
        Cslib.Decidability.BlumClass Φ g f
    := by
  intro Φ t ht hm
  obtain ⟨D, hD, hDeq⟩ := ComputablePred.computable_iff.mp Φ.graph_decidable
  let d : ℕ × ℕ × ℕ → Bool := fun p => D (Nat.pair p.1 (Nat.pair p.2.1 p.2.2))
  have hd : Computable d :=
    hD.comp (Primrec₂.natPair.to_comp.comp Computable.fst
      (Primrec₂.natPair.to_comp.comp (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd)))
  have hd_spec : ∀ e n m, d (e, n, m) = true ↔
      Φ.cost (Denumerable.ofNat Nat.Partrec.Code e) n = Part.some m := by
    intro e n m
    simpa [d] using (Iff.of_eq (congrFun hDeq (Nat.pair e (Nat.pair n m)))).symm
  have hw_spec : ∀ e n b, within d e n b = true ↔
      ∃ m, m ≤ b ∧ Φ.cost (Denumerable.ofNat Nat.Partrec.Code e) n = Part.some m := by
    intro e n b
    simp only [within, costScan_iff, Nat.lt_succ_iff, hd_spec]
  let g : ℕ → ℕ := fun n => boundScan d t n (n + 1)
  refine ⟨g, (computable_boundScan d hd t ht).comp Computable.id Computable.succ, ?_⟩
  intro f
  constructor
  · rintro ⟨i, hi⟩
    exact Cslib.Decidability.BlumClass.mono (bound_eventual d t hm i) hi
  · intro hf
    obtain ⟨c, hc, N, hN⟩ := (Cslib.Decidability.blumClass_iff Φ g f).mp hf
    let e : ℕ := Encodable.encode c
    let M : ℕ := max N e
    have hw : ∀ n, M ≤ n → within d e n (t (counter d t e n) n) = true := by
      intro n hn
      by_cases h : within d e n (t (counter d t e n) n) = true
      · exact h
      · have hfalse : within d e n (t (counter d t e n) n) = false := by
          simpa using h
        obtain ⟨m, hm, hcost⟩ := hN n (le_trans (le_max_left _ _) hn)
        have hg : g n ≤ t (counter d t e n) n :=
          boundScan_le d t n (n + 1) e (by dsimp [M] at hn; omega) hfalse
        have htrue := (hw_spec e n (t (counter d t e n) n)).mpr
          ⟨m, le_trans hm hg, by simpa [e] using hcost⟩
        exact False.elim (h htrue)
    have hr : ∀ n, M ≤ n → counter d t e n = counter d t e M := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ n hn ih =>
        change (if within d e n (t (counter d t e n) n) then counter d t e n
          else counter d t e n + 1) = counter d t e M
        rw [ite_eq_left (hw n hn)]
        exact ih
    refine ⟨counter d t e M, (Cslib.Decidability.blumClass_iff Φ _ f).mpr
      ⟨c, hc, M, ?_⟩⟩
    intro n hn
    have hcost := (hw_spec e n (t (counter d t e n) n)).mp (hw n hn)
    simpa [e, hr n hn] using hcost

end Cslib.BlumUnionWanted

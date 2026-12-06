/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Monoid.Multiset
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A payload form of Chung's pebbling theorem for weighted directed cubes

In the directed cube with weights `k₁, …, kₙ` (vertices `{false, true}ⁿ`), a pebbling move along
coordinate `i` takes `kᵢ` pebbles from a vertex `v` with `vᵢ = false` and puts one pebble on the
vertex obtained by setting `vᵢ = true`. Chung's Theorem 3 says that `k₁ ⋯ kₙ` pebbles, placed
anywhere, can move one pebble to the top vertex `(true, …, true)`. That operational statement is
not formalised here.

What this module proves is a payload form of the theorem, the form Chung's Theorem 6 (the
Lemke–Kleitman theorem) uses. Each pebble carries a payload (a multiset), and a predicate `Good v b`
says which payloads may sit at `v`. `Adm ws Good` asks that any `kᵢ` payloads good at a vertex `v`
with `vᵢ = false` have a payload good at the vertex with `vᵢ = true` that is at most their sum.
`hasGoodPayloads_top_of_prod_le_size` then gives, for any `k₁ ⋯ kₙ` good payloads, a payload good
at the top vertex that is at most their total payload (`HasGoodPayloads`). It says nothing about
where the pebbles sit beyond the hypothesis `AllGood`, so it does not by itself describe a
sequence of moves; Chung's operational statement is the case of a `Good` that records which
starting pebbles can reach `v`, which is not carried out here.

The proof follows Bergwerf (Chapter 5), with payloads in place of pebbles. Besides the analogue of
`π ≤ p` (`PiG`), the induction carries that of `τ_{2,k} ≤ 2p` (`TauG`): a configuration `C` with
`|C| + s(C) ≥ 2p + 1 + m`, where `s(C)` is the number of occupied vertices, has a sub-configuration
with two good payloads at the target whose complement has `k`-reduced size
`|C'| - (k - 1)(s(C') - 1) ≥ m`, so that enough blocks of `k` payloads on single vertices remain to
be combined along a coordinate of weight `k`. Coordinates are added from the largest weight to the
smallest, which is why the weights are assumed sorted (`k₁ ≤ ⋯ ≤ kₙ`); this order is a hypothesis
of Bergwerf's Theorem 5.15, not of Chung's Theorem 3. Two details differ from the source: the
reduced size uses truncated subtraction, so that the empty configuration has reduced size `0`, and
in the second case of Lemma 5.14 the bound uses `s(C₀ + C₁) - 1 ≤ s(C₀) + (s(C₁) - 1)`.

## References

* F. R. K. Chung, *Pebbling in hypercubes*, SIAM J. Discrete Math. 2 (1989), 467–472.
* H. Bergwerf, *An Exploration of Graph Pebbling*, MSc thesis, Radboud University, 2023,
  arXiv:2303.04590, Chapter 5.
-/

@[expose] public section

namespace MetaMathlibExt.WeightedCubePebbling

open Finset

section Configurations

variable {V ι : Type*} [Fintype V]

/-- **Pebble configurations with payloads.** A configuration on a vertex type `V` assigns to each
vertex a multiset of payloads, one payload (a multiset over `ι`) per pebble on that vertex. -/
abbrev Cfg (V ι : Type*) := V → Multiset (Multiset ι)

/-- **Number of pebbles.** The total number of pebbles of a configuration, over all vertices. -/
def size (C : Cfg V ι) : ℕ := ∑ v, Multiset.card (C v)

/-- The number of occupied vertices of a configuration. -/
private def supp [DecidableEq ι] (C : Cfg V ι) : ℕ := ∑ v, if C v = 0 then 0 else 1

/-- **Total payload.** The sum of the payloads of all pebbles of a configuration. -/
def pay (C : Cfg V ι) : Multiset ι := ∑ v, (C v).sum

/-- The `k`-reduced size `|C| - (k - 1) (s(C) - 1)` of a configuration, with truncated
subtraction in `s(C) - 1`, so that the empty configuration has reduced size `0`. -/
private def rk [DecidableEq ι] (k : ℕ) (C : Cfg V ι) : ℤ :=
  (size C : ℤ) - ((k : ℤ) - 1) * ((supp C - 1 : ℕ) : ℤ)

/-- **Good configurations.** Every pebble of the configuration `C` satisfies `Good` at the vertex
it sits on. -/
def AllGood (Good : V → Multiset ι → Prop) (C : Cfg V ι) : Prop := ∀ v, ∀ b ∈ C v, Good v b

/-- **Good payloads at a target bounded by the total payload.** There are `n` payloads, each good
at the vertex `t`, whose sum is at most the total payload of `C`. This uses `C` only through its
total payload; it does not record any pebbling moves. -/
def HasGoodPayloads (Good : V → Multiset ι → Prop) (t : V) (n : ℕ) (C : Cfg V ι) : Prop :=
  ∃ R : Multiset (Multiset ι), Multiset.card R = n ∧ (∀ b ∈ R, Good t b) ∧ R.sum ≤ pay C

private lemma multiset_sum_mono {s t : Multiset (Multiset ι)} (h : t ≤ s) : t.sum ≤ s.sum := by
  obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [Multiset.sum_add]
  exact le_self_add

private lemma exists_le_card_eq' {α : Type*} (s : Multiset α) :
    ∀ n ≤ Multiset.card s, ∃ t ≤ s, Multiset.card t = n := by
  induction s using Multiset.induction_on with
  | empty => intro n hn; exact ⟨0, le_rfl, by rw [Multiset.card_zero] at hn ⊢; omega⟩
  | cons a s ih =>
    intro n hn
    rcases n with _ | n
    · exact ⟨0, Multiset.zero_le _, rfl⟩
    · rw [Multiset.card_cons] at hn
      obtain ⟨t, ht, hc⟩ := ih n (by omega)
      exact ⟨a ::ₘ t, Multiset.cons_le_cons a ht, by rw [Multiset.card_cons, hc]⟩

private lemma pay_mono {C D : Cfg V ι} (h : D ≤ C) : pay D ≤ pay C :=
  Finset.sum_le_sum fun v _ => multiset_sum_mono (h v)

private lemma pay_add (C D : Cfg V ι) : pay (C + D) = pay C + pay D := by
  simp only [pay, Pi.add_apply, Multiset.sum_add, Finset.sum_add_distrib]

private lemma size_add (C D : Cfg V ι) : size (C + D) = size C + size D := by
  simp only [size, Pi.add_apply, Multiset.card_add, Finset.sum_add_distrib]

private lemma size_sub_add [DecidableEq ι] {C D : Cfg V ι} (h : D ≤ C) :
    size (C - D) + size D = size C := by
  rw [← size_add]
  congr 1
  funext v
  exact tsub_add_cancel_of_le (h v)

private lemma supp_mono [DecidableEq ι] {C D : Cfg V ι} (h : D ≤ C) : supp D ≤ supp C := by
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases hD : D v = 0
  · simp [hD]
  · have hC : C v ≠ 0 := fun hC => hD (le_antisymm (hC ▸ h v) (Multiset.zero_le _))
    simp [hD, hC]

private lemma supp_le_size [DecidableEq ι] (C : Cfg V ι) : supp C ≤ size C := by
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases hC : C v = 0
  · simp [hC]
  · simp only [hC, ↓reduceIte]
    exact Multiset.card_pos.mpr hC

private lemma supp_le_card [DecidableEq ι] (C : Cfg V ι) : supp C ≤ Fintype.card V := by
  calc supp C ≤ ∑ _v : V, 1 := Finset.sum_le_sum fun v _ => by split_ifs <;> omega
    _ = Fintype.card V := by simp

private lemma rk_le_size [DecidableEq ι] {k : ℕ} (hk : 1 ≤ k) (C : Cfg V ι) : rk k C ≤ size C := by
  unfold rk
  have : (0 : ℤ) ≤ ((k : ℤ) - 1) * ((supp C - 1 : ℕ) : ℤ) :=
    mul_nonneg (by have : (1 : ℤ) ≤ k := (by exact_mod_cast hk); linarith) (by positivity)
  linarith

private lemma rk_anti [DecidableEq ι] {k l : ℕ} (hkl : k ≤ l) (C : Cfg V ι) : rk l C ≤ rk k C := by
  unfold rk
  have : ((k : ℤ) - 1) * ((supp C - 1 : ℕ) : ℤ) ≤ ((l : ℤ) - 1) * ((supp C - 1 : ℕ) : ℤ) :=
    mul_le_mul_of_nonneg_right (by have : (k : ℤ) ≤ l := (by exact_mod_cast hkl); linarith)
      (by positivity)
  linarith

/-- Removing a sub-configuration lowers the reduced size by at most its size. -/
private lemma rk_sub [DecidableEq ι] {k : ℕ} (hk : 1 ≤ k) {C D : Cfg V ι} (h : D ≤ C) :
    rk k C - size D ≤ rk k (C - D) := by
  unfold rk
  have hs := size_sub_add h
  have hsupp : supp (C - D) ≤ supp C := supp_mono (tsub_le_self)
  have h1 : ((supp (C - D) - 1 : ℕ) : ℤ) ≤ ((supp C - 1 : ℕ) : ℤ) := by
    exact_mod_cast Nat.sub_le_sub_right hsupp 1
  have h2 : ((k : ℤ) - 1) * ((supp (C - D) - 1 : ℕ) : ℤ) ≤
      ((k : ℤ) - 1) * ((supp C - 1 : ℕ) : ℤ) :=
    mul_le_mul_of_nonneg_left h1 (by have : (1 : ℤ) ≤ k := (by exact_mod_cast hk); linarith)
  have hs' : ((size (C - D) : ℕ) : ℤ) + size D = size C := by exact_mod_cast hs
  linarith

private lemma HasGoodPayloads.mono {Good : V → Multiset ι → Prop} {t : V} {n : ℕ} {C D : Cfg V ι}
    (h : HasGoodPayloads Good t n D) (hDC : D ≤ C) : HasGoodPayloads Good t n C := by
  obtain ⟨R, h1, h2, h3⟩ := h
  exact ⟨R, h1, h2, h3.trans (pay_mono hDC)⟩

private lemma HasGoodPayloads.add {Good : V → Multiset ι → Prop} {t : V} {n m : ℕ}
    {C D : Cfg V ι}
    (hC : HasGoodPayloads Good t n C) (hD : HasGoodPayloads Good t m D) :
    HasGoodPayloads Good t (n + m) (C + D) := by
  obtain ⟨R, h1, h2, h3⟩ := hC
  obtain ⟨S, h1', h2', h3'⟩ := hD
  refine ⟨R + S, by rw [Multiset.card_add, h1, h1'], fun b hb => ?_, ?_⟩
  · rcases Multiset.mem_add.mp hb with hb | hb
    · exact h2 b hb
    · exact h2' b hb
  · rw [Multiset.sum_add, pay_add]
    exact add_le_add h3 h3'

/-- A sub-configuration of any size up to the size of `C`. -/
private lemma exists_le_size_eq (C : Cfg V ι) {n : ℕ} (hn : n ≤ size C) :
    ∃ D ≤ C, size D = n := by
  classical
  suffices H : ∀ s : Finset V, ∀ n ≤ ∑ v ∈ s, Multiset.card (C v),
      ∃ D ≤ C, (∀ v ∉ s, D v = 0) ∧ ∑ v ∈ s, Multiset.card (D v) = n by
    obtain ⟨D, h1, -, h3⟩ := H Finset.univ n hn
    exact ⟨D, h1, h3⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro n hn
    exact ⟨0, fun v => Multiset.zero_le _, fun _ _ => rfl, by rw [Finset.sum_empty] at hn ⊢; omega⟩
  | insert a s ha ih =>
    intro n hn
    rw [Finset.sum_insert ha] at hn
    obtain ⟨D, hD, hout, hsum⟩ := ih (n - min n (Multiset.card (C a))) (by omega)
    obtain ⟨t, ht, htc⟩ := exists_le_card_eq' (C a) (min n (Multiset.card (C a))) (min_le_right _ _)
    refine ⟨Function.update D a t, fun v => ?_, fun v hv => ?_, ?_⟩
    · by_cases hv : v = a
      · subst hv; simpa using ht
      · simpa [hv] using hD v
    · have hva : v ≠ a := fun h => hv (h ▸ Finset.mem_insert_self _ _)
      simp [hva, hout v (fun h => hv (Finset.mem_insert_of_mem h))]
    · rw [Finset.sum_insert ha, Function.update_self, htc,
        Finset.sum_congr rfl fun v hv => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hv ha)],
        hsum]
      omega

/-- Lifting `e` groups of `k` pebbles, each group combined into one pebble. -/
private lemma lift_groups {P Q : Multiset ι → Prop} {k : ℕ}
    (hcomb : ∀ S : Multiset (Multiset ι), Multiset.card S = k → (∀ b ∈ S, P b) →
      ∃ b, Q b ∧ b ≤ S.sum) :
    ∀ (e : ℕ) (S : Multiset (Multiset ι)), Multiset.card S = k * e → (∀ b ∈ S, P b) →
      ∃ T : Multiset (Multiset ι), Multiset.card T = e ∧ (∀ b ∈ T, Q b) ∧ T.sum ≤ S.sum := by
  classical
  intro e
  induction e with
  | zero => intro S _ _; exact ⟨0, rfl, by simp, by simp⟩
  | succ e ih =>
    intro S hS hP
    obtain ⟨S1, hS1, hc1⟩ := exists_le_card_eq' S k (by rw [hS]; nlinarith)
    obtain ⟨b, hb, hbs⟩ := hcomb S1 hc1 fun x hx => hP x (Multiset.mem_of_le hS1 hx)
    obtain ⟨T, hT, hQ, hTs⟩ := ih (S - S1) (by rw [Multiset.card_sub hS1, hS, hc1]; ring_nf; omega)
      fun x hx => hP x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
    refine ⟨b ::ₘ T, by rw [Multiset.card_cons, hT], fun x hx => ?_, ?_⟩
    · rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact hb
      · exact hQ x hx
    · rw [Multiset.sum_cons]
      calc b + T.sum ≤ S1.sum + (S - S1).sum := add_le_add hbs hTs
        _ = S.sum := by rw [← Multiset.sum_add, add_tsub_cancel_of_le hS1]

/-- If the `k`-reduced size is at least `k n`, then `n` blocks of `k` pebbles, each on one
vertex, can be chosen. -/
private lemma le_sum_div_of_rk [DecidableEq ι] {k n : ℕ} (hk : 1 ≤ k) {C : Cfg V ι}
    (h : (k : ℤ) * n ≤ rk k C) :
    n ≤ ∑ v, Multiset.card (C v) / k := by
  have key : ∀ v, (Multiset.card (C v) : ℤ) - ((k : ℤ) - 1) * (if C v = 0 then 0 else 1 : ℕ) ≤
      (k : ℤ) * ((Multiset.card (C v) / k : ℕ) : ℤ) := by
    intro v
    by_cases hv : C v = 0
    · simp [hv]
    · simp only [hv, ↓reduceIte, Nat.cast_one, mul_one]
      have h1 := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_add_mod (Multiset.card (C v)) k)
      simp only [Nat.cast_add, Nat.cast_mul] at h1
      have h2 := Nat.mod_lt (Multiset.card (C v)) (by omega : k > 0)
      have h2' : ((Multiset.card (C v) % k : ℕ) : ℤ) + 1 ≤ k := by exact_mod_cast h2
      generalize ((Multiset.card (C v) / k : ℕ) : ℤ) = q at *
      generalize ((Multiset.card (C v) % k : ℕ) : ℤ) = r at *
      linarith
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => key v
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hsz : ∑ v, (Multiset.card (C v) : ℤ) = size C := by simp [size]
  have hsp : ∑ v, (((if C v = 0 then 0 else 1 : ℕ)) : ℤ) = supp C := by simp [supp]
  rw [hsz, hsp] at hsum
  unfold rk at h
  have h3 : ((supp C : ℤ)) - 1 ≤ ((supp C - 1 : ℕ) : ℤ) := by omega
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have h4 : ((k : ℤ) - 1) * ((supp C : ℤ) - 1) ≤ ((k : ℤ) - 1) * ((supp C - 1 : ℕ) : ℤ) :=
    mul_le_mul_of_nonneg_left h3 (by linarith)
  rw [← Nat.cast_sum] at hsum
  suffices hT : (n : ℤ) ≤ ((∑ v, Multiset.card (C v) / k : ℕ) : ℤ) by exact_mod_cast hT
  generalize ((∑ v, Multiset.card (C v) / k : ℕ) : ℤ) = T at hsum ⊢
  by_contra hcon
  rw [not_le] at hcon
  have h7 : (k : ℤ) * (T + 1) ≤ (k : ℤ) * n :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

omit [Fintype V] in
private lemma AllGood.mono {Good : V → Multiset ι → Prop} {C D : Cfg V ι} (h : AllGood Good C)
    (hD : D ≤ C) : AllGood Good D :=
  fun v b hb => h v b (Multiset.mem_of_le (hD v) hb)

private lemma exists_le_sum_eq (f : V → ℕ) {n : ℕ} (hn : n ≤ ∑ v, f v) :
    ∃ e : V → ℕ, e ≤ f ∧ ∑ v, e v = n := by
  classical
  suffices H : ∀ s : Finset V, ∀ n ≤ ∑ v ∈ s, f v,
      ∃ e : V → ℕ, e ≤ f ∧ (∀ v ∉ s, e v = 0) ∧ ∑ v ∈ s, e v = n by
    obtain ⟨e, h1, -, h3⟩ := H Finset.univ n hn
    exact ⟨e, h1, h3⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro n hn
    exact ⟨0, fun v => Nat.zero_le _, fun _ _ => rfl, by rw [Finset.sum_empty] at hn ⊢; omega⟩
  | insert a s ha ih =>
    intro n hn
    rw [Finset.sum_insert ha] at hn
    obtain ⟨e, he, hout, hsum⟩ := ih (n - min n (f a)) (by omega)
    refine ⟨Function.update e a (min n (f a)), fun v => ?_, fun v hv => ?_, ?_⟩
    · by_cases hv : v = a
      · subst hv; simp
      · simpa [hv] using he v
    · have hva : v ≠ a := fun h => hv (h ▸ Finset.mem_insert_self _ _)
      simp [hva, hout v (fun h => hv (Finset.mem_insert_of_mem h))]
    · rw [Finset.sum_insert ha, Function.update_self,
        Finset.sum_congr rfl fun v hv => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hv ha)],
        hsum]
      omega

/-- Lifting groups of `k` pebbles along a matching, given how to combine each group. -/
private lemma extract_lift [DecidableEq ι] {P Q : V → Multiset ι → Prop} {k : ℕ} (hk : 1 ≤ k)
    (hcomb : ∀ v (S : Multiset (Multiset ι)), Multiset.card S = k → (∀ b ∈ S, P v b) →
      ∃ b, Q v b ∧ b ≤ S.sum)
    {R : Cfg V ι} (hR : AllGood P R) {n m : ℕ} (h : (k : ℤ) * n + m ≤ rk k R) :
    ∃ E ≤ R, ∃ L : Cfg V ι, AllGood Q L ∧ size L = n ∧ pay L ≤ pay E ∧ (m : ℤ) ≤ rk k (R - E) := by
  have hn : n ≤ ∑ v, Multiset.card (R v) / k :=
    le_sum_div_of_rk hk (by have : (0 : ℤ) ≤ m := by positivity
                            linarith)
  obtain ⟨e, he, hesum⟩ := exists_le_sum_eq _ hn
  have hke : ∀ v, k * e v ≤ Multiset.card (R v) := fun v =>
    (Nat.mul_le_mul_left k (he v)).trans (Nat.mul_div_le _ _)
  choose E hE hEc using fun v => exists_le_card_eq' (R v) (k * e v) (hke v)
  choose T hTc hTg hTs using fun v =>
    lift_groups (hcomb v) (e v) (E v) (hEc v) fun b hb => hR v b (Multiset.mem_of_le (hE v) hb)
  refine ⟨E, hE, T, hTg, ?_, Finset.sum_le_sum fun v _ => hTs v, ?_⟩
  · simp only [size, hTc, hesum]
  · have hsE : size E = k * n := by
      simp only [size, hEc, ← Finset.mul_sum, hesum]
    have := rk_sub hk hE
    rw [hsE] at this
    push_cast at this
    linarith

end Configurations

section Product

variable {V ι : Type*} [Fintype V]

/-- The lower layer `{false} × V` of a configuration on `Bool × V`. -/
private def lo (C : Cfg (Bool × V) ι) : Cfg V ι := fun v => C (false, v)

/-- The upper layer `{true} × V` of a configuration on `Bool × V`. -/
private def hi (C : Cfg (Bool × V) ι) : Cfg V ι := fun v => C (true, v)

/-- The configuration on `Bool × V` with lower layer `D₀` and upper layer `D₁`. -/
private def glue (D₀ D₁ : Cfg V ι) : Cfg (Bool × V) ι := fun x => cond x.1 (D₁ x.2) (D₀ x.2)

private lemma sum_bool_prod {M : Type*} [AddCommMonoid M] (f : Bool × V → M) :
    ∑ x, f x = ∑ v, f (false, v) + ∑ v, f (true, v) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  exact add_comm _ _

omit [Fintype V] in
private lemma glue_lo_hi (C : Cfg (Bool × V) ι) : glue (lo C) (hi C) = C := by
  funext ⟨b, v⟩
  cases b <;> rfl

private lemma size_glue (D₀ D₁ : Cfg V ι) : size (glue D₀ D₁) = size D₀ + size D₁ := by
  unfold size; rw [sum_bool_prod]; rfl

private lemma supp_glue [DecidableEq ι] (D₀ D₁ : Cfg V ι) :
    supp (glue D₀ D₁) = supp D₀ + supp D₁ := by
  unfold supp; rw [sum_bool_prod]; rfl

private lemma pay_glue (D₀ D₁ : Cfg V ι) : pay (glue D₀ D₁) = pay D₀ + pay D₁ := by
  unfold pay; rw [sum_bool_prod]; rfl

omit [Fintype V] in
private lemma glue_le {D₀ D₁ : Cfg V ι} {C : Cfg (Bool × V) ι} (h₀ : D₀ ≤ lo C) (h₁ : D₁ ≤ hi C) :
    glue D₀ D₁ ≤ C := by
  rintro ⟨b, v⟩
  cases b
  · exact h₀ v
  · exact h₁ v

omit [Fintype V] in
private lemma sub_glue [DecidableEq ι] (C : Cfg (Bool × V) ι) (D₀ D₁ : Cfg V ι) :
    C - glue D₀ D₁ = glue (lo C - D₀) (hi C - D₁) := by
  funext ⟨b, v⟩
  cases b <;> rfl

private lemma rk_glue_zero [DecidableEq ι] (k : ℕ) (D : Cfg V ι) : rk k (glue D 0) = rk k D := by
  have h0 : size (0 : Cfg V ι) = 0 := by simp [size]
  have h1 : supp (0 : Cfg V ι) = 0 := by simp [supp]
  simp only [rk, size_glue, supp_glue, h0, h1, add_zero]

/-- Lower bound for the reduced size of a glued configuration. -/
private lemma rk_glue_ge [DecidableEq ι] {k : ℕ} (hk : 1 ≤ k) (D₀ D₁ : Cfg V ι) :
    (size D₀ : ℤ) - ((k : ℤ) - 1) * supp D₀ + rk k D₁ ≤ rk k (glue D₀ D₁) := by
  simp only [rk, size_glue, supp_glue]
  have h : ((supp D₀ + supp D₁ - 1 : ℕ) : ℤ) ≤ (supp D₀ : ℤ) + ((supp D₁ - 1 : ℕ) : ℤ) := by
    omega
  have hk' : (0 : ℤ) ≤ (k : ℤ) - 1 := by have : (1 : ℤ) ≤ k := (by exact_mod_cast hk); linarith
  have := mul_le_mul_of_nonneg_left h hk'
  push_cast
  nlinarith

end Product

section Steps

variable {V ι : Type*} [Fintype V]

/-- Payload analogue of `π ≤ p`: `p` good pebbles give one payload good at `t`. -/
private def PiG (Good : V → Multiset ι → Prop) (t : V) (p : ℕ) : Prop :=
  ∀ C : Cfg V ι, AllGood Good C → p ≤ size C → HasGoodPayloads Good t 1 C

/-- Payload analogue of Bergwerf's `τ_{2,l} ≤ 2p`: a configuration with
`|C| + s(C) ≥ 2p + 1 + m` has a sub-configuration with two payloads good at `t` whose complement
has `l`-reduced size at least `m`. -/
private def TauG [DecidableEq ι] (Good : V → Multiset ι → Prop) (t : V) (p l : ℕ) : Prop :=
  ∀ (C : Cfg V ι) (m : ℕ), AllGood Good C → 2 * p + 1 + m ≤ size C + supp C →
    ∃ D ≤ C, HasGoodPayloads Good t 2 D ∧ (m : ℤ) ≤ rk l (C - D)

/-- Payload analogue of Bergwerf's Lemma 5.11: `n ≥ 2` good payloads from
`np + 1 + m ≤ |C| + s(C)`. -/
private lemma nfold [DecidableEq ι] {Good : V → Multiset ι → Prop} {t : V} {p l : ℕ} (hl : 1 ≤ l)
    (hpi : PiG Good t p) (htau : TauG Good t p l) :
    ∀ n, 2 ≤ n → ∀ (C : Cfg V ι) (m : ℕ), AllGood Good C → n * p + 1 + m ≤ size C + supp C →
      ∃ D ≤ C, HasGoodPayloads Good t n D ∧ (m : ℤ) ≤ rk l (C - D) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact htau
  | succ n hn ih =>
    intro C m hC hsz
    obtain ⟨D, hDC, hD, hrk⟩ := ih C (m + p) hC (by rw [Nat.succ_mul] at hsz; omega)
    have hsE : p ≤ size (C - D) := by
      have := rk_le_size hl (C - D)
      have : ((m + p : ℕ) : ℤ) ≤ size (C - D) := hrk.trans this
      omega
    obtain ⟨F, hF, hFs⟩ := exists_le_size_eq (C - D) hsE
    have hFsolv := hpi F ((hC.mono tsub_le_self).mono hF) hFs.ge
    refine ⟨D + F, fun v => ?_, hD.add hFsolv, ?_⟩
    · exact (le_tsub_iff_left (hDC v)).mp (hF v)
    · have h1 : C - (D + F) = C - D - F := by rw [tsub_add_eq_tsub_tsub]
      rw [h1]
      have := rk_sub hl hF
      rw [hFs] at this
      push_cast at hrk
      linarith

variable {Good : Bool × V → Multiset ι → Prop} {t : V} {p k : ℕ}

/-- Payload analogue of Bergwerf's Lemma 5.13 for `↓(k) □ G` and the bound `k p`. -/
private lemma pi_step [DecidableEq ι] (hk : 2 ≤ k)
    (hlift : ∀ v (S : Multiset (Multiset ι)), Multiset.card S = k →
      (∀ b ∈ S, Good (false, v) b) → ∃ b, Good (true, v) b ∧ b ≤ S.sum)
    (h0pi : PiG (fun v b => Good (false, v) b) t p)
    (h0tau : TauG (fun v b => Good (false, v) b) t p k)
    (h1pi : PiG (fun v b => Good (true, v) b) t p) :
    PiG Good (true, t) (k * p) := by
  intro C hC hsz
  rw [← glue_lo_hi C, size_glue] at hsz
  have hC0 : AllGood (fun v b => Good (false, v) b) (lo C) := fun v b hb => hC _ b hb
  have hC1 : AllGood (fun v b => Good (true, v) b) (hi C) := fun v b hb => hC _ b hb
  have hpayC : pay (lo C) + pay (hi C) = pay C := by rw [← pay_glue, glue_lo_hi]
  by_cases hcase : supp (lo C) ≤ size (hi C)
  · by_cases hhi : p ≤ size (hi C)
    · obtain ⟨R, hRc, hRg, hRs⟩ := h1pi (hi C) hC1 hhi
      exact ⟨R, hRc, hRg, hRs.trans (hpayC ▸ le_add_self)⟩
    rw [not_le] at hhi
    -- lift blocks from the lower layer
    have hrk : (k : ℤ) * (p - size (hi C) : ℕ) + (0 : ℕ) ≤ rk k (lo C) := by
      simp only [rk, Nat.cast_zero, add_zero]
      rcases Nat.eq_zero_or_pos (size (hi C)) with h0 | hpos
      · have hs0 : supp (lo C) = 0 := by omega
        rw [h0, hs0]
        push_cast
        have : (k : ℤ) * p ≤ size (lo C) := by exact_mod_cast (by omega : k * p ≤ size (lo C))
        have : (k : ℤ) * ((p - 0 : ℕ) : ℤ) = k * p := by simp
        linarith
      · have h1 : supp (lo C) - 1 ≤ size (hi C) - 1 := Nat.sub_le_sub_right hcase 1
        have h1' : ((supp (lo C) - 1 : ℕ) : ℤ) ≤ (size (hi C) : ℤ) - 1 := by omega
        have hk' : (0 : ℤ) ≤ (k : ℤ) - 1 := by
          have : (2 : ℤ) ≤ k := (by exact_mod_cast hk)
          linarith
        have h2 := mul_le_mul_of_nonneg_left h1' hk'
        have hsz' : (k : ℤ) * p ≤ size (lo C) + size (hi C) := by exact_mod_cast hsz
        rw [Nat.cast_sub hhi.le]
        nlinarith
    obtain ⟨E, hE, L, hL, hLs, hLp, -⟩ := extract_lift (by omega) hlift hC0 hrk
    obtain ⟨R, hRc, hRg, hRs⟩ := h1pi (hi C + L) (fun v b hb => by
      rcases Multiset.mem_add.mp hb with hb | hb
      · exact hC1 v b hb
      · exact hL v b hb) (by rw [size_add, hLs]; omega)
    refine ⟨R, hRc, hRg, ?_⟩
    calc R.sum ≤ pay (hi C + L) := hRs
      _ = pay (hi C) + pay L := pay_add _ _
      _ ≤ pay (lo C) + pay (hi C) := by
        rw [add_comm (pay (lo C))]
        exact add_le_add le_rfl (hLp.trans (pay_mono hE))
      _ = pay C := hpayC
  · -- bring `k` pebbles to the lower copy of `t`
    rw [not_le] at hcase
    obtain ⟨D, hD, ⟨R, hRc, hRg, hRs⟩, -⟩ :=
      nfold (by omega) h0pi h0tau k hk (lo C) 0 hC0 (by omega)
    obtain ⟨b, hb, hbs⟩ := hlift t R hRc hRg
    refine ⟨{b}, rfl, by simpa using hb, ?_⟩
    rw [Multiset.sum_singleton]
    calc b ≤ R.sum := hbs
      _ ≤ pay D := hRs
      _ ≤ pay (lo C) := pay_mono hD
      _ ≤ pay C := hpayC ▸ le_self_add

/-- Payload analogue of Bergwerf's Lemma 5.14 for `↓(k) □ G` and the bound `2 k p`. -/
private lemma tau_step [DecidableEq ι] (hk : 2 ≤ k)
    (hlift : ∀ v (S : Multiset (Multiset ι)), Multiset.card S = k →
      (∀ b ∈ S, Good (false, v) b) → ∃ b, Good (true, v) b ∧ b ≤ S.sum)
    (h0pi : PiG (fun v b => Good (false, v) b) t p)
    (h0tau : TauG (fun v b => Good (false, v) b) t p k)
    (h1pi : PiG (fun v b => Good (true, v) b) t p)
    (h1tau : TauG (fun v b => Good (true, v) b) t p k)
    (hVp : Fintype.card V ≤ p) :
    TauG Good (true, t) (k * p) k := by
  intro C m hC hsz
  rw [← glue_lo_hi C, size_glue, supp_glue] at hsz
  have hC0 : AllGood (fun v b => Good (false, v) b) (lo C) := fun v b hb => hC _ b hb
  have hC1 : AllGood (fun v b => Good (true, v) b) (hi C) := fun v b hb => hC _ b hb
  have hs1 := supp_le_size (hi C)
  have hs0 : supp (lo C) ≤ p := (supp_le_card _).trans hVp
  have h2p : 2 * p ≤ k * p := Nat.mul_le_mul_right p hk
  by_cases hcase : size (hi C) + supp (hi C) ≤ 2 * p
  · -- the lower layer sends `k` pebbles to `(false, t)` and lifts blocks to the upper layer
    obtain ⟨D₀, hD₀, ⟨R₀, hR₀c, hR₀g, hR₀s⟩, hrk₀⟩ :=
      nfold (by omega) h0pi h0tau k hk (lo C) (k * p - size (hi C) - supp (hi C) + m) hC0
        (by omega)
    have hdiv := Nat.mul_div_le (k * p - size (hi C) - supp (hi C)) k
    obtain ⟨E, hE, L, hL, hLs, hLp, hrkE⟩ :=
      extract_lift (n := (k * p - size (hi C) - supp (hi C)) / k) (m := m) (by omega) hlift
        (hC0.mono tsub_le_self) (by push_cast at hrk₀ ⊢; nlinarith)
    have hp1 : p ≤ size (hi C) + (k * p - size (hi C) - supp (hi C)) / k := by
      rcases le_or_gt p (size (hi C)) with h | h
      · omega
      · have hmul : (p - size (hi C)) * k ≤ k * p - size (hi C) - supp (hi C) := by
          have e1 : (p - size (hi C)) * k = k * p - k * size (hi C) := by
            rw [Nat.sub_mul, mul_comm p, mul_comm (size (hi C))]
          have e2 : 2 * size (hi C) ≤ k * size (hi C) := Nat.mul_le_mul_right _ hk
          have e3 : k * size (hi C) ≤ k * p := Nat.mul_le_mul_left _ h.le
          rw [e1]
          generalize k * p = A at *
          generalize k * size (hi C) = B at *
          omega
        have := (Nat.le_div_iff_mul_le (by omega)).mpr hmul
        omega
    obtain ⟨R₁, hR₁c, hR₁g, hR₁s⟩ := h1pi (hi C + L) (fun v b hb => by
      rcases Multiset.mem_add.mp hb with hb | hb
      · exact hC1 v b hb
      · exact hL v b hb) (by rw [size_add, hLs]; exact hp1)
    obtain ⟨b, hb, hbs⟩ := hlift t R₀ hR₀c hR₀g
    have hD₀E : D₀ + E ≤ lo C := fun v => (le_tsub_iff_left (hD₀ v)).mp (hE v)
    refine ⟨glue (D₀ + E) (hi C), glue_le hD₀E le_rfl, ⟨b ::ₘ R₁, ?_, ?_, ?_⟩, ?_⟩
    · rw [Multiset.card_cons, hR₁c]
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact hb
      · exact hR₁g x hx
    · rw [Multiset.sum_cons, pay_glue, pay_add]
      calc b + R₁.sum ≤ pay D₀ + (pay (hi C) + pay L) :=
            add_le_add (hbs.trans hR₀s) (hR₁s.trans (pay_add _ _).le)
        _ ≤ pay D₀ + (pay (hi C) + pay E) := add_le_add le_rfl (add_le_add le_rfl hLp)
        _ = pay D₀ + pay E + pay (hi C) := by abel
    · rw [sub_glue, tsub_self, tsub_add_eq_tsub_tsub, rk_glue_zero]
      exact hrkE
  · -- the upper layer alone sends two pebbles to `(true, t)`
    rw [not_le] at hcase
    obtain ⟨D₁, hD₁, ⟨R, hRc, hRg, hRs⟩, hrk₁⟩ :=
      h1tau (hi C) (size (hi C) + supp (hi C) - 2 * p - 1) hC1 (by omega)
    refine ⟨glue 0 D₁, glue_le (fun v => Multiset.zero_le _) hD₁, ⟨R, hRc, hRg, ?_⟩, ?_⟩
    · have h0 : pay (0 : Cfg V ι) = 0 := by simp [pay]
      rw [pay_glue, h0, zero_add]
      exact hRs
    · rw [sub_glue, tsub_zero]
      have hge := rk_glue_ge (by omega : 1 ≤ k) (lo C) (hi C - D₁)
      have hks : k * supp (lo C) ≤ k * p := Nat.mul_le_mul_left _ hs0
      have hsz' : (2 * (k * p) + 1 + m : ℤ) ≤
          size (lo C) + size (hi C) + (supp (lo C) + supp (hi C)) := by exact_mod_cast hsz
      have hks' : (k : ℤ) * supp (lo C) ≤ k * p := by exact_mod_cast hks
      have h2p' : (2 : ℤ) * p ≤ k * p := by exact_mod_cast h2p
      have hcast : ((size (hi C) + supp (hi C) - 2 * p - 1 : ℕ) : ℤ) =
          (size (hi C) : ℤ) + supp (hi C) - 2 * p - 1 := by omega
      rw [hcast] at hrk₁
      nlinarith

end Steps

section Cube

variable {ι : Type*}

/-- **Vertices of a directed weighted cube.** For a list of edge weights `[k₁, …, kₙ]`, the
vertices are the tuples `(x₁, …, xₙ)` with each `xᵢ ∈ {false, true}`, the coordinate of weight
`kᵢ` being the `i`-th one. -/
def Vertex : List ℕ → Type
  | [] => Unit
  | _ :: ws => Bool × Vertex ws

/-- The directed weighted cube has finitely many vertices. -/
instance instFintypeVertex : (ws : List ℕ) → Fintype (Vertex ws)
  | [] => inferInstanceAs (Fintype Unit)
  | _ :: ws => letI := instFintypeVertex ws; inferInstanceAs (Fintype (Bool × Vertex ws))

private instance : Unique (Vertex []) := inferInstanceAs (Unique Unit)

/-- **Target vertex of a directed weighted cube.** The vertex `(true, …, true)`. -/
def top : (ws : List ℕ) → Vertex ws
  | [] => ()
  | _ :: ws => (true, top ws)

/-- **Admissible predicates on a directed weighted cube.** A predicate `Good v b` says that a
payload `b` may sit at the vertex `v`. It is admissible for the weights `[k₁, …, kₙ]` if, for every
coordinate `i` and every vertex `v` with `vᵢ = false`, any `kᵢ` payloads good at `v` have a payload
good at the vertex obtained by setting `vᵢ = true` that is at most the sum of the `kᵢ` payloads. -/
def Adm : (ws : List ℕ) → (Vertex ws → Multiset ι → Prop) → Prop
  | [], _ => True
  | k :: ws, Good =>
    (∀ (v : Vertex ws) (S : Multiset (Multiset ι)), Multiset.card S = k →
        (∀ b ∈ S, Good (false, v) b) → ∃ b, Good (true, v) b ∧ b ≤ S.sum) ∧
      Adm ws (fun v b => Good (false, v) b) ∧ Adm ws (fun v b => Good (true, v) b)

private lemma card_vertex_le : ∀ ws : List ℕ, (∀ w ∈ ws, 2 ≤ w) →
    Fintype.card (Vertex ws) ≤ ws.prod
  | [], _ => by
    change Fintype.card Unit ≤ 1
    simp
  | k :: ws, h => by
    change Fintype.card (Bool × Vertex ws) ≤ (k :: ws).prod
    rw [Fintype.card_prod, Fintype.card_bool, List.prod_cons]
    exact Nat.mul_le_mul (h k List.mem_cons_self)
      (card_vertex_le ws fun w hw => h w (List.mem_cons_of_mem k hw))

private theorem pi_tau [DecidableEq ι] : ∀ (ws : List ℕ), ws.Pairwise (· ≤ ·) → (∀ w ∈ ws, 2 ≤ w) →
    ∀ (Good : Vertex ws → Multiset ι → Prop), Adm ws Good →
      PiG Good (top ws) ws.prod ∧
        ∀ l, 1 ≤ l → (∀ w ∈ ws, l ≤ w) → TauG Good (top ws) ws.prod l
  | [], _, _, Good, _ => by
    have hsum : ∀ {M : Type _} [AddCommMonoid M] (f : Vertex [] → M), ∑ v, f v = f () :=
      fun f => Fintype.sum_unique f
    refine ⟨fun C hC hsz => ?_, fun l hl _ C m hC hsz => ?_⟩
    · have hsz' : 1 ≤ Multiset.card (C ()) := by
        unfold size at hsz
        rw [hsum] at hsz
        exact hsz
      obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.mp hsz'
      refine ⟨{b}, rfl, fun x hx => ?_, ?_⟩
      · rw [Multiset.mem_singleton] at hx
        subst hx
        exact hC () x hb
      · rw [Multiset.sum_singleton, pay, Fintype.sum_unique]
        calc b = ({b} : Multiset (Multiset ι)).sum := (Multiset.sum_singleton b).symm
          _ ≤ (C ()).sum := multiset_sum_mono (Multiset.singleton_le.mpr hb)
    · have hs1 : supp C ≤ 1 := (supp_le_card C).trans (by simp)
      obtain ⟨D, hD, hDs⟩ := exists_le_size_eq C (n := 2) (by simp at hsz; omega)
      refine ⟨D, hD, ⟨D (), ?_, fun b hb => hC () b (Multiset.mem_of_le (hD ()) hb), ?_⟩, ?_⟩
      · unfold size at hDs
        rw [hsum] at hDs
        exact hDs
      · rw [pay, Fintype.sum_unique]
        rfl
      · have hsC : supp (C - D) ≤ 1 := (supp_le_card _).trans (by simp)
        have hsub := size_sub_add hD
        simp only [rk, show supp (C - D) - 1 = 0 by omega, Nat.cast_zero, mul_zero, sub_zero]
        simp at hsz
        omega
  | k :: ws, hs, h2, Good, hadm => by
    rw [List.pairwise_cons] at hs
    have h2' : ∀ w ∈ ws, 2 ≤ w := fun w hw => h2 w (List.mem_cons_of_mem k hw)
    have hk : 2 ≤ k := h2 k List.mem_cons_self
    obtain ⟨h0pi, h0tau⟩ := pi_tau ws hs.2 h2' _ hadm.2.1
    obtain ⟨h1pi, h1tau⟩ := pi_tau ws hs.2 h2' _ hadm.2.2
    have hVp := card_vertex_le ws h2'
    have htau : TauG Good (top (k :: ws)) (k :: ws).prod k := by
      rw [List.prod_cons]
      exact tau_step hk hadm.1 h0pi (h0tau k (by omega) hs.1) h1pi (h1tau k (by omega) hs.1) hVp
    refine ⟨?_, fun l hl hlw => ?_⟩
    · rw [List.prod_cons]
      exact pi_step hk hadm.1 h0pi (h0tau k (by omega) hs.1) h1pi
    · intro C m hC hsz
      obtain ⟨D, hD, hsol, hrk⟩ := htau C m hC hsz
      exact ⟨D, hD, hsol, hrk.trans (rk_anti (hlw k List.mem_cons_self) _)⟩

/-- **Payload form of Chung's theorem for directed weighted cubes.** Let `k₁ ≤ k₂ ≤ ⋯ ≤ kₙ` be
integers with every `kᵢ ≥ 2`, and let `Good` be admissible on the directed cube with these
weights: any `kᵢ` payloads good at a vertex `v` with `vᵢ = false` have a payload good at the
vertex where `vᵢ` is set to `true` that is at most their sum. Then for every configuration of at
least `k₁ k₂ ⋯ kₙ` pebbles whose payloads are good at their vertices, some payload good at the top
vertex `(true, …, true)` is at most the total payload of the configuration.

This is not the operational statement that pebbling moves reach the top vertex, which is not
formalised here. The order `k₁ ≤ ⋯ ≤ kₙ` is an assumption of this version, taken from Bergwerf's
Theorem 5.15; Chung's Theorem 3 has no such assumption.

Source: F. R. K. Chung, *Pebbling in hypercubes*, SIAM J. Discrete Math. 2 (1989), 467–472,
Theorems 3 and 6 (Theorem 3 is stated there with a sketch of proof); the proof follows
H. Bergwerf, *An Exploration of Graph Pebbling*, MSc thesis, Radboud University (2023),
arXiv:2303.04590, Theorem 5.15. -/
theorem hasGoodPayloads_top_of_prod_le_size {ws : List ℕ} (hs : ws.Pairwise (· ≤ ·))
    (h2 : ∀ w ∈ ws, 2 ≤ w) {Good : Vertex ws → Multiset ι → Prop} (hadm : Adm ws Good)
    {C : Cfg (Vertex ws) ι} (hC : AllGood Good C) (hsize : ws.prod ≤ size C) :
    HasGoodPayloads Good (top ws) 1 C := by
  classical
  exact (pi_tau ws hs h2 Good hadm).1 C hC hsize

end Cube

end MetaMathlibExt.WeightedCubePebbling

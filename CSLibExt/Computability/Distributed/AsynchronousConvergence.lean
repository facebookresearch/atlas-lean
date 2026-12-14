/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Distributed.TotallyAsynchronousIteration
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The asynchronous convergence theorem

In the totally asynchronous iteration model, suppose that sets $X^0, X^1, \dots$ of vectors satisfy
Bertsekas's Assumption B, and that every node's buffers start in $X^0$. If every buffer has only
finitely many updates in every bounded time interval, every coordinate at every node converges to
the fixed point $x^*$ that Assumption B singles out.

## Main results

* `asynchronous_convergence`: the convergence theorem, for histories whose buffers have finitely
  many updates in every bounded time interval.

## Implementation notes

* The proof follows Bertsekas's, with one change of order. It shows that for every $k$ there is a
  time after which every buffer content lies in $X^k$. For $k = 0$ this follows the updates one at
  a time, using Assumption B (b) and (c); finitely many updates in every bounded interval let it
  follow them in order. The step from $k$ to $k + 1$ uses Assumption B (d) only: after a
  computation of every node and then a transmission from every node to every other, the block of
  each node is computed from a buffer content of that node in $X^k$.
* The model allows updates of a buffer to accumulate from the left at a time, and the model then
  constrains nothing at that time; without the hypothesis on update times the theorem fails
  (`CSLibExtTest.Computability.Distributed.AsynchronousConvergenceTests`).

## References

* [D. P. Bertsekas, *Distributed asynchronous computation of fixed points*
  (§3, Assumption B and the Proposition)][bertsekas1983distributed]
-/

public section

namespace Cslib.Distributed.TotallyAsynchronousIteration

open Filter Topology

variable {I : Type*} {n : ℕ} {owner : I → Fin n} {X : Set (I → EReal)} {f : X → X}
  {σ : Schedule n} {τ : TransmissionIntervals n} {x : BufferHistory I n}

/-- Every update time is positive. -/
private theorem pos_of_mem_updateTimes (hS : IsSchedule n σ)
    (hT : TransmissionsUninterrupted n σ τ) {j m : Fin n} {u : ℝ}
    (hu : u ∈ UpdateTimes n σ τ j m) : 0 < u := by
  rcases hu with ⟨rfl, a, ha⟩ | ⟨_, a, ha⟩
  · have h := hS.1 j _ ha
    exact lt_of_le_of_lt h.1 h.2
  · obtain ⟨_, hab, s, w, hs, hsa, _⟩ := hT m j a u ha
    have h := hS.1 m _ hs
    linarith [h.1]

/-- The last update of a buffer up to time `t`, after a given one. -/
private theorem exists_last_update (hfin : ∀ j m T, (UpdateTimes n σ τ j m ∩ Set.Iic T).Finite)
    {j m : Fin n} {u₀ t : ℝ} (hu₀ : u₀ ∈ UpdateTimes n σ τ j m) (ht : u₀ ≤ t) :
    ∃ u ∈ UpdateTimes n σ τ j m, u₀ ≤ u ∧ u ≤ t ∧
      Disjoint (Set.Ioc u t) (UpdateTimes n σ τ j m) := by
  have hfinS : (UpdateTimes n σ τ j m ∩ Set.Icc u₀ t).Finite :=
    (hfin j m t).subset fun w hw => ⟨hw.1, hw.2.2⟩
  obtain ⟨u, ⟨hu, hu₀u, hut⟩, hmax⟩ :=
    Set.exists_max_image _ id hfinS ⟨u₀, hu₀, le_rfl, ht⟩
  refine ⟨u, hu, hu₀u, hut, Set.disjoint_left.mpr fun w hw hwU => ?_⟩
  have := hmax w ⟨hwU, hu₀u.trans hw.1.le, hw.2⟩
  exact absurd hw.1 (not_lt.mpr this)

/-- The last update of a buffer strictly before a positive time `u`, or `0` when there is none. -/
private theorem exists_last_update_before
    (hfin : ∀ j m T, (UpdateTimes n σ τ j m ∩ Set.Iic T).Finite) (j m : Fin n) {u : ℝ}
    (hu : 0 < u) : ∃ s, 0 ≤ s ∧ s < u ∧ Disjoint (Set.Ioo s u) (UpdateTimes n σ τ j m) := by
  by_cases hne : (UpdateTimes n σ τ j m ∩ Set.Ioo 0 u).Nonempty
  · have hfinS : (UpdateTimes n σ τ j m ∩ Set.Ioo 0 u).Finite :=
      (hfin j m u).subset fun w hw => ⟨hw.1, hw.2.2.le⟩
    obtain ⟨s, ⟨_, hs0, hsu⟩, hmax⟩ := Set.exists_max_image _ id hfinS hne
    refine ⟨s, hs0.le, hsu, Set.disjoint_left.mpr fun w hw hwU => ?_⟩
    have := hmax w ⟨hwU, hs0.trans hw.1, hw.2⟩
    exact absurd hw.1 (not_lt.mpr this)
  · refine ⟨0, le_rfl, hu, Set.disjoint_left.mpr fun w hw hwU => hne ⟨w, hwU, hw⟩⟩

/-- After a computation of node `j` that ends by time `t`, node `j`'s own block at `t` is `f`
applied to its view at the start of a computation that starts no earlier. -/
private theorem exists_own_block (hS : IsSchedule n σ) (hT : TransmissionsUninterrupted n σ τ)
    (hC : ComputationRule I n owner X f σ x) (hB : BuffersConstant I n owner σ τ x)
    (hfin : ∀ j m T, (UpdateTimes n σ τ j m ∩ Set.Iic T).Finite) {j : Fin n} {a₀ b₀ t : ℝ}
    (hcomp : (Activity.compute, a₀, b₀) ∈ σ j) (ht : b₀ ≤ t) :
    ∃ a, a₀ ≤ a ∧ ∃ hx : x a j ∈ X, ∀ i, owner i = j → x t j i = (f ⟨x a j, hx⟩).val i := by
  have hb₀ : b₀ ∈ UpdateTimes n σ τ j j := Or.inl ⟨rfl, a₀, hcomp⟩
  obtain ⟨b, hb, hb₀b, hbt, hdisj⟩ := exists_last_update hfin hb₀ ht
  rcases hb with ⟨-, a, hcomp'⟩ | ⟨hjj, -⟩
  swap
  · exact absurd rfl hjj
  have ha₀b₀ := (hS.1 j _ hcomp).2
  have ha₀a : a₀ ≤ a := by
    refine le_of_not_gt fun hlt => ?_
    have hne : ((Activity.compute, a, b) : Activity × ℝ × ℝ) ≠ (Activity.compute, a₀, b₀) := by
      intro h
      simp only [Prod.mk.injEq] at h
      exact absurd h.2.1 hlt.ne
    have hd := hS.2.1 j hcomp' hcomp hne
    exact Set.disjoint_left.mp hd ⟨hlt.le, ha₀b₀.trans_le hb₀b⟩ ⟨le_rfl, ha₀b₀⟩
  obtain ⟨hx, hval⟩ := hC j a b hcomp'
  refine ⟨a, ha₀a, hx, fun i hi => ?_⟩
  rw [hB j j b t (pos_of_mem_updateTimes hS hT (Or.inl ⟨rfl, a, hcomp'⟩)).le hbt hdisj i hi]
  exact hval i hi

/-- After a computation of node `m` and then a transmission from `m` to `j`, ending by time `t`,
the block of `m` at node `j` at time `t` is `f` applied to a view of `m` at the start of a
computation that starts no earlier than the first one. -/
private theorem exists_received_block (hS : IsSchedule n σ)
    (hT : TransmissionsUninterrupted n σ τ) (hC : ComputationRule I n owner X f σ x)
    (hR : TransmissionRule I n owner τ x) (hB : BuffersConstant I n owner σ τ x)
    (hfin : ∀ j m T, (UpdateTimes n σ τ j m ∩ Set.Iic T).Finite) {j m : Fin n}
    {aₘ bₘ a₀ b₀ t : ℝ} (hcomp : (Activity.compute, aₘ, bₘ) ∈ σ m) (htr : (a₀, b₀) ∈ τ m j)
    (hbₘ : bₘ ≤ a₀) (ht : b₀ ≤ t) :
    ∃ a, aₘ ≤ a ∧ ∃ hx : x a m ∈ X, ∀ i, owner i = m → x t j i = (f ⟨x a m, hx⟩).val i := by
  obtain ⟨hmj, ha₀b₀, -⟩ := hT m j a₀ b₀ htr
  have hb₀ : b₀ ∈ UpdateTimes n σ τ j m := Or.inr ⟨Ne.symm hmj, a₀, htr⟩
  obtain ⟨b, hb, hb₀b, hbt, hdisj⟩ := exists_last_update hfin hb₀ ht
  rcases hb with ⟨hjm, -⟩ | ⟨-, a', htr'⟩
  · exact absurd hjm.symm hmj
  obtain ⟨-, ha'b, s, w, hs, hsa', hbw⟩ := hT m j a' b htr'
  have hs0 := (hS.1 m _ hs).1
  -- The block of `m` that the last transmission carries.
  have hcarry : ∃ a, aₘ ≤ a ∧ ∃ hx : x a m ∈ X,
      ∀ i, owner i = m → x a' m i = (f ⟨x a m, hx⟩).val i := by
    rcases le_or_gt a₀ a' with h | h
    · exact exists_own_block hS hT hC hB hfin hcomp (hbₘ.trans h)
    · obtain ⟨a, ha, hx, hval⟩ := exists_own_block hS hT hC hB hfin hcomp hbₘ
      refine ⟨a, ha, hx, fun i hi => ?_⟩
      have hdisj' : Disjoint (Set.Ioc a' a₀) (UpdateTimes n σ τ m m) := by
        refine Set.disjoint_left.mpr fun d hd hdU => ?_
        rcases hdU with ⟨-, c, hcd⟩ | ⟨hmm, -⟩
        swap
        · exact hmm rfl
        have hcd' := (hS.1 m _ hcd).2
        have hne : ((Activity.compute, c, d) : Activity × ℝ × ℝ) ≠ (Activity.transmit, s, w) := by
          intro h
          simp only [Prod.mk.injEq, reduceCtorEq, false_and] at h
        have hdisj2 := hS.2.1 m hcd hs hne
        have h1 : max c s ∈ Set.Ico c d := ⟨le_max_left _ _, max_lt hcd' (hsa'.trans_lt hd.1)⟩
        have h2 : max c s ∈ Set.Ico s w := ⟨le_max_right _ _, by linarith [h1.2, hd.2]⟩
        exact Set.disjoint_left.mp hdisj2 h1 h2
      rw [← hB m m a' a₀ (hs0.trans hsa') h.le hdisj' i hi]
      exact hval i hi
  obtain ⟨a, ha, hx, hval⟩ := hcarry
  refine ⟨a, ha, hx, fun i hi => ?_⟩
  rw [hB j m b t (pos_of_mem_updateTimes hS hT (Or.inr ⟨Ne.symm hmj, a', htr'⟩)).le hbt hdisj i
    hi, hR m j a' b htr' i hi]
  exact hval i hi

/-- From every time on, there is a later time by which every node has completed a computation
that started after the first time, and a still later time by which every node has completed a
transmission to every other node that started after the second time. -/
private theorem exists_rounds (hA : AssumptionA n σ τ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    ∃ T₁ T₂, t₀ ≤ T₁ ∧ T₁ ≤ T₂ ∧
      (∀ m, ∃ a b, t₀ ≤ a ∧ b ≤ T₁ ∧ (Activity.compute, a, b) ∈ σ m) ∧
      ∀ m j, m ≠ j → ∃ a b, T₁ ≤ a ∧ b ≤ T₂ ∧ (a, b) ∈ τ m j := by
  choose T hT using fun m => hA m t₀ ht₀
  obtain ⟨M, hM⟩ := Finite.exists_le T
  have hT₁ : 0 ≤ max t₀ M := ht₀.trans (le_max_left _ _)
  choose T' hT' using fun m => hA m (max t₀ M) hT₁
  obtain ⟨M', hM'⟩ := Finite.exists_le T'
  refine ⟨max t₀ M, max (max t₀ M) M', le_max_left _ _, le_max_left _ _, fun m => ?_,
    fun m j hmj => ?_⟩
  · obtain ⟨-, ⟨a, b, ha, hb, hab⟩, -⟩ := hT m
    exact ⟨a, b, ha, hb.trans ((hM m).trans (le_max_right _ _)), hab⟩
  · obtain ⟨-, -, htr⟩ := hT' m
    obtain ⟨a, b, ha, hb, hab⟩ := htr j (Ne.symm hmj)
    exact ⟨a, b, ha, hb.trans ((hM' m).trans (le_max_right _ _)), hab⟩

/-- If every buffer content lies in `Xs k` from time `t₀` on, then every buffer content lies in
`Xs (k + 1)` from some later time on. -/
private theorem exists_time_mem_succ (hS : IsSchedule n σ) (hT : TransmissionsUninterrupted n σ τ)
    (hC : ComputationRule I n owner X f σ x) (hR : TransmissionRule I n owner τ x)
    (hB : BuffersConstant I n owner σ τ x) (hA : AssumptionA n σ τ)
    (hfin : ∀ j m T, (UpdateTimes n σ τ j m ∩ Set.Iic T).Finite) (Xs : ℕ → Set (I → EReal))
    (hXs : ∀ k, Xs k ⊆ X)
    (hround : ∀ k (y : Fin n → I → EReal) (hy : ∀ j, y j ∈ Xs k),
      (fun i => (f ⟨y (owner i), hXs k (hy (owner i))⟩).val i) ∈ Xs (k + 1))
    {k : ℕ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hk : ∀ t, t₀ ≤ t → ∀ j, x t j ∈ Xs k) :
    ∃ t₁, t₀ ≤ t₁ ∧ ∀ t, t₁ ≤ t → ∀ j, x t j ∈ Xs (k + 1) := by
  obtain ⟨T₁, T₂, hT₁, hT₂, hcomp, htr⟩ := exists_rounds hA ht₀
  refine ⟨T₂, hT₁.trans hT₂, fun t ht j => ?_⟩
  have hblock : ∀ m, ∃ a, t₀ ≤ a ∧ ∃ hx : x a m ∈ X,
      ∀ i, owner i = m → x t j i = (f ⟨x a m, hx⟩).val i := by
    intro m
    obtain ⟨aₘ, bₘ, haₘ, hbₘ, hcm⟩ := hcomp m
    by_cases hmj : m = j
    · subst hmj
      obtain ⟨a, ha, hx, hval⟩ :=
        exists_own_block hS hT hC hB hfin hcm (hbₘ.trans (hT₂.trans ht))
      exact ⟨a, haₘ.trans ha, hx, hval⟩
    · obtain ⟨a₀, b₀, ha₀, hb₀, htr₀⟩ := htr m j hmj
      obtain ⟨a, ha, hx, hval⟩ :=
        exists_received_block hS hT hC hR hB hfin hcm htr₀ (hbₘ.trans ha₀) (hb₀.trans ht)
      exact ⟨a, haₘ.trans ha, hx, hval⟩
  choose a ha hx hval using hblock
  have hy : ∀ m, x (a m) m ∈ Xs k := fun m => hk (a m) (ha m) m
  convert hround k (fun m => x (a m) m) hy using 1
  funext i
  exact hval (owner i) i rfl

/-- A vector each of whose blocks agrees with a vector of `Xs k` lies in `Xs k`, by Assumption B
(c). -/
private theorem mem_of_blocks {Xs : ℕ → Set (I → EReal)} {k : ℕ}
    (hcommunicate : ∀ k j (z z' : I → EReal), z ∈ Xs k → z' ∈ Xs k →
      (fun i => if owner i = j then z' i else z i) ∈ Xs k)
    (src : Fin n → I → EReal) (hsrc : ∀ m, src m ∈ Xs k) (m₀ : Fin n) (z : I → EReal)
    (hz : ∀ i, z i = src (owner i) i) : z ∈ Xs k := by
  have key : ∀ S : Finset (Fin n),
      (fun i => if owner i ∈ S then src (owner i) i else src m₀ i) ∈ Xs k := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using hsrc m₀
    | insert m S _ ih =>
      convert hcommunicate k m _ _ ih (hsrc m) using 1
      funext i
      by_cases him : owner i = m
      · simp [him]
      · simp [him, Finset.mem_insert]
  convert key Finset.univ using 1
  funext i
  simp [hz i]

/-- If the initial buffer contents lie in `Xs 0`, all buffer contents do, at all times. -/
private theorem mem_zero (hS : IsSchedule n σ) (hT : TransmissionsUninterrupted n σ τ)
    (hC : ComputationRule I n owner X f σ x) (hR : TransmissionRule I n owner τ x)
    (hB : BuffersConstant I n owner σ τ x)
    (hfin : ∀ j m T, (UpdateTimes n σ τ j m ∩ Set.Iic T).Finite) (Xs : ℕ → Set (I → EReal))
    (hXs : ∀ k, Xs k ⊆ X)
    (hcompute : ∀ k j (z : I → EReal) (hz : z ∈ Xs k),
      (fun i => if owner i = j then (f ⟨z, hXs k hz⟩).val i else z i) ∈ Xs k)
    (hcommunicate : ∀ k j (z z' : I → EReal), z ∈ Xs k → z' ∈ Xs k →
      (fun i => if owner i = j then z' i else z i) ∈ Xs k)
    (hinit : ∀ j, x 0 j ∈ Xs 0) :
    ∀ t, 0 ≤ t → ∀ j, x t j ∈ Xs 0 := by
  let U : Set ℝ := {u | ∃ j m, u ∈ UpdateTimes n σ τ j m}
  have hUfin : ∀ T, (U ∩ Set.Ioc 0 T).Finite := by
    intro T
    refine (Set.finite_iUnion fun j => Set.finite_iUnion fun m => hfin j m T).subset ?_
    rintro u ⟨⟨j, m, hu⟩, -, huT⟩
    exact Set.mem_iUnion₂.mpr ⟨j, m, hu, huT⟩
  -- With no update in `(0, t]`, every buffer still holds its initial content.
  have hnone : ∀ t, 0 ≤ t → U ∩ Set.Ioc 0 t = ∅ → ∀ j, x t j ∈ Xs 0 := by
    intro t ht hempty j
    have he : x t j = x 0 j := by
      funext i
      refine hB j (owner i) 0 t le_rfl ht (Set.disjoint_left.mpr fun w hw hwU => ?_) i rfl
      exact (Set.eq_empty_iff_forall_notMem.mp hempty) w ⟨⟨j, owner i, hwU⟩, hw⟩
    rw [he]
    exact hinit j
  have hmain : ∀ N : ℕ, ∀ t, 0 ≤ t → (U ∩ Set.Ioc 0 t).ncard ≤ N → ∀ j, x t j ∈ Xs 0 := by
    intro N
    induction N with
    | zero =>
      intro t ht hN
      exact hnone t ht ((Set.ncard_eq_zero (hUfin t)).mp (Nat.le_zero.mp hN))
    | succ N ih =>
      intro t ht hN
      rcases Set.eq_empty_or_nonempty (U ∩ Set.Ioc 0 t) with hempty | hne
      · exact hnone t ht hempty
      obtain ⟨u, ⟨huU, hu0, hut⟩, hmax⟩ := Set.exists_max_image _ id (hUfin t) hne
      -- Every time before the last update `u` has fewer updates before it.
      have hbefore : ∀ a, 0 ≤ a → a < u → ∀ j, x a j ∈ Xs 0 := by
        intro a ha hau
        refine ih a ha ?_
        have hsub : U ∩ Set.Ioc 0 a ⊂ U ∩ Set.Ioc 0 t := by
          refine ⟨fun w hw => ⟨hw.1, hw.2.1, hw.2.2.trans (hau.le.trans hut)⟩, fun h => ?_⟩
          exact absurd (h ⟨huU, hu0, hut⟩).2.2 (not_le.mpr hau)
        have := Set.ncard_lt_ncard hsub (hUfin t)
        omega
      have hu : ∀ j, x u j ∈ Xs 0 := by
        intro j
        have hsrc : ∀ m, ∃ z ∈ Xs 0, ∀ i, owner i = m → x u j i = z i := by
          intro m
          by_cases hupd : u ∈ UpdateTimes n σ τ j m
          · rcases hupd with ⟨rfl, a, hcomp⟩ | ⟨-, a, htr⟩
            · obtain ⟨hx, hval⟩ := hC j a u hcomp
              have ha := hS.1 j _ hcomp
              refine ⟨_, hcompute 0 j (x a j) (hbefore a ha.1 ha.2 j), fun i hi => ?_⟩
              simp only [hi, ↓reduceIte]
              exact hval i hi
            · obtain ⟨-, hau, s, w, hs, hsa, -⟩ := hT m j a u htr
              exact ⟨x a m, hbefore a ((hS.1 m _ hs).1.trans hsa) hau m,
                fun i hi => hR m j a u htr i hi⟩
          · obtain ⟨s, hs0, hsu, hdisj⟩ := exists_last_update_before hfin j m hu0
            refine ⟨x s j, hbefore s hs0 hsu j, fun i hi => hB j m s u hs0 hsu.le ?_ i hi⟩
            refine Set.disjoint_left.mpr fun w hw hwU => ?_
            rcases eq_or_lt_of_le hw.2 with rfl | hwu
            · exact hupd hwU
            · exact Set.disjoint_left.mp hdisj ⟨hw.1, hwu⟩ hwU
        choose z hz hzx using hsrc
        exact mem_of_blocks hcommunicate z hz j (x u j) fun i => hzx (owner i) i rfl
      -- No buffer changes after `u` up to `t`.
      intro j
      have he : x t j = x u j := by
        funext i
        refine hB j (owner i) u t hu0.le hut (Set.disjoint_left.mpr fun w hw hwU => ?_) i rfl
        have := hmax w ⟨⟨j, owner i, hwU⟩, hu0.trans hw.1, hw.2⟩
        exact absurd hw.1 (not_lt.mpr this)
      rw [he]
      exact hu j
  exact fun t ht => hmain _ t ht le_rfl

/-- **The asynchronous convergence theorem.** In the totally asynchronous iteration model, with
vectors $x = (x_i)_{i \in I}$ of coordinates $x_i \in [-\infty, \infty]$, the index set $I$ split
into the blocks $I_1, \dots, I_n$ of the nodes, and $f$ a self-map of a set $X$ of vectors, let
$X^0, X^1, \dots$ be subsets of $X$ such that:

1. there is a fixed point $x^*$ of $f$ such that every sequence $(x^k)$ with $x^k \in X^k$ for all
   $k$ converges coordinatewise to $x^*$;
2. each $X^k$ is closed under a computation at a single node: $x \in X^k$ implies
   $f(x; j) \in X^k$, where $f(x; j)$ replaces the coordinates in $I_j$ by $f_i(x)$ and keeps the
   others;
3. each $X^k$ is closed under a single communication: $x, x' \in X^k$ implies
   $C(x, x'; j) \in X^k$, where $C(x, x'; j)$ takes the coordinates in $I_j$ from $x'$ and the
   others from $x$;
4. a synchronous round moves $X^k$ into $X^{k+1}$: if $x^1, \dots, x^n \in X^k$, then the vector
   $F$ with $F_i = f_i(x^j)$ for $i \in I_j$ lies in $X^{k+1}$.

Take a history of the model in which every buffer has only finitely many updates in every bounded
time interval, the updates of the buffer $B_{jj}$ being the ends of the computation intervals of
node $j$, and those of $B_{jm}$, $m \ne j$, the ends of the transmission intervals from $m$ to $j$.
If the initial buffer contents $x^0(j)$ of every node $j$ lie in $X^0$, then
$\lim_{t \to \infty} x^t_i(j) = x^*_i$ for every coordinate $i$ and node $j$, where $x^t(j)$ is
the vector of all buffer contents of node $j$ at time $t$.

The source states the theorem with no hypothesis on the timing of the intervals beyond its
Assumption A; the hypothesis that every buffer has only finitely many updates in every bounded
time interval is added here.

Source: [D. P. Bertsekas, *Distributed asynchronous computation of fixed points* (§3, Assumption B,
(10)–(16), and the Proposition)][bertsekas1983distributed]. -/
theorem asynchronous_convergence (I : Type*) (n : ℕ) (owner : I → Fin n)
    (X : Set (I → EReal)) (f : X → X) (Xs : ℕ → Set (I → EReal)) (hXs : ∀ k, Xs k ⊆ X)
    (xStar : X) (hfixed : f xStar = xStar)
    (hlimit : ∀ y : ℕ → I → EReal, (∀ k, y k ∈ Xs k) →
      ∀ i, Tendsto (fun k => y k i) atTop (𝓝 (xStar.val i)))
    (hcompute : ∀ k j (z : I → EReal) (hz : z ∈ Xs k),
      (fun i => if owner i = j then (f ⟨z, hXs k hz⟩).val i else z i) ∈ Xs k)
    (hcommunicate : ∀ k j (z z' : I → EReal), z ∈ Xs k → z' ∈ Xs k →
      (fun i => if owner i = j then z' i else z i) ∈ Xs k)
    (hround : ∀ k (y : Fin n → I → EReal) (hy : ∀ j, y j ∈ Xs k),
      (fun i => (f ⟨y (owner i), hXs k (hy (owner i))⟩).val i) ∈ Xs (k + 1))
    (σ : Schedule n) (τ : TransmissionIntervals n) (x : BufferHistory I n)
    (hmodel : (σ, τ, x) ∈ (totallyAsynchronousIterationModel I n owner X f).1)
    (hfinite : ∀ j m T, (UpdateTimes n σ τ j m ∩ Set.Iic T).Finite)
    (hinit : ∀ j, x 0 j ∈ Xs 0) :
    ConvergenceQuestion I n X f x xStar := by
  obtain ⟨hS, hT, hC, hR, hB, hA⟩ :=
    ((totallyAsynchronousIterationModel I n owner X f).2 σ τ x).mp hmodel
  have hk : ∀ k, ∃ t₀, 0 ≤ t₀ ∧ ∀ t, t₀ ≤ t → ∀ j, x t j ∈ Xs k := by
    intro k
    induction k with
    | zero =>
      exact ⟨0, le_rfl,
        mem_zero hS hT hC hR hB hfinite Xs hXs hcompute hcommunicate hinit⟩
    | succ k ih =>
      obtain ⟨t₀, ht₀, hk⟩ := ih
      obtain ⟨t₁, ht₁, h⟩ :=
        exists_time_mem_succ hS hT hC hR hB hA hfinite Xs hXs hround ht₀ hk
      exact ⟨t₁, ht₀.trans ht₁, h⟩
  choose T _ hT using hk
  refine ⟨hfixed, fun i j => ?_⟩
  by_contra hnot
  obtain ⟨V, hV, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp hnot
  rw [frequently_atTop] at hfreq
  choose s hs hsV using fun k => hfreq (T k)
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (hlimit (fun k => x (s k) j) (fun k => hT k (s k) (hs k) j) i hV)
  exact hsV K (hK K le_rfl)

end Cslib.Distributed.TotallyAsynchronousIteration

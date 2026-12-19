/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Stable routing under changing server sets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Theorem 3.26, p. 66; §3.5.3, pp. 66–67. Vadhan constructs pairwise independent functions
and discusses a static dictionary. The deletion-consistency characterization and probability laws
for changing server sets are proved here, not properties asserted for that hash family.
-/

open Finset Equiv

namespace Cslib.Algorithms.StableBucketRankings

section
variable {X : Type*} [DecidableEq X]

/-- **Deterministic routing rule for one key.**
For every finite nonempty menu $S$, return an available server. Nothing is required or
returned on an empty menu.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, pp. 66–67, motivates allocating keys to buckets. The choice from changing nonempty sets
is the model defined here. -/
public structure Rule (X : Type*) where
  pick (S : Finset X) (h : S.Nonempty) : X
  valid (S : Finset X) (h : S.Nonempty) : pick S h ∈ S

/-- **Deletion consistency.**
For nonempty menus $T⊆S$, a winner in $S$ which belongs to $T$ must also win in $T$.
There is no restriction on the new winner when the previous one has been removed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, pp. 66–67, uses a static table. This stability condition is imposed here for a fixed key
as the available buckets vary. -/
@[expose] public def Stable (c : Rule X) := ∀ (S T : Finset X) (hs : S.Nonempty) (ht : T.Nonempty),
  T ⊆ S → c.pick S hs ∈ T → c.pick T ht = c.pick S hs

/-- **First available server in a ranking.**
Scan an ordered list for its first element in the menu. This gives none exactly when the
list contains no available server, in particular for an empty menu.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67, discusses static hashing. The first-available ranking method for changing menus is
introduced here. -/
@[expose] public def first (l : List X) (S : Finset X) := l.find? fun x ↦ x ∈ S

/-- **Recover the ranking by successive deletion.**
Start with a finite menu, prepend its chosen server and recurse on what remains. The list
order is determined entirely by the rule, even before assuming deletion consistency.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, pp. 66–67, concerns static buckets. This finite ranking reconstruction for a
deterministic dynamic rule is proved here. -/
@[expose] public def peel (c : Rule X) (S : Finset X) : List X :=
  if h : S.Nonempty then c.pick S h :: peel c (S.erase (c.pick S h)) else []
termination_by S.card
decreasing_by exact card_erase_lt_of_mem (c.valid S h)

private theorem peeling (c : Rule X) (hc : Stable c) (S : Finset X) :
    (peel c S).toFinset = S ∧ (peel c S).Nodup ∧ ∀ T ⊆ S, ∀ ht : T.Nonempty,
      first (peel c S) T = some (c.pick T ht) := by
  rw [peel]; split_ifs with h
  · let a := c.pick S h; have ha := c.valid S h
    obtain ⟨eqn, nd, rep⟩ := peeling c hc (S.erase a)
    have no : a ∉ peel c (S.erase a) := by rw [← List.mem_toFinset, eqn]; simp
    refine ⟨by simp [eqn, a, ha], List.nodup_cons.mpr ⟨no, nd⟩, ?_⟩
    intro T sub ht; by_cases mem : a ∈ T
    · simp [first, mem, ← show a = c.pick S h from rfl, hc S T h ht sub mem]
    · simpa [first, ← show a = c.pick S h from rfl, mem] using
        rep T (subset_erase.mpr ⟨sub, mem⟩) ht
  · simp_all [not_nonempty_iff_eq_empty]
termination_by S.card
decreasing_by exact card_erase_lt_of_mem ha

private theorem forced (c : Rule X) (l : List X) (nd : l.Nodup)
    (rep : ∀ T ⊆ l.toFinset, ∀ ht : T.Nonempty, first l T = some (c.pick T ht)) :
    peel c l.toFinset = l := by
  induction l with
  | nil => rw [peel]; simp
  | cons a l ih =>
    have hn : a ∉ l.toFinset := by simpa using (List.nodup_cons.mp nd).1
    have hS : (a :: l).toFinset.Nonempty := ⟨a, by simp⟩
    have head : c.pick (a :: l).toFinset hS = a := by simpa [first] using (rep _ Subset.rfl hS).symm
    rw [peel, dite_eq_left hS, head]; congr 1
    simp only [List.toFinset_cons, erase_insert hn]
    apply ih (List.nodup_cons.mp nd).2; intro T sub ht
    have ha : a ∉ T := fun h ↦ hn (sub h)
    simpa [first, ha] using rep T (sub.trans (by simp)) ht

private theorem keep (l : List X) {S T : Finset X} {a : X} (hf : first l S = some a)
    (sub : T ⊆ S) (ha : a ∈ T) : first l T = some a := by
  obtain ⟨_, q, t, eqn, hq⟩ := List.find?_eq_some_iff_append.mp hf
  apply List.find?_eq_some_iff_append.mpr; refine ⟨by simpa using ha, q, t, eqn,?_⟩
  intro x hx; have := hq x hx
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at this ⊢
  exact fun h ↦ this (sub h)

/-- **Stable rules are exactly the unique fixed rankings.**
On a finite universe, consistency under deletion is equivalent to representation on every
nonempty menu by one unique duplicate-free list containing every server. For a stable rule
this list is obtained by peeling the full universe, not by selecting a representation arbitrarily.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, pp. 66–67, treats a static dictionary. This dynamic representation and its uniqueness are
proved here. -/
public theorem characterization [Fintype X] (c : Rule X) :
    let R (l : List X) := l.toFinset = univ ∧ l.Nodup ∧ ∀ S (hs : S.Nonempty),
      first l S = some (c.pick S hs)
    Stable c ↔ R (peel c univ) ∧ ∃! l, R l := by
  intro R; constructor
  · intro h; obtain ⟨he, hn, hr⟩ := peeling c h univ
    have hp : R (peel c univ) := ⟨he, hn, fun S ↦ hr S (subset_univ _)⟩
    refine ⟨hp, peel c univ, hp, ?_⟩
    rintro l ⟨he', hn', hr'⟩; rw [← he']; exact (forced c l hn' fun T _ ↦ hr' T).symm
  · rintro ⟨_, l, ⟨_, _, hr⟩, _⟩ S T hs ht sub ha
    exact Option.some.inj ((hr T ht).symm.trans (keep l (hr S hs) sub ha))

end

variable {X : Type*} [Fintype X] [LinearOrder X]

/-- **Ranking sampled by a random permutation.**
With any fixed reference order on a finite server universe, permute the ranks by $σ$ and
choose the server of least permuted rank in the nonempty menu. Uniform $σ$ gives a uniform
ranking; one shared $σ$ is used at all menus.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67, discusses static buckets. This permutation experiment is the changing-menu model
analyzed here. -/
@[expose] public def ranked (σ : Perm X) : Rule X where
  pick S h := σ.symm ((S.image σ).min' (h.image σ))
  valid S h := by
    obtain ⟨x, hx, he⟩ := mem_image.mp ((S.image σ).min'_mem (h.image σ)); simpa [← he]

omit [Fintype X] in
private theorem least (σ : Perm X) (S : Finset X) (hs : S.Nonempty) (a : X) :
    (ranked σ).pick S hs = a ↔ a ∈ S ∧ ∀ x ∈ S, σ a ≤ σ x := by
  constructor
  · rintro rfl; refine ⟨(ranked σ).valid S hs, fun x hx ↦ ?_⟩
    simpa [ranked] using (S.image σ).min'_le (σ x) (mem_image_of_mem _ hx)
  · rintro ⟨ha, h⟩; change σ.symm _ = a; rw [Equiv.symm_apply_eq]
    apply le_antisymm (min'_le _ _ (mem_image_of_mem _ ha)); apply le_min'
    intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; exact h x hx

omit [Fintype X] in
/-- **A ranking is deletion consistent.**
For every permutation $σ$ of a linearly ordered server universe, the rule `ranked σ` (choose the
server of least permuted rank) is stable: for nonempty menus $T⊆S$, if the winner in $S$ belongs
to $T$, it is also the winner in $T$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, pp. 66–67, concerns fixed buckets. This stability of ranking rules for changing menus is
proved here. -/
public theorem rank_stable (σ : Perm X) : Stable (ranked σ) := by
  intro S T hs ht sub ha; apply (least ..).mpr
  exact ⟨ha, fun x hx ↦ ((least ..).mp rfl).2 x (sub hx)⟩

private theorem uniform_counts (S : Finset X) (h : S.Nonempty) {a b : X} (ha : a ∈ S) (hb : b ∈ S) :
    (univ.filter fun σ : Perm X ↦ (ranked σ).pick S h = a).card =
    (univ.filter fun σ : Perm X ↦ (ranked σ).pick S h = b).card := by
  let t := Equiv.swap a b
  have mem (x : X) (hx : x ∈ S) : t x ∈ S := by by_cases h₁ : x = a <;> by_cases h₂ : x = b <;>
                                                   simp_all [t, swap_apply_def]
  have hh (σ : Perm X) : (ranked σ).pick S h = a ↔ (ranked (σ * t)).pick S h = b := by
    rw [least, least]
    simp only [ha, hb, true_and, Perm.mul_apply, t, swap_apply_right]; constructor
    · exact fun m x hx ↦ m _ (mem x hx)
    · intro m x hx; simpa [t] using m (t x) (mem x hx)
  exact (Fintype.card_subtype _).symm.trans ((Fintype.card_congr ((Equiv.mulRight t).subtypeEquiv
    (p := fun σ ↦ (ranked σ).pick S h = a) (q := fun σ ↦ (ranked σ).pick S h = b) hh)).trans
    (Fintype.card_subtype _))

/-- **Uniform server marginals.**
For a nonempty finite menu $S$ and any $D⊆S$, the winner of a uniform random ranking falls
in $D$ with probability $|D|/|S|$. A singleton event gives the probability for one server.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, pp. 66–67, motivates static hashing. The uniform marginal here is obtained by swapping
available server labels in the ranking experiment. -/
public theorem marginal (S D : Finset X) (h : S.Nonempty) (sub : D ⊆ S) :
    ((univ.filter fun σ : Perm X ↦ (ranked σ).pick S h ∈ D).card : ℝ) / Fintype.card (Perm X) =
      D.card / (S.card : ℝ) := by
  obtain ⟨a, ha⟩ := h; have h : S.Nonempty := ⟨a, ha⟩
  let c := (univ.filter fun σ : Perm X ↦ (ranked σ).pick S h = a).card
  have count (T : Finset X) (ht : T ⊆ S) :
      (univ.filter fun σ : Perm X ↦ (ranked σ).pick S h ∈ T).card = T.card * c := by
    rw [← sum_card_fiberwise_eq_card_filter]
    calc _ = ∑ _x ∈ T, c := Finset.sum_congr rfl fun x hx ↦ uniform_counts S h (ht hx) ha
         _ = _ := by simp
  have he := count S Subset.rfl
  rw [count D sub]
  have hh : Fintype.card (Perm X) = S.card * c := by simpa [(ranked _).valid] using he
  have hS : (S.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
  field_simp
  exact_mod_cast (by rw [hh]; ring : D.card * c * S.card = Fintype.card (Perm X) * D.card)

omit [Fintype X] [LinearOrder X] in
private theorem agree [DecidableEq X] (c : Rule X) (hc : Stable c) {S T : Finset X}
    (h : S.Nonempty) (k : T.Nonempty) :
    c.pick S h = c.pick T k ↔ c.pick (S ∪ T) (h.mono subset_union_left) ∈ S ∩ T := by
  let x := c.pick (S ∪ T) (h.mono subset_union_left)
  have ha (hs : x ∈ S) := hc _ _ _ h subset_union_left hs
  have hb (ht : x ∈ T) := hc _ _ _ k subset_union_right ht
  constructor
  · intro eqn; rcases mem_union.mp (c.valid (S ∪ T) (h.mono subset_union_left)) with hs | ht
    · exact mem_inter.mpr ⟨hs, (eqn.symm.trans (ha hs)) ▸ c.valid T k⟩
    · exact mem_inter.mpr ⟨(eqn.trans (hb ht)) ▸ c.valid S h, ht⟩
  · rintro hh; exact (ha (mem_inter.mp hh).1).trans (hb (mem_inter.mp hh).2).symm

/-- **Churn under a shared ranking.**
For nonempty old and new menus $S,T$, the probability of changing winner is one minus
$|S∩T|/|S∪T|$. On nested menus the smaller size replaces the intersection and the larger
replaces the union. Inserting or deleting one server thus moves one over the larger size.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, pp. 66–67, concerns fixed buckets. These update probabilities come from consistency and
the uniform union winner, not from pairwise hash independence. -/
public theorem churn (S T : Finset X) (h : S.Nonempty) (k : T.Nonempty) :
    let same := univ.filter fun σ : Perm X ↦ (ranked σ).pick S h = (ranked σ).pick T k
    (same.card : ℝ) / Fintype.card (Perm X) = (S ∩ T).card / ((S ∪ T).card : ℝ) ∧
    (sameᶜ.card : ℝ) / Fintype.card (Perm X) = 1 - (S ∩ T).card / ((S ∪ T).card : ℝ) := by
  intro same
  have he : (same.card : ℝ) / Fintype.card (Perm X) = (S ∩ T).card / ((S ∪ T).card : ℝ) := by
    unfold same; simp_rw [agree _ (rank_stable _)]
    exact marginal _ _ _ (inter_subset_left.trans subset_union_left)
  refine ⟨he, ?_⟩
  rw [← he, card_compl, Nat.cast_sub (card_le_univ _), sub_div, div_self (by positivity)]

/-- **Coupling with prescribed marginals.**
For real functions $u,v$ on a finite universe, a real matrix $C$ couples them when every entry
is nonnegative, each row sum $\sum_j C_{ij}$ equals $u_i$ and each column sum $\sum_i C_{ij}$
equals $v_j$. No normalisation is required: for instance $u=v=0$ and $C=0$ satisfy it. When $u$
and $v$ are probability vectors (nonnegative, total mass one), $C$ is a joint law of the old and
new winners with these marginals and its trace $\sum_i C_{ii}$ is the probability that they
agree; in general the trace is only the diagonal mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, pp. 66–67, treats static hashing. This comparison allows any joint reassignment having
the required marginals, not just stable rankings. -/
@[expose] public def Couples (u v : X → ℝ) (C : X → X → ℝ) : Prop :=
  (∀ i j, 0 ≤ C i j) ∧ (∀ i, ∑ j, C i j = u i) ∧ (∀ j, ∑ i, C i j = v j)

omit [LinearOrder X] in
private theorem best_trace (u v : X → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (su : ∑ i, u i = 1) (sv : ∑ i, v i = 1) :
    IsGreatest {t | ∃ C, Couples u v C ∧ ∑ i, C i i = t} (∑ i, min (u i) (v i)) := by
  classical
  let d i := min (u i) (v i); let a i := u i - d i; let b i := v i - d i; let m := 1 - ∑ i, d i
  have ha i : 0 ≤ a i := sub_nonneg.mpr (min_le_left ..)
  have hb i : 0 ≤ b i := sub_nonneg.mpr (min_le_right ..)
  have sa : ∑ i, a i = m := by simp [a, m, sum_sub_distrib, su]
  have sb : ∑ i, b i = m := by simp [b, m, sum_sub_distrib, sv]
  have hm : 0 ≤ m := sa ▸ sum_nonneg fun i _ ↦ ha i
  have cancel (f : X → ℝ) (fn : ∀ i, 0 ≤ f i) (fs : ∑ i, f i = m) (i) : f i * m / m = f i := by
    by_cases hz : m = 0
    · have he := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ fn j)).mp (fs.trans hz) i (mem_univ i)
      simp [he]
    · field_simp
  let C i j := (if i = j then d i else 0) + a i * b j / m
  constructor
  · refine ⟨C, ⟨fun i j ↦ add_nonneg (by split_ifs <;> simp_all [d])
        (div_nonneg (mul_nonneg (ha i) (hb j)) hm), ?_, ?_⟩, ?_⟩
    · intro i; simp [C, sum_add_distrib, ← sum_div, ← mul_sum, sb, cancel a ha sa, a]
    · intro j; simp [C, sum_add_distrib, ← sum_div, ← sum_mul, sa, mul_comm m, cancel b hb sb, b]
    · apply Finset.sum_congr rfl; intro i _; rcases le_total (u i) (v i) with h | h
      · simp [C, a, d, min_eq_left h]
      · simp [C, b, d, min_eq_right h]
  · rintro _ ⟨C, ⟨nn, row, col⟩, rfl⟩; apply sum_le_sum; intro i _
    exact le_min (row i ▸ single_le_sum (fun j _ ↦ nn i j) (mem_univ i))
      (col i ▸ single_le_sum (fun j _ ↦ nn j i) (mem_univ i))

/-- **Largest feasible agreement for arbitrary menu replacement.**
For old and new nonempty finite menus, consider *every* joint law with their uniform
marginals. The largest attainable agreement is $|S∩T|/\max(|S|,|T|)$. The proof constructs
a coupling by keeping the common mass on the diagonal and pairing the remaining masses.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, pp. 66–67, treats static tables. This optimum allows menu-pair-specific couplings, unlike
the single ranking shared across all menus. -/
public theorem optimal (S T : Finset X) (h : S.Nonempty) (k : T.Nonempty) :
    let p (U : Finset X) (x : X) : ℝ := if x ∈ U then 1 / U.card else 0
    IsGreatest {t | ∃ C, Couples (p S) (p T) C ∧ ∑ i, C i i = t}
      ((S ∩ T).card / (max S.card T.card : ℝ)) := by
  intro p
  have norm (U : Finset X) (hn : U.Nonempty) : ∑ i, p U i = 1 := by
    dsimp [p]; rw [← sum_filter]; simp [(card_pos.mpr hn).ne']
  have nn (U : Finset X) i : 0 ≤ p U i := by unfold p; split_ifs <;> positivity
  have he (i) : min (p S i) (p T i) = if i ∈ S ∩ T then 1 / (max S.card T.card : ℝ) else 0 := by
    have both : min (S.card : ℝ)⁻¹ (T.card : ℝ)⁻¹ = (max (S.card : ℝ) T.card)⁻¹ := by
      rcases le_total (S.card : ℝ) (T.card : ℝ) with hh | hh
      · rw [max_eq_right hh, min_eq_right (inv_anti₀ (by exact_mod_cast card_pos.mpr h) hh)]
      · rw [max_eq_left hh, min_eq_left (inv_anti₀ (by exact_mod_cast card_pos.mpr k) hh)]
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [p, hs, ht, both]
  have hh := best_trace (p S) (p T) (nn _) (nn _) (norm S h) (norm T k)
  simpa only [he, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
    mul_one_div] using hh

/-- **Optimal churn on nested menus and single-server updates.**
When nonempty $S⊆T$, sharing the ranking attains the maximum agreement over uniform-marginal
couplings, $|S|/|T|$. If the larger menu has one extra server the change probability is
$1/|T|$. Reversing the same pair of winners gives the same change event for a deletion.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, pp. 66–67, concerns static hashing. These sharp update rates follow here by comparing
shared rankings with the best coupling. -/
public theorem nested (S T : Finset X) (h : S.Nonempty) (sub : S ⊆ T) :
    let same := univ.filter fun σ : Perm X ↦ (ranked σ).pick S h = (ranked σ).pick T (h.mono sub)
    let v := (same.card : ℝ) / Fintype.card (Perm X)
    let p (U : Finset X) (x : X) : ℝ := if x ∈ U then 1 / U.card else 0
    v = S.card / (T.card : ℝ) ∧ IsGreatest {t | ∃ C, Couples (p S) (p T) C ∧ ∑ i, C i i = t} v ∧
      (T.card = S.card + 1 → (sameᶜ.card : ℝ) / Fintype.card (Perm X) = 1 / (T.card : ℝ)) := by
  intro same v p; have H := churn S T h (h.mono sub)
  rw [inter_eq_left.mpr sub, union_eq_right.mpr sub] at H
  refine ⟨H.1, ?_, fun hh ↦ ?_⟩
  · have le : (S.card : ℝ) ≤ T.card := by exact_mod_cast card_le_card sub
    rw [show v = S.card / (T.card : ℝ) from H.1]
    simpa only [p, inter_eq_left.mpr sub, max_eq_right le] using optimal S T h (h.mono sub)
  · rw [H.2, hh]; push_cast; field_simp; ring

end Cslib.Algorithms.StableBucketRankings

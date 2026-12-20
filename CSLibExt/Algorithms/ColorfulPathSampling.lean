/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-!
# One-sided colorful path search

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, Definition 2.9, p. 18; §3.5.5, Definition 3.31 and Proposition 3.33, p. 72. Vadhan defines
one-sided randomized decision and k-wise uniform hash families, and proves uniformity for a
finite-field polynomial construction. The path recurrence, detection probability and amplification
for this application are derived here, not a machine-time theorem.
-/

@[expose] public section
open Finset

namespace ColorfulPathSampling

variable {n k : ℕ}
local notation "V" => Fin n
local notation "C" => Fin k

/-- **Directed walk.** A vertex list in *endpoint-first* order describes a walk when each next
list entry has an arc to the preceding entry. Reading the list backwards follows the arcs.
Loops are allowed in the input; distinctness of path vertices is a separate condition.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, Definition 2.9, p. 18, provides one-sided decision context. This finite directed-path
model is local. -/
def walk (G : V → V → Bool) (p : List V) : Prop := p.IsChain fun v u => G u v = true

/-- **Subset DP layer.** With coloring `c`, the keys after `m` extensions are an exact set
of used colors paired with an ending vertex. Singletons start the table; extend any stored key
by an outgoing edge only to a color not already used. Finset union merges duplicate keys.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, p. 72, supplies a hashing notion, not this subset recurrence. -/
def layer (G : V → V → Bool) (c : V → C) : ℕ → Finset (Finset C × V)
  | 0 => univ.image fun v => ({c v}, v)
  | m + 1 => (layer G c m).biUnion fun (S, u) =>
      (univ.filter fun v => G u v = true ∧ c v ∉ S).image fun v => (insert (c v) S, v)

private theorem next (G : V → V → Bool) (c : V → C) (S : Finset C) (v : V) (m : ℕ) :
    (S, v) ∈ layer G c (m + 1) ↔
      c v ∈ S ∧ ∃ u, G u v = true ∧ (S.erase (c v), u) ∈ layer G c m := by
  constructor
  · intro h; obtain ⟨⟨T,u⟩, ht, hv⟩ := mem_biUnion.mp h
    obtain ⟨v', h', eq⟩ := mem_image.mp hv
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    obtain ⟨hg, hn⟩ := (mem_filter.mp h').2
    exact ⟨mem_insert_self .., u, hg, by simpa [hn] using ht⟩
  · rintro ⟨hv,u,hg,hu⟩
    apply mem_biUnion.mpr; refine ⟨(_, u), hu, mem_image.mpr ⟨v, ?_, ?_⟩⟩
    · exact mem_filter.mpr ⟨mem_univ _, hg, notMem_erase _ _⟩
    · simp [insert_erase hv]

/-- **Exact endpoint/set semantics.** A key `(S,v)` occurs after `m` extensions iff there is a
walk ending at `v` on `m+1` vertices with pairwise distinct colors whose color set is precisely
`S`. Distinct colors imply distinct vertices even on graphs containing loops and cycles.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, p. 72, concerns random functions. This combinatorial invariant and both directions of the
dynamic program are proved here. -/
theorem layer_iff (G : V → V → Bool) (c : V → C) (S : Finset C) (v : V) (m : ℕ) :
    (S, v) ∈ layer G c m ↔ ∃ l : List V, l.length = m ∧ walk G (v :: l) ∧
      ((v :: l).map c).Nodup ∧ ((v :: l).map c).toFinset = S := by
  induction m generalizing S v with
  | zero => simp [layer, walk]
  | succ m ih =>
    rw [next]; constructor
    · rintro ⟨hv,u,hg,hu⟩; obtain ⟨l,hm,hw,hn,he⟩ := (ih _ _).1 hu
      refine ⟨u :: l, by simp [hm], List.isChain_cons_cons.mpr ⟨hg, hw⟩, ?_, ?_⟩
      · rw [List.map_cons, List.nodup_cons]; refine ⟨?_, hn⟩
        intro h; have hh := List.mem_toFinset.mpr h; rw [he] at hh; exact notMem_erase _ _ hh
      · rw [List.map_cons, List.toFinset_cons, he, insert_erase hv]
    · rintro ⟨l,hm,hw,hn,he⟩; cases l with
      | nil => simp at hm
      | cons u l =>
        obtain ⟨hg,hw⟩ := List.isChain_cons_cons.mp hw
        rw [List.map_cons, List.nodup_cons] at hn
        rw [List.map_cons, List.toFinset_cons] at he; subst S
        refine ⟨mem_insert_self .., u, hg, (ih _ _).2 ⟨l, by simpa using hm, hw, hn.2, ?_⟩⟩
        rw [erase_insert (by simpa only [List.mem_toFinset] using hn.1)]

/-- **Trace a key backwards.** Choose the first eligible predecessor vertex in the finite DP
layer with the endpoint's color erased. Prepend the endpoint and continue. Only the behavior
on reachable keys is specified. This returns the actual vertices in endpoint-first order.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, p. 18, motivates one-sided decision. This deterministic witness reconstruction is
supplied here. -/
def trace (G : V → V → Bool) (c : V → C) : ℕ → Finset C → V → List V
  | 0, _, v => [v]
  | m + 1, S, v =>
    let T := S.erase (c v)
    let prev := layer G c m
    match (List.finRange n).find? (fun u => G u v && decide ((T, u) ∈ prev)) with
    | none => []
    | some u => v :: trace G c m T u

private theorem found {p : Fin n → Bool} (h : ∃ u, p u = true) :
    ∃ u, (List.finRange n).find? p = some u ∧ p u = true := by
  cases he : (List.finRange n).find? p with
  | none =>
    obtain ⟨u,hu⟩ := h; exact False.elim ((List.find?_eq_none.mp he u (List.mem_finRange u)) hu)
  | some u => exact ⟨u, rfl, List.find?_some he⟩

private theorem traced (G : V → V → Bool) (c : V → C) (m : ℕ) (S : Finset C) (v : V)
    (h : (S, v) ∈ layer G c m) : ∃ l, trace G c m S v = v :: l ∧ l.length = m ∧ walk G (v :: l) ∧
      ((v :: l).map c).Nodup ∧ ((v :: l).map c).toFinset = S := by
  induction m generalizing S v with
  | zero => exact (layer_iff G c S v 0).1 h |>.imp fun l ⟨hl,hw,hn,hs⟩ => by
              obtain rfl := List.length_eq_zero_iff.mp hl; exact ⟨rfl, rfl, hw, hn, hs⟩
  | succ m ih =>
    obtain ⟨hv,u,hu,he⟩ := (next ..).1 h
    obtain ⟨a,ha,hp⟩ := found (p := fun b => G b v && decide ((S.erase (c v), b) ∈ layer G c m))
      ⟨u, by simp [hu, he]⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨l,eq,hl,hw,hn,hs⟩ := ih _ _ hp.2
    refine ⟨a :: l, by simp only [trace, ha, eq], by simp [hl],
      List.isChain_cons_cons.mpr ⟨hp.1, hw⟩, ?_, ?_⟩
    · rw [List.map_cons, List.nodup_cons]; refine ⟨?_, hn⟩
      intro h; have hh := List.mem_toFinset.mpr h; rw [hs] at hh; exact notMem_erase _ _ hh
    · rw [List.map_cons, List.toFinset_cons, hs, insert_erase hv]

/-- **Find a colorful path.** For a palette of `k` colors search for a path on `k` vertices,
not `k` edges. At positive length select an endpoint with full color set; at zero return the
empty path. The result is a deterministic function of the supplied coloring.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, p. 18, defines one-sided randomized decision. This colorful path algorithm is separate; a
successful output is a witness, not a uniform random path. -/
def search (G : V → V → Bool) : {k : ℕ} → (V → Fin k) → Option (List V)
  | 0, _ => some []
  | m + 1, c =>
    let ends := layer G c m
    ((List.finRange n).find? fun v => decide ((univ, v) ∈ ends)).map (trace G c m univ)

/-- **No false positives; completeness for colorful paths.** Every returned list has exactly
`k` distinct vertices joined by directed arcs (endpoint first), with distinct colors. Conversely
any such colorful walk makes the search succeed, even if it chooses a different witness.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, Definition 2.9, p. 18, requires no false positives. This certificate applies that
principle to the search defined here, without an RP time claim. -/
theorem search_spec (G : V → V → Bool) (c : V → C) :
    (∀ p, search G c = some p → p.length = k ∧ p.Nodup ∧ walk G p ∧ (p.map c).Nodup) ∧
    (∀ p : List V, p.length = k → walk G p → (p.map c).Nodup → (search G c).isSome = true) := by
  cases k with
  | zero => simp [search, walk]
  | succ m =>
    constructor
    · intro p h; obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
      have hm := List.find?_some (p := fun u => decide ((univ, u) ∈ layer G c m)) hv
      obtain ⟨l,eq,hl,hw,hn,_⟩ := traced G c m univ v (of_decide_eq_true hm)
      rw [eq]; exact ⟨by simp [hl], hn.of_map _, hw, hn⟩
    · intro p hl hw hn; cases p with
      | nil => simp at hl
      | cons v l =>
        have he : ((v :: l).map c).toFinset = univ := eq_univ_of_card _ (by
          rw [List.toFinset_card_of_nodup hn, List.length_map, hl, Fintype.card_fin])
        have mem := (layer_iff G c _ v m).2 ⟨l, by simpa using hl, hw, hn, he⟩
        obtain ⟨u,hu,_⟩ := found (p := fun b => decide ((univ,b) ∈ layer G c m)) ⟨v, by simp [mem]⟩
        simp [search, hu]

/-- **Uniform finite probability.** Fraction of the finite seed space satisfying an event,
i.e. the number of seeds satisfying it divided by the number of seeds. On an empty seed type
every event, even the sure one, gets chance `0` (division by zero is `0`).

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Definition 3.31, p. 72, draws a random hash function. Here uniform seeds may represent
repeated colorings. -/
noncomputable def chance {R : Type*} [Fintype R] (P : R → Prop) : ℚ := by
  classical exact (#{s | P s} : ℚ) / Fintype.card R

variable {R : Type*} [Fintype R]

/-- **Uniform on distinct k-tuples.** For uniform finite seeds, the coloring assigns any
prescribed ordered tuple of `k` colors to `k` distinct vertices with probability `1/k^k`.
No joint independence involving more than `k` vertices is assumed. When `k > n` there are no
`k` distinct vertices, so the condition holds vacuously, for any seed type, even an empty one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Definition 3.31, p. 72; Construction 3.32 and Proposition 3.33 give a finite-field
polynomial example. No such field construction is assumed here. -/
def KUniform (h : R → V → C) : Prop := ∀ (e : C ↪ V) (y : C → C),
  chance (fun s => h s ∘ e = y) = 1 / (k : ℚ) ^ k

private theorem by_cells {X : Type*} (f : R → X) (S : Finset X) :
    chance (fun r => f r ∈ S) = ∑ y ∈ S, chance (fun r => f r = y) := by
  classical
  simp only [chance, ← sum_div]; congr 1
  have h := sum_fiberwise_eq_sum_filter (univ : Finset R) S f (fun _ => (1 : ℕ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h.symm

private theorem perms : #{y : Fin k → Fin k | Function.Injective y} = k.factorial := by
  classical
  let E : {y : C → C // Function.Injective y} ≃ Equiv.Perm C :=
    { toFun := fun y => Equiv.ofBijective y.val (Finite.injective_iff_bijective.mp y.property)
      invFun := fun e => ⟨e, e.injective⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Equiv.ext fun _ => rfl }
  simpa only [Fintype.card_subtype, Fintype.card_perm, Fintype.card_fin] using Fintype.card_congr E

/-- **A fixed path is colorful with exact probability.** For any injection of the `k` path
positions into the vertex set and any k-wise uniform coloring family, the tuple has no color
collision on precisely a `k!/k^k` fraction of seeds. This statement does not count successful
paths or assume that they are disjoint events. It also holds for the empty tuple.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Definition 3.31, p. 72. The ratio of permutations to color tuples and its use for a path
search are derived here. -/
theorem colorful (h : R → V → C) (hh : KUniform h) (e : C ↪ V) :
    chance (fun s => Function.Injective (h s ∘ e)) = k.factorial / (k : ℚ) ^ k := by
  classical
  let S := univ.filter (fun y : C → C => Function.Injective y)
  have evt : (fun s => Function.Injective (h s ∘ e)) = fun s => h s ∘ e ∈ S := by simp [S]
  rw [evt, by_cells]; simp only [hh e, sum_const, nsmul_eq_mul, S, perms]; ring

/-- **One-sided success.** Let the coloring family `h` be k-wise uniform (`KUniform h`): a
uniform seed assigns each prescribed tuple of `k` colors to any `k` distinct vertices with
probability `1/k^k`. Fix a simple directed path, indexed by the injection `e` in
endpoint-first order. The chance of returning some path is *at least* `k!/k^k`: colorfulness
of this path suffices, but the search may succeed using another path when this one collides.
With no simple path, `search_spec` prevents a positive answer on any seed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, Definition 2.9, p. 18, supplies the one-sided framework; §3.5.5, p. 72, supplies the hash
hypothesis. This path-success guarantee is local. -/
theorem success (G : V → V → Bool) (h : R → V → C) (hh : KUniform h) (e : C ↪ V)
    (hw : walk G (List.ofFn e)) : k.factorial / (k : ℚ) ^ k ≤
      chance (fun s => (search G (h s)).isSome = true) := by
  classical
  rw [← colorful h hh e]; unfold chance; gcongr with s _
  intro hs; apply (search_spec G (h s)).2 (List.ofFn e) (List.length_ofFn ..) hw
  simpa only [List.map_ofFn, List.nodup_ofFn] using hs

/-- **Independent attempts.** Given `t` seeds, stop on the first returned path; `none` means
all colorings failed. Two separate conditions enter `amplified`: the `t` seeds are independent
uniform draws (the product seed space is uniform), and each single draw is k-wise uniform.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, p. 18, defines the RP setting. This finite search and its repeat-trial analysis are
proved here, not a polynomial-time claim. -/
def attempts {R : Type*} (G : V → V → Bool) (h : R → V → C) {t : ℕ} (r : Fin t → R) :=
  (List.finRange t).findSome? fun j => search G (h (r j))

private theorem product_miss [Nonempty R] (f : R → Bool) (t : ℕ) :
    chance (fun r : Fin t → R => ∀ j, f (r j) = false) =
      (1 - chance (fun s => f s = true)) ^ t := by
  classical
  have h := Fintype.card_congr (Equiv.subtypePiEquivPi (α := Fin t) (β := fun _ => R)
    (p := fun _ r => f r = false))
  simp only [Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin] at h
  have both : #{r | f r = true} + #{r | f r = false} = Fintype.card R := by
    simpa using card_filter_add_card_filter_not (s := univ) (fun r => f r = true)
  have num : (#{r | f r = false} : ℚ) = Fintype.card R - (#{r | f r = true} : ℕ) := by
    apply eq_sub_of_add_eq; exact_mod_cast (Nat.add_comm ..).trans both
  have hr : (0 : ℚ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  simp only [chance, h, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← div_pow]
  congr 1; rw [num]; field_simp

/-- **Amplified failure bound.** Let the seed space be finite and nonempty, let the coloring
family `h` be k-wise uniform (`KUniform h`: a uniform seed assigns each prescribed tuple of `k`
colors to any `k` distinct vertices with probability `1/k^k`), and draw `t` seeds independently
and uniformly. On a graph containing the fixed `k`-vertex path `e`, the
probability that all `t` attempts fail is at most `(1-k!/k^k)^t`. A single trial
may do strictly better than the fixed-path bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, p. 18 and §3.5.5, p. 72, motivate the probability model. The amplification formula for
this local search is proved here. -/
theorem amplified [Nonempty R] (G : V → V → Bool) (h : R → V → C) (hh : KUniform h) (e : C ↪ V)
    (hw : walk G (List.ofFn e)) (t : ℕ) : chance (fun r : Fin t → R => attempts G h r = none) ≤
      (1 - k.factorial / (k : ℚ) ^ k) ^ t := by
  let f (s : R) := (search G (h s)).isSome
  have eq : (fun r : Fin t → R => attempts G h r = none) = fun r => ∀ j, f (r j) = false := by
    funext r; simp [attempts, List.findSome?_eq_none_iff, f]
  rw [eq, product_miss]; apply pow_le_pow_left₀ _ (sub_le_sub_left (success G h hh e hw) 1)
  unfold chance; have hr : (0 : ℚ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  apply sub_nonneg.mpr; apply (div_le_one hr).mpr; exact_mod_cast card_le_univ _

/-- **Fully independent colors instantiate the hash hypothesis.** With a positive palette size
`k`, use the entire uniformly sampled table `Fin n → Fin k` as the seed. All ordered tuples on
`k` distinct vertices then have probability `1/k^k`; when `k > n` this holds vacuously, as
there are no `k` distinct vertices. Swapping colors separately at the selected
vertices gives bijections between any two restriction fibers.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, p. 72, defines k-wise independence. This is the unrestricted table, not the finite-field
polynomial construction of Proposition 3.33. -/
theorem independent (hk : 0 < k) : KUniform (fun f : V → C => f) := by
  classical
  intro e y
  let F (c : V → C) := c ∘ e
  have same (u : C → C) : chance (fun c => F c = u) = chance (fun c => F c = y) := by
    let σ := Function.extend e (fun i => Equiv.swap (u i) (y i)) (fun _ => Equiv.refl C)
    let E := Equiv.piCongrRight σ
    have atVertex (c : V → C) (i : C) : F (E c) i = Equiv.swap (u i) (y i) (F c i) := by
      change σ (e i) (c (e i)) = _; rw [show σ (e i) = _ from e.injective.extend_apply ..]; rfl
    have iff (c : V → C) : F c = u ↔ F (E c) = y := by
      constructor
      · intro h; funext i; rw [atVertex, h, Equiv.swap_apply_left]
      · intro h; funext i; apply (Equiv.swap (u i) (y i)).injective
        rw [← atVertex, h, Equiv.swap_apply_left]
    have he := Fintype.card_congr
      (E.subtypeEquiv (p := fun c => F c = u) (q := fun c => F c = y) iff)
    simpa only [chance, Fintype.card_subtype] using
      congrArg (fun m : ℕ => (m : ℚ) / Fintype.card (V → C)) he
  have H := by_cells F univ
  have eq := sum_congr (s₁ := univ) rfl (fun u _ => same u)
  rw [eq, sum_const] at H
  have pos : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have all : chance (fun c => F c ∈ univ) = 1 := by simp [chance, hk.ne']
  rw [all] at H
  simp only [card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at H
  exact (eq_div_iff (pow_ne_zero _ pos)).mpr ((mul_comm ..).trans H.symm)

end ColorfulPathSampling

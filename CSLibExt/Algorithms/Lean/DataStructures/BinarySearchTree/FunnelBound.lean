/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Wilber's funnel bound

For an access sequence `X = (x₁, …, xₘ)` and a time `t`, the *funnel* of `x t` is the set of
keys `a ≠ x t` accessed before time `t` whose last access `τ a` before `t` is "visible" from
`(x t, t)`: no key in the closed key interval between `a` and `x t` is accessed at a time
strictly between `τ a` and `t`. Equivalently, `(a, τ a)` is a point of the access point set
whose closed rectangle with `(x t, t)` contains no other point of the set.

Ordering the funnel by `τ a` and counting the **alternations** between keys below `x t` and
keys above it gives `κ t`, and the funnel bound is `W2(X) = ∑ t, κ t`. This is the page's
alternation form; Lecomte and Weinstein instead count blocks, which exceeds `κ t` by one on
each nonempty funnel (see the references).

Keys and times are the zero-based list indices here. The page's one-based picture is the
`+ 1` embedding used by the access-point-set page, whose `pointSet` sends the access at time
`i` to `(key + 1, i + 1)`; `InClosedRect` below is stated on those same shifted coordinates,
so the rectangle condition matches the page's geometry. That page's own definitions live in
a `WantedExt` module, which a `Domains` module may not import, so the shift is written out
here rather than taken from it.

## Main definitions

* `lastAccessBefore`: the last time before `t` at which a key is accessed.
* `IsFunnelKey`, `funnel`: the funnel of the access at time `t`, by the interval condition.
* `InClosedRect`, `IsRectFunnelKey`: the same set by the empty-rectangle condition.
* `alternationCount`: the number of alternations in a list of sides.
* `funnelOrder`: the funnel listed by increasing last access time, the page's order.
* `funnelSides`, `funnelAlternations`, `funnelBound`: `κ t` and `W2(X)`.

## Main results

* `isFunnelKey_iff_isRectFunnelKey`: the interval and rectangle descriptions agree — the
  page's "equivalently".
* `funnel_zero`: the first access has an empty funnel, so `κ 0 = 0`.
* `notMem_funnel_self`: the accessed key is not in its own funnel.
* `funnelOrder_nodup_and_toFinset`: the funnel order lists exactly the funnel, without
  repetition — so it really is "the funnel in `τ` order".
* `alternationCount_le`: `κ t` is at most one less than the funnel's size, and
  `alternationCount_eq_zero_of_const` gives `κ t = 0` when every funnel key is on one side.
* `funnelBound_nil`, `funnelBound_singleton`: the bound vanishes on sequences too short to
  alternate.

## References

* Victor Lecomte and Omri Weinstein, "Settling the Relationship Between Wilber's Bounds for
  Dynamic Optimality", ESA (2020), arXiv:1912.02858, Definitions 7, 8, 13 and 14, pp. 6–8:
  the funnel is their Definitions 12–13, and their Definition 14 counts the **blocks** of
  consecutive funnel keys on one side (their `mixValue`, Definitions 7–8), which for a
  nonempty funnel is `κ t + 1`; their `Funnel(X)` is therefore this `funnelBound` plus the
  number of times with a nonempty funnel, the additive `O(m)` of their footnote 6.
* Robert Wilber, "Lower Bounds for Accessing Binary Search Trees with Rotations", *SIAM
  Journal on Computing* 18(1) (1989); FOCS (1986) — listed as the origin of the bound; not
  consulted for this statement.
-/

open Finset List

@[expose] public section

namespace Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

variable {n : ℕ}

/-- **The last time before `t` at which key `a` is accessed**, as an index into the request
list, or `none` when `a` has not been accessed before `t`. -/
def lastAccessBefore (requests : List (Fin n)) (a : Fin n) (t : ℕ) : Option ℕ :=
  (List.range t).reverse.find? fun i => requests[i]? = some a

/-- `lastAccessBefore` returns a time before `t` at which `a` is accessed. -/
theorem lastAccessBefore_spec {requests : List (Fin n)} {a : Fin n} {t s : ℕ}
    (h : lastAccessBefore requests a t = some s) :
    s < t ∧ requests[s]? = some a := by
  rw [lastAccessBefore] at h
  have hmem := List.find?_some h
  have hmem' := List.mem_of_find?_eq_some h
  refine ⟨?_, by simpa using hmem⟩
  have : s ∈ List.range t := by simpa using hmem'
  simpa using this

/-- **The closed rectangle** spanned by two integer points: the product of the closed key
interval and the closed time interval. -/
def InClosedRect (p q r : ℤ × ℤ) : Prop :=
  min p.1 q.1 ≤ r.1 ∧ r.1 ≤ max p.1 q.1 ∧ min p.2 q.2 ≤ r.2 ∧ r.2 ≤ max p.2 q.2

/-- **The funnel condition, interval form.** The key `a` is in the funnel of the access at
time `t` when `a ≠ x t`, `a` was accessed before `t` at its last such time `s`, and no access
at a time strictly between `s` and `t` falls in the closed key interval between `a` and
`x t`. -/
def IsFunnelKey (requests : List (Fin n)) (t : ℕ) (a : Fin n) : Prop :=
  ∃ s ∈ Finset.range t, lastAccessBefore requests a t = some s ∧
    (∀ x : Fin n, requests[t]? = some x → a ≠ x) ∧
    ∀ i ∈ Finset.Ioo s t, ∀ b x : Fin n, requests[i]? = some b → requests[t]? = some x →
      ¬ (min (a : ℕ) (x : ℕ) ≤ (b : ℕ) ∧ (b : ℕ) ≤ max (a : ℕ) (x : ℕ))

instance (requests : List (Fin n)) (t : ℕ) (a : Fin n) :
    Decidable (IsFunnelKey requests t a) := by
  unfold IsFunnelKey; infer_instance

/-- **The funnel condition, rectangle form.** The point `(a, s)` of the access point set has
an empty closed rectangle with `(x t, t)`: no other access point lies inside it. -/
def IsRectFunnelKey (requests : List (Fin n)) (t : ℕ) (a : Fin n) : Prop :=
  ∃ s ∈ Finset.range t, lastAccessBefore requests a t = some s ∧
    (∀ x : Fin n, requests[t]? = some x → a ≠ x) ∧
    ∀ i ∈ Finset.range requests.length, i ≠ s → i ≠ t → ∀ b x : Fin n,
      requests[i]? = some b → requests[t]? = some x →
      ¬ InClosedRect (((a : ℕ) : ℤ) + 1, (s : ℤ) + 1) (((x : ℕ) : ℤ) + 1, (t : ℤ) + 1)
        ((((b : ℕ) : ℤ) + 1, (i : ℤ) + 1))

/-- **The two funnel conditions agree** — the page's "equivalently". The rectangle's time
range forces `s < i < t`, and on that range its key range is the closed key interval; the
accesses at `i = s` and `i = t` are the rectangle's own corners, and no access strictly
between `s` and `t` can be at `a` itself, since `s` is the last access of `a` before `t`.

Source: V. Lecomte and O. Weinstein, ESA (2020), arXiv:1912.02858, Definitions 12–13; the
equivalence of the two descriptions is derived here. -/
theorem isFunnelKey_iff_isRectFunnelKey (requests : List (Fin n)) (t : ℕ) (a : Fin n)
    (ht : t < requests.length) :
    IsFunnelKey requests t a ↔ IsRectFunnelKey requests t a := by
  constructor
  · rintro ⟨s, hsr, hs, hne, hfun⟩
    refine ⟨s, hsr, hs, hne, ?_⟩
    intro i hilen hine hint b x hb hx hrect
    rw [Finset.mem_range] at hilen
    obtain ⟨hslt, -⟩ := lastAccessBefore_spec hs
    obtain ⟨hk1, hk2, hr1, hr2⟩ := hrect
    -- the time range pins s < i < t
    have hmin : min ((s : ℤ) + 1) ((t : ℤ) + 1) = (s : ℤ) + 1 := by
      have : (s : ℤ) ≤ (t : ℤ) := by exact_mod_cast hslt.le
      omega
    have hmax : max ((s : ℤ) + 1) ((t : ℤ) + 1) = (t : ℤ) + 1 := by
      have : (s : ℤ) ≤ (t : ℤ) := by exact_mod_cast hslt.le
      omega
    rw [hmin] at hr1
    rw [hmax] at hr2
    have hsi : s ≤ i := by
      have : (s : ℤ) ≤ (i : ℤ) := by omega
      exact_mod_cast this
    have hit : i ≤ t := by
      have : (i : ℤ) ≤ (t : ℤ) := by omega
      exact_mod_cast this
    have hsi' : s < i := lt_of_le_of_ne hsi (Ne.symm hine)
    have hit' : i < t := lt_of_le_of_ne hit hint
    -- the key range is the closed key interval
    refine hfun i (Finset.mem_Ioo.mpr ⟨hsi', hit'⟩) b x hb hx ⟨?_, ?_⟩
    · have : ((min (a : ℕ) (x : ℕ) : ℕ) : ℤ) ≤ ((b : ℕ) : ℤ) := by
        rw [Nat.cast_min]
        simp only [min_le_iff] at *
        omega
      exact_mod_cast this
    · have : ((b : ℕ) : ℤ) ≤ ((max (a : ℕ) (x : ℕ) : ℕ) : ℤ) := by
        rw [Nat.cast_max]
        simp only [le_max_iff] at *
        omega
      exact_mod_cast this
  · rintro ⟨s, hsr, hs, hne, hrect⟩
    refine ⟨s, hsr, hs, hne, ?_⟩
    intro i hi b x hb hx hkey
    rw [Finset.mem_Ioo] at hi
    obtain ⟨hsi, hit⟩ := hi
    obtain ⟨hslt, -⟩ := lastAccessBefore_spec hs
    have hilen : i < requests.length := lt_trans hit ht
    refine hrect i (Finset.mem_range.mpr hilen) (by omega) (by omega) b x hb hx ?_
    obtain ⟨hk1, hk2⟩ := hkey
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : ((min (a : ℕ) (x : ℕ) : ℕ) : ℤ) ≤ ((b : ℕ) : ℤ) := by exact_mod_cast hk1
      rw [Nat.cast_min] at this
      omega
    · have : ((b : ℕ) : ℤ) ≤ ((max (a : ℕ) (x : ℕ) : ℕ) : ℤ) := by exact_mod_cast hk2
      rw [Nat.cast_max] at this
      omega
    · have h1 : (s : ℤ) ≤ (i : ℤ) := by exact_mod_cast hsi.le
      have h2 : (s : ℤ) ≤ (t : ℤ) := by exact_mod_cast hslt.le
      omega
    · have h1 : (i : ℤ) ≤ (t : ℤ) := by exact_mod_cast hit.le
      have h2 : (s : ℤ) ≤ (t : ℤ) := by exact_mod_cast hslt.le
      omega

/-- **The funnel** of the access at time `t`, as a finite set of keys. Meant for
`t < requests.length`, where there is an access at time `t`; at larger `t` the "accessed key"
conditions are vacuous. -/
def funnel (requests : List (Fin n)) (t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun a => IsFunnelKey requests t a

/-- **The accessed key is not in its own funnel.** -/
theorem notMem_funnel_self {requests : List (Fin n)} {t : ℕ} {x : Fin n}
    (hx : requests[t]? = some x) : x ∉ funnel requests t := by
  intro hmem
  rw [funnel, Finset.mem_filter] at hmem
  obtain ⟨-, s, -, -, hne, -⟩ := hmem
  exact hne x hx rfl

/-- **The first access has an empty funnel**: nothing was accessed before time `0`. -/
@[simp] theorem funnel_zero (requests : List (Fin n)) : funnel requests 0 = ∅ := by
  rw [funnel, Finset.filter_eq_empty_iff]
  intro a _
  rintro ⟨s, hsr, -, -, -⟩
  rw [Finset.mem_range] at hsr
  exact absurd hsr (Nat.not_lt_zero s)

/-- **The number of alternations** in a list of sides: the count of adjacent pairs that
differ. -/
def alternationCount : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | b :: c :: rest => (if b = c then 0 else 1) + alternationCount (c :: rest)

@[simp] theorem alternationCount_nil : alternationCount ([] : List Bool) = 0 := rfl

@[simp] theorem alternationCount_singleton (b : Bool) : alternationCount [b] = 0 := rfl

/-- **A constant list has no alternations.** -/
theorem alternationCount_eq_zero_of_const :
    ∀ (l : List Bool) (b : Bool), (∀ c ∈ l, c = b) → alternationCount l = 0
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | x :: y :: rest, b, h => by
    have hx : x = b := h x (by simp)
    have hy : y = b := h y (by simp)
    rw [alternationCount,
      alternationCount_eq_zero_of_const (y :: rest) b (fun c hc => h c (by simp [hc]))]
    simp [hx, hy]

/-- **The alternation count is at most one less than the length.** -/
theorem alternationCount_le : ∀ l : List Bool, alternationCount l + 1 ≤ max 1 l.length
  | [] => by simp
  | [_] => by simp
  | x :: y :: rest => by
    have ih := alternationCount_le (y :: rest)
    rw [alternationCount]
    simp only [List.length_cons] at *
    split <;> omega

/-- **The funnel in the page's order**: its keys listed by increasing last access time
`τ a`. Each time before `t` contributes at most one key, namely the key accessed then, and
only when that time is the key's last access before `t` and the key is in the funnel. -/
def funnelOrder (requests : List (Fin n)) (t : ℕ) : List (Fin n) :=
  (List.range t).filterMap fun i =>
    match requests[i]? with
    | none => none
    | some a =>
        if lastAccessBefore requests a t = some i ∧ IsFunnelKey requests t a then some a
        else none

/-- **Every key of `funnelOrder` is a funnel key.** -/
theorem mem_funnel_of_mem_funnelOrder {requests : List (Fin n)} {t : ℕ} {a : Fin n}
    (h : a ∈ funnelOrder requests t) : a ∈ funnel requests t := by
  rw [funnelOrder, List.mem_filterMap] at h
  obtain ⟨i, -, hi⟩ := h
  rw [funnel, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  cases hr : requests[i]? with
  | none => simp [hr] at hi
  | some b =>
    by_cases hc : lastAccessBefore requests b t = some i ∧ IsFunnelKey requests t b
    · have : a = b := by simpa [hr, hc] using hi.symm
      exact this ▸ hc.2
    · simp [hr, hc] at hi

/-- **The first access has an empty funnel order.** -/
@[simp] theorem funnelOrder_zero (requests : List (Fin n)) : funnelOrder requests 0 = [] := by
  rw [funnelOrder]; simp


/-- **The funnel order lists exactly the funnel, without repetition.** Each key appears at
most once, since a key occurs only at its own last access before `t`, and every funnel key
occurs, at that time. So `funnelOrder` really is "the funnel in `τ` order".

Derived here. -/
theorem funnelOrder_nodup_and_toFinset (requests : List (Fin n)) (t : ℕ) :
    (funnelOrder requests t).Nodup ∧
      (funnelOrder requests t).toFinset = funnel requests t := by
  constructor
  · -- a key occurs only at the index that is its last access, so indices determine keys
    rw [funnelOrder]
    apply List.Nodup.filterMap ?_ (List.nodup_range)
    intro i j a hi hj
    by_cases hri : requests[i]? = none
    · simp [hri] at hi
    by_cases hrj : requests[j]? = none
    · simp [hrj] at hj
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hri
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hrj
    by_cases hbc : lastAccessBefore requests b t = some i ∧ IsFunnelKey requests t b
    · by_cases hcc : lastAccessBefore requests c t = some j ∧ IsFunnelKey requests t c
      · have hab : a = b := by simpa [hb, hbc] using hi.symm
        have hac : a = c := by simpa [hc, hcc] using hj.symm
        have : lastAccessBefore requests a t = some i := hab ▸ hbc.1
        have h2 : lastAccessBefore requests a t = some j := hac ▸ hcc.1
        rw [this] at h2
        exact (Option.some.inj h2).symm ▸ rfl
      · simp [hc, hcc] at hj
    · simp [hb, hbc] at hi
  · ext a
    rw [List.mem_toFinset]
    constructor
    · exact mem_funnel_of_mem_funnelOrder
    · intro ha
      have hfun : IsFunnelKey requests t a := by
        rw [funnel, Finset.mem_filter] at ha; exact ha.2
      obtain ⟨s, hsr, hs, hne, hint⟩ := hfun
      rw [funnelOrder, List.mem_filterMap]
      refine ⟨s, by simpa using hsr, ?_⟩
      obtain ⟨-, hreq⟩ := lastAccessBefore_spec hs
      have hcond : lastAccessBefore requests a t = some s ∧ IsFunnelKey requests t a :=
        ⟨hs, ⟨s, hsr, hs, hne, hint⟩⟩
      simp [hreq, hcond]

/-- **The sides of the funnel keys** in that order: `true` for keys above the accessed key,
`false` for keys below it. -/
def funnelSides (requests : List (Fin n)) (t : ℕ) (x : Fin n) : List Bool :=
  (funnelOrder requests t).map fun a => decide ((x : ℕ) < (a : ℕ))

/-- **The alternation count of the access at time `t`**, the page's `κ t`. -/
def funnelAlternations (requests : List (Fin n)) (t : ℕ) : ℕ :=
  match requests[t]? with
  | none => 0
  | some x => alternationCount (funnelSides requests t x)

/-- **Wilber's funnel bound** `W2(X) = ∑ₜ κ t`.

Source: the page's alternation form. Lecomte and Weinstein's `Funnel(X)` (ESA (2020),
arXiv:1912.02858, Definition 14) counts blocks instead and so exceeds this by the number of
times with a nonempty funnel. -/
def funnelBound (requests : List (Fin n)) : ℕ :=
  ∑ t ∈ Finset.range requests.length, funnelAlternations requests t

/-- **The empty sequence has bound `0`.** -/
@[simp] theorem funnelBound_nil : funnelBound ([] : List (Fin n)) = 0 := by
  rw [funnelBound]; simp

/-- **A single access has bound `0`**: its funnel is empty, so there is nothing to
alternate. -/
@[simp] theorem funnelBound_singleton (a : Fin n) : funnelBound [a] = 0 := by
  rw [funnelBound]
  simp only [List.length_singleton, Finset.sum_range_one]
  rw [funnelAlternations]
  cases h : ([a] : List (Fin n))[0]? with
  | none => rfl
  | some x => simp [funnelSides]

/-- **The alternation count is bounded by the funnel's size**: `κ t + 1 ≤ max 1 |funnel|`,
since the funnel order lists the funnel without repetition
(`funnelOrder_nodup_and_toFinset`).

Derived here. -/
theorem funnelAlternations_lt_card {requests : List (Fin n)} {t : ℕ} {x : Fin n}
    (hx : requests[t]? = some x) :
    funnelAlternations requests t + 1 ≤ max 1 (funnel requests t).card := by
  rw [funnelAlternations, hx]
  have h := alternationCount_le (funnelSides requests t x)
  have hlen : (funnelSides requests t x).length = (funnelOrder requests t).length := by
    simp [funnelSides]
  obtain ⟨hnd, hts⟩ := funnelOrder_nodup_and_toFinset requests t
  have hcard : (funnelOrder requests t).length = (funnel requests t).card := by
    rw [← hts, List.toFinset_card_of_nodup hnd]
  rwa [hlen, hcard] at h

end Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

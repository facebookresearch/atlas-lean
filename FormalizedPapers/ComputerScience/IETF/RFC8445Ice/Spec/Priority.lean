/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# RFC 8445 §5.1.2 candidate priority and §6.1.2.3 pair priority

The recommended candidate formula (§5.1.2.1) with its parameter domains, the §5.1.2
range rule, the 64-bit pair formula (§6.1.2.3) and the checklist order. Roles are part of
the pair formula: G is the controlling agent's candidate, D the controlled agent's.
-/

namespace Ice

/-- `omega` on goals it handles without `Classical.choice`: conjunction and `↔` goals are
split, negated goals introduced, and negated conjunctions in hypotheses turned into
disjunctions. -/
scoped macro (name := omegaNc) "omega_nc" : tactic => `(tactic|
  (repeat' (first | apply And.intro | apply Iff.intro)
   all_goals (try intro)
   all_goals (try simp only [Decidable.not_and_iff_not_or_not] at *)
   all_goals omega))

/-- §6.1.1: the two ICE roles. -/
inductive Role where
  /-- The controlling agent (§6.1.1), which nominates. -/
  | controlling
  /-- The controlled agent (§6.1.1). -/
  | controlled
deriving DecidableEq, Repr

/-- The other role. -/
def Role.flip : Role → Role
  | .controlling => .controlled
  | .controlled => .controlling

/-! ## Candidate priority (§5.1.2) -/

/-! §5.1.2.2: the RECOMMENDED type preferences. -/

/-- §5.1.2.2: the recommended type preference of host candidates. -/
def typePrefHost : Nat := 126
/-- §5.1.2.2: the recommended type preference of peer-reflexive candidates. -/
def typePrefPrflx : Nat := 110
/-- §5.1.2.2: the recommended type preference of server-reflexive candidates. -/
def typePrefSrflx : Nat := 100
/-- §5.1.2.2: the recommended type preference of relayed candidates. -/
def typePrefRelay : Nat := 0

/-- §5.1.2.1: `priority = (2^24)*(type preference) + (2^8)*(local preference) +
(2^0)*(256 - component ID)`. -/
def candPriority (typePref localPref compId : Nat) : Nat :=
  16777216 * typePref + 256 * localPref + (256 - compId)

/-- §5.1.2.1 domains: type preference 0-126, local preference 0-65535, component ID
1-256. -/
def PrefsOk (typePref localPref compId : Nat) : Prop :=
  typePref ≤ 126 ∧ localPref ≤ 65535 ∧ 1 ≤ compId ∧ compId ≤ 256

/-- §5.1.2: a priority "MUST be a positive integer between 1 and (2**31 - 1)". -/
def priorityOk (p : Nat) : Bool := decide (1 ≤ p) && decide (p ≤ 2147483647)

theorem candPriority_le (t l c : Nat) (h : PrefsOk t l c) : candPriority t l c ≤ 2147483647 := by
  unfold PrefsOk at h; unfold candPriority; omega

/-- The formula reaches 0 only for type preference 0, local preference 0 and component
256, which §5.1.2's positivity rule then excludes. -/
theorem candPriority_eq_zero (t l c : Nat) (h : PrefsOk t l c) :
    candPriority t l c = 0 → t = 0 ∧ l = 0 ∧ c = 256 := by
  unfold PrefsOk at h; unfold candPriority; intro h0; omega_nc

theorem candPriority_pos (t l c : Nat) (ht : 0 < t) :
    1 ≤ candPriority t l c := by
  unfold candPriority; omega

/-- The formula is injective on its domain, so distinct (type, local preference,
component) triples give the distinct priorities §5.1.2 requires. -/
theorem candPriority_inj (t l c t' l' c' : Nat) (h : PrefsOk t l c) (h' : PrefsOk t' l' c')
    (heq : candPriority t l c = candPriority t' l' c') : t = t' ∧ l = l' ∧ c = c' := by
  unfold PrefsOk at h h'; unfold candPriority at heq; omega_nc

/-- §7.1.1: the PRIORITY a check carries is the local candidate's priority computed with
the peer-reflexive type preference. -/
def prflxPriority (localPref compId : Nat) : Nat := candPriority typePrefPrflx localPref compId

theorem prflxPriority_ok (l c : Nat) (hl : l ≤ 65535) (hc1 : 1 ≤ c) (hc : c ≤ 256) :
    priorityOk (prflxPriority l c) = true := by
  unfold priorityOk prflxPriority candPriority typePrefPrflx
  rw [decide_eq_true (by omega : 1 ≤ 16777216 * 110 + 256 * l + (256 - c)),
    decide_eq_true (by omega : 16777216 * 110 + 256 * l + (256 - c) ≤ 2147483647)]
  rfl

/-! ## Pair priority (§6.1.2.3) -/

/-- `pair priority = 2^32*MIN(G,D) + 2*MAX(G,D) + (G>D?1:0)`. -/
def pairPriority (g d : Nat) : Nat :=
  4294967296 * min g d + 2 * max g d + (if g > d then 1 else 0)

/-- The pair priority an agent computes from its local and remote candidate priorities:
G is the controlling agent's candidate. -/
def pairPriorityAs : Role → Nat → Nat → Nat
  | .controlling, l, r => pairPriority l r
  | .controlled, l, r => pairPriority r l

/-- Both agents compute the same priority for a pair: each sees the other's candidate as
remote and holds the opposite role. -/
theorem pairPriorityAs_agree (role : Role) (l r : Nat) :
    pairPriorityAs role l r = pairPriorityAs role.flip r l := by
  cases role <;> rfl

/-- For candidate priorities in the §5.1.2 range, pair priorities fit in 63 bits. -/
theorem pairPriority_lt (g d : Nat) (hg : g ≤ 2147483647) (hd : d ≤ 2147483647) :
    pairPriority g d < 9223372036854775808 := by
  unfold pairPriority
  split <;> omega

/-- The formula orders pairs first by MIN(G,D) ... -/
theorem pairPriority_lt_of_min_lt (g d g' d' : Nat) (hg : g ≤ 2147483647) (hd : d ≤ 2147483647)
    (h : min g d < min g' d') : pairPriority g d < pairPriority g' d' := by
  unfold pairPriority
  split <;> split <;> omega

/-- ... then by MAX(G,D) ... -/
theorem pairPriority_lt_of_max_lt (g d g' d' : Nat) (hm : min g d = min g' d')
    (h : max g d < max g' d') : pairPriority g d < pairPriority g' d' := by
  unfold pairPriority
  split <;> split <;> omega

/-- ... and distinct (G, D) give distinct priorities. -/
theorem pairPriority_inj (g d g' d' : Nat) (hg : g ≤ 2147483647) (hd : d ≤ 2147483647)
    (hg' : g' ≤ 2147483647) (hd' : d' ≤ 2147483647)
    (h : pairPriority g d = pairPriority g' d') : g = g' ∧ d = d' := by
  unfold pairPriority at h
  revert h
  split <;> split <;> intro h <;> omega_nc

/-- §6.1.2.3: the checklist is sorted in decreasing pair priority (ties in any order). -/
def SortedDesc {α : Type} (prio : α → Nat) (l : List α) : Prop :=
  l.Pairwise (fun a b => prio b ≤ prio a)

end Ice

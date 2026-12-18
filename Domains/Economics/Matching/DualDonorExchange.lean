/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Defs.Unbundled
public import Mathlib.Tactic.FinCases

/-!
# Blood-type model of dual-donor organ exchange

The blood-type model of dual-donor organ exchange of Ergin, Sönmez and Ünver: the four blood
types $O$, $A$, $B$, $AB$ ordered by compatibility, patients who come with two donors of their
own (triples), exchange pools counting the incompatible triples of each type, and $K$-way
exchanges, in which $K$ triples of a pool reassign their $2K$ donors so that every patient
receives organs from two donors who can donate to her.

## Main definitions

* `BloodType`: the blood types $O$, $A$, $B$, $AB$.
* `CanDonate`: blood-type compatibility $X \trianglerighteq Y$, which holds when $X = Y$, or
  $X = O$, or $Y = AB$. The order on `BloodType` has $X \le Y$ exactly when
  $Y \trianglerighteq X$, so $O$ is its greatest and $AB$ its least element, as drawn in the
  source.
* `IsCompatibleTriple`: a patient both of whose donors can donate to her.
* `ExchangePool`: a count $n(X - Y - Z)$ of triples of each type, symmetric in the two donors
  and zero on compatible types.
* `Exchange`: a $K$-way exchange in an exchange pool.

## Main statements

* `isPartialOrder_canDonate`: blood-type compatibility is a partial order.
* `Exchange.exists_ne_and_recipient_eq`: every patient of an exchange receives an organ from a
  donor of another triple.

## Implementation notes

A triple type $X - Y - Z$ lists the blood types of a patient and of her two donors. An
exchange pool has an entry $n(X - Y - Z)$ for each such ordered list, and the two orders of the
donors have equal entries. In an exchange, triple $i$ has patient type `patient i` and donor
types `donor i 0` and `donor i 1`; for each type, the triples of that type, counted in either
order of their donors, number at most its entry, so distinct indices are distinct triples of
the pool.

The source considers $K$-way exchanges for $K \ge 2$. `Exchange E K` is defined for every $K$:
for $K = 0$ it is the empty exchange, and for $K = 1$ there is none, since a patient who
receives both organs from her own donors has a compatible triple, which no pool contains
(`Exchange.two_le_of_ne_zero`).

## References

* [H. Ergin, T. Sönmez and M. U. Ünver, *Dual-Donor Organ Exchange*][ergin2017dualdonor]
-/

@[expose] public section

namespace Domains.Economics.Matching.DualDonorExchange

/-- **Blood types for dual-donor organ exchange.** The set $\mathcal B = \{O, A, B, AB\}$ of
the four human blood types.

Source: [H. Ergin, T. Sönmez and M. U. Ünver, *Dual-Donor Organ Exchange* (§2, p. 1648; §4,
p. 1656)][ergin2017dualdonor]. -/
inductive BloodType
  /-- Blood type $O$. -/
  | O
  /-- Blood type $A$. -/
  | A
  /-- Blood type $B$. -/
  | B
  /-- Blood type $AB$. -/
  | AB
  deriving DecidableEq

namespace BloodType

instance instFintype : Fintype BloodType where
  elems := {O, A, B, AB}
  complete x := by cases x <;> decide

end BloodType

/-- **Blood-type compatibility for dual-donor organ exchange.** For blood types
$X, Y \in \mathcal B = \{O, A, B, AB\}$, $X \trianglerighteq Y$ (a donor of blood type $X$ can
donate to a patient of blood type $Y$) holds exactly when $X = Y$, or $X = O$, or $Y = AB$.

Source: [H. Ergin, T. Sönmez and M. U. Ünver, *Dual-Donor Organ Exchange* (§2, pp. 1648–1649;
§4, Figure 3 and footnote 15, p. 1656)][ergin2017dualdonor]. -/
def CanDonate (X Y : BloodType) : Prop :=
  X = Y ∨ X = .O ∨ Y = .AB

instance instDecidableRelCanDonate : DecidableRel CanDonate := fun X Y =>
  inferInstanceAs (Decidable (X = Y ∨ X = .O ∨ Y = .AB))

-- Blood types ordered as in the source's Figure 3: `X ≤ Y` when `Y` can donate to `X`, so `O`
-- is the greatest and `AB` the least element.
instance BloodType.instPartialOrder : PartialOrder BloodType where
  le X Y := CanDonate Y X
  le_refl _ := Or.inl rfl
  le_trans X Y Z := by cases X <;> cases Y <;> cases Z <;> decide
  le_antisymm X Y := by cases X <;> cases Y <;> decide

theorem canDonate_iff_le {X Y : BloodType} : CanDonate X Y ↔ Y ≤ X :=
  Iff.rfl

instance BloodType.instDecidableLE : DecidableLE BloodType := fun X Y =>
  inferInstanceAs (Decidable (CanDonate Y X))

/-- **Blood-type compatibility is a partial order.** On the set $\mathcal B = \{O, A, B, AB\}$
of blood types, the relation $X \trianglerighteq Y$, which holds exactly when $X = Y$, or
$X = O$, or $Y = AB$, is reflexive, transitive and antisymmetric.

Source: [H. Ergin, T. Sönmez and M. U. Ünver, *Dual-Donor Organ Exchange* (§4, Figure 3 and
footnote 15, p. 1656)][ergin2017dualdonor]. -/
theorem isPartialOrder_canDonate : IsPartialOrder BloodType CanDonate where
  refl X := show X ≤ X from le_refl X
  trans X Y Z (hXY : Y ≤ X) (hYZ : Z ≤ Y) := show Z ≤ X from le_trans hYZ hXY
  antisymm X Y (hXY : Y ≤ X) (hYX : X ≤ Y) := le_antisymm hYX hXY

/-- **Compatible dual-donor triples.** A triple of type $X - Y - Z \in \mathcal B^3$, a patient
of blood type $X$ with two donors of blood types $Y$ and $Z$, is compatible when both donors
can donate to the patient: $Y \trianglerighteq X$ and $Z \trianglerighteq X$. Here
$\mathcal B = \{O, A, B, AB\}$ is the set of blood types, and $U \trianglerighteq V$ holds
exactly when $U = V$, or $U = O$, or $V = AB$.

Source: [H. Ergin, T. Sönmez and M. U. Ünver, *Dual-Donor Organ Exchange* (§4, condition 2 of
Definition 1 and the remark after it, pp. 1656–1657)][ergin2017dualdonor]. -/
def IsCompatibleTriple (X Y Z : BloodType) : Prop :=
  CanDonate Y X ∧ CanDonate Z X

instance instDecidableIsCompatibleTriple (X Y Z : BloodType) :
    Decidable (IsCompatibleTriple X Y Z) :=
  inferInstanceAs (Decidable (CanDonate Y X ∧ CanDonate Z X))

/-- **Dual-donor exchange pools.** An exchange pool
$E = \{n(X - Y - Z) : X - Y - Z \in \mathcal B^3\}$ assigns a nonnegative integer
$n(X - Y - Z)$ to each triple type $X - Y - Z$, a patient of blood type $X$ with two donors of
blood types $Y$ and $Z$, such that

- $n(X - Y - Z) = n(X - Z - Y)$ for all $X, Y, Z \in \mathcal B$, and
- $n(X - Y - Z) = 0$ whenever the type is compatible, that is, when $Y \trianglerighteq X$ and
  $Z \trianglerighteq X$.

The entry $n(X - Y - Z)$ counts the triples of type $X - Y - Z$ that take part. Here
$\mathcal B = \{O, A, B, AB\}$ is the set of blood types, and $U \trianglerighteq V$ holds
exactly when $U = V$, or $U = O$, or $V = AB$.

Source: [H. Ergin, T. Sönmez and M. U. Ünver, *Dual-Donor Organ Exchange* (§4, Definition 1,
p. 1656)][ergin2017dualdonor]. -/
structure ExchangePool where
  /-- The number $n(X - Y - Z)$ of triples of type $X - Y - Z$ that take part. -/
  count : BloodType → BloodType → BloodType → ℕ
  /-- The order of the two donors does not matter. -/
  count_swap : ∀ X Y Z, count X Y Z = count X Z Y
  /-- No compatible triple participates. -/
  count_eq_zero_of_isCompatibleTriple : ∀ X Y Z, IsCompatibleTriple X Y Z → count X Y Z = 0

/-- **$K$-way dual-donor exchanges.** Let $E$ be an exchange pool: a nonnegative integer
$n(X - Y - Z)$ for each type $X - Y - Z \in \mathcal B^3$ of a patient of blood type $X$ with
two donors of blood types $Y$ and $Z$, with $n(X - Y - Z) = n(X - Z - Y)$, and with
$n(X - Y - Z) = 0$ when $Y \trianglerighteq X$ and $Z \trianglerighteq X$. For a natural number
$K$, a $K$-way exchange in $E$ (for $K = 0$, the empty exchange) consists of

- $K$ triples $i \in \{0, \dots, K - 1\}$, where triple $i$ has a patient of blood type $P_i$
  and two donors $(i, 0)$ and $(i, 1)$ of blood types $D_{i,0}$ and $D_{i,1}$, such that for
  every type $X - Y - Z$ at most $n(X - Y - Z)$ of the triples $i$ have $P_i = X$ and donor
  types $Y$ and $Z$ in either order, and
- a recipient $r(i, l) \in \{0, \dots, K - 1\}$ for each of the $2K$ donors $(i, l)$, such
  that every patient $j$ receives from exactly two donors, that is, $r(i, l) = j$ for exactly
  two donors $(i, l)$, and every donor can donate to his recipient:
  $D_{i,l} \trianglerighteq P_{r(i,l)}$.

Here $\mathcal B = \{O, A, B, AB\}$ is the set of blood types, and $U \trianglerighteq V$
holds exactly when $U = V$, or $U = O$, or $V = AB$.

Source: introduced here, for the $K$-way exchanges of [H. Ergin, T. Sönmez and M. U. Ünver,
*Dual-Donor Organ Exchange* (§1, Figures 1 and 2, pp. 1647–1648; §5, p. 1657; §6,
pp. 1658–1659)][ergin2017dualdonor], which are described there in words and for $K \ge 2$. -/
structure Exchange (E : ExchangePool) (K : ℕ) where
  /-- The blood type of the patient of each triple. -/
  patient : Fin K → BloodType
  /-- The blood types of the two donors of each triple. -/
  donor : Fin K → Fin 2 → BloodType
  /-- The patient who receives the organ of each donor. -/
  recipient : Fin K → Fin 2 → Fin K
  /-- The triples are triples of the pool: at most $n(X - Y - Z)$ of them have type
  $X - Y - Z$, in either order of the donors. -/
  card_le_count : ∀ X Y Z : BloodType,
    (Finset.univ.filter fun i => patient i = X ∧
      (donor i 0 = Y ∧ donor i 1 = Z ∨ donor i 0 = Z ∧ donor i 1 = Y)).card ≤ E.count X Y Z
  /-- Every patient receives from exactly two donors. -/
  card_recipient_eq_two : ∀ j : Fin K,
    (Finset.univ.filter fun d : Fin K × Fin 2 => recipient d.1 d.2 = j).card = 2
  /-- Every donor can donate to his recipient. -/
  canDonate : ∀ i l, CanDonate (donor i l) (patient (recipient i l))

namespace Exchange

variable {E : ExchangePool} {K : ℕ}

-- The triples of an exchange are triples of the pool, so none of them is compatible.
theorem not_isCompatibleTriple (x : Exchange E K) (i : Fin K) :
    ¬ IsCompatibleTriple (x.patient i) (x.donor i 0) (x.donor i 1) := by
  intro hcomp
  have hcard := x.card_le_count (x.patient i) (x.donor i 0) (x.donor i 1)
  rw [E.count_eq_zero_of_isCompatibleTriple _ _ _ hcomp, Nat.le_zero, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff] at hcard
  exact hcard (Finset.mem_univ i) ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩

/-- **Every patient in a dual-donor exchange gets an organ from another triple.** Let $E$ be an
exchange pool: a nonnegative integer $n(X - Y - Z)$ for each type $X - Y - Z \in \mathcal B^3$
of a patient of blood type $X$ with two donors of blood types $Y$ and $Z$, with
$n(X - Y - Z) = n(X - Z - Y)$, and with $n(X - Y - Z) = 0$ when $Y \trianglerighteq X$ and
$Z \trianglerighteq X$. Consider a $K$-way exchange in $E$: triples $i \in \{0, \dots, K - 1\}$,
where triple $i$ has a patient of blood type $P_i$ and donors $(i, 0)$ and $(i, 1)$ of blood
types $D_{i,0}$ and $D_{i,1}$, at most $n(X - Y - Z)$ of them of each type $X - Y - Z$ in either
order of the donors, together with a recipient $r(i, l) \in \{0, \dots, K - 1\}$ for each
donor $(i, l)$, such that every patient receives from exactly two donors and
$D_{i,l} \trianglerighteq P_{r(i,l)}$ for every donor. Then every patient $j$ receives an
organ from a donor of a triple other than her own: $r(i, l) = j$ for some donor $(i, l)$ with
$i \ne j$. Here $\mathcal B = \{O, A, B, AB\}$ is the set of blood types, and
$U \trianglerighteq V$ holds exactly when $U = V$, or $U = O$, or $V = AB$.

Source: derived here. -/
theorem exists_ne_and_recipient_eq (x : Exchange E K) (j : Fin K) :
    ∃ i l, i ≠ j ∧ x.recipient i l = j := by
  by_contra! h
  -- The two donors who give to `j` are then `j`'s own donors `(j, 0)` and `(j, 1)`.
  have hsub : (Finset.univ.filter fun d : Fin K × Fin 2 => x.recipient d.1 d.2 = j) ⊆
      {(j, 0), (j, 1)} := by
    intro d hd
    obtain ⟨i, l⟩ := d
    have hi : i = j := by
      by_contra hij
      exact h i l hij (Finset.mem_filter.mp hd).2
    subst hi
    fin_cases l <;> simp
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [x.card_recipient_eq_two j]
    exact Finset.card_le_two)
  have h0 : x.recipient j 0 = j := by
    have : ((j, 0) : Fin K × Fin 2) ∈ Finset.univ.filter
        (fun d : Fin K × Fin 2 => x.recipient d.1 d.2 = j) := by
      rw [heq]; simp
    exact (Finset.mem_filter.mp this).2
  have h1 : x.recipient j 1 = j := by
    have : ((j, 1) : Fin K × Fin 2) ∈ Finset.univ.filter
        (fun d : Fin K × Fin 2 => x.recipient d.1 d.2 = j) := by
      rw [heq]; simp
    exact (Finset.mem_filter.mp this).2
  -- So both of `j`'s donors can donate to her, and her triple would be compatible.
  have c0 := x.canDonate j 0
  have c1 := x.canDonate j 1
  rw [h0] at c0
  rw [h1] at c1
  exact x.not_isCompatibleTriple j ⟨c0, c1⟩

-- An exchange with at least one triple has at least two, so a pool admits no `1`-way exchange.
theorem two_le_of_ne_zero (x : Exchange E K) (hK : K ≠ 0) : 2 ≤ K := by
  obtain ⟨i, -, hi, -⟩ := x.exists_ne_and_recipient_eq ⟨0, Nat.pos_of_ne_zero hK⟩
  by_contra! h
  have : K = 1 := by omega
  subst this
  exact hi (Subsingleton.elim _ _)

end Exchange

end Domains.Economics.Matching.DualDonorExchange

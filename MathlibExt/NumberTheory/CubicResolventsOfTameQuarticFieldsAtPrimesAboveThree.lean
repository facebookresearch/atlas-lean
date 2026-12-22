/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# The quartic tame field census and its cubic resolvents
-/

namespace TameQuarticResolvent
open Finset
private abbrev S :=
  Fin 24

private abbrev V :=
  Fin 4

private abbrev R :=
  Fin 3

private abbrev Pair :=
  S × S

private def act : S → V → V :=
  ![![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3], ![0, 2, 3, 1], ![0, 3, 1, 2],
    ![0, 3, 2, 1], ![1, 0, 2, 3], ![1, 0, 3, 2], ![1, 2, 0, 3], ![1, 2, 3, 0],
    ![1, 3, 0, 2], ![1, 3, 2, 0], ![2, 0, 1, 3], ![2, 0, 3, 1], ![2, 1, 0, 3],
    ![2, 1, 3, 0], ![2, 3, 0, 1], ![2, 3, 1, 0], ![3, 0, 1, 2], ![3, 0, 2, 1],
    ![3, 1, 0, 2], ![3, 1, 2, 0], ![3, 2, 0, 1], ![3, 2, 1, 0]]

private def mul : S → S → S :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
      23],
    ![1, 0, 4, 5, 2, 3, 7, 6, 10, 11, 8, 9, 18, 19, 20, 21, 22, 23, 12, 13, 14, 15, 16,
      17],
    ![2, 3, 0, 1, 5, 4, 12, 13, 14, 15, 16, 17, 6, 7, 8, 9, 10, 11, 19, 18, 22, 23, 20,
      21],
    ![3, 2, 5, 4, 0, 1, 13, 12, 16, 17, 14, 15, 19, 18, 22, 23, 20, 21, 6, 7, 8, 9, 10,
      11],
    ![4, 5, 1, 0, 3, 2, 18, 19, 20, 21, 22, 23, 7, 6, 10, 11, 8, 9, 13, 12, 16, 17, 14,
      15],
    ![5, 4, 3, 2, 1, 0, 19, 18, 22, 23, 20, 21, 13, 12, 16, 17, 14, 15, 7, 6, 10, 11, 8,
      9],
    ![6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 14, 15, 12, 13, 17, 16, 20, 21, 18, 19, 23,
      22],
    ![7, 6, 10, 11, 8, 9, 1, 0, 4, 5, 2, 3, 20, 21, 18, 19, 23, 22, 14, 15, 12, 13, 17,
      16],
    ![8, 9, 6, 7, 11, 10, 14, 15, 12, 13, 17, 16, 0, 1, 2, 3, 4, 5, 21, 20, 23, 22, 18,
      19],
    ![9, 8, 11, 10, 6, 7, 15, 14, 17, 16, 12, 13, 21, 20, 23, 22, 18, 19, 0, 1, 2, 3, 4,
      5],
    ![10, 11, 7, 6, 9, 8, 20, 21, 18, 19, 23, 22, 1, 0, 4, 5, 2, 3, 15, 14, 17, 16, 12,
      13],
    ![11, 10, 9, 8, 7, 6, 21, 20, 23, 22, 18, 19, 15, 14, 17, 16, 12, 13, 1, 0, 4, 5, 2,
      3],
    ![12, 13, 14, 15, 16, 17, 2, 3, 0, 1, 5, 4, 8, 9, 6, 7, 11, 10, 22, 23, 19, 18, 21,
      20],
    ![13, 12, 16, 17, 14, 15, 3, 2, 5, 4, 0, 1, 22, 23, 19, 18, 21, 20, 8, 9, 6, 7, 11,
      10],
    ![14, 15, 12, 13, 17, 16, 8, 9, 6, 7, 11, 10, 2, 3, 0, 1, 5, 4, 23, 22, 21, 20, 19,
      18],
    ![15, 14, 17, 16, 12, 13, 9, 8, 11, 10, 6, 7, 23, 22, 21, 20, 19, 18, 2, 3, 0, 1, 5,
      4],
    ![16, 17, 13, 12, 15, 14, 22, 23, 19, 18, 21, 20, 3, 2, 5, 4, 0, 1, 9, 8, 11, 10, 6,
      7],
    ![17, 16, 15, 14, 13, 12, 23, 22, 21, 20, 19, 18, 9, 8, 11, 10, 6, 7, 3, 2, 5, 4, 0,
      1],
    ![18, 19, 20, 21, 22, 23, 4, 5, 1, 0, 3, 2, 10, 11, 7, 6, 9, 8, 16, 17, 13, 12, 15,
      14],
    ![19, 18, 22, 23, 20, 21, 5, 4, 3, 2, 1, 0, 16, 17, 13, 12, 15, 14, 10, 11, 7, 6, 9,
      8],
    ![20, 21, 18, 19, 23, 22, 10, 11, 7, 6, 9, 8, 4, 5, 1, 0, 3, 2, 17, 16, 15, 14, 13,
      12],
    ![21, 20, 23, 22, 18, 19, 11, 10, 9, 8, 7, 6, 17, 16, 15, 14, 13, 12, 4, 5, 1, 0, 3,
      2],
    ![22, 23, 19, 18, 21, 20, 16, 17, 13, 12, 15, 14, 5, 4, 3, 2, 1, 0, 11, 10, 9, 8, 7,
      6],
    ![23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1,
      0]]

private def inv : S → S :=
  ![0, 1, 2, 4, 3, 5, 6, 7, 12, 18, 13, 19, 8, 10, 14, 20, 16, 22, 9, 11, 15, 21, 17, 23]

private def res : S → R → R :=
  ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0], ![0, 2, 1],
    ![0, 1, 2], ![2, 0, 1], ![2, 1, 0], ![1, 0, 2], ![1, 2, 0], ![1, 2, 0], ![1, 0, 2],
    ![2, 1, 0], ![2, 0, 1], ![0, 1, 2], ![0, 2, 1], ![2, 1, 0], ![2, 0, 1], ![1, 2, 0],
    ![1, 0, 2], ![0, 2, 1], ![0, 1, 2]]

private def pow (g : S) : ℕ → S
  | 0 => 0
  | n + 1 => mul g (pow g n)

private lemma table :
    (∀ g h : S, ∀ v : V, act (mul g h) v = act g (act h v)) ∧
      (∀ g : S, ∀ v : V, act (inv g) (act g v) = v) ∧
        (∀ v : V, act 0 v = v) ∧
          (∀ g h : S, (∀ v : V, act g v = act h v) → g = h) ∧
            (∀ g : S, pow g 12 = 0) ∧
              (∀ g : S,
                ∀ j : R,
                  ∀ a b : V,
                    (a.val ^^^ b.val = j.val + 1) ↔
                      ((act g a).val ^^^ (act g b).val = (res g j).val + 1)) :=
  by decide +kernel

private lemma permEquiv : ∃ e : S ≃ Equiv.Perm V, ∀ g v, e g v = act g v := by
  let f : S → Equiv.Perm V := fun g =>
    ⟨act g, act (inv g), table.2.1 g,
      by
      have t : ∀ g : S, ∀ v : V, act g (act (inv g) v) = v := by decide +kernel
      exact t g⟩
  have inj : Function.Injective f := by
    intro g h e; apply table.2.2.2.1; intro v
    exact congrArg (fun t : Equiv.Perm V => t v) e
  exact
    ⟨Equiv.ofBijective f
        ((Fintype.bijective_iff_injective_and_card f).mpr
          ⟨inj, by rw [Fintype.card_perm]; decide⟩),
      fun _ _ => rfl⟩

private lemma powerAdd (g : S) (i j : ℕ) : pow g (i + j) = mul (pow g i) (pow g j) := by
  induction i with
  | zero => apply table.2.2.2.1; intro v; rw [Nat.zero_add, pow, table.1, table.2.2.1]
  | succ i ih =>
    rw [Nat.succ_add, pow, pow, ih]; apply table.2.2.2.1; intro v
    simp only [table.1]

private lemma reducePower (g : S) (n : ℕ) : pow g n = pow g (n % 12) := by
  have per : Function.Periodic (pow g) 12 := by
    intro i; rw [powerAdd, table.2.2.2.2.1]
    apply table.2.2.2.1; intro v; rw [table.1, table.2.2.1]
  exact (per.map_mod_nat n).symm

private def conjugate (h : S) (u v : Pair) : Bool :=
  decide (mul h u.1 = mul v.1 h ∧ mul h u.2 = mul v.2 h)

private def same (u v : Pair) : Bool :=
  decide (∃ h : S, conjugate h u v = true)

private def grow (p : Pair) (t : Finset V) : Finset V :=
  t ∪ t.image (act p.1) ∪ t.image (act p.2)

private def reach (p : Pair) : Finset V :=
  (grow p)^[3] {0}

private lemma stable : ∀ p : Pair, grow p (reach p) = reach p := by decide +kernel

private lemma transit (p : Pair) :
    reach p = univ ↔
      ∀ t : Finset V, 0 ∈ t → (∀ v ∈ t, act p.1 v ∈ t ∧ act p.2 v ∈ t) → t = univ := by
  constructor
  · intro r t z closed
    have step (s : Finset V) (h : s ⊆ t) : grow p s ⊆ t := by
      intro x hx; rcases mem_union.mp hx with hx | hx
      · rcases mem_union.mp hx with u | u
        · exact h u
        · obtain ⟨v, vv, rfl⟩ := mem_image.mp u; exact (closed _ (h vv)).1
      · obtain ⟨v, vv, rfl⟩ := mem_image.mp hx; exact (closed _ (h vv)).2
    apply eq_univ_of_forall; intro x
    exact
      step _ (step _ (step _ (singleton_subset_iff.mpr z)))
        (show x ∈ reach p by rw [r]; exact mem_univ _)
  · intro h; apply h
    · change 0 ∈ grow p (grow p (grow p {0})); simp [grow]
    · intro v hv
      constructor <;> rw [← stable p] <;>
        first
        | exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hv))
        | exact mem_union_right _ (mem_image_of_mem _ hv)

private def valid (k : ℕ) (u : Pair) : Bool :=
  decide (mul u.1 u.2 = mul (pow u.2 k) u.1 ∧ reach u = univ)

private def models (p : ℕ) : Finset Pair :=
  if p % 4 = 1 then {(0, 9), (7, 16), (7, 17), (9, 0), (9, 9), (9, 16), (9, 18)}
  else {(1, 17), (7, 9), (7, 16), (9, 0), (9, 16)}

private def category (p : Pair) : ℕ × ℕ × Bool × ℕ × ℕ × ℕ :=
  let e := if p.2 = 0 then 1 else if pow p.2 2 = 0 then 2 else 4
  let G :=
    ((univ : Finset (Fin 4 × Fin 4)).image fun v =>
      mul (pow p.2 v.1.val) (pow p.1 v.2.val))
  (e, G.card, decide (∃ v ∈ G, pow v 2 ≠ 0),
    ((univ : Finset S).filter fun h => conjugate h p p).card,
    ((univ : Finset R).filter fun j => res p.2 j = j).card,
    ((univ : Finset R).filter fun j => res p.2 j = j ∧ res p.1 j = j).card)

private def representatives (k : ℕ) : Prop :=
  (∀ r ∈ models k, valid k r = true) ∧
    (∀ u ∈ (univ : Finset Pair),
      valid k u = true → ((models k).filter fun r => same u r).card = 1)

private def groups (p : Pair) : Finset S :=
  (univ : Finset (Fin 4 × Fin 4)).image fun v => mul (pow p.2 v.1.val) (pow p.1 v.2.val)

private def laws (r : Pair) : Bool :=
  let G := groups r
  decide
    (0 ∈ G ∧ r.1 ∈ G ∧ r.2 ∈ G ∧ (∀ a ∈ G, inv a ∈ G) ∧ ∀ a ∈ G, ∀ b ∈ G, mul a b ∈ G)

private def stats (k : ℕ) (t : ℕ × ℕ × Bool × ℕ × ℕ × ℕ) : ℕ :=
  ((models k).filter fun u => category u = t).card

private def hist (k : ℕ) : Prop :=
  stats k (1, 4, true, 4, 3, 1) = 1 ∧
    stats k (2, 4, true, 4, 3, 1) = 1 ∧
      stats k (2, 4, false, 4, 3, 3) = 1 ∧
        stats k (4, 4, true, 4, 1, 1) = (if k % 4 = 1 then 4 else 0) ∧
          stats k (4, 8, true, 2, 1, 1) = (if k % 4 = 1 then 0 else 2) ∧
            (models k).card = (if k % 4 = 1 then 7 else 5) ∧ ∀ u ∈ models k, laws u = true

private lemma cert1 : representatives 1 ∧ hist 1 := by
  unfold representatives hist
  decide +kernel

private lemma cert5 : representatives 5 ∧ hist 5 := by
  unfold representatives hist
  decide +kernel

private lemma cert7 : representatives 7 ∧ hist 7 := by
  unfold representatives hist
  decide +kernel

private lemma cert11 : representatives 11 ∧ hist 11 := by
  unfold representatives hist
  decide +kernel

private lemma modTwelve {p : ℕ} (pr : p.Prime) (hp : 3 < p) :
    p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have not3 : ¬3 ∣ p := fun h => (Nat.dvd_prime pr).mp h |>.elim (by decide) (by omega)
  have a : p % 12 % 2 = p % 2 := Nat.mod_mod_of_dvd _ (by decide)
  have b : p % 12 % 3 = p % 3 := Nat.mod_mod_of_dvd _ (by decide); omega

private lemma result {p : ℕ} (pr : p.Prime) (hp : 3 < p) : representatives p ∧ hist p := by
  have m : p % 12 % 4 = p % 4 := Nat.mod_mod_of_dvd _ (by decide)
  have z : models p = models (p % 12) := by simp only [models, m]
  have v (x : Pair) : valid p x = valid (p % 12) x := by
    unfold valid
    rw [reducePower _ p]
  have c : representatives (p % 12) ∧ hist (p % 12) := by
    rcases modTwelve pr hp with e | e | e | e <;> rw [e] <;>
      first
      | exact cert1
      | exact cert5
      | exact cert7
      | exact cert11
  simpa only [representatives, hist, stats, z, v, m] using c

private def weight (u : Pair) (t : ℚ) : ℚ :=
  let e : ℕ := (category u).1
  t ^ (4 - 4 / e) / ((category u).2.2.2.1 : ℚ)

private lemma changeModels (p k : ℕ) (h : p % 4 = k % 4) : models p = models k := by
  simp only [models, h]

private lemma massOne (t : ℚ) : ∑ u ∈ models 1, weight u t = 1 / 4 + t ^ 2 / 2 + t ^ 3 := by
  have h0 : weight (0, 9) t = t ^ 3 / 4 := by
    change t ^ (_ : ℕ) / ((_ : ℕ) : ℚ) = _
    rw [show 4 - 4 / (category (0, 9)).1 = 3 by decide +kernel,
      show (category (0, 9)).2.2.2.1 = 4 by
    decide +kernel]
    rfl
  have h1 : weight (7, 16) t = t ^ 2 / 4 := by
    change t ^ (_ : ℕ) / ((_ : ℕ) : ℚ) = _
    rw [show 4 - 4 / (category (7, 16)).1 = 2 by decide +kernel,
      show (category (7, 16)).2.2.2.1 = 4 by
    decide +kernel]
    rfl
  have h2 : weight (7, 17) t = t ^ 3 / 4 := by
    change t ^ (_ : ℕ) / ((_ : ℕ) : ℚ) = _
    rw [show 4 - 4 / (category (7, 17)).1 = 3 by decide +kernel,
      show (category (7, 17)).2.2.2.1 = 4 by
    decide +kernel]
    rfl
  have h3 : weight (9, 0) t = t ^ 0 / 4 := by
    change t ^ (_ : ℕ) / ((_ : ℕ) : ℚ) = _
    rw [show 4 - 4 / (category (9, 0)).1 = 0 by decide +kernel,
      show (category (9, 0)).2.2.2.1 = 4 by
    decide +kernel]
    rfl
  have h4 : weight (9, 9) t = t ^ 3 / 4 := by
    change t ^ (_ : ℕ) / ((_ : ℕ) : ℚ) = _
    rw [show 4 - 4 / (category (9, 9)).1 = 3 by decide +kernel,
      show (category (9, 9)).2.2.2.1 = 4 by
    decide +kernel]
    rfl
  have h5 : weight (9, 16) t = t ^ 2 / 4 := by
    change t ^ (_ : ℕ) / ((_ : ℕ) : ℚ) = _
    rw [show 4 - 4 / (category (9, 16)).1 = 2 by decide +kernel,
      show (category (9, 16)).2.2.2.1 = 4 by
    decide +kernel]
    rfl
  have h6 : weight (9, 18) t = t ^ 3 / 4 := by
    change t ^ (_ : ℕ) / ((_ : ℕ) : ℚ) = _
    rw [show 4 - 4 / (category (9, 18)).1 = 3 by decide +kernel,
      show (category (9, 18)).2.2.2.1 = 4 by
    decide +kernel]
    rfl
  simp [models, h0, h1, h2, h3, h4, h5, h6]; ring

private lemma massThree (t : ℚ) :
    ∑ u ∈ models 3, weight u t = 1 / 4 + t ^ 2 / 2 + t ^ 3 := by
  have h0 : weight (1, 17) t = t ^ 3 / 2 := by
    change t ^ (_ : ℕ) / ((_ : ℕ) : ℚ) = _
    rw [show 4 - 4 / (category (1, 17)).1 = 3 by decide +kernel,
      show (category (1, 17)).2.2.2.1 = 2 by
    decide +kernel]
    rfl
  have h1 : weight (7, 9) t = t ^ 3 / 2 := by
    change t ^ (_ : ℕ) / ((_ : ℕ) : ℚ) = _
    rw [show 4 - 4 / (category (7, 9)).1 = 3 by decide +kernel,
      show (category (7, 9)).2.2.2.1 = 2 by
    decide +kernel]
    rfl
  have h2 : weight (7, 16) t = t ^ 2 / 4 := by
    change t ^ (_ : ℕ) / ((_ : ℕ) : ℚ) = _
    rw [show 4 - 4 / (category (7, 16)).1 = 2 by decide +kernel,
      show (category (7, 16)).2.2.2.1 = 4 by
    decide +kernel]
    rfl
  have h3 : weight (9, 0) t = t ^ 0 / 4 := by
    change t ^ (_ : ℕ) / ((_ : ℕ) : ℚ) = _
    rw [show 4 - 4 / (category (9, 0)).1 = 0 by decide +kernel,
      show (category (9, 0)).2.2.2.1 = 4 by
    decide +kernel]
    rfl
  have h4 : weight (9, 16) t = t ^ 2 / 4 := by
    change t ^ (_ : ℕ) / ((_ : ℕ) : ℚ) = _
    rw [show 4 - 4 / (category (9, 16)).1 = 2 by decide +kernel,
      show (category (9, 16)).2.2.2.1 = 4 by
    decide +kernel]
    rfl
  simp [models, h0, h1, h2, h3, h4]; ring

private lemma mass (p : ℕ) (pr : p.Prime) (hp : 3 < p) (t : ℚ) :
    ∑ u ∈ models p, weight u t = 1 / 4 + t ^ 2 / 2 + t ^ 3 := by
  have d := modTwelve pr hp
  have e : p % 12 % 4 = p % 4 := Nat.mod_mod_of_dvd _ (by decide)
  rcases d with a | a | a | a <;> rw [a] at e <;>
    first
    | rw [changeModels p 1 (by omega)]; exact massOne t
    | rw [changeModels p 3 (by omega)]; exact massThree t

/-- **Tame quartic fields and their cubic resolvents.**
For a prime $p>3$, use the tame correspondence between quartic fields over
$\mathbf Q_p$ and transitive permutation pairs $(F,I)$ on four embeddings
up to simultaneous conjugacy, with $FI=I^pF$. Inertia generates the group
of order $e$, the residue degree is $4/e$, and the discriminant exponent
is $4-4/e$. The simultaneous centralizer gives the field automorphisms.
The cubic resolvent acts on the three partitions into two pairs.

There is one unramified cyclic field. Its resolvent is $\mathbf Q_p$ times
the unramified quadratic field. There are two fields with $(e,f)=(2,2)$:
a cyclic one with that same resolvent, and a biquadratic one with completely
split resolvent. All three have four automorphisms. If $p=1\pmod4$ there
are four totally ramified cyclic fields, each with four automorphisms.
If $p=3\pmod4$ there are two totally ramified fields with dihedral normal
closure, each with two automorphisms. Every totally ramified case has
resolvent $\mathbf Q_p$ times a ramified quadratic field. Hence there are
seven or five field classes, but weighting each class by the reciprocal
of its automorphism order gives $1/4+T^2/2+T^3$ in both cases.

Source: M. M. Wood, [Asymptotics for number fields and class groups](https://swc-math.github.io/aws/2014/2014WoodNotes.pdf#page=25),
§6 and §10.1, pp. 10–11 and 25–26. The notes give the tame relation and
discriminant weight. The quartic enumeration and resolvent types are derived. -/
public theorem cubic_resolvents_of_tame_quartic_fields_at_primes_above_three (p : ℕ)
    (pr : p.Prime) (hp : 3 < p) :
    let S := Fin 24
    let V := Fin 4
    let R := Fin 3
    let P := S × S
    ∃ (enc : S ≃ Equiv.Perm V) (m : S → S → S) (iv : S → S) (pw : S → ℕ → S) (res :
      S → R → R) (W : Finset P),
      (∀ x y : S, ∀ v : V, enc (m x y) v = enc x (enc y v)) ∧
        (∀ x : S, ∀ v : V, enc (iv x) (enc x v) = v) ∧
          (∀ v : V, enc 0 v = v) ∧
            (∀ x : S, ∀ n : ℕ, enc (pw x n) = (enc x) ^ n) ∧
              (∀ x : S,
                  ∀ j : R,
                    ∀ a b : V,
                      (a.val ^^^ b.val = j.val + 1 ↔
                        (enc x a).val ^^^ (enc x b).val = (res x j).val + 1)) ∧
                (let sim (h : S) (u v : P) := m h u.1 = m v.1 h ∧ m h u.2 = m v.2 h
                let conj (u v : P) := ∃ h : S, sim h u v
                let good (u : P) :=
                  m u.1 u.2 = m (pw u.2 p) u.1 ∧
                    ∀ t : Finset V,
                      0 ∈ t → (∀ v ∈ t, enc u.1 v ∈ t ∧ enc u.2 v ∈ t) → t = univ
                let G (u : P) :=
                  (univ : Finset (Fin 4 × Fin 4)).image fun a =>
                    m (pw u.2 a.1.val) (pw u.1 a.2.val)
                let E (u : P) : ℕ := if u.2 = 0 then 1 else if pw u.2 2 = 0 then 2 else 4
                let A (u : P) := ((univ : Finset S).filter fun h => sim h u u).card
                let N (e g : ℕ) (cyclic : Bool) (a i f : ℕ) :=
                  (W.filter fun u =>
                      (E u, (G u).card, decide (∃ v ∈ G u, pw v 2 ≠ 0), A u,
                          ((univ : Finset R).filter fun j => res u.2 j = j).card,
                          ((univ : Finset R).filter fun j =>
                              res u.2 j = j ∧ res u.1 j = j).card) =
                        (e, g, cyclic, a, i, f)).card
                (∀ r ∈ W, good r) ∧
                  (∀ u : P, good u → (W.filter fun r => conj u r).card = 1) ∧
                    (∀ r ∈ W,
                        0 ∈ G r ∧
                          r.1 ∈ G r ∧
                            r.2 ∈ G r ∧
                              (∀ a ∈ G r, iv a ∈ G r) ∧
                                ∀ a ∈ G r, ∀ b ∈ G r, m a b ∈ G r) ∧
                      N 1 4 true 4 3 1 = 1 ∧
                        N 2 4 true 4 3 1 = 1 ∧
                          N 2 4 false 4 3 3 = 1 ∧
                            N 4 4 true 4 1 1 = (if p % 4 = 1 then 4 else 0) ∧
                              N 4 8 true 2 1 1 = (if p % 4 = 1 then 0 else 2) ∧
                                W.card = (if p % 4 = 1 then 7 else 5) ∧
                                  ∀ t : ℚ,
                                    ∑ r ∈ W, t ^ (4 - 4 / E r) / (A r : ℚ) =
                                      1 / 4 + t ^ 2 / 2 + t ^ 3) := by
  intro S V R P; obtain ⟨enc, encAct⟩ := permEquiv
  refine ⟨enc, mul, inv, pow, res, models p, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [encAct] using table.1
  · simpa only [encAct] using table.2.1
  · simpa only [encAct] using table.2.2.1
  · intro x n
    induction n with
    | zero => ext v; rw [pow_zero, encAct, pow, table.2.2.1]; rfl
    | succ n ih =>
      ext v
      rw [pow_succ', Equiv.Perm.mul_apply, ← ih, encAct, encAct, encAct, pow, table.1]
  · simpa only [encAct] using table.2.2.2.2.2
  · intro sim conj good G E A N
    obtain ⟨⟨every, unique⟩, h⟩ := result pr hp; obtain ⟨a, b, c, d, e, f, g⟩ := h
    have tr (u : P) : good u ↔ valid p u = true := by
      dsimp only [good, valid, S, V, P]
      rw [decide_eq_true_eq, transit]; simp only [encAct]
    have si (x y : P) : conj x y ↔ same x y = true := by
      dsimp only [conj, sim, same, conjugate, S, V, P]; simp only [decide_eq_true_eq]
    have aut (u : P) : A u = (category u).2.2.2.1 := by
      dsimp only [A, category, conjugate, sim, S]; simp only [decide_eq_true_eq]
    have count (e g : ℕ) (cy : Bool) (a i f : ℕ) :
      N e g cy a i f = stats p (e, g, cy, a, i, f) := by
      dsimp only [N, stats, category, E, G]; simp_rw [aut]; rfl
    simp only [count]
    refine ⟨fun r hr => (tr r).mpr (every r hr), ?_, ?_, a, b, c, d, e, f, ?_⟩
    · intro u hu; simpa only [si] using unique u (mem_univ _) ((tr u).mp hu)
    · intro r hr; exact of_decide_eq_true (g r hr)
    · intro t; have deg (u : P) : E u = (category u).1 := rfl
      simpa only [aut, deg, weight] using mass p pr hp t


end TameQuarticResolvent

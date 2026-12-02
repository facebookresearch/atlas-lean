/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Int.Basic
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Characteristic numbers in the generalized Markov tree

For a middle Farey fraction strictly between zero and one, the characteristic number satisfies
the positive-sign congruence modulo the middle generalized Markov number.

Farey triples are preserved by both mediant steps, and the vertices of the Farey tree are
strictly ordered by cross multiplication. Each positive coprime numerator and denominator
occurs in the middle at a unique path, recovered by subtracting the smaller coordinate from
the larger. The triple condition uses absolute determinants, as in Definition 3.21.

## References

* Yasuaki Gyoda and Shuhei Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
  Are Prime Powers*, INTEGERS 26 (2026), Article A91, pp. 1–27, Sections 1.2, 2 and 4,
  and Proposition 3.22 (p. 17). <https://math.colgate.edu/~integers/aa91/aa91.pdf#page=17>
* Martin Aigner, *Markov’s Theorem and 100 Years of the Uniqueness Conjecture: A Mathematical
  Journey from Irrational Numbers to Perfect Matchings*, Springer, Cham (2013), Section 3.2.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Generalized Markov triple.** For a natural number $k$, a $k$-generalized Markov triple
is a triple $(a, b, c)$ of positive integers satisfying the $k$-generalized Markov equation
$\mathrm{GME}(k)$:
$$a^2 + b^2 + c^2 + k(bc + ca + ab) = (3 + 3k)abc.$$
For $k = 0$ these are the classical Markov triples.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Section 1.2. -/
public def IsGenMarkovTriple (k a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧
    a ^ 2 + b ^ 2 + c ^ 2 + k * (b * c + c * a + a * b) = (3 + 3 * k) * a * b * c

/-- **$(1, 1, 1)$ is a generalized Markov triple.** For every natural number $k$, the triple
$(1, 1, 1)$ is a $k$-generalized Markov triple.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Section 1.2. -/
public theorem isGenMarkovTriple_one_one_one (k : ℕ) : IsGenMarkovTriple k 1 1 1 := by
  refine ⟨Nat.one_pos, Nat.one_pos, Nat.one_pos, ?_⟩
  ring

/-- **The Markov triple $(1, 1, 2)$.** The triple $(1, 1, 2)$ is a $0$-generalized Markov
triple, that is, a classical Markov triple: $1^2 + 1^2 + 2^2 = 3 \cdot 1 \cdot 1 \cdot 2$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Section 1.1. -/
public theorem isGenMarkovTriple_zero_one_one_two : IsGenMarkovTriple 0 1 1 2 := by
  refine ⟨Nat.one_pos, Nat.one_pos, Nat.two_pos, ?_⟩
  norm_num

/-- **Vieta jumping of generalized Markov triples.** For a natural number $k$, the left Vieta
jumping sends a triple $(a, b, c)$ of natural numbers to
$(a, \lfloor (a^2 + kab + b^2)/c \rfloor, b)$ and the right Vieta jumping sends it to
$(b, \lfloor (b^2 + kbc + c^2)/a \rfloor, c)$, where division by $0$ gives $0$. The left jumping
is indexed by the boolean value false and the right one by true.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Section 2. -/
public def genMarkovVieta (k : ℕ) : Bool → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | false, (a, b, c) => (a, (a ^ 2 + k * a * b + b ^ 2) / c, b)
  | true, (a, b, c) => (b, (b ^ 2 + k * b * c + c ^ 2) / a, c)

/-- **Left Vieta jumping.** For natural numbers $k,a,b,c$, the left Vieta jumping of
$(a,b,c)$ is $(a, \lfloor (a^2 + kab + b^2)/c \rfloor, b)$, where division by $0$ gives $0$. -/
public theorem genMarkovVieta_false (k a b c : ℕ) :
    genMarkovVieta k false (a, b, c) = (a, (a ^ 2 + k * a * b + b ^ 2) / c, b) := rfl

/-- **Right Vieta jumping.** For natural numbers $k,a,b,c$, the right Vieta jumping of
$(a,b,c)$ is $(b, \lfloor (b^2 + kbc + c^2)/a \rfloor, c)$, where division by $0$ gives $0$. -/
public theorem genMarkovVieta_true (k a b c : ℕ) :
    genMarkovVieta k true (a, b, c) = (b, (b ^ 2 + k * b * c + c ^ 2) / a, c) := rfl

/-- **The wide generalized Markov tree.** Fix a natural number $k$. The wide $k$-generalized
Markov tree $\mathrm{WMT}(k)$ is the binary tree of triples of natural numbers with root
$(1, 1, 1)$ in which a vertex $(a, b, c)$ has left child
$(a, \lfloor (a^2 + kab + b^2)/c \rfloor, b)$ and right child
$(b, \lfloor (b^2 + kbc + c^2)/a \rfloor, c)$, the left and right Vieta jumpings. For a path $w$,
a finite sequence of left and right steps, the vertex of $\mathrm{WMT}(k)$ at $w$ is the triple
reached from the root by taking the steps of $w$ in order; the empty path gives the root.

The quotients are divisions of natural numbers, rounded down, with division by $0$ giving $0$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Section 2. -/
public def wideGenMarkovTree (k : ℕ) (w : List Bool) : ℕ × ℕ × ℕ :=
  w.foldl (fun t d => genMarkovVieta k d t) (1, 1, 1)

/-- **Generalized Markov tree.** For a natural number $k$ and a finite sequence $w$ of left and
right steps, the vertex of the $k$-generalized Markov tree $MT(k)$ at $w$ is the vertex of the
wide $k$-generalized Markov tree $WMT(k)$ reached from its root by one left step followed by the
steps of $w$ in order. Thus $MT(k)$ is the full subtree of $WMT(k)$ rooted at the left child of
the root.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Section 2. -/
public def genMarkovTree (k : ℕ) (w : List Bool) : ℕ × ℕ × ℕ :=
  wideGenMarkovTree k (false :: w)

/-- **Root of the wide generalized Markov tree.** For any natural number $k$, the empty path
in $\mathrm{WMT}(k)$ gives $(1,1,1)$. -/
public theorem wideGenMarkovTree_nil (k : ℕ) : wideGenMarkovTree k [] = (1, 1, 1) := rfl

/-- **Both first branches give the generalized Markov tree.** For every natural number $k$,
first direction $d$ and continuation $w$, the vertex of $\mathrm{WMT}(k)$ at $d$ followed by $w$
is the vertex of $MT(k)$ at $w$. -/
public theorem wideGenMarkovTree_cons (k : ℕ) (d : Bool) (w : List Bool) :
    wideGenMarkovTree k (d :: w) = genMarkovTree k w := by
  cases d with
  | false => rfl
  | true =>
    simp only [genMarkovTree, wideGenMarkovTree, List.foldl_cons, genMarkovVieta_true,
      genMarkovVieta_false]

/-- **Children in the wide generalized Markov tree are Vieta jumpings.** For every natural
number $k$, every path $w$ and every direction $d$ (left or right), the vertex of the wide
$k$-generalized Markov tree $\mathrm{WMT}(k)$ at the path $w$ followed by one step in direction
$d$ is the image of the vertex at $w$ under the Vieta jumping in direction $d$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Section 2. -/
public theorem wideGenMarkovTree_append_singleton (k : ℕ) (w : List Bool) (d : Bool) :
    wideGenMarkovTree k (w ++ [d]) = genMarkovVieta k d (wideGenMarkovTree k w) := by
  simp [wideGenMarkovTree, List.foldl_append]

/-- **Root of the generalized Markov tree.** For every natural number $k$, the root of the
$k$-generalized Markov tree $MT(k)$, its vertex at the empty path, is $(1, k + 2, 1)$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Section 4. -/
public theorem genMarkovTree_nil (k : ℕ) : genMarkovTree k [] = (1, k + 2, 1) := by
  simp only [genMarkovTree, wideGenMarkovTree, List.foldl_cons, List.foldl_nil, genMarkovVieta]
  congr 2
  rw [Nat.div_one]
  ring

/-- **Left child of the root of the classical Markov tree.** For $k = 0$, the vertex of the
Markov tree $MT(0)$ reached from the root by one left step is $(1, 5, 2)$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Section 2. -/
public theorem genMarkovTree_zero_false : genMarkovTree 0 [false] = (1, 5, 2) := by
  decide

/-- **One Farey tree step.** For a triple of pairs of natural numbers, take the left two
pairs when the direction is false, and the right two when it is true. Return those pairs
as endpoints, with their componentwise sum in the middle. -/
public def fareyTreeStep (T : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) (d : Bool) :
    (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) :=
  match d, T with
  | false, (x, y, _) => (x, (x.1 + y.1, x.2 + y.2), y)
  | true, (_, y, z) => (y, (y.1 + z.1, y.2 + z.2), z)

/-- **The Farey tree.** Write a fraction $n/d$, with $n$ and $d$ natural numbers, for the pair
$(n, d)$, so that $1/0$ stands for $\infty$. The Farey tree $\mathrm{FT}$ is the infinite binary
tree of triples of fractions with root $(0/1, 1/1, 1/0)$ in which a vertex $(a/b, c/d, e/f)$
has left child $(a/b, (a+c)/(b+d), c/d)$ and right child $(c/d, (c+e)/(d+f), e/f)$. For a path
$w$, a finite sequence of left and right moves, this gives the vertex of $\mathrm{FT}$ reached
from the root by making the moves of $w$ in order.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Section 3.2. -/
public def fareyTree (w : List Bool) : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) :=
  w.foldl fareyTreeStep ((0, 1), (1, 1), (1, 0))

/-- **Left child of the root of the Farey tree.** The left child of the root $(0/1, 1/1, 1/0)$
of the Farey tree is $(0/1, 1/2, 1/1)$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Section 4. -/
public theorem fareyTree_false : fareyTree [false] = ((0, 1), (1, 2), (1, 1)) := by
  decide

-- The empty-path equation exposes the root for computations with the tree.
public theorem fareyTree_nil : fareyTree [] = ((0, 1), (1, 1), (1, 0)) := rfl

/-- **Last-step recursion for the Farey tree.** Appending a left step to a path takes the
mediant of its left and middle entries, and appending a right step takes the mediant of its
middle and right entries. The two entries used to form the mediant become the endpoints. -/
public theorem fareyTree_append_singleton (w : List Bool) (d : Bool) :
    fareyTree (w ++ [d]) =
      let (x, y, z) := fareyTree w
      if d then (y, (y.1 + z.1, y.2 + z.2), z) else (x, (x.1 + y.1, x.2 + y.2), y) := by
  simp only [fareyTree, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases d <;> rfl

/-- **Farey triples.** Write a pair $(a, b)$ of natural numbers as the fraction $a/b$, so that
$1/0$ is allowed. Three such fractions $(a/b, c/d, e/f)$ form a Farey triple if
$\gcd(a, b) = \gcd(c, d) = \gcd(e, f) = 1$ and
$$|ad - bc| = |cf - de| = |eb - fa| = 1,$$
where the differences are taken in $\mathbb{Z}$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Section 3.2. -/
public def IsFareyTriple (x y z : ℕ × ℕ) : Prop :=
  Nat.Coprime x.1 x.2 ∧ Nat.Coprime y.1 y.2 ∧ Nat.Coprime z.1 z.2 ∧
    |(x.1 : ℤ) * y.2 - x.2 * y.1| = 1 ∧ |(y.1 : ℤ) * z.2 - y.2 * z.1| = 1 ∧
    |(z.1 : ℤ) * x.2 - z.2 * x.1| = 1

/-- **The triple $(0/1, 1/1, 1/0)$ is a Farey triple.** The fractions $0/1$, $1/1$ and $1/0$,
given as the pairs of natural numbers $(0, 1)$, $(1, 1)$ and $(1, 0)$, form a Farey triple.

This triple is the root of the Farey tree.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Section 3.2. -/
public theorem isFareyTriple_root : IsFareyTriple (0, 1) (1, 1) (1, 0) := by
  unfold IsFareyTriple
  decide

private def fareyDet (x y : ℕ × ℕ) : ℤ := (x.1 : ℤ) * y.2 - x.2 * y.1

private theorem fareyDet_neg_iff {x y : ℕ × ℕ} :
    fareyDet x y < 0 ↔ x.1 * y.2 < y.1 * x.2 := by
  rw [fareyDet, sub_neg, mul_comm (x.2 : ℤ)]
  exact_mod_cast Iff.rfl

private theorem fareyDet_swap (x y : ℕ × ℕ) : fareyDet y x = -fareyDet x y := by
  unfold fareyDet
  ring

private theorem fareyDet_mediant (x y : ℕ × ℕ) :
    fareyDet x (x + y) = fareyDet x y ∧ fareyDet (x + y) y = fareyDet x y := by
  constructor <;> simp only [fareyDet, Prod.fst_add, Prod.snd_add, Nat.cast_add] <;> ring

private theorem coprime_of_abs_fareyDet_eq_one {x y : ℕ × ℕ} (h : |fareyDet x y| = 1) :
    Nat.Coprime x.1 x.2 := by
  have hd : (↑(x.1.gcd x.2) : ℤ) ∣ fareyDet x y := by
    exact dvd_sub (dvd_mul_of_dvd_left (by exact_mod_cast Nat.gcd_dvd_left x.1 x.2) _)
      (dvd_mul_of_dvd_left (by exact_mod_cast Nat.gcd_dvd_right x.1 x.2) _)
  have ha := Int.natAbs_dvd_natAbs.mpr hd
  have h1 : (fareyDet x y).natAbs = 1 := by
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_natAbs, h, Nat.cast_one]
  rw [Int.natAbs_natCast, h1] at ha
  exact Nat.dvd_one.mp ha

/-- **Characterization by the three determinants.** Three pairs of natural numbers form a
Farey triple exactly when all three cyclic determinants have absolute value one. No separate
coprimality tests are needed. -/
public theorem isFareyTriple_iff (x y z : ℕ × ℕ) :
    IsFareyTriple x y z ↔
      |(x.1 : ℤ) * y.2 - x.2 * y.1| = 1 ∧ |(y.1 : ℤ) * z.2 - y.2 * z.1| = 1 ∧
      |(z.1 : ℤ) * x.2 - z.2 * x.1| = 1 := by
  change IsFareyTriple x y z ↔ |fareyDet x y| = 1 ∧ |fareyDet y z| = 1 ∧ |fareyDet z x| = 1
  constructor
  · exact fun h => h.2.2.2
  · rintro ⟨hxy, hyz, hzx⟩
    exact ⟨coprime_of_abs_fareyDet_eq_one hxy, coprime_of_abs_fareyDet_eq_one hyz,
      coprime_of_abs_fareyDet_eq_one hzx, hxy, hyz, hzx⟩

private theorem isFareyTriple_mediant {x y : ℕ × ℕ} (h : |fareyDet x y| = 1) :
    IsFareyTriple x (x + y) y := by
  obtain ⟨hl, hr⟩ := fareyDet_mediant x y
  have hswap : |fareyDet y x| = 1 := by rw [fareyDet_swap, abs_neg, h]
  apply (isFareyTriple_iff ..).mpr
  change |fareyDet x (x + y)| = 1 ∧ |fareyDet (x + y) y| = 1 ∧ |fareyDet y x| = 1
  rw [hl, hr]
  exact ⟨h, h, hswap⟩

-- The middle entry is the mediant, and the endpoint determinant is oriented.
private theorem fareyTree_mediant_det (w : List Bool) :
    (fareyTree w).2.1 = (fareyTree w).1 + (fareyTree w).2.2 ∧
      fareyDet (fareyTree w).1 (fareyTree w).2.2 = -1 := by
  induction w using List.reverseRecOn with
  | nil => rw [fareyTree_nil]; decide
  | append_singleton w d ih =>
    rw [fareyTree_append_singleton]
    generalize fareyTree w = t at ih ⊢
    obtain ⟨x, y, z⟩ := t
    obtain ⟨hm, hd⟩ := ih
    change y = x + z at hm
    subst y
    obtain ⟨hl, hr⟩ := fareyDet_mediant x z
    cases d
    · exact ⟨rfl, hl.trans hd⟩
    · exact ⟨rfl, hr.trans hd⟩

-- A path specifies the coefficients of the right and left endpoints, respectively.
private def fareyPathPair : List Bool → ℕ × ℕ
  | [] => (1, 1)
  | false :: w => ((fareyPathPair w).1, (fareyPathPair w).1 + (fareyPathPair w).2)
  | true :: w => ((fareyPathPair w).1 + (fareyPathPair w).2, (fareyPathPair w).2)

private theorem fareyPathPair_pos (w : List Bool) :
    0 < (fareyPathPair w).1 ∧ 0 < (fareyPathPair w).2 := by
  induction w with
  | nil => decide
  | cons d w ih =>
    cases d <;> simp only [fareyPathPair] <;> omega

private theorem fareyTree_middle_eq_fareyPathPair (w : List Bool) :
    (fareyTree w).2.1 = fareyPathPair w := by
  -- Run the same path between arbitrary endpoints, with their mediant in the middle.
  suffices h : ∀ (x z : ℕ × ℕ),
      (w.foldl fareyTreeStep (x, x + z, z)).2.1 =
        ((fareyPathPair w).2 • x + (fareyPathPair w).1 • z) by
    change (w.foldl fareyTreeStep ((0, 1), (0, 1) + (1, 0), (1, 0))).2.1 = _
    rw [h (0, 1) (1, 0)]
    ext <;> simp
  induction w with
  | nil => intro x z; simp [fareyPathPair]
  | cons d w ih =>
    intro x z
    cases d
    · rw [List.foldl_cons]
      change (w.foldl fareyTreeStep (x, x + (x + z), x + z)).2.1 = _
      rw [ih x (x + z)]
      simp [fareyPathPair, smul_add, add_smul, add_assoc, add_comm, add_left_comm]
    · rw [List.foldl_cons]
      change (w.foldl fareyTreeStep (x + z, x + z + z, z)).2.1 = _
      rw [ih (x + z) z]
      simp [fareyPathPair, smul_add, add_smul, add_comm, add_left_comm]

-- A nonempty path is forced into its first branch by the strict coordinate inequality.
private theorem existsUnique_fareyPathPair_step (d : Bool) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : ∃! w, fareyPathPair w = (a, b)) :
    ∃! w, fareyPathPair w = if d then (a + b, b) else (a, a + b) := by
  obtain ⟨w, hw, hu⟩ := h
  refine ⟨d :: w, by cases d <;> simp [fareyPathPair, hw], ?_⟩
  intro v hv
  cases v with
  | nil => cases d <;> simp [fareyPathPair] at hv <;> omega
  | cons e v =>
    have hp := fareyPathPair_pos v
    have hd : e = d := by
      cases d <;> cases e <;> simp [fareyPathPair] at hv ⊢ <;> omega
    subst e
    have he : fareyPathPair v = (a, b) := by
      apply Prod.ext <;> cases d <;> simp [fareyPathPair] at hv <;> omega
    exact congrArg (d :: ·) (hu v he)

private theorem existsUnique_fareyPathPair (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) : ∃! w, fareyPathPair w = (a, b) := by
  induction hn : a + b using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    rcases lt_trichotomy a b with hab | rfl | hba
    · have hp : 0 < b - a := by omega
      have h := ih (a + (b - a)) (by omega) a (b - a) ha hp
        ((Nat.coprime_sub_self_right hab.le).mpr hc) rfl
      simpa [Nat.add_sub_of_le hab.le] using existsUnique_fareyPathPair_step false ha hp h
    · have ha1 : a = 1 := by simpa [Nat.Coprime] using hc
      subst a
      refine ⟨[], rfl, ?_⟩
      intro v hv
      cases v with
      | nil => rfl
      | cons d v =>
        have hp := fareyPathPair_pos v
        cases d <;> simp only [fareyPathPair, Prod.mk.injEq] at hv <;> omega
    · have hp : 0 < a - b := by omega
      have h := ih ((a - b) + b) (by omega) (a - b) b hp hb
        ((Nat.coprime_sub_self_left hba.le).mpr hc) rfl
      simpa [Nat.sub_add_cancel hba.le] using existsUnique_fareyPathPair_step true hp hb h

/-- **Basic properties of the Farey tree.** Write a fraction $a/b$, with $a$ and $b$ natural
numbers, for the pair $(a, b)$, so that $1/0$ stands for $\infty$, and compare fractions by
cross multiplication: $a/b < c/d$ means $ad < cb$. (1) If $(a/b, c/d, e/f)$ is a Farey triple,
then so are $(a/b, (a+c)/(b+d), c/d)$ and $(c/d, (c+e)/(d+f), e/f)$; and the vertex of the
Farey tree reached along every path is a Farey triple. (2) For all coprime positive natural
numbers $a$ and $b$ there is exactly one path along which the vertex of the Farey tree has
second entry $a/b$. (3) Every vertex $(a/b, c/d, e/f)$ of the Farey tree satisfies
$a/b < c/d < e/f$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Proposition 3.22 (citing Aigner,
Section 3.2). -/
public theorem fareyTree_properties :
    (∀ x y z, IsFareyTriple x y z →
      IsFareyTriple x (x.1 + y.1, x.2 + y.2) y ∧ IsFareyTriple y (y.1 + z.1, y.2 + z.2) z) ∧
    (∀ w, IsFareyTriple (fareyTree w).1 (fareyTree w).2.1 (fareyTree w).2.2) ∧
    (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → ∃! w, (fareyTree w).2.1 = (a, b)) ∧
    ∀ w, (fareyTree w).1.1 * (fareyTree w).2.1.2 < (fareyTree w).2.1.1 * (fareyTree w).1.2 ∧
      (fareyTree w).2.1.1 * (fareyTree w).2.2.2 < (fareyTree w).2.2.1 * (fareyTree w).2.1.2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z h
    obtain ⟨hxy, hyz, _⟩ := (isFareyTriple_iff ..).mp h
    exact ⟨isFareyTriple_mediant hxy, isFareyTriple_mediant hyz⟩
  · intro w
    obtain ⟨hm, hd⟩ := fareyTree_mediant_det w
    rw [hm]
    exact isFareyTriple_mediant (by rw [hd, abs_neg, abs_one])
  · intro a b ha hb hc
    simpa only [fareyTree_middle_eq_fareyPathPair] using existsUnique_fareyPathPair a b ha hb hc
  · intro w
    obtain ⟨hm, hd⟩ := fareyTree_mediant_det w
    obtain ⟨hl, hr⟩ := fareyDet_mediant (fareyTree w).1 (fareyTree w).2.2
    rw [hm]
    rw [hd] at hl hr
    exact ⟨fareyDet_neg_iff.mp (hl.trans_lt (by decide)),
      fareyDet_neg_iff.mp (hr.trans_lt (by decide))⟩

/-- **Characteristic number.** For natural numbers $m_r$, $m_t$, $m_s$, a natural number $x$ is
a characteristic number of $(m_r, m_t, m_s)$ when $0 < x < m_t/2$ and
$m_r x \equiv \pm m_s \pmod{m_t}$, that is, $m_t$ divides $m_r x - m_s$ or $m_r x + m_s$ in
$\mathbb{Z}$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Definition 4.3. -/
public def IsGenMarkovCharNumber (mr mt ms x : ℕ) : Prop :=
  0 < x ∧ 2 * x < mt ∧ ((mt : ℤ) ∣ mr * x - ms ∨ (mt : ℤ) ∣ mr * x + ms)

/-- **Characteristic number from a centered representative.** Let $a,b,c,u$ be natural
numbers with $a$ and $b$ coprime. If integers $p,q$ satisfy $aq-bp=c$ and $2|q|\le b$,
then $u$ is a characteristic number of $(a,b,c)$ exactly when $0<u$, $2u<b$ and $u=|q|$.
In particular, the boundary values $|q|=0$ and $2|q|=b$ yield no characteristic number. -/
public theorem isGenMarkovCharNumber_iff_eq_abs {a b c u : ℕ} {p q : ℤ}
    (hcop : IsCoprime (a : ℤ) b) (he : (a : ℤ) * q - b * p = c) (hq : 2 * |q| ≤ b) :
    IsGenMarkovCharNumber a b c u ↔ 0 < u ∧ 2 * u < b ∧ (u : ℤ) = |q| := by
  constructor
  · rintro ⟨hu, hb, hs⟩
    have cancel (r : ℤ) (hr : |r| = |q|) (hd : (b : ℤ) ∣ (a : ℤ) * ((u : ℤ) - r)) :
        (u : ℤ) = |q| := by
      have hb' : 2 * (u : ℤ) < b := by exact_mod_cast hb
      have hsmall : |(u : ℤ) - r| < b := (abs_sub _ _).trans_lt (by
        rw [abs_of_nonneg (Int.natCast_nonneg u), hr]
        omega)
      have hzero := Int.eq_zero_of_abs_lt_dvd (hcop.symm.dvd_of_dvd_mul_left hd) hsmall
      rw [← hr, ← sub_eq_zero.mp hzero, abs_of_nonneg (Int.natCast_nonneg u)]
    refine ⟨hu, hb, ?_⟩
    rcases hs with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact cancel q rfl ⟨z - p, by linear_combination hz - he⟩
    · exact cancel (-q) (abs_neg _) ⟨z + p, by linear_combination hz + he⟩
  · rintro ⟨hu, hb, huq⟩
    refine ⟨hu, hb, ?_⟩
    by_cases hq0 : 0 ≤ q
    · rw [abs_of_nonneg hq0] at huq
      exact Or.inl ⟨p, by rw [huq]; linear_combination he⟩
    · rw [abs_of_neg (lt_of_not_ge hq0)] at huq
      exact Or.inr ⟨-p, by rw [huq]; linear_combination -he⟩

/-- **Characteristic number of $(1, 5, 2)$.** The number $2$ is a characteristic number of
$(m_r, m_t, m_s) = (1, 5, 2)$: indeed $0 < 2 < 5/2$ and $1 \cdot 2 \equiv 2 \pmod 5$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Definition 4.3. -/
public theorem isGenMarkovCharNumber_one_five_two : IsGenMarkovCharNumber 1 5 2 2 := by
  refine ⟨by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩⟩

end

namespace genMarkovCharNumber_dvd_sub

-- The endpoints carry fractions p/a and q/c in [0, 1/2]. Their cross difference
-- is the opposite Markov number d. Splitting this interval constructs the desired residue.
private def Edge (a c d : ℕ) : Prop :=
  IsCoprime (a : ℤ) c ∧ ∃ p q : ℤ, 0 ≤ p ∧ 2 * q ≤ c ∧ a * q - c * p = d

private def Vertex (k : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  IsGenMarkovTriple k t.1 t.2.1 t.2.2 ∧ Edge t.1 t.2.1 t.2.2 ∧ Edge t.2.1 t.2.2 t.1

-- The opposite entries are the two roots of the Markov equation in its middle variable.
private theorem vieta_product {k a d c : ℕ} (h : IsGenMarkovTriple k a d c) :
    let b := (a ^ 2 + k * a * c + c ^ 2) / d
    b * d = a ^ 2 + k * a * c + c ^ 2 ∧ IsGenMarkovTriple k a b c := by
  obtain ⟨ha, hd, hc, he⟩ := h
  intro b
  have hsum : a ^ 2 + k * a * c + c ^ 2 + (d + k * (a + c)) * d =
      (3 + 3 * k) * a * c * d := by linarith only [he]
  have hdiv : d ∣ a ^ 2 + k * a * c + c ^ 2 := by
    apply (Nat.dvd_add_iff_left (dvd_mul_left d (d + k * (a + c)))).mpr
    rw [hsum]
    exact dvd_mul_left ..
  have hprod : b * d = a ^ 2 + k * a * c + c ^ 2 := Nat.div_mul_cancel hdiv
  have hroots : b + d + k * (a + c) = (3 + 3 * k) * a * c := by
    apply mul_right_cancel₀ hd.ne'
    linarith only [hprod, hsum]
  refine ⟨hprod, ha, ?_, hc, ?_⟩
  · apply Nat.pos_of_mul_pos_right (b := d)
    rw [hprod]
    positivity
  · linarith only [congrArg (b * ·) hroots, hprod]

private theorem vertex_of_edge {k a d c : ℕ} (h : IsGenMarkovTriple k a d c) (edge : Edge a c d) :
    Vertex k (a, (a ^ 2 + k * a * c + c ^ 2) / d, c) := by
  let b := (a ^ 2 + k * a * c + c ^ 2) / d
  obtain ⟨hprod, ht⟩ : b * d = a ^ 2 + k * a * c + c ^ 2 ∧ IsGenMarkovTriple k a b c :=
    vieta_product h
  obtain ⟨cop, p, q, hp, hq, hdet⟩ := edge
  have he : (b : ℤ) * d = (a : ℤ) ^ 2 + k * a * c + (c : ℤ) ^ 2 := by exact_mod_cast hprod
  -- Multiplying by c clears the congruence for the new numerator v. Coprimality cancels c.
  have hdiv : (a : ℤ) ∣ b * p + c := by
    apply cop.dvd_of_dvd_mul_left
    refine ⟨(b : ℤ) * q - a - k * c, ?_⟩
    linear_combination -(b : ℤ) * hdet - he
  obtain ⟨v, hv⟩ := hdiv
  have hleft : (a : ℤ) * v - b * p = c := by linarith only [hv]
  have ha : (0 : ℤ) < a := by exact_mod_cast ht.1
  have hb : (0 : ℤ) < b := by exact_mod_cast ht.2.1
  have hc : (0 : ℤ) < c := by exact_mod_cast ht.2.2.1
  have hright : (b : ℤ) * q - c * (v + k) = a := by
    apply mul_left_cancel₀ ha.ne'
    linear_combination (b : ℤ) * hdet + he - (c : ℤ) * hleft
  have hvpos : 0 < v := by
    apply pos_of_mul_pos_right (a := (a : ℤ)) _ ha.le
    linarith only [hleft, hc, mul_nonneg hb.le hp]
  have hvbound : 2 * v ≤ b := by
    apply le_of_mul_le_mul_right (a := (c : ℤ)) _ hc
    linarith only [hright, ha, mul_le_mul_of_nonneg_left hq hb.le,
      mul_nonneg hc.le (Int.natCast_nonneg k)]
  obtain ⟨x, y, hxy⟩ := cop
  refine ⟨ht, ⟨⟨x + y * v, -y * p, ?_⟩, p, v, hp, hvbound, hleft⟩,
    ⟨⟨x * q, y - x * (v + k), ?_⟩, v + k, q, by positivity, hq, hright⟩⟩
  · linear_combination hxy + y * hleft
  · linear_combination hxy + x * hright

private theorem Vertex.step {k : ℕ} {t : ℕ × ℕ × ℕ} (h : Vertex k t) (direction : Bool) :
    Vertex k (genMarkovVieta k direction t) := by
  obtain ⟨a, b, c⟩ := t
  obtain ⟨⟨ha, hb, hc, he⟩, hl, hr⟩ := h
  cases direction with
  | false => exact vertex_of_edge ⟨ha, hc, hb, by linarith only [he]⟩ hl
  | true => exact vertex_of_edge ⟨hb, ha, hc, by linarith only [he]⟩ hr

private theorem vertex_left_subtree (k : ℕ) (w : List Bool) :
    Vertex k (genMarkovTree k (false :: w)) := by
  have root : IsGenMarkovTriple k 1 1 (k + 2) := ⟨by decide, by decide, by omega, by ring⟩
  have edge : Edge 1 (k + 2) 1 := ⟨isCoprime_one_left, 0, 1, by decide, by omega, by simp⟩
  change Vertex k (w.foldl _ (genMarkovVieta k false (genMarkovTree k [])))
  rw [genMarkovTree_nil]
  exact w.foldlRecOn _ (vertex_of_edge root edge) fun _ h dir _ => h.step dir

private theorem fareyTree_right_den_le_num (w : List Bool) :
    (fareyTree (true :: w)).2.1.2 ≤ (fareyTree (true :: w)).2.1.1 := by
  let P (t : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :=
    t.1.2 ≤ t.1.1 ∧ t.2.1.2 ≤ t.2.1.1 ∧ t.2.2.2 ≤ t.2.2.1
  suffices h : P (fareyTree (true :: w)) from h.2.1
  unfold fareyTree
  rw [List.foldl_cons]
  apply w.foldlRecOn (motive := P) _ (by decide)
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc⟩ dir _
  cases dir
  · exact ⟨ha, Nat.add_le_add ha hb, hb⟩
  · exact ⟨hb, Nat.add_le_add hb hc, hc⟩

private theorem Vertex.dvd_sub {k a b c u : ℕ} (h : Vertex k (a, b, c))
    (hu : IsGenMarkovCharNumber a b c u) : (b : ℤ) ∣ a * u - c := by
  obtain ⟨ht, ⟨cop, p, q, hp, hq, he⟩, _⟩ := h
  have ha : (0 : ℤ) < a := by exact_mod_cast ht.1
  have hc : (0 : ℤ) < c := by exact_mod_cast ht.2.2.1
  have hqpos : 0 < q := by
    apply pos_of_mul_pos_right (a := (a : ℤ)) _ ha.le
    linarith only [he, hc, mul_nonneg (Int.natCast_nonneg b) hp]
  have hqabs : |q| = q := abs_of_pos hqpos
  have huq := ((isGenMarkovCharNumber_iff_eq_abs cop he (by rwa [hqabs])).mp hu).2.2
  exact ⟨p, by rw [huq, hqabs]; linear_combination he⟩

end genMarkovCharNumber_dvd_sub

open genMarkovCharNumber_dvd_sub in
/-- **The characteristic number solves $m_r x \equiv m_s \pmod{m_t}$.** Let $k \in \mathbb{N}$,
let $w$ be a finite sequence of left and right moves, let $(r, t, s)$ be the vertex of the
Farey tree at $w$, and let $(m_r, m_t, m_s)$ be the vertex of the $k$-generalized Markov tree
$\mathrm{MT}(k)$ at $w$. Write $t = n/d$. If $0 < n < d$ and $u$ is a characteristic number
of $(m_r, m_t, m_s)$, then $m_t$ divides $m_r u - m_s$ in $\mathbb{Z}$, that is,
$m_r u \equiv m_s \pmod{m_t}$.

Of the two congruences $m_r x \equiv \pm m_s \pmod{m_t}$ allowed in the definition of a
characteristic number, the one with the plus sign holds.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Corollary 4.6. -/
public theorem genMarkovCharNumber_dvd_sub (k : ℕ) (w : List Bool)
    (ht : 0 < (fareyTree w).2.1.1) (ht1 : (fareyTree w).2.1.1 < (fareyTree w).2.1.2) (u : ℕ)
    (hu : IsGenMarkovCharNumber (genMarkovTree k w).1 (genMarkovTree k w).2.1
      (genMarkovTree k w).2.2 u) :
    ((genMarkovTree k w).2.1 : ℤ) ∣ (genMarkovTree k w).1 * u - (genMarkovTree k w).2.2 := by
  cases w with
  | nil => exact (Nat.lt_irrefl _ ht1).elim
  | cons dir w =>
    cases dir
    · exact Vertex.dvd_sub (vertex_left_subtree k w) hu
    · exact (Nat.not_lt_of_ge (fareyTree_right_den_le_num w) ht1).elim

open genMarkovCharNumber_dvd_sub in
/-- **The characteristic number solves $x^2 + kx + 1 \equiv 0 \pmod{m_t}$.** Let
$k \in \mathbb{N}$, let $w$ be a finite sequence of left and right moves, let $(r, t, s)$ be
the vertex of the Farey tree at $w$, and let $(m_r, m_t, m_s)$ be the vertex of the
$k$-generalized Markov tree $\mathrm{MT}(k)$ at $w$. Write $t = n/d$. If $0 < n < d$ and $u$
is a characteristic number of $(m_r, m_t, m_s)$, then $m_t$ divides $u^2 + ku + 1$, that is,
$u^2 + ku + 1 \equiv 0 \pmod{m_t}$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Lemma 4.7. -/
public theorem genMarkovCharNumber_sq_add (k : ℕ) (w : List Bool)
    (ht : 0 < (fareyTree w).2.1.1) (ht1 : (fareyTree w).2.1.1 < (fareyTree w).2.1.2) (u : ℕ)
    (hu : IsGenMarkovCharNumber (genMarkovTree k w).1 (genMarkovTree k w).2.1
      (genMarkovTree k w).2.2 u) :
    (genMarkovTree k w).2.1 ∣ u ^ 2 + k * u + 1 := by
  cases w with
  | nil => exact (Nat.lt_irrefl _ ht1).elim
  | cons dir w =>
    cases dir
    · have hsub := genMarkovCharNumber_dvd_sub k (false :: w) ht ht1 u hu
      have hv := vertex_left_subtree k w
      generalize genMarkovTree k (false :: w) = t at hv hsub ⊢
      obtain ⟨a, b, c⟩ := t
      obtain ⟨⟨_, _, _, he⟩, ⟨cop, _⟩, _⟩ := hv
      have he' : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 +
          k * ((b : ℤ) * c + (c : ℤ) * a + (a : ℤ) * b) = (3 + 3 * (k : ℤ)) * a * b * c := by
        exact_mod_cast he
      have hmarkov : (b : ℤ) ∣ (a : ℤ) ^ 2 + k * a * c + (c : ℤ) ^ 2 := by
        refine ⟨(3 + 3 * (k : ℤ)) * a * c - b - k * (c + (a : ℤ)), ?_⟩
        linear_combination he'
      -- Replacing c by a * u changes the polynomial by a multiple of b.
      have hdiff : (b : ℤ) ∣ (a * (u : ℤ) - c) * (a * (u : ℤ) + c + k * a) :=
        dvd_mul_of_dvd_left hsub _
      have hscaled : (b : ℤ) ∣ (a : ℤ) * (a * ((u : ℤ) ^ 2 + k * u + 1)) := by
        obtain ⟨x, hx⟩ := hmarkov
        obtain ⟨y, hy⟩ := hdiff
        exact ⟨x + y, by linear_combination hx + hy⟩
      have hquad := cop.symm.dvd_of_dvd_mul_left (cop.symm.dvd_of_dvd_mul_left hscaled)
      exact_mod_cast hquad
    · exact (Nat.not_lt_of_ge (fareyTree_right_den_le_num w) ht1).elim

end MetaMathlibExt

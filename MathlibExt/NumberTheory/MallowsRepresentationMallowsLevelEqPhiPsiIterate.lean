/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Function.Iterate

/-!
# Mallows levels from the Stern–Brocot maps

Fractions are pairs `(n, m) : ℕ × ℕ` (numerator, denominator). This module defines the mediant,
Mallows' insertion and refinement rules, the levels `mallowsLevel i` of Mallows' construction
and the Stern–Brocot maps `sternBrocotPhi` and `sternBrocotPsi`, and proves Theorem 1 of Hida:
`mallowsLevel i` is `φ_SBT(ψ_SBT^i(⟨1/2⟩))`.

Call a gap `(a, b)` good when the numerator of its mediant `a ⊕ b` is odd. The root gap
`(0/1, 1/1)` is good, and Mallows' insertion splits a good gap into three good gaps. On a good
gap, the left Stern–Brocot child has numerator of the parity of `b`, which is opposite to that
of `a`; so `ψ_SBT` gives exactly the three gaps of Mallows' insertion and `φ_SBT` gives exactly
the two inserted fractions. Following the gaps of the refined lists by induction gives the
identity.

## References

* Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25 (2025),
  Article A78, Section 2.3 and Theorem 1.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Mediant of a gap.** For a gap bounded by two fractions $n_1/m_1$ and $n_2/m_2$, each encoded
as the pair (numerator, denominator) of natural numbers, the mediant is the fraction
$(n_1 + n_2)/(m_1 + m_2)$, encoded as the pair $(n_1 + n_2, m_1 + m_2)$.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Definition 1 (mediant construction). -/
def gapMediant (I : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ :=
  (I.1.1 + I.2.1, I.1.2 + I.2.2)

/-- **Mallows' insertion rule.** Let $n_1/m_1$ and $n_2/m_2$ be fractions, given as pairs of
natural numbers (numerator, denominator). Mallows' insertion rule inserts between them the
ordered pair of fractions
$\langle (n_1 + n_2)/(m_1 + m_2),\ (n_1 + 2n_2)/(m_1 + 2m_2) \rangle$ if $n_1$ is even, and
$\langle (2n_1 + n_2)/(2m_1 + m_2),\ (n_1 + n_2)/(m_1 + m_2) \rangle$ if $n_1$ is odd.
The rule is applied to adjacent fractions $n_1/m_1 < n_2/m_2$.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Section 2.3 (definition of `MT_{i+1}`). -/
def mallowsInsert (a b : ℕ × ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  if a.1 % 2 = 0 then ((a.1 + b.1, a.2 + b.2), (a.1 + 2 * b.1, a.2 + 2 * b.2))
  else ((2 * a.1 + b.1, 2 * a.2 + b.2), (a.1 + b.1, a.2 + b.2))

/-- **One refinement step of the Mallows tree.** Let $a_1, a_2, \ldots, a_k$ be a finite list of
fractions, each fraction $n/m$ recorded as the pair $(n, m)$ of natural numbers. Its refinement is
the list obtained by keeping every entry and inserting, between each two consecutive entries
$a_t$ and $a_{t+1}$, the two fractions that Mallows' insertion rule places between them, in the
order the rule gives them. A list with fewer than two entries is its own refinement.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Section 2.3. -/
def mallowsRefine : List (ℕ × ℕ) → List (ℕ × ℕ)
  | a :: b :: rest =>
      a :: (mallowsInsert a b).1 :: (mallowsInsert a b).2 :: mallowsRefine (b :: rest)
  | l => l

/-- **Fractions inserted by one Mallows step.** Fractions $n/m$ are written as pairs $(n, m)$ of
natural numbers. For a list of fractions $a_0, a_1, \dots, a_k$, this is the list obtained by
taking, for $j = 0, 1, \dots, k - 1$ in turn, the two fractions $p_j, q_j$ (in this order) that
Mallows' insertion rule inserts between $a_j$ and $a_{j+1}$, that is, the list
$p_0, q_0, p_1, q_1, \dots, p_{k-1}, q_{k-1}$. It is empty when the list has fewer than two
entries.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Section 2.3. -/
def mallowsInserted : List (ℕ × ℕ) → List (ℕ × ℕ)
  | a :: b :: rest => (mallowsInsert a b).1 :: (mallowsInsert a b).2 :: mallowsInserted (b :: rest)
  | _ => []

/-- **Mallows levels.** Fractions $n/m$ are written as pairs $(n, m)$ of natural numbers. Start
from the list $\langle 0/1, 1/1\rangle$ and refine it repeatedly, each refinement step inserting
between every two adjacent entries the pair of fractions given by Mallows' insertion rule. For a
natural number $i$, `mallowsLevel i` is the list of the fractions inserted at step $i + 1$: the
fractions that Mallows' rule inserts between adjacent entries of the list obtained after $i$
steps, taken from left to right, two for each adjacent pair.

The index is zero-based: in the paper's numbering, where $MT_j$ is the list of fractions
inserted at step $j \ge 1$, `mallowsLevel i` is $MT_{i+1}$; for example
`mallowsLevel 0` is $MT_1 = \langle 1/2, 2/3\rangle$. After $k$ steps the list has $3^k + 1$
entries, so `mallowsLevel i` has $2 \cdot 3^i$ entries.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Section 2.3. -/
def mallowsLevel (i : ℕ) : List (ℕ × ℕ) :=
  mallowsInserted (mallowsRefine^[i] [(0, 1), (1, 1)])

/-- **The map $\varphi_{SBT}$.** Let $a = n_1/m_1$ and $b = n_2/m_2$ be fractions, given by
numerator and denominator, and consider the Stern–Brocot vertex with gap $(a, b)$: its label is
the mediant $f = a \oplus b = (n_1 + n_2)/(m_1 + m_2)$, and its left and right children have
labels $l = a \oplus f$ and $r = f \oplus b$. Then $\varphi_{SBT}$ of this vertex is the pair
$\langle l, f \rangle$ if the numerator of $l$ is even, and $\langle f, r \rangle$ otherwise.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Section 2.3 (definition of `φ_SBT`). -/
def sternBrocotPhi (I : (ℕ × ℕ) × (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if (gapMediant (I.1, gapMediant I)).1 % 2 = 0 then
    [gapMediant (I.1, gapMediant I), gapMediant I]
  else [gapMediant I, gapMediant (gapMediant I, I.2)]

/-- **The map $\psi_{SBT}$.** Encode a Stern–Brocot vertex by its gap $(a, b)$ of fractions: its
label is the mediant $a \oplus b$ (numerators added, denominators added), and its left and right
children are the vertices with gaps $(a, a \oplus b)$ and $(a \oplus b, b)$. Let $v_L$ and $v_R$
be the left and right children of a vertex $v$. If the label of $v_L$ has odd numerator, then
$\psi_{SBT}(v)$ is the list consisting of $v_L$ followed by the left and right children of
$v_R$; otherwise it is the list consisting of the left and right children of $v_L$ followed by
$v_R$.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Section 2.3 (definition of `ψ_SBT`). -/
def sternBrocotPsi (I : (ℕ × ℕ) × (ℕ × ℕ)) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  if (gapMediant (I.1, gapMediant I)).1 % 2 = 1 then
    [(I.1, gapMediant I), (gapMediant I, gapMediant (gapMediant I, I.2)),
      (gapMediant (gapMediant I, I.2), I.2)]
  else
    [(I.1, gapMediant (I.1, gapMediant I)), (gapMediant (I.1, gapMediant I), gapMediant I),
      (gapMediant I, I.2)]

/-- The gaps of a list of fractions: its pairs of adjacent entries, from left to right. -/
private def gapsOf : List (ℕ × ℕ) → List ((ℕ × ℕ) × (ℕ × ℕ))
  | a :: b :: rest => (a, b) :: gapsOf (b :: rest)
  | _ => []

/-- The three gaps into which Mallows' insertion splits the gap `(a, b)`. -/
private def mallowsSplit (g : (ℕ × ℕ) × (ℕ × ℕ)) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [(g.1, (mallowsInsert g.1 g.2).1), ((mallowsInsert g.1 g.2).1, (mallowsInsert g.1 g.2).2),
    ((mallowsInsert g.1 g.2).2, g.2)]

/-- The two fractions Mallows' insertion places in the gap `g`. -/
private def mallowsPair (g : (ℕ × ℕ) × (ℕ × ℕ)) : List (ℕ × ℕ) :=
  [(mallowsInsert g.1 g.2).1, (mallowsInsert g.1 g.2).2]

private theorem mallowsRefine_cons (a : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    ∃ t, mallowsRefine (a :: l) = a :: t := by
  cases l with
  | nil => exact ⟨[], rfl⟩
  | cons b rest => exact ⟨_, rfl⟩

private theorem gapsOf_mallowsRefine : ∀ (l : List (ℕ × ℕ)) (a : ℕ × ℕ),
    gapsOf (mallowsRefine (a :: l)) = (gapsOf (a :: l)).flatMap mallowsSplit
  | [], a => rfl
  | b :: rest, a => by
    obtain ⟨t, ht⟩ := mallowsRefine_cons b rest
    have ih := gapsOf_mallowsRefine rest b
    rw [ht] at ih
    simp only [mallowsRefine, gapsOf, List.flatMap_cons, mallowsSplit]
    rw [ht, gapsOf, ← ih]
    rfl

private theorem mallowsInserted_eq : ∀ (l : List (ℕ × ℕ)) (a : ℕ × ℕ),
    mallowsInserted (a :: l) = (gapsOf (a :: l)).flatMap mallowsPair
  | [], a => rfl
  | b :: rest, a => by
    simp only [mallowsInserted, gapsOf, List.flatMap_cons, mallowsPair]
    rw [mallowsInserted_eq rest b]
    rfl

/-- A gap is good when the numerator of its mediant is odd. -/
private def Good (g : (ℕ × ℕ) × (ℕ × ℕ)) : Prop := (g.1.1 + g.2.1) % 2 = 1

private theorem good_of_mem_mallowsSplit {g h : (ℕ × ℕ) × (ℕ × ℕ)} (hg : Good g)
    (hh : h ∈ mallowsSplit g) : Good h := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := g
  simp only [Good] at hg
  simp only [mallowsSplit, mallowsInsert, List.mem_cons, List.not_mem_nil, or_false] at hh
  by_cases ha : a1 % 2 = 0
  · simp only [ha, ↓reduceIte] at hh
    rcases hh with rfl | rfl | rfl <;> simp only [Good] <;> omega
  · simp only [ha, ↓reduceIte] at hh
    rcases hh with rfl | rfl | rfl <;> simp only [Good] <;> omega

private theorem psi_eq_split {g : (ℕ × ℕ) × (ℕ × ℕ)} (hg : Good g) :
    sternBrocotPsi g = mallowsSplit g := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := g
  simp only [Good] at hg
  simp only [sternBrocotPsi, mallowsSplit, mallowsInsert, gapMediant]
  by_cases ha : a1 % 2 = 0
  · have hb : (a1 + (a1 + b1)) % 2 = 1 := by omega
    simp only [hb, ha, ↓reduceIte, List.cons.injEq, Prod.mk.injEq, and_true, true_and]
    omega
  · have hb : ¬ (a1 + (a1 + b1)) % 2 = 1 := by omega
    simp only [hb, ha, ↓reduceIte, List.cons.injEq, Prod.mk.injEq, and_true, true_and]
    omega

private theorem phi_eq_pair {g : (ℕ × ℕ) × (ℕ × ℕ)} (hg : Good g) :
    sternBrocotPhi g = mallowsPair g := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := g
  simp only [Good] at hg
  simp only [sternBrocotPhi, mallowsPair, mallowsInsert, gapMediant]
  by_cases ha : a1 % 2 = 0
  · have hb : ¬ (a1 + (a1 + b1)) % 2 = 0 := by omega
    simp only [hb, ha, ↓reduceIte, List.cons.injEq, Prod.mk.injEq, and_true, true_and]
    omega
  · have hb : (a1 + (a1 + b1)) % 2 = 0 := by omega
    simp only [hb, ha, ↓reduceIte, List.cons.injEq, Prod.mk.injEq, and_true]
    omega

/-- **Mallows levels from the Stern–Brocot maps.** Encode each vertex of the Stern–Brocot tree
(left subtree, root $1/2$) by its gap, so that the root is the gap $(0/1, 1/1)$, and extend
$\psi_{\mathrm{SBT}}$ and $\varphi_{\mathrm{SBT}}$ to lists of vertices by applying them to each
entry and concatenating the results in order. Then for every natural number $i$ the ordered list
$MT_{i+1}$ of fractions inserted at step $i + 1$ of Mallows' construction (the zero-based
`mallowsLevel i`) is
$MT_{i+1} = \varphi_{\mathrm{SBT}}(\psi_{\mathrm{SBT}}^{\,i}(\langle 1/2\rangle))$, where
$\psi_{\mathrm{SBT}}^{\,i}$ is the $i$-fold iterate and $\langle 1/2\rangle$ is the list whose
only entry is the root. Equivalently, in the paper's one-based numbering, for every $j \ge 1$,
$MT_j = \varphi_{\mathrm{SBT}}(\psi_{\mathrm{SBT}}^{\,j-1}(\langle 1/2\rangle))$.

The paper quotes this identity from Hida, J. Comb. 14 (2023).

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Theorem 1 (`integers-2025-A78-thm-1`). -/
public theorem mallowsLevel_eq_phi_psi_iterate (i : ℕ) :
    mallowsLevel i =
      ((fun l : List ((ℕ × ℕ) × (ℕ × ℕ)) => l.flatMap sternBrocotPsi)^[i]
        [((0, 1), (1, 1))]).flatMap sternBrocotPhi := by
  -- the refined lists always start with `(0, 1)`, and their gaps are good and follow `ψ`
  have key : ∀ i, ∃ t, mallowsRefine^[i] [(0, 1), (1, 1)] = (0, 1) :: t ∧
      (∀ g ∈ gapsOf (mallowsRefine^[i] [(0, 1), (1, 1)]), Good g) ∧
      gapsOf (mallowsRefine^[i] [(0, 1), (1, 1)]) =
        (fun l : List ((ℕ × ℕ) × (ℕ × ℕ)) => l.flatMap sternBrocotPsi)^[i]
          [((0, 1), (1, 1))] := by
    intro i
    induction i with
    | zero =>
      refine ⟨[(1, 1)], rfl, ?_, rfl⟩
      intro g hg
      simp only [Function.iterate_zero, id_eq, gapsOf, List.mem_cons, List.not_mem_nil,
        or_false] at hg
      subst hg
      change (0 + 1) % 2 = 1
      rfl
    | succ n ih =>
      obtain ⟨t, ht, hgood, heq⟩ := ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ht]
      obtain ⟨t', ht'⟩ := mallowsRefine_cons (0, 1) t
      refine ⟨t', ht', ?_, ?_⟩
      · rw [gapsOf_mallowsRefine, ← ht]
        intro g hg
        obtain ⟨h, hh, hgh⟩ := List.mem_flatMap.mp hg
        exact good_of_mem_mallowsSplit (hgood h hh) hgh
      · rw [gapsOf_mallowsRefine, ← ht, ← heq]
        exact List.flatMap_congr (fun g hg => (psi_eq_split (hgood g hg)).symm)
  obtain ⟨t, ht, hgood, heq⟩ := key i
  rw [mallowsLevel, ht, mallowsInserted_eq, ← ht, ← heq]
  exact List.flatMap_congr (fun g hg => (phi_eq_pair (hgood g hg)).symm)

end

end MetaMathlibExt

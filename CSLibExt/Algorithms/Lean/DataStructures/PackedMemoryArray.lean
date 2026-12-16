/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Packed memory arrays

A packed memory array stores elements of a linearly ordered type in sorted order, with gaps, in
an array of slots divided into segments. An implicit complete binary tree over the segments gives
each node, a contiguous window of slots, a lower and an upper density threshold, linear in the
depth. To insert an element, it is placed in its segment; if the segment then exceeds its upper
threshold, the elements of the nearest ancestor window within its thresholds are redistributed
evenly over that window.

## Main definitions

* `PackedMemoryArray α s h`: an array of `s * 2 ^ h` slots, `2 ^ h` segments of `s` slots, whose
  elements are in sorted order.
* `PackedMemoryArray.window`, `PackedMemoryArray.capacity`, `PackedMemoryArray.density`: the
  window of a node of the implicit tree, its number of slots and its density.
* `PackedMemoryArray.Thresholds`, `Thresholds.lower`, `Thresholds.upper`, `WithinThresholds`: the
  density thresholds.
* `PackedMemoryArray.EvenlySpread`, `PackedMemoryArray.IsRebalanceDepth`,
  `PackedMemoryArray.IsInsertion`: even redistribution, the node an insertion rebalances, and the
  insertion step.
* `PackedMemoryArray.IsThetaSized`: families of arrays with $\Theta(N)$ slots and segments of
  $\Theta(\log N)$ slots.

## Conventions

Where this description leaves a choice open, the choices of Michael A. Bender, Erik D. Demaine,
Martín Farach-Colton, *Cache-Oblivious B-Trees*, SIAM Journal on Computing 35(2) (2005), Section
2.3, are made:

* the implicit tree is perfect: the number of segments is a power of $2$, here $2^h$ (that source
  asks for segments of $\Theta(\log P)$ slots each, $P$ the size of the array, without saying that
  they all have the same size; that every segment has the same number $s$ of slots is this
  module's choice);
* the thresholds satisfy that source's
  $0 < \rho_{\mathrm{leaf}} < \rho_{\mathrm{root}} < \tau_{\mathrm{root}} < \tau_{\mathrm{leaf}}$
  with $\tau_{\mathrm{leaf}} = 1$, the upper threshold at the leaves;
* a segment that does not exceed its upper threshold once the new element is placed in it is
  itself rebalanced: its elements and the new one are spread evenly over it, as that source does
  for a leaf with free space. When $h > 0$ and $s > 0$, a segment does not exceed its upper
  threshold $1$ with the new element exactly when it has a free slot.

Neither this description nor that source says which segment receives the new element when
several fit, nor what "evenly" means. Any segment in which the new element fits in sorted order may
receive it. "Evenly" is read as: every run of consecutive slots of the window holds its
proportional share of the elements up to less than one element, as when element $t$ of $k$ is put
at slot $\lfloor t w / k \rfloor$ of a window of $w$ slots. The densities tested count the new
element, which this description places before testing; that source tests the ancestors before
placing it.

When the segment exceeds its upper threshold and no ancestor window is within its thresholds, a
case this description leaves open, that segment gives no result. That source rebuilds the
structure in a new array whenever the number of elements changes by a constant factor; that
rebuilding is not modelled, and the array is never resized. Neither this description nor that
source covers a tree of height $0$: its single segment, both root and leaf, takes the root's
thresholds.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean

/-- **Packed memory array.** For a linearly ordered type $\alpha$ and natural numbers $s$ and $h$,
a packed memory array over $\alpha$ with $2^h$ segments of $s$ slots is an array of
$s \cdot 2^h$ slots, each a gap or holding an element of $\alpha$, such that the held elements,
read from left to right with the gaps skipped, form a non-decreasing list (equal elements may
repeat). Segment $j$, for $j < 2^h$, is the run of slots $j s, \dots, (j + 1) s - 1$. That the
array has $\Theta(N)$ slots and segments of $\Theta(\log N)$ slots, for $N$ the number of held
elements, is a condition on families of arrays, defined separately.

Source: Michael A. Bender, Erik D. Demaine, Martín Farach-Colton, *Cache-Oblivious B-Trees*, SIAM
Journal on Computing 35(2) (2005), Section 2.3, pages 8–9 of the copy its authors post; that
section bases its structure and analysis on Itai, Konheim and Rodeh, *A Sparse Table
Implementation of Priority Queues* (ICALP 1981). -/
structure PackedMemoryArray (α : Type*) [LinearOrder α] (s h : ℕ) where
  /-- The content of each slot: `none` for a gap, `some a` for a slot holding `a`. -/
  slot : Fin (s * 2 ^ h) → Option α
  /-- The held elements, read from left to right with the gaps skipped, are non-decreasing. -/
  sorted : (List.ofFn slot).reduceOption.SortedLE

namespace PackedMemoryArray

variable {α : Type*} [LinearOrder α] {s h : ℕ}

/-- **Stored elements of a packed memory array.** The stored elements of a packed memory array
$A$ are the elements its slots hold, read from left to right with the gaps skipped, as a list. Its
length is the number $N$ of elements that $A$ stores.

Source: Michael A. Bender, Erik D. Demaine, Martín Farach-Colton, *Cache-Oblivious B-Trees*, SIAM
Journal on Computing 35(2) (2005), Section 2.3, pages 8–9 of the copy its authors post; that
section bases its structure and analysis on Itai, Konheim and Rodeh, *A Sparse Table
Implementation of Priority Queues* (ICALP 1981). -/
def elements (A : PackedMemoryArray α s h) : List α :=
  (List.ofFn A.slot).reduceOption

/-- **Capacity of a node of a packed memory array.** In the implicit complete binary tree of
height $h$ over $2^h$ segments of $s$ slots, the capacity of a node of depth $d$ is
$s \cdot 2^{h - d}$, the number of slots of its window, with truncated subtraction ($h - d = 0$
when $d \ge h$).

Source: Michael A. Bender, Erik D. Demaine, Martín Farach-Colton, *Cache-Oblivious B-Trees*, SIAM
Journal on Computing 35(2) (2005), Section 2.3, pages 8–9 of the copy its authors post; that
section bases its structure and analysis on Itai, Konheim and Rodeh, *A Sparse Table
Implementation of Priority Queues* (ICALP 1981). -/
def capacity (s h d : ℕ) : ℕ := s * 2 ^ (h - d)

/-- **Window of a node of a packed memory array.** The implicit complete binary tree of height $h$
over $2^h$ segments of $s$ slots has, at each depth $d \le h$, the nodes $(d, i)$ with $i < 2^d$.
The window of node $(d, i)$ is the set of slot indices $p$ with $i w \le p < (i + 1) w$, where
$w = s \cdot 2^{h - d}$ is its capacity. The root $(0, 0)$ has the whole array as its window, and
the leaves $(h, j)$ have the segments.

Source: Michael A. Bender, Erik D. Demaine, Martín Farach-Colton, *Cache-Oblivious B-Trees*, SIAM
Journal on Computing 35(2) (2005), Section 2.3, pages 8–9 of the copy its authors post; that
section bases its structure and analysis on Itai, Konheim and Rodeh, *A Sparse Table
Implementation of Priority Queues* (ICALP 1981). -/
def window (s h d i : ℕ) : Finset ℕ :=
  Finset.Ico (i * capacity s h d) ((i + 1) * capacity s h d)

/-- **Occupied slots of a packed memory array in a set of indices.** For a packed memory array $A$
with $2^h$ segments of $s$ slots and a finite set $r$ of natural numbers, the occupancy of $r$ is
the number of slots $p < s \cdot 2^h$ with $p \in r$ that hold an element of $A$.

Source: derived here, after Michael A. Bender, Erik D. Demaine, Martín Farach-Colton,
*Cache-Oblivious B-Trees*, SIAM Journal on Computing 35(2) (2005), Section 2.3, page 8 of the copy
its authors post, which counts the elements held in the window of a node of its tree. -/
def occupancy (A : PackedMemoryArray α s h) (r : Finset ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin (s * 2 ^ h) => (p : ℕ) ∈ r ∧ (A.slot p).isSome).card

/-- **Number of elements of a node of a packed memory array.** For a packed memory array $A$ with
$2^h$ segments of $s$ slots, the count of node $(d, i)$ is the number of slots of its window that
hold an element of $A$.

Source: Michael A. Bender, Erik D. Demaine, Martín Farach-Colton, *Cache-Oblivious B-Trees*, SIAM
Journal on Computing 35(2) (2005), Section 2.3, pages 8–9 of the copy its authors post; that
section bases its structure and analysis on Itai, Konheim and Rodeh, *A Sparse Table
Implementation of Priority Queues* (ICALP 1981). -/
def count (A : PackedMemoryArray α s h) (d i : ℕ) : ℕ :=
  A.occupancy (window s h d i)

/-- **Density of a node of a packed memory array.** In the implicit tree of height $h$ over
segments of $s$ slots, a node of depth $d$ whose window holds $c$ elements has density
$c / (s \cdot 2^{h - d})$, its number of elements divided by its capacity, a real number; it is
$0$ when $s = 0$, by the convention $x / 0 = 0$.

Source: Michael A. Bender, Erik D. Demaine, Martín Farach-Colton, *Cache-Oblivious B-Trees*, SIAM
Journal on Computing 35(2) (2005), Section 2.3, pages 8–9 of the copy its authors post; that
section bases its structure and analysis on Itai, Konheim and Rodeh, *A Sparse Table
Implementation of Priority Queues* (ICALP 1981). -/
noncomputable def density (s h d c : ℕ) : ℝ := (c : ℝ) / capacity s h d

/-- **Density thresholds of a packed memory array.** Density thresholds are real numbers
$\rho_{\mathrm{leaf}}$, $\rho_{\mathrm{root}}$ and $\tau_{\mathrm{root}}$, the lower thresholds at
the leaves and at the root and the upper threshold at the root, with
$0 < \rho_{\mathrm{leaf}} < \rho_{\mathrm{root}} < \tau_{\mathrm{root}} < 1$. The upper threshold
at the leaves is $1$. These are the conditions
$0 < \rho_d < \rho_0 < \tau_0 < \tau_d = 1$ of the source, whose $\rho_d$ and $\tau_d$ are the
thresholds at the leaves, of depth $d$, and $\rho_0$ and $\tau_0$ those at the root.

Source claims: The source presents the lower thresholds as what chiefly sets its structure apart
from that of Itai, Konheim and Rodeh (Michael A. Bender, Erik D. Demaine, Martín Farach-Colton,
*Cache-Oblivious B-Trees*, SIAM Journal on Computing 35(2) (2005), Section 2.3, page 9 of the copy
its authors post).

Source: Michael A. Bender, Erik D. Demaine, Martín Farach-Colton, *Cache-Oblivious B-Trees*, SIAM
Journal on Computing 35(2) (2005), Section 2.3, pages 8–9 of the copy its authors post; that
section bases its structure and analysis on Itai, Konheim and Rodeh, *A Sparse Table
Implementation of Priority Queues* (ICALP 1981). -/
structure Thresholds where
  /-- The lower density threshold $\rho_{\mathrm{leaf}}$ at the leaves. -/
  lowerLeaf : ℝ
  /-- The lower density threshold $\rho_{\mathrm{root}}$ at the root. -/
  lowerRoot : ℝ
  /-- The upper density threshold $\tau_{\mathrm{root}}$ at the root. -/
  upperRoot : ℝ
  /-- $0 < \rho_{\mathrm{leaf}}$. -/
  lowerLeaf_pos : 0 < lowerLeaf
  /-- $\rho_{\mathrm{leaf}} < \rho_{\mathrm{root}}$: the lower threshold increases from the
  leaves to the root. -/
  lowerLeaf_lt_lowerRoot : lowerLeaf < lowerRoot
  /-- $\rho_{\mathrm{root}} < \tau_{\mathrm{root}}$. -/
  lowerRoot_lt_upperRoot : lowerRoot < upperRoot
  /-- $\tau_{\mathrm{root}} < 1$: the upper threshold decreases from $1$ at the leaves to
  $\tau_{\mathrm{root}}$ at the root. -/
  upperRoot_lt_one : upperRoot < 1

/-- **Lower density threshold of a node of a packed memory array.** For density thresholds $T$,
the lower density threshold of a node of depth $d$ in the implicit tree of height $h$ is
$\rho(d) = \rho_{\mathrm{root}} + \frac{d}{h} (\rho_{\mathrm{leaf}} - \rho_{\mathrm{root}})$,
linear in $d$: $\rho(0) = \rho_{\mathrm{root}}$ at the root and, when $h > 0$,
$\rho(h) = \rho_{\mathrm{leaf}}$ at the leaves. When $h = 0$ the single node, both root and
leaf, gets $\rho_{\mathrm{root}}$, by the convention $x / 0 = 0$.

Source claims: The source presents the lower thresholds as what chiefly sets its structure apart
from that of Itai, Konheim and Rodeh (Michael A. Bender, Erik D. Demaine, Martín Farach-Colton,
*Cache-Oblivious B-Trees*, SIAM Journal on Computing 35(2) (2005), Section 2.3, page 9 of the copy
its authors post).

Source: Michael A. Bender, Erik D. Demaine, Martín Farach-Colton, *Cache-Oblivious B-Trees*, SIAM
Journal on Computing 35(2) (2005), Section 2.3, page 9 of the copy its authors post, for $h > 0$;
the value for $h = 0$ is derived here, after that section, whose formulas divide by the depth of the
leaves. -/
noncomputable def Thresholds.lower (T : Thresholds) (h d : ℕ) : ℝ :=
  AffineMap.lineMap T.lowerRoot T.lowerLeaf ((d : ℝ) / h)

/-- **Upper density threshold of a node of a packed memory array.** For density thresholds $T$,
the upper density threshold of a node of depth $d$ in the implicit tree of height $h$ is
$\tau(d) = \tau_{\mathrm{root}} + \frac{d}{h} (1 - \tau_{\mathrm{root}})$, linear in $d$:
$\tau(0) = \tau_{\mathrm{root}}$ at the root and, when $h > 0$, $\tau(h) = 1$ at the leaves. When
$h = 0$ the single node, both root and leaf, gets $\tau_{\mathrm{root}}$, by the convention
$x / 0 = 0$.

Source: Michael A. Bender, Erik D. Demaine, Martín Farach-Colton, *Cache-Oblivious B-Trees*, SIAM
Journal on Computing 35(2) (2005), Section 2.3, page 9 of the copy its authors post, for $h > 0$;
the value for $h = 0$ is derived here, after that section, whose formulas divide by the depth of the
leaves. -/
noncomputable def Thresholds.upper (T : Thresholds) (h d : ℕ) : ℝ :=
  AffineMap.lineMap T.upperRoot 1 ((d : ℝ) / h)

/-- **Node of a packed memory array within its thresholds.** For density thresholds $T$, a node
of depth $d$ in the implicit tree of height $h$ over segments of $s$ slots, holding $c$ elements,
is within its thresholds when $\rho(d) \le c / (s \cdot 2^{h - d}) \le \tau(d)$, where $\rho(d)$
and $\tau(d)$ are its lower and upper density thresholds and the middle term is its density.

Source claims: The source presents the lower thresholds as what chiefly sets its structure apart
from that of Itai, Konheim and Rodeh (Michael A. Bender, Erik D. Demaine, Martín Farach-Colton,
*Cache-Oblivious B-Trees*, SIAM Journal on Computing 35(2) (2005), Section 2.3, page 9 of the copy
its authors post).

Source: Michael A. Bender, Erik D. Demaine, Martín Farach-Colton, *Cache-Oblivious B-Trees*, SIAM
Journal on Computing 35(2) (2005), Section 2.3, pages 8–9 of the copy its authors post; that
section bases its structure and analysis on Itai, Konheim and Rodeh, *A Sparse Table
Implementation of Priority Queues* (ICALP 1981). -/
def WithinThresholds (T : Thresholds) (s h d c : ℕ) : Prop :=
  T.lower h d ≤ density s h d c ∧ density s h d c ≤ T.upper h d

/-- **Ancestor of a segment of a packed memory array.** In the implicit tree of height $h$, the
ancestor of depth $d \le h$ of segment $j$, the leaf $(h, j)$, is the node
$(d, \lfloor j / 2^{h - d} \rfloor)$. This declaration is its index
$\lfloor j / 2^{h - d} \rfloor$ among the nodes of depth $d$, which is $j$ for $d = h$.

Source: derived here, after Michael A. Bender, Erik D. Demaine, Martín Farach-Colton,
*Cache-Oblivious B-Trees*, SIAM Journal on Computing 35(2) (2005), Section 2.3, page 8 of the copy
its authors post, which builds a perfect binary tree with the segments as its leaves. -/
def ancestor (h d j : ℕ) : ℕ := j / 2 ^ (h - d)

/-- **Segment of an element in a packed memory array.** For a packed memory array $A$ with $2^h$
segments of $s$ slots and an element $x$, segment $j$ is a segment of $x$ when $j < 2^h$ and $x$
fits in segment $j$ in sorted order: every element held by a slot $p < j s$ is at most $x$, and
every element held by a slot $p \ge (j + 1) s$ is at least $x$. Several segments may be segments
of $x$.

Source: derived here, after Michael A. Bender, Erik D. Demaine, Martín Farach-Colton,
*Cache-Oblivious B-Trees*, SIAM Journal on Computing 35(2) (2005), Section 2.3, page 9 of the copy
its authors post, whose insertion first locates the leaf that is to receive the new element. -/
def IsSegmentOf (A : PackedMemoryArray α s h) (x : α) (j : ℕ) : Prop :=
  j < 2 ^ h ∧ ∀ (p : Fin (s * 2 ^ h)) (a : α), A.slot p = some a →
    ((p : ℕ) < j * s → a ≤ x) ∧ ((j + 1) * s ≤ (p : ℕ) → x ≤ a)

/-- **Depth an insertion into a packed memory array rebalances.** Let $T$ be density thresholds,
$A$ a packed memory array with $2^h$ segments of $s$ slots, $j$ a segment and $d$ a depth, and for
each depth $e \le h$ let $c_e$ be the number of elements of $A$ in the window of the ancestor of
depth $e$ of segment $j$. Placing a new element in segment $j$ rebalances the ancestor of depth $d$
of segment $j$ when one of the following holds, each density counting the new element:

* $d = h$, and segment $j$ does not exceed its upper threshold: $(c_h + 1) / s \le \tau(h)$, with
  $x / 0 = 0$ when $s = 0$;
* segment $j$ exceeds its upper threshold, $(c_h + 1) / s > \tau(h)$; $d < h$; the ancestor of
  depth $d$ holding $c_d + 1$ elements is within its thresholds; and for no depth $e$ with
  $d < e < h$ is the ancestor of depth $e$ holding $c_e + 1$ elements within its thresholds.

In the first case the segment itself is rebalanced; when $h > 0$ and $s > 0$, so that $\tau(h) = 1$,
that case is $c_h < s$: the segment has a free slot. In the second case the nearest ancestor window
within its thresholds is rebalanced. When segment $j$ exceeds its upper threshold and no ancestor of
depth $d < h$ is within its thresholds, no depth is rebalanced.

Source claims: The source rebalances a leaf that has a free slot by spreading its elements and the
new one evenly over it; for a full leaf, it looks for the ancestor to rebalance, and rebalances it,
before it places the new element (Michael A. Bender, Erik D. Demaine, Martín Farach-Colton,
*Cache-Oblivious B-Trees*, SIAM Journal on Computing 35(2) (2005), Section 2.3, page 9 of the copy
its authors post).

Source: Michael A. Bender, Erik D. Demaine, Martín Farach-Colton, *Cache-Oblivious B-Trees*, SIAM
Journal on Computing 35(2) (2005), Section 2.3, pages 8–9 of the copy its authors post; that
section bases its structure and analysis on Itai, Konheim and Rodeh, *A Sparse Table
Implementation of Priority Queues* (ICALP 1981). -/
def IsRebalanceDepth (T : Thresholds) (A : PackedMemoryArray α s h) (j d : ℕ) : Prop :=
  (d = h ∧ density s h h (A.count h j + 1) ≤ T.upper h h) ∨
    (T.upper h h < density s h h (A.count h j + 1) ∧ d < h ∧
      WithinThresholds T s h d (A.count d (ancestor h d j) + 1) ∧
      ∀ e, d < e → e < h → ¬ WithinThresholds T s h e (A.count e (ancestor h e j) + 1))

/-- **Elements spread evenly over a window of a packed memory array.** A packed memory array $A$
with $2^h$ segments of $s$ slots spreads $k$ elements evenly over the window of node $(d, i)$,
which has $w = s \cdot 2^{h - d}$ slots starting at slot $i w$, when every run of consecutive
slots of the window holds its proportional share of the $k$ elements up to less than one element:
for all $a \le b \le w$, the number of slots among $i w + a, \dots, i w + b - 1$ that hold an
element of $A$ differs from $(b - a) k / w$ by less than $1$. When $s = 0$, so that $w = 0$, the
condition always holds.

Source: derived here, after Michael A. Bender, Erik D. Demaine, Martín Farach-Colton,
*Cache-Oblivious B-Trees*, SIAM Journal on Computing 35(2) (2005), Section 2.3, page 9 of the copy
its authors post, which asks for the elements to be spread evenly but gives no precise condition. -/
def EvenlySpread (A : PackedMemoryArray α s h) (d i k : ℕ) : Prop :=
  ∀ a b : ℕ, a ≤ b → b ≤ capacity s h d →
    |(A.occupancy (Finset.Ico (i * capacity s h d + a) (i * capacity s h d + b)) : ℝ) -
        ((b : ℝ) - a) * k / capacity s h d| < 1

/-- **Insertion into a packed memory array.** Let $T$ be density thresholds, $A$ and $A'$ packed
memory arrays with $2^h$ segments of $s$ slots, and $x$ an element. Then $A'$ results from
inserting $x$ into $A$ when the stored elements of $A'$ are a permutation of $x$ followed by the
stored elements of $A$, and there are a segment $j$ of $x$ in $A$ and a depth $d$ such that:

* placing $x$ in segment $j$ rebalances the ancestor of depth $d$ of segment $j$, in the sense
  defined above for the depth an insertion rebalances: segment $j$ itself if, holding $x$, it
  does not exceed its upper threshold, and otherwise the nearest ancestor that, holding $x$, is
  within its thresholds;
* every slot outside the window $v$ of that ancestor has the same content in $A'$ as in $A$;
* $A'$ spreads $k + 1$ elements evenly over $v$, where $k$ is the number of elements of $A$ in
  $v$.

As a packed memory array, $A'$ holds its elements in sorted order, and it has the segments of $A$:
the array is not resized. When, for every segment $j$ of $x$, segment $j$ holding $x$ exceeds its
upper threshold and none of its ancestors of depth less than $h$, holding $x$, is within its
thresholds, no array results from inserting $x$ into $A$.

Source claims: When the segment receiving the new element has no free slot, the source first goes up
the tree to the nearest ancestor within its thresholds, spreads the elements of that ancestor evenly
over its window, and then spreads the new element and the elements of the segment evenly over the
segment. The source also rebuilds the structure in a new array each time the number of elements
grows or shrinks by a constant factor (Michael A. Bender, Erik D. Demaine, Martín Farach-Colton,
*Cache-Oblivious B-Trees*, SIAM Journal on Computing 35(2) (2005), Section 2.3, page 9 of the copy
its authors post).

Source: Michael A. Bender, Erik D. Demaine, Martín Farach-Colton, *Cache-Oblivious B-Trees*, SIAM
Journal on Computing 35(2) (2005), Section 2.3, pages 8–9 of the copy its authors post; that
section bases its structure and analysis on Itai, Konheim and Rodeh, *A Sparse Table
Implementation of Priority Queues* (ICALP 1981). -/
def IsInsertion (T : Thresholds) (A : PackedMemoryArray α s h) (x : α)
    (A' : PackedMemoryArray α s h) : Prop :=
  A'.elements.Perm (x :: A.elements) ∧ ∃ j d, A.IsSegmentOf x j ∧ IsRebalanceDepth T A j d ∧
    (∀ p : Fin (s * 2 ^ h), (p : ℕ) ∉ window s h d (ancestor h d j) → A'.slot p = A.slot p) ∧
    A'.EvenlySpread d (ancestor h d j) (A.count d (ancestor h d j) + 1)

/-- **Packed memory arrays with $\Theta(N)$ slots and segments of $\Theta(\log N)$ slots.** Let
$(A_i)_{i \in \iota}$ be a family of packed memory arrays, where $A_i$ has $2^{h_i}$ segments of
$s_i$ slots and stores $N_i$ elements. The family has $\Theta(N)$ slots and segments of
$\Theta(\log N)$ slots when $s_i \cdot 2^{h_i} = \Theta(N_i)$ and $s_i = \Theta(\log N_i)$ as
$N_i \to \infty$, with $\log$ the natural logarithm: for some constants $C$ and $C'$ and some
$N_0$, every index $i$ with $N_i \ge N_0$ satisfies $s_i 2^{h_i} \le C N_i$,
$N_i \le C' s_i 2^{h_i}$, $s_i \le C \log N_i$ and $\log N_i \le C' s_i$. Here each $\Theta$ is
a two-sided bound up to constant factors that holds for all indices $i$ with $N_i$ large enough
(eventually as $N_i \to \infty$). A family whose
$N_i$ are bounded always qualifies, since an $N_0$ above them leaves no index to check.

Source: derived here, after Michael A. Bender, Erik D. Demaine, Martín Farach-Colton,
*Cache-Oblivious B-Trees*, SIAM Journal on Computing 35(2) (2005), Section 2.3, page 8 of the copy
its authors post, which takes an array of size $P = cN$ for a constant $c$ and segments of
$\Theta(\log P)$ slots. -/
def IsThetaSized {ι : Type*} {s h : ι → ℕ} (A : (i : ι) → PackedMemoryArray α (s i) (h i)) :
    Prop :=
  (fun i => ((s i * 2 ^ h i : ℕ) : ℝ))
      =Θ[Filter.comap (fun i => (A i).elements.length) Filter.atTop]
      (fun i => ((A i).elements.length : ℝ)) ∧
    (fun i => (s i : ℝ))
      =Θ[Filter.comap (fun i => (A i).elements.length) Filter.atTop]
      (fun i => Real.log ((A i).elements.length : ℝ))

end PackedMemoryArray

end Cslib.Algorithms.Lean

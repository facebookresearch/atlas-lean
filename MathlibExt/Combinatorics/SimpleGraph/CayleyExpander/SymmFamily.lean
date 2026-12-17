/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.PropertyT.LeftTranslate
public import MathlibExt.Combinatorics.SimpleGraph.SpectralExpander
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Symmetric families of group elements and their adjacency operators

A `SymmFamily G ι` is a family `gen : ι → G` indexed by a finite type, with a fixed-point-free
involution `inv` of the labels such that `gen (inv i) = (gen i)⁻¹`; labels carrying the identity
are allowed. It defines a regular Cayley multigraph on `G`, whose adjacency operator acts on real
functions by `(op f) g = ∑ i, f (gen i * g)`. `HasBound μ` says `‖op f‖ ≤ μ ‖f‖` (`L²` norms)
for every `f` with `∑ g, f g = 0`; for `μ ≥ 0` this is
`MathlibExt.Combinatorics.SpectralExpander.IsSpectralBound` for the adjacency matrix
(`hasBound_iff_isSpectralBound`).

The constructions used to amplify a spectral bound:

* `hasBound_of_abs_inner_le`: a bound on the quadratic form of `op` on mean-zero functions bounds
  `op` itself (polarization; `op` is self-adjoint, `sum_op_mul`);
* `cube`: the family of triple products `gen c * gen b * gen a`, whose operator is `op³`, and
  `exists_power`, its iterates;
* `idCount_le`: the number of identity labels is at most `μ + |ι| / |G|` (a return-probability
  bound);
* `repair`: replace the identity labels, in inverse pairs, by a fixed `g₀ ≠ 1` and `g₀⁻¹`;
* `copies`, `sum`, `transfer` and `pairFamily`: copies, disjoint unions, relabelling, and inverse
  pairs of one element.
-/

namespace MathlibExt.Combinatorics.CayleyExpander

open Finset MathlibExt.GroupTheory.PropertyT

/-- **Symmetric family of group elements.** For a group $G$ and a set $I$ of labels, a family
$(g_i)_{i \in I}$ of elements of $G$, together with an involution $\iota$ of $I$ without fixed
points such that $g_{\iota(i)} = g_i^{-1}$ for every $i \in I$. Labels carrying the identity are
allowed, repetitions among the $g_i$ are allowed, and the $g_i$ need not generate $G$.

Source: defined here. -/
structure SymmFamily (G : Type*) [Group G] (ι : Type*) where
  /-- The element $g_i$ of $G$ carried by the label $i$. -/
  gen : ι → G
  /-- The involution $\iota$ of the labels, with $g_{\iota(i)} = g_i^{-1}$. -/
  inv : ι → ι
  inv_inv : ∀ i, inv (inv i) = i
  inv_ne : ∀ i, inv i ≠ i
  gen_inv : ∀ i, gen (inv i) = (gen i)⁻¹

namespace SymmFamily

variable {G ι κ : Type*} [Group G] [Fintype ι] [Fintype κ] (S : SymmFamily G ι)

/-- **The label involution as a permutation.** For a group $G$ and a symmetric family
$(g_i)_{i \in I}$ of elements of $G$ with involution $\iota$ of the labels, the map $\iota$ as a
bijection of $I$ onto itself, with inverse $\iota$.

Source: defined here. -/
def invEquiv : ι ≃ ι :=
  ⟨S.inv, S.inv, S.inv_inv, S.inv_inv⟩

/-- **Adjacency operator.** For a group $G$ and a symmetric family $(g_i)_{i \in I}$ of elements of
$G$ indexed by a finite set $I$, the operator $A$ on functions $f : G \to \mathbb{R}$ given by
$(Af)(g) = \sum_{i \in I} f(g_i g)$ for $g \in G$.

Source: defined here. -/
def op (f : G → ℝ) : G → ℝ :=
  fun g => ∑ i, f (S.gen i * g)

theorem op_eq_sum_leftTranslate (f : G → ℝ) : S.op f = ∑ i, leftTranslate (S.gen i) f := by
  funext g
  simp [op, Finset.sum_apply]

/-- **No identity label.** A symmetric family $(g_i)_{i \in I}$ of elements of a group $G$ has no
identity label if $g_i \ne 1$ for every $i \in I$.

Source: defined here. -/
def NeOne : Prop :=
  ∀ i, S.gen i ≠ 1

variable [Fintype G]

/-- **Total sum under the adjacency operator.** Let $G$ be a finite group and $(g_i)_{i \in I}$ a
symmetric family of elements of $G$ indexed by a finite set $I$, with adjacency operator
$(Af)(g) = \sum_{i \in I} f(g_i g)$. Then $\sum_{g \in G} (Af)(g) = |I| \sum_{g \in G} f(g)$ for
every $f : G \to \mathbb{R}$. -/
theorem sum_op (f : G → ℝ) : ∑ g, S.op f g = Fintype.card ι * ∑ g, f g := by
  simp only [op]
  rw [Finset.sum_comm]
  have : ∀ i, ∑ g, f (S.gen i * g) = ∑ g, f g := fun i =>
    Equiv.sum_comp (Equiv.mulLeft (S.gen i)) f
  simp [this]

theorem sum_op_eq_zero {f : G → ℝ} (hf : ∑ g, f g = 0) : ∑ g, S.op f g = 0 := by
  rw [sum_op, hf, mul_zero]

/-- **Self-adjointness of the adjacency operator.** Let $G$ be a finite group and $(g_i)_{i \in I}$
a symmetric family of elements of $G$ indexed by a finite set $I$, with adjacency operator
$(Af)(g) = \sum_{i \in I} f(g_i g)$. Then
$\sum_{g \in G} (Af)(g)\, h(g) = \sum_{g \in G} f(g)\, (Ah)(g)$ for all
$f, h : G \to \mathbb{R}$. -/
theorem sum_op_mul (f h : G → ℝ) : ∑ g, S.op f g * h g = ∑ g, f g * S.op h g := by
  simp only [op, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have key : ∀ i, ∑ g, f (S.gen i * g) * h g = ∑ g, f g * h (S.gen (S.inv i) * g) := by
    intro i
    rw [← Equiv.sum_comp (Equiv.mulLeft (S.gen i)⁻¹)]
    simp [S.gen_inv]
  simp only [key]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  exact Equiv.sum_comp S.invEquiv (fun i => f g * h (S.gen i * g))

/-- **Operator bound on mean-zero functions.** For a finite group $G$, a symmetric family
$(g_i)_{i \in I}$ of elements of $G$ indexed by a finite set $I$, with adjacency operator
$(Af)(g) = \sum_{i \in I} f(g_i g)$, and $\mu \in \mathbb{R}$, the family has operator bound
$\mu$ if $\lVert Af \rVert \le \mu \lVert f \rVert$ for every $f : G \to \mathbb{R}$ with
$\sum_{g \in G} f(g) = 0$, where $\lVert f \rVert = \bigl(\sum_{g \in G} f(g)^2\bigr)^{1/2}$.

Source: defined here. -/
def HasBound (μ : ℝ) : Prop :=
  ∀ f : G → ℝ, ∑ g, f g = 0 → ‖WithLp.toLp 2 (S.op f)‖ ≤ μ * ‖WithLp.toLp 2 f‖

theorem HasBound.mono {S : SymmFamily G ι} {μ ν : ℝ} (h : S.HasBound μ) (hμν : μ ≤ ν) :
    S.HasBound ν :=
  fun f hf => (h f hf).trans (mul_le_mul_of_nonneg_right hμν (norm_nonneg _))

/-- **Trivial bound on the adjacency operator.** Let $G$ be a finite group and $(g_i)_{i \in I}$ a
symmetric family of elements of $G$ indexed by a finite set $I$, with adjacency operator
$(Af)(g) = \sum_{i \in I} f(g_i g)$. Then $\lVert Af \rVert \le |I|\, \lVert f \rVert$ for every
$f : G \to \mathbb{R}$, where $\lVert f \rVert = \bigl(\sum_{g \in G} f(g)^2\bigr)^{1/2}$. -/
theorem norm_toLp_op_le (f : G → ℝ) :
    ‖WithLp.toLp 2 (S.op f)‖ ≤ Fintype.card ι * ‖WithLp.toLp 2 f‖ := by
  rw [op_eq_sum_leftTranslate, WithLp.toLp_sum]
  refine (norm_sum_le _ _).trans ?_
  simp

theorem hasBound_card : S.HasBound (Fintype.card ι) :=
  fun f _ => S.norm_toLp_op_le f

/-- **Operator bound from a bound on the quadratic form.** Let $G$ be a finite group,
$(g_i)_{i \in I}$ a symmetric family of elements of $G$ indexed by a finite set $I$, with
adjacency operator $(Af)(g) = \sum_{i \in I} f(g_i g)$, and $\mu > 0$. If
$\bigl\lvert \sum_{g \in G} (Af)(g)\, f(g) \bigr\rvert \le \mu \lVert f \rVert^2$ for every
$f : G \to \mathbb{R}$ with $\sum_{g \in G} f(g) = 0$, where
$\lVert f \rVert = \bigl(\sum_{g \in G} f(g)^2\bigr)^{1/2}$, then the family has operator bound
$\mu$. -/
theorem hasBound_of_abs_inner_le {μ : ℝ} (hμ : 0 < μ)
    (h : ∀ f : G → ℝ, ∑ g, f g = 0 → |∑ g, S.op f g * f g| ≤ μ * ‖WithLp.toLp 2 f‖ ^ 2) :
    S.HasBound μ := by
  intro x hx
  set y := S.op x with hy
  set t := 1 / μ with ht
  have hy0 : ∑ g, y g = 0 := S.sum_op_eq_zero hx
  have op_lin : ∀ (c : ℝ), S.op (fun g => x g + c * y g) = fun g => y g + c * S.op y g := by
    intro c
    funext g
    simp [op, Finset.sum_add_distrib, Finset.mul_sum, hy]
  have mz : ∀ c : ℝ, ∑ g, (x g + c * y g) = 0 := by
    intro c
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx, hy0, mul_zero, add_zero]
  have hp := h _ (mz t)
  have hm := h _ (mz (-t))
  rw [op_lin, sq_norm_toLp_eq_sum_sq] at hp hm
  set A := ∑ g, x g ^ 2
  set B := ∑ g, y g ^ 2
  set C := ∑ g, y g * x g
  set D := ∑ g, S.op y g * y g
  have hsym : ∑ g, S.op y g * x g = B := by
    rw [S.sum_op_mul, ← hy]
    simp only [B, sq]
  have e1 : ∀ c : ℝ, ∑ g, (y g + c * S.op y g) * (x g + c * y g) =
      C + c * B + c * B + c ^ 2 * D := by
    intro c
    have : ∑ g, (y g + c * S.op y g) * (x g + c * y g) =
        C + c * B + c * (∑ g, S.op y g * x g) + c ^ 2 * D := by
      simp only [C, B, D, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      ring
    rw [this, hsym]
  have e2 : ∀ c : ℝ, ∑ g, (x g + c * y g) ^ 2 = A + 2 * c * C + c ^ 2 * B := by
    intro c
    simp only [A, B, C, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  rw [e1, e2] at hp hm
  have hdiff : 4 * t * B ≤ 2 * μ * A + 2 * μ * t ^ 2 * B := by
    have := abs_le.mp hp
    have := abs_le.mp hm
    nlinarith
  have hB : B ≤ μ ^ 2 * A := by
    have htμ : μ * t = 1 := by rw [ht]; field_simp
    have : 2 * t * B ≤ 2 * μ * A := by
      have h2 : 2 * μ * t ^ 2 * B = 2 * t * B * (μ * t) := by ring
      rw [h2, htμ] at hdiff
      linarith
    have h3 : 2 * t * B * μ ≤ 2 * μ * A * μ := mul_le_mul_of_nonneg_right this hμ.le
    have h4 : 2 * t * B * μ = 2 * B * (μ * t) := by ring
    rw [h4, htμ] at h3
    nlinarith
  have hA : A = ‖WithLp.toLp 2 x‖ ^ 2 := (sq_norm_toLp_eq_sum_sq x).symm
  have hB' : B = ‖WithLp.toLp 2 y‖ ^ 2 := (sq_norm_toLp_eq_sum_sq y).symm
  rw [hA, hB'] at hB
  have := mul_nonneg hμ.le (norm_nonneg (WithLp.toLp 2 x))
  nlinarith [norm_nonneg (WithLp.toLp 2 y), sq_nonneg (‖WithLp.toLp 2 y‖ - μ * ‖WithLp.toLp 2 x‖),
    sq_nonneg (‖WithLp.toLp 2 y‖ + μ * ‖WithLp.toLp 2 x‖)]

/-! ### Triple products -/

/-- **Family of triple products.** For a group $G$ and a symmetric family $(g_i)_{i \in I}$ of
elements of $G$ with involution $\iota$ of the labels, the symmetric family indexed by $I^3$ in
which the label $(a, b, c)$ carries $g_c g_b g_a$, with involution
$(a, b, c) \mapsto (\iota(c), \iota(b), \iota(a))$.

Source: defined here. -/
def cube : SymmFamily G (ι × ι × ι) where
  gen x := S.gen x.2.2 * S.gen x.2.1 * S.gen x.1
  inv x := (S.inv x.2.2, S.inv x.2.1, S.inv x.1)
  inv_inv x := by simp [S.inv_inv]
  inv_ne x h := S.inv_ne x.2.1 (congrArg (fun y => y.2.1) h)
  gen_inv x := by simp [S.gen_inv, mul_assoc]

omit [Fintype G] in
theorem op_cube (f : G → ℝ) : S.cube.op f = S.op (S.op (S.op f)) := by
  funext g
  simp [op, cube, Fintype.sum_prod_type, mul_assoc]

theorem HasBound.cube {S : SymmFamily G ι} {μ : ℝ} (h : S.HasBound μ) (hμ : 0 ≤ μ) :
    S.cube.HasBound (μ ^ 3) := by
  intro f hf
  rw [op_cube]
  have h1 := h f hf
  have h2 := h _ (S.sum_op_eq_zero hf)
  have h3 := h _ (S.sum_op_eq_zero (S.sum_op_eq_zero hf))
  calc ‖WithLp.toLp 2 (S.op (S.op (S.op f)))‖ ≤ μ * ‖WithLp.toLp 2 (S.op (S.op f))‖ := h3
    _ ≤ μ * (μ * ‖WithLp.toLp 2 (S.op f)‖) := mul_le_mul_of_nonneg_left h2 hμ
    _ ≤ μ * (μ * (μ * ‖WithLp.toLp 2 f‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hμ) hμ
    _ = μ ^ 3 * ‖WithLp.toLp 2 f‖ := by ring

/-! ### Relabelling, copies, sums and inverse pairs -/

/-- **Relabelling a family.** For a group $G$, a symmetric family $(g_i)_{i \in I}$ of elements of
$G$ with involution $\iota$ of the labels and a bijection $e : I \to K$, the symmetric family
indexed by $K$ in which the label $k$ carries $g_{e^{-1}(k)}$, with involution
$e \circ \iota \circ e^{-1}$.

Source: defined here. -/
def transfer (e : ι ≃ κ) : SymmFamily G κ where
  gen k := S.gen (e.symm k)
  inv k := e (S.inv (e.symm k))
  inv_inv k := by simp [S.inv_inv]
  inv_ne k h := S.inv_ne (e.symm k) (by simpa using congrArg e.symm h)
  gen_inv k := by simp [S.gen_inv]

omit [Fintype G] in
theorem op_transfer (e : ι ≃ κ) (f : G → ℝ) : (S.transfer e).op f = S.op f := by
  funext g
  exact Equiv.sum_comp e.symm (fun i => f (S.gen i * g))

theorem HasBound.transfer {S : SymmFamily G ι} {μ : ℝ} (h : S.HasBound μ) (e : ι ≃ κ) :
    (S.transfer e).HasBound μ := by
  intro f hf
  rw [op_transfer]
  exact h f hf

omit [Fintype ι] [Fintype κ] [Fintype G] in
theorem NeOne.transfer {S : SymmFamily G ι} (h : S.NeOne) (e : ι ≃ κ) : (S.transfer e).NeOne :=
  fun k => h (e.symm k)

/-- **Copies of a family.** For a group $G$, a symmetric family $(g_i)_{i \in I}$ of elements of $G$
with involution $\iota$ of the labels and a set $K$, the symmetric family indexed by $K \times I$
in which the label $(k, i)$ carries $g_i$, with involution $(k, i) \mapsto (k, \iota(i))$.

Source: defined here. -/
def copies (κ : Type*) : SymmFamily G (κ × ι) where
  gen x := S.gen x.2
  inv x := (x.1, S.inv x.2)
  inv_inv x := by simp [S.inv_inv]
  inv_ne x h := S.inv_ne x.2 (congrArg Prod.snd h)
  gen_inv x := S.gen_inv x.2

omit [Fintype G] in
theorem op_copies (f : G → ℝ) : (S.copies κ).op f = fun g => Fintype.card κ * S.op f g := by
  funext g
  simp [op, copies, Fintype.sum_prod_type]

theorem HasBound.copies {S : SymmFamily G ι} {μ : ℝ} (h : S.HasBound μ) :
    (S.copies κ).HasBound (Fintype.card κ * μ) := by
  intro f hf
  rw [op_copies]
  have : ‖WithLp.toLp 2 (fun g => (Fintype.card κ : ℝ) * S.op f g)‖ =
      Fintype.card κ * ‖WithLp.toLp 2 (S.op f)‖ := by
    have e : (fun g => (Fintype.card κ : ℝ) * S.op f g) = (Fintype.card κ : ℝ) • S.op f := by
      funext g
      simp
    rw [e, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [this, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h f hf) (Nat.cast_nonneg _)

omit [Fintype ι] [Fintype κ] [Fintype G] in
theorem NeOne.copies {S : SymmFamily G ι} (h : S.NeOne) : (S.copies κ).NeOne :=
  fun x => h x.2

/-- **Union of two families.** For a group $G$ and symmetric families $(g_i)_{i \in I}$ and
$(h_k)_{k \in K}$ of elements of $G$ with involutions $\iota$ of $I$ and $\kappa$ of $K$, the
symmetric family indexed by the disjoint union $I \sqcup K$ in which $i \in I$ carries $g_i$ and
$k \in K$ carries $h_k$, with involution $\iota$ on $I$ and $\kappa$ on $K$.

Source: defined here. -/
def sum (T : SymmFamily G κ) : SymmFamily G (ι ⊕ κ) where
  gen := Sum.elim S.gen T.gen
  inv := Sum.map S.inv T.inv
  inv_inv x := by cases x <;> simp [S.inv_inv, T.inv_inv]
  inv_ne x h := by
    cases x with
    | inl i => exact S.inv_ne i (by simpa using h)
    | inr k => exact T.inv_ne k (by simpa using h)
  gen_inv x := by cases x <;> simp [S.gen_inv, T.gen_inv]

omit [Fintype G] in
theorem op_sum (T : SymmFamily G κ) (f : G → ℝ) : (S.sum T).op f = S.op f + T.op f := by
  funext g
  simp [op, sum, Fintype.sum_sum_type]

theorem HasBound.sum {S : SymmFamily G ι} {T : SymmFamily G κ} {μ ν : ℝ} (hS : S.HasBound μ)
    (hT : T.HasBound ν) : (S.sum T).HasBound (μ + ν) := by
  intro f hf
  rw [op_sum, add_mul, WithLp.toLp_add]
  exact (norm_add_le _ _).trans (add_le_add (hS f hf) (hT f hf))

omit [Fintype ι] [Fintype κ] [Fintype G] in
theorem NeOne.sum {S : SymmFamily G ι} {T : SymmFamily G κ} (hS : S.NeOne) (hT : T.NeOne) :
    (S.sum T).NeOne := by
  intro x
  cases x with
  | inl i => exact hS i
  | inr k => exact hT k

end SymmFamily

/-- **Inverse pairs of one element.** For a group $G$, an element $g_0 \in G$ and
$n \in \mathbb{N}$, the symmetric family indexed by
$\{0, \dots, n - 1\} \times \{\mathrm{true}, \mathrm{false}\}$ in which $(j, \mathrm{true})$ carries
$g_0$ and $(j, \mathrm{false})$ carries $g_0^{-1}$, with involution $(j, b) \mapsto (j, \lnot b)$.
The case $g_0 = 1$ is allowed, and for $n = 0$ the family is empty.

Source: defined here. -/
def pairFamily {G : Type*} [Group G] (g₀ : G) (n : ℕ) : SymmFamily G (Fin n × Bool) where
  gen x := if x.2 then g₀ else g₀⁻¹
  inv x := (x.1, !x.2)
  inv_inv x := by simp
  inv_ne x h := by cases x with | mk j b => cases b <;> simp at h
  gen_inv x := by cases x with | mk j b => cases b <;> simp

theorem pairFamily_neOne {G : Type*} [Group G] {g₀ : G} (hg₀ : g₀ ≠ 1) (n : ℕ) :
    (pairFamily g₀ n).NeOne := by
  intro x
  cases x with
  | mk j b => cases b <;> simp [pairFamily, hg₀]

namespace SymmFamily

variable {G ι : Type*} [Group G] [Fintype ι] (S : SymmFamily G ι)

/-! ### Identity labels -/

open Classical in
/-- **Number of identity labels.** For a group $G$ and a symmetric family $(g_i)_{i \in I}$ of
elements of $G$ indexed by a finite set $I$, the number of labels $i \in I$ with $g_i = 1$.

Source: defined here. -/
noncomputable def idCount : ℕ :=
  (univ.filter fun i => S.gen i = 1).card

variable [Fintype G]

open Classical in
/-- **Identity labels under an operator bound.** Let $G$ be a finite group and $(g_i)_{i \in I}$ a
symmetric family of elements of $G$ indexed by a finite set $I$ that has operator bound $\mu$,
where $\mu \ge 0$. Then the number of labels $i$ with $g_i = 1$ is at most $\mu + |I| / |G|$. -/
theorem idCount_le {μ : ℝ} (h : S.HasBound μ) (hμ : 0 ≤ μ) :
    (S.idCount : ℝ) ≤ μ + Fintype.card ι / Fintype.card G := by
  set n : ℝ := (Fintype.card G : ℝ)
  set K : ℝ := (Fintype.card ι : ℝ)
  have hn : 0 < n := by simp [n, Fintype.card_pos]
  set c : ℝ := 1 / n
  set δ : G → ℝ := fun g => if g = 1 then 1 else 0
  set x : G → ℝ := fun g => δ g - c
  have hδ : ∑ g, δ g = 1 := by simp [δ]
  have hδ2 : ∑ g, δ g ^ 2 = 1 := by simp [δ]
  have hcn : c * n = 1 := by simp only [c]; rw [one_div, inv_mul_cancel₀ hn.ne']
  have hx : ∑ g, x g = 0 := by
    simp only [x, Finset.sum_sub_distrib, hδ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h' : n * c = 1 := by rw [mul_comm]; exact hcn
    have h'' : (Fintype.card G : ℝ) * c = 1 := h'
    linarith
  have hopx : ∀ g, S.op x g = S.op δ g - K * c := by
    intro g
    simp [op, x, Finset.sum_sub_distrib, K]
  have hid : ∑ g, S.op δ g * δ g = S.idCount := by
    simp only [δ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [op, idCount, Finset.sum_boole]
  have hsumδ : ∑ g, S.op δ g = K := by rw [sum_op, hδ, mul_one]
  have hinner : ∑ g, S.op x g * x g = S.idCount - K * c := by
    simp only [hopx, x]
    have : ∀ g, (S.op δ g - K * c) * (δ g - c) =
        S.op δ g * δ g - c * S.op δ g - K * c * δ g + K * c * c := by
      intro g; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hid,
      hsumδ, hδ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (Fintype.card G : ℝ) = n := rfl
    rw [this]
    have : K * c * c * n = K * c := by rw [mul_assoc, hcn, mul_one]
    nlinarith [this]
  have hx2 : ‖WithLp.toLp 2 x‖ ^ 2 ≤ 1 := by
    rw [sq_norm_toLp_eq_sum_sq]
    have : ∀ g, x g ^ 2 = δ g ^ 2 - 2 * c * δ g + c * c := by intro g; simp only [x]; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hδ2, hδ,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (Fintype.card G : ℝ) = n := rfl
    rw [this]
    have hc : 0 ≤ c := by positivity
    nlinarith [hcn]
  have hcs : |∑ g, S.op x g * x g| ≤ ‖WithLp.toLp 2 (S.op x)‖ * ‖WithLp.toLp 2 x‖ :=
    (abs_sum_le_sum_abs _ _).trans
      (by simpa [abs_mul] using sum_abs_mul_abs_le_norm_toLp_mul (S.op x) x)
  have hb := h x hx
  have : |∑ g, S.op x g * x g| ≤ μ * ‖WithLp.toLp 2 x‖ ^ 2 := by
    refine hcs.trans ?_
    calc ‖WithLp.toLp 2 (S.op x)‖ * ‖WithLp.toLp 2 x‖ ≤ μ * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 x‖ :=
          mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ = μ * ‖WithLp.toLp 2 x‖ ^ 2 := by ring
  rw [hinner] at this
  have h1 : (S.idCount : ℝ) - K * c ≤ μ := by
    have := (abs_le.mp this).2
    nlinarith [mul_le_mul_of_nonneg_left hx2 hμ]
  have : K * c = K / n := by simp [c, div_eq_mul_inv]
  linarith

open Classical in
/-- **Replacing the identity labels.** For a group $G$, a symmetric family $(g_i)_{i \in I}$ of
elements of $G$ with involution $\iota$ of the labels, a linear order on $I$ and $g_0 \in G$, the
symmetric family with the same labels and the same involution in which a label $i$ with
$g_i \ne 1$ carries $g_i$, and a label $i$ with $g_i = 1$ carries $g_0$ if $i < \iota(i)$ and
$g_0^{-1}$ if $\iota(i) < i$.

Source: defined here. -/
noncomputable def repair [LinearOrder ι] (g₀ : G) : SymmFamily G ι where
  gen i := if S.gen i = 1 then (if i < S.inv i then g₀ else g₀⁻¹) else S.gen i
  inv := S.inv
  inv_inv := S.inv_inv
  inv_ne := S.inv_ne
  gen_inv i := by
    have hiff : S.gen (S.inv i) = 1 ↔ S.gen i = 1 := by rw [S.gen_inv, inv_eq_one]
    by_cases h1 : S.gen i = 1
    · have h2 : S.gen (S.inv i) = 1 := hiff.mpr h1
      have hne := S.inv_ne i
      simp only [h1, h2, S.inv_inv, ↓reduceIte]
      rcases lt_or_gt_of_ne hne with h | h
      · simp [h, lt_asymm h]
      · simp [h, lt_asymm h]
    · have h2 : ¬ S.gen (S.inv i) = 1 := fun h => h1 (hiff.mp h)
      simp only [h1, h2, ↓reduceIte]
      exact S.gen_inv i

omit [Fintype ι] [Fintype G] in
theorem neOne_repair [LinearOrder ι] {g₀ : G} (hg₀ : g₀ ≠ 1) : (S.repair g₀).NeOne := by
  intro i
  simp only [repair]
  split_ifs with h1 h2
  · exact hg₀
  · exact inv_ne_one.mpr hg₀
  · exact h1

open Classical in
theorem HasBound.repair [LinearOrder ι] {S : SymmFamily G ι} {μ : ℝ} (h : S.HasBound μ)
    (g₀ : G) : (S.repair g₀).HasBound (μ + 2 * S.idCount) := by
  intro f hf
  have hdiff : (S.repair g₀).op f - S.op f =
      ∑ i ∈ univ.filter (fun i => S.gen i = 1), (leftTranslate ((S.repair g₀).gen i) f - f) := by
    rw [op_eq_sum_leftTranslate, op_eq_sum_leftTranslate, ← Finset.sum_sub_distrib,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : S.gen i = 1
    · simp only [h1, ↓reduceIte, leftTranslate_one]
    · have hg : (S.repair g₀).gen i = S.gen i := by unfold SymmFamily.repair; simp [h1]
      simp [h1, hg]
  have hle : ‖WithLp.toLp 2 ((S.repair g₀).op f - S.op f)‖ ≤
      S.idCount * (2 * ‖WithLp.toLp 2 f‖) := by
    rw [hdiff, WithLp.toLp_sum]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ univ.filter (fun i => S.gen i = 1),
          ‖WithLp.toLp 2 (leftTranslate ((S.repair g₀).gen i) f - f)‖
        ≤ ∑ _i ∈ univ.filter (fun i => S.gen i = 1), 2 * ‖WithLp.toLp 2 f‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [WithLp.toLp_sub]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_toLp_leftTranslate]
          linarith
      _ = S.idCount * (2 * ‖WithLp.toLp 2 f‖) := by simp [idCount]
  have := norm_add_le (WithLp.toLp 2 ((S.repair g₀).op f - S.op f)) (WithLp.toLp 2 (S.op f))
  rw [← WithLp.toLp_add, sub_add_cancel] at this
  have h2 := h f hf
  nlinarith

end SymmFamily

/-- **Powers of an operator bound.** Let $G$ be a finite group, $(g_i)_{i \in I}$ a symmetric family
of elements of $G$ indexed by a finite set $I$ that has operator bound $\mu$, where $\mu \ge 0$,
and $n \in \mathbb{N}$. Then there is a symmetric family of elements of $G$, indexed by a finite
set with $|I|^{3^n}$ elements, that has operator bound $\mu^{3^n}$. -/
theorem SymmFamily.exists_power {G : Type} [Group G] [Fintype G] {ι : Type} [Fintype ι]
    (S : SymmFamily G ι) {μ : ℝ} (hμ : 0 ≤ μ) (hS : S.HasBound μ) (n : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (P : SymmFamily G κ),
      Fintype.card κ = Fintype.card ι ^ 3 ^ n ∧ P.HasBound (μ ^ 3 ^ n) := by
  induction n with
  | zero => exact ⟨ι, inferInstance, S, by simp, by simpa using hS⟩
  | succ n ih =>
    obtain ⟨κ, _, P, hcard, hP⟩ := ih
    refine ⟨κ × κ × κ, inferInstance, P.cube, ?_, ?_⟩
    · simp [Fintype.card_prod, hcard, pow_succ, pow_mul]
      ring
    · have := hP.cube (pow_nonneg hμ _)
      rwa [← pow_mul, ← pow_succ] at this

/-! ### The adjacency matrix -/

namespace SymmFamily

open Matrix

variable {G ι : Type*} [Group G] [Fintype ι] [Fintype G] [DecidableEq G] (S : SymmFamily G ι)

/-- **Adjacency matrix of the Cayley multigraph.** For a group $G$ and a symmetric family
$(g_i)_{i \in I}$ of elements of $G$ indexed by a finite set $I$, the real matrix $M$ indexed by
$G \times G$ whose entry $M_{g, h}$ is the number of labels $i$ with $g_i g = h$.

Source: defined here. -/
noncomputable def cayleyMatrix : Matrix G G ℝ :=
  fun g h => (univ.filter fun i => S.gen i * g = h).card

/-- **Adjacency matrix and adjacency operator.** Let $G$ be a finite group and $(g_i)_{i \in I}$ a
symmetric family of elements of $G$ indexed by a finite set $I$, with adjacency matrix $M$, where
$M_{g, h}$ is the number of labels $i$ with $g_i g = h$. Then
$\sum_{h \in G} M_{g, h}\, x(h) = \sum_{i \in I} x(g_i g)$ for every $x : G \to \mathbb{R}$ and
every $g \in G$. -/
theorem cayleyMatrix_mulVec (x : G → ℝ) : S.cayleyMatrix *ᵥ x = S.op x := by
  funext g
  simp only [Matrix.mulVec, dotProduct, cayleyMatrix, card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [op]

/-- **Operator bound as a spectral bound on the adjacency matrix.** Let $G$ be a finite group,
$(g_i)_{i \in I}$ a symmetric family of elements of $G$ indexed by a finite set $I$, $M$ its
adjacency matrix, where $M_{g, h}$ is the number of labels $i$ with $g_i g = h$, and $\mu \ge 0$.
The family has operator bound $\mu$ if and only if
$\lVert M x \rVert^2 \le \mu^2 \lVert x \rVert^2$ (Euclidean norms) for every
$x : G \to \mathbb{R}$ with $\sum_{g \in G} x(g) = 0$. -/
theorem hasBound_iff_isSpectralBound {μ : ℝ} (hμ : 0 ≤ μ) :
    S.HasBound μ ↔ SpectralExpander.IsSpectralBound S.cayleyMatrix μ := by
  have e : ∀ y : G → ℝ, y ⬝ᵥ y = ‖WithLp.toLp 2 y‖ ^ 2 := fun y => by
    rw [sq_norm_toLp_eq_sum_sq]
    simp [dotProduct, sq]
  refine forall_congr' fun x => imp_congr_right fun _ => ?_
  rw [cayleyMatrix_mulVec, e, e, ← mul_pow,
    pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hμ (norm_nonneg _)) two_ne_zero]

end SymmFamily

end MathlibExt.Combinatorics.CayleyExpander

end

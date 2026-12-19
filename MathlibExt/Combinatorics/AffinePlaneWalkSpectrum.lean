/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RotationMapExpansion
public import MathlibExt.Combinatorics.ZigZagExpanderFamily
import Mathlib.Tactic

/-!
# The line-neighbor walk on the finite affine plane

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.8, pp. 124–125. The problem asks for regularity and the spectral upper bound and
suggests squaring the graph. O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag
graph product, and new constant-degree expanders*, Ann. of Math. 155 (2002), §5.1, Lemma 5.1 and its
proof, p. 178 (not read; unverified), for the line intersections, the two-step counts and the exact
norm, and Proposition 5.2 (not read; unverified) for the zig-zag tower. The explicit crossing point,
the energy identity and its equality case, the witness vector, the closed-form bound and the field
size threshold are derived here. No infinite family runtime is asserted. -/

open Finset Matrix Real

namespace MathlibExt.Combinatorics.AffinePlaneWalk

/-- **Line-neighbor rotation.** In the plane over a field $F$, the label $c$ at $(a,b)$ goes
to $(c,ac-b)$ and has reverse label $a$. A loop uses one label, not two half-edges.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.8(1), pp. 124–125, specifies the finite-field edge relation and asks for
regularity. Here the involution records both ends' labels explicitly. -/
@[expose] public def plane (F : Type*) [Field F] : RotationMap (F × F) F where
  rot p := ((p.2, p.1.1 * p.2 - p.1.2), p.1.1)
  rot_rot := by rintro ⟨⟨a, b⟩, c⟩; simp [mul_comm]

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Exactly one label for each point on the neighbor line.**
Here $F$ is a finite field. For vertices $(a,b),(c,d)$ the adjacency entry is one if $ac=b+d$ and
zero otherwise. Every vertex has $q=|F|$ distinct neighbors, including itself once precisely when
$a^2=2b$; this holds also in characteristic two.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.8(1), pp. 124–125, asks for regularity of the line-neighbor graph. Here the
adjacency multiplicities and distinct neighbor count are explicit. -/
public theorem neighbors (a b c d : F) : ((plane F).adjMatrix (a, b) (c, d) =
    if d = a * c - b then 1 else 0) ∧ (univ.image (fun i ↦ ((plane F).rot ((a, b), i)).1)).card =
      Fintype.card F := by
  constructor
  · simp only [RotationMap.adjMatrix, plane, card_filter, Prod.mk.injEq]
    simp [ite_and, eq_comm]
  · rw [card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h), card_univ]

/-- **Intersection of two actual neighbor sets.**
Here $F$ is a finite field. Equal vertices have the whole neighbor line in common; different
vertices with the same first coordinate have none. Otherwise the common point has first
coordinate $(d-b)/(c-a)$ and lies on the first vertex's line.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.8(1), pp. 124–125, defines adjacency by point-line incidence and hints to consider
the square. O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product, and
new constant-degree expanders*, Ann. of Math. 155 (2002), §5.1, proof of Lemma 5.1, p. 178 (not
read; unverified), gives the intersection sizes. Only the explicit crossing point is derived here.
-/
public theorem common_neighbors (a b c d : F) :
    let N (v : F × F) := univ.image fun i ↦ ((plane F).rot (v, i)).1
    let t := (d - b) / (c - a)
    N (a, b) ∩ N (c, d) = if a = c then (if b = d then N (a, b) else ∅)
      else {(t, a * t - b)} := by
  intro N t
  have mem (i j x y : F) : (x, y) ∈ N (i, j) ↔ y = i * x - j := by
    change (x, y) ∈ univ.image (fun s : F ↦ (s, i * s - j)) ↔ _
    simp [Prod.ext_iff, eq_comm]
  by_cases ha : a = c
  · subst c; by_cases hb : b = d
    · subst d; simp
    · ext ⟨x, y⟩
      suffices ¬ (y = a * x - b ∧ y = a * x - d) by simpa [hb, mem] using this
      rintro ⟨h, h'⟩; apply hb; linear_combination h - h'
  · simp only [ha, ite_false]
    ext ⟨x, y⟩
    simp only [mem_inter, mem, mem_singleton, Prod.mk.injEq]
    have hx : x = t ↔ x * (c - a) = d - b := eq_div_iff_mul_eq (sub_ne_zero.mpr (Ne.symm ha))
    constructor
    · rintro ⟨h1, h2⟩; have e : x = t := hx.mpr (by linear_combination h1 - h2)
      exact ⟨e, e ▸ h1⟩
    · rintro ⟨e, hy⟩; rw [← e] at hy; exact ⟨hy, by linear_combination hy - hx.mp e⟩

/-- **Counts of two-step walks.**
Here $F$ is a finite field. For $q=|F|$ there are $q$ labeled walks of length two from $(a,b)$ to
itself, none to a different vertex with first coordinate $a$, and exactly one to each vertex with
first coordinate $c≠a$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.8(1), pp. 124–125, suggests squaring the walk to prove the bound. O. Reingold,
S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product, and new constant-degree
expanders*, Ann. of Math. 155 (2002), §5.1, proof of Lemma 5.1, p. 178 (not read; unverified),
computes these entries. -/
public theorem two_step (a b c d : F) : (plane F).square.adjMatrix (a, b) (c, d) =
    if a = c then (if b = d then Fintype.card F else 0) else 1 := by
  rw [RotationMap.adjMatrix_square, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [(neighbors ..).1, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  by_cases h : a = c
  · subst c; simp [mul_comm, eq_comm]
  · have hn := sub_ne_zero.mpr (Ne.symm h)
    have eqn (x : F) : d = x * c - (a * x - b) ↔ x = (d - b) / (c - a) := by
      rw [eq_div_iff_mul_eq hn]; constructor <;> intro he <;> linear_combination (norm := ring) -he
    simp [h, eqn]

private theorem square_apply (x : F × F → ℝ) (a b : F) :
    ((plane F).square.adjMatrix *ᵥ x) (a, b) = Fintype.card F * x (a, b) +
      (∑ v, x v) - ∑ t, x (a, t) := by
  change ∑ v : F × F, (plane F).square.adjMatrix (a, b) v * x v = _
  have ent (v : F × F) : (plane F).square.adjMatrix (a, b) v =
      (if (a, b) = v then (Fintype.card F : ℝ) else 0) + 1 - (if a = v.1 then 1 else 0) := by
    rcases v with ⟨c, d⟩; rw [two_step]; by_cases ha : a = c <;> by_cases hb : b = d <;> simp [*]
  simp_rw [ent, sub_mul, add_mul, ite_mul, zero_mul, one_mul, sum_sub_distrib, sum_add_distrib]
  simp only [sum_ite_eq, mem_univ, ite_true]
  congr 1
  rw [Fintype.sum_prod_type, sum_comm]; simp

/-- **Energy identity for the unnormalized adjacency operator.**
Here $F$ is a finite field. For every real function $x$ on the $q^2$ vertices, its squared energy
after adjacency is $q$ times its original squared energy plus the square of its total sum minus
the sum of squared first-coordinate fiber sums.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.8(1), pp. 124–125, asks for an upper bound. Here self-adjointness and the
two-step counts give an equality for every input, centered or not. -/
public theorem energy (x : F × F → ℝ) :
    let y := (plane F).adjMatrix *ᵥ x
    y ⬝ᵥ y = Fintype.card F * (x ⬝ᵥ x) + (∑ v, x v) ^ 2 - ∑ a, (∑ b, x (a, b)) ^ 2 := by
  intro y
  have he : y ⬝ᵥ y = x ⬝ᵥ ((plane F).square.adjMatrix *ᵥ x) := by
    symm
    rw [RotationMap.adjMatrix_square, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      RotationMap.adjMatrix_transpose]
  rw [he, dotProduct]
  have h (v : F × F) := square_apply x v.1 v.2
  simp_rw [Prod.mk.eta] at h
  simp_rw [h, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  congr 1
  · congr 1
    · rw [dotProduct, mul_sum]; apply sum_congr rfl; intro v _; ring
    · rw [← sum_mul]; ring
  · rw [Fintype.sum_prod_type]; apply sum_congr rfl; intro i _; dsimp only; rw [← sum_mul]; ring

/-- **Which centered inputs attain the spectral bound.**
Here $F$ is a finite field. For a real function $x$ of total sum zero on the $q^2$ vertices,
adjacency scales its squared norm by exactly $q$ if and only if its sum within each fixed
first-coordinate fiber vanishes. This includes the zero input.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.8(1), pp. 124–125, asks for a norm bound. The characterization of equality here
follows by inspecting the sum of squared fiber sums. -/
public theorem attains_iff (x : F × F → ℝ) (hx : ∑ v, x v = 0) :
    let y := (plane F).adjMatrix *ᵥ x
    y ⬝ᵥ y = Fintype.card F * (x ⬝ᵥ x) ↔ ∀ a, ∑ b, x (a, b) = 0 := by
  intro y
  rw [energy, hx, zero_pow (by decide : 2 ≠ 0), add_zero]
  constructor
  · intro h a
    have hs : (∑ a, (∑ b, x (a, b)) ^ 2) = 0 := by linarith
    have ha := (sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (∑ b, x (i, b))).mp hs a (mem_univ _)
    exact pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp ha
  · intro h; simp [h]

private theorem scale (F : Type*) [Field F] [Fintype F] :
    (Fintype.card F : ℝ) * (1 / √(Fintype.card F)) = √(Fintype.card F) := by
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [mul_one_div, div_eq_iff (Real.sqrt_pos.mpr hq).ne']; nlinarith [Real.sq_sqrt hq.le]

/-- **Absolute normalized spectral bound.** For a finite field of size $q$, on the subspace
orthogonal to constants, the real adjacency operator has norm at most $\sqrt q$, or at most
$1/\sqrt q$ after division by the $q$ labels. No bipartiteness or loop deletion is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.8(1), pp. 124–125, asks for this spectral bound. Here the subtracted fiber
energies prove it for the actual labeled rotation map. -/
public theorem spectral (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    (plane F).IsNDLambdaGraph (1 / √(Fintype.card F)) := by
  refine ⟨by positivity, fun x hx ↦ ?_⟩
  have h := energy x
  dsimp only at h
  rw [hx, zero_pow (by decide : 2 ≠ 0), add_zero] at h
  rw [scale, Real.sq_sqrt (by positivity)]
  linarith [sum_nonneg (s := univ) fun a _ ↦ sq_nonneg (∑ b, x (a, b))]

/-- **Sharp norm on the mean-zero subspace.** For every finite field of size $q$, the
absolute normalized walk norm is exactly $1/\sqrt q$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.8(1), pp. 124–125, asks for an upper bound. O. Reingold, S. Vadhan and A. Wigderson,
*Entropy waves, the zig-zag graph product, and new constant-degree expanders*, Ann. of Math. 155
(2002), §5.1, Lemma 5.1 and its proof, p. 178 (not read; unverified), gives the exact value. -/
public theorem exact_norm (F : Type*) [Field F] [Fintype F] :
    (plane F).walkLambda = 1 / √(Fintype.card F) := by
  classical
  let G := plane F
  have hw := (G.isWalkBound_iff_isNDLambdaGraph _).mpr (spectral F)
  apply le_antisymm (G.walkLambda_le_of_bound hw)
  -- A signed pair of intercepts in one slope fiber has nonzero norm and attains the bound;
  -- it need not be an eigenvector.
  let x (v : F × F) : ℝ := (if v = (0, 0) then 1 else 0) - (if v = (0, 1) then 1 else 0)
  have fiber (a : F) : ∑ b, x (a, b) = 0 := by
    simp [x, Prod.mk.injEq, ite_and, sum_sub_distrib, sum_ite_irrel]
  have hz : ∑ v, x v = 0 := by rw [Fintype.sum_prod_type]; simp [fiber]
  have pos : 0 < x ⬝ᵥ x := by
    apply sum_pos' (fun v _ ↦ mul_self_nonneg (x v))
    exact ⟨(0, 0), mem_univ _, by simp [x, zero_ne_one]⟩
  have h := energy x
  simp only [hz, fiber, zero_pow (by decide : 2 ≠ 0), sum_const_zero, add_zero, sub_zero] at h
  have lam := (G.isWalkBound_iff_isNDLambdaGraph _).mp G.walkLambda_isLeast.1
  have hh := lam.2 x hz
  change ((plane F).adjMatrix *ᵥ x) ⬝ᵥ ((plane F).adjMatrix *ᵥ x) ≤ _ at hh
  rw [h] at hh
  have hsq := le_of_mul_le_mul_right hh pos
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left (a := (Fintype.card F : ℝ)) _ hq
  rw [scale]
  have hn := mul_nonneg hq.le lam.1
  nlinarith [Real.sq_sqrt hq.le, Real.sqrt_nonneg (Fintype.card F)]

/-- **Growing the number of vertices at fixed degree.** Start with the square of the
line-neighbor graph over $F$. At each round zig-zag the current graph with the original,
unsquared graph. The labels are pairs in $F^2$ at every depth, including round zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.8(2), p. 125, asks for appropriate graph operations to obtain a base graph.
O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product, and new
constant-degree expanders*, Ann. of Math. 155 (2002), §5.1 and Proposition 5.2, pp. 177–178 (not
read; unverified), build the same zig-zag tower, except that its first step tensors the graph with
itself where this one squares it. -/
@[expose] public def levels (F : Type*) [Field F] :
    (s : ℕ) → RotationMap (RotationMap.ZigZagFamilyVertex (F × F) s) (F × F)
  | 0 => (plane F).square
  | s + 1 => (levels F s).zigzag (plane F)

/-- **Parameters after each growth round.**
Here $F$ is a finite field. For $q=|F|$ and $u=1/\sqrt q$, round $s≥0$ has $(q^2)^{s+1}$
vertices, $q^2$ labels and absolute normalized norm at most $u^2+s(u+u^2)$. For large $s$ the
bound exceeds 1.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.8(2), p. 125, asks for a suitable finite base. The closed-form bound is derived
here from the rotation-map squaring and zig-zag estimates. -/
public theorem parameters (F : Type*) [Field F] [Fintype F] [DecidableEq F] (s : ℕ) :
    let q := Fintype.card F
    let u := 1 / √q
    Fintype.card (RotationMap.ZigZagFamilyVertex (F × F) s) = (q ^ 2) ^ (s + 1) ∧
    Fintype.card (F × F) = q ^ 2 ∧ (levels F s).IsNDLambdaGraph (u ^ 2 + s * (u + u ^ 2)) := by
  intro q u
  refine ⟨by simp [RotationMap.card_zigzagFamilyVertex, Fintype.card_prod, q, sq],
    by simp [Fintype.card_prod, q, sq], ?_⟩
  induction s with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact (spectral F).square
  | succ s ih =>
    exact (ih.zigzag (spectral F)).mono (by dsimp [u, q]; push_cast; exact le_of_eq (by ring))

/-- **A base graph for the fully explicit expander recursion.** For $q=|F|≥4096$ take
$D=q^2$. The graph at depth seven has exactly $D^8$ vertices, degree $D$, and absolute
normalized norm at most $1/8$, equivalently absolute spectral gap at least $7/8$.
This constructs the finite base, not the full expander family or a running-time bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.8(2), p. 125, asks for the base used in §4.3.3, Construction 4.38, p. 114. The
depth, sufficient field size and numerical estimate here come from the preceding finite
recurrence. -/
public theorem base_graph (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hq : 4096 ≤ Fintype.card F) :
    let D := Fintype.card F ^ 2
    Fintype.card (RotationMap.ZigZagFamilyVertex (F × F) 7) = D ^ 8 ∧
    Fintype.card (F × F) = D ∧ (levels F 7).IsNDLambdaGraph (1 / 8) := by
  obtain ⟨hv, hd, h⟩ := parameters F 7
  refine ⟨hv, hd, h.mono ?_⟩
  let u := 1 / √(Fintype.card F)
  have hs : (64 : ℝ) ≤ √(Fintype.card F) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    norm_num; exact_mod_cast hq
  have hu : u ≤ 1 / 64 := by dsimp [u]; gcongr
  have hz : 0 ≤ u := by dsimp [u]; positivity
  change u ^ 2 + (7 : ℕ) * (u + u ^ 2) ≤ 1 / 8
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (add_nonneg hz (show 0 ≤ (1 / 64 : ℝ) by norm_num))]

end MathlibExt.Combinatorics.AffinePlaneWalk

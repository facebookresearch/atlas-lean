/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.LovaszThetaBody
public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.ENat.Basic
import MathlibExt.Analysis.Convex.RationalLPOptimality
import MathlibExt.Analysis.Convex.LinearProgrammingDuality
import MathlibExt.Analysis.Convex.RationalLinearFeasibility
import MathlibExt.Geometry.LinearProgramming.FreeVariables
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Rational polyhedral and Euclidean convex-body oracles

A facet bound limits the encoding of a whole inequality, not the number of rows. Strong
answers are checked against real feasible points. Weak answers use Euclidean balls, not
coordinate boxes; the two membership answers can both be correct near the boundary.
-/

@[expose] public section

namespace MathlibExt.Analysis.Convex.ConvexOracle

open Finset Set Metric
open scoped RealInnerProductSpace

local notation "QVec" => (fun n : ℕ ↦ Fin n → ℚ)
local notation "Space" => (fun n : ℕ ↦ EuclideanSpace ℝ (Fin n))

/-- **Embedding of rational oracle data in Euclidean space.** A rational coordinate vector
represents the real point with the same coordinates, in the Euclidean rather than sup norm.

Source: R. O'Donnell, *Ellipsoid II*, [§§9.3–9.4, pp. 4–5](https://www.cs.cmu.edu/afs/cs.cmu.edu/academic/class/15859-f11/www/notes/lecture09.pdf#page=4),
for rational queries and Euclidean tolerance balls. -/
def point {n : ℕ} (q : QVec n) : Space n := WithLp.toLp 2 (fun i ↦ (q i : ℝ))

/-- **Coefficient length for signed reduced fractions.** Count one sign bit and the binary
sizes of the numerator magnitude and positive denominator. The magnitude zero has size zero.

Source: O. Fercoq, *PageRank optimization applied to spam detection*,
[§3, Definition 1, p. 3](https://arxiv.org/pdf/1203.1457v1#page=3), for counting binary lengths
of rational coefficients. The individual signed-fraction convention is chosen here. -/
def ratBits (a : ℚ) : ℕ := 1 + a.num.natAbs.size + a.den.size

/-- **Binary length of a rational vector.** Sum the component lengths; a bound on the
largest component alone is not a bound of the same size on the whole vector.

Source: O. Fercoq, *PageRank optimization applied to spam detection*,
[§3, Definition 1, p. 3](https://arxiv.org/pdf/1203.1457v1#page=3), for additive coefficient
lengths. -/
def vecBits {n : ℕ} (v : QVec n) : ℕ := ∑ i, ratBits (v i)

/-- **Rational half-space description with bounded facet complexity.** A real polyhedron
in positive dimension $n$ is well described with parameter $\varphi$ if a finite rational
inequality system defines it and each whole row, including its right-hand side, fits in
$\varphi$ bits. The parameter is at least $n+1$, including for the empty list of rows.
The number of rows is not part of the size parameter $n+\varphi$.

Sources:
- O. Fercoq, *PageRank optimization applied to spam detection*,
  [§3, Definition 1, p. 3](https://arxiv.org/pdf/1203.1457v1#page=3), for summed coefficient
  lengths and unary $n+\varphi$. The signed reduced-fraction convention is specified here.
- N. Karalias et al., *Geometric Algorithms for Neural Combinatorial Optimization with
  Constraints*, [Appendix B, Definition B.1, p. 18](https://arxiv.org/pdf/2510.24039v3#page=18),
  for the all-space convention. -/
structure WellDescribed (n : ℕ) where
  /-- The real feasible set. -/
  carrier : Set (Space n)
  /-- Upper bound on the binary length of one entire row. -/
  facetBits : ℕ
  posDim : 0 < n
  dim_le : n + 1 ≤ facetBits
  description : ∃ rows : List (QVec n × ℚ),
    (∀ r ∈ rows, vecBits r.1 + ratBits r.2 ≤ facetBits) ∧
    ∀ x, x ∈ carrier ↔ ∀ r ∈ rows, ⟪point r.1, x⟫ ≤ (r.2 : ℝ)

/-- **A centered convex body with rational size data.** A compact convex body $K$ contains
the closed Euclidean ball of positive rational radius $r$ about a rational point $a_0$ and
is contained in the closed ball of positive rational radius $R$ about the origin.

Sources:
- R. O'Donnell, *Ellipsoid II: Grötschel–Lovász–Schrijver theorems*,
  [Lecture 9, §§9.2, 9.5.1, pp. 2, 6–7](https://www.cs.cmu.edu/afs/cs.cmu.edu/academic/class/15859-f11/www/notes/lecture09.pdf#page=6),
  for the origin-centered outer bound and the specified inner ball.
- D. Dadush, C. Peikert and S. Vempala, *Enumerative Lattice Algorithms in Any Norm via
  M-Ellipsoid Coverings*, [Appendix B.2, p. 37](https://arxiv.org/pdf/1011.5666v4#page=38),
  for explicit rational center and radii; their outer ball is centered at $a_0$ instead. -/
structure CenteredBody (n : ℕ) where
  /-- The convex compact nonempty feasible body. -/
  body : ConvexBody (Space n)
  /-- Center of the supplied inner ball. -/
  center : QVec n
  /-- Radius of the inner ball. -/
  r : ℚ
  /-- Radius of the outer ball about zero. -/
  R : ℚ
  r_pos : 0 < r
  R_pos : 0 < R
  inner_ball : closedBall (point center) (r : ℝ) ⊆ (body : Set (Space n))
  outer_ball : (body : Set (Space n)) ⊆ closedBall 0 (R : ℝ)

/-- **Inner Euclidean parallel set.** At nonnegative tolerance the retained points are the
centers whose entire closed tolerance ball lies in the original set.

Source: D. Dadush, C. Peikert and S. Vempala, *Enumerative Lattice Algorithms in Any Norm via
M-Ellipsoid Coverings*, [Appendix B.2, Eq. (B.4)](https://arxiv.org/pdf/1011.5666v4#page=38). -/
def erosion {n : ℕ} (K : Set (Space n)) (δ : ℝ) : Set (Space n) := {x | closedBall x δ ⊆ K}

/-- **Strong optimization outputs for a rational polyhedron.** The output alternatives are
an emptiness flag, a rational maximizer, or an improving rational recession direction.

Source: R. O'Donnell, *Ellipsoid II*, [§9.5.3, Theorem 9.9, p. 9](https://www.cs.cmu.edu/afs/cs.cmu.edu/academic/class/15859-f11/www/notes/lecture09.pdf#page=9),
for exact optimization and feasibility/unboundedness testing. An unbounded answer is required
here to exhibit a direction, not just report unboundedness. -/
inductive StrongAnswer (n : ℕ) where
  | empty
  | maximizer (x : QVec n)
  | ray (z : QVec n)

/-- **The four geometric oracle queries.** Strong separation and optimization take a rational
query point or cost vector for a well-described polyhedron. Weak membership and optimization
take a rational point or objective and a positive rational tolerance for a centered body.

Sources:
- O. Fercoq, *PageRank optimization applied to spam detection*,
  [§3, Definitions 1–2, p. 3](https://arxiv.org/pdf/1203.1457v1#page=3), for the strong separator.
- R. O'Donnell, *Ellipsoid II*, [§§9.3–9.5](https://www.cs.cmu.edu/afs/cs.cmu.edu/academic/class/15859-f11/www/notes/lecture09.pdf#page=4),
  for optimization, separation and the rational query model.
- D. Dadush, C. Peikert and S. Vempala, *Enumerative Lattice Algorithms in Any Norm via
  M-Ellipsoid Coverings*, [Appendix B.2, Definition B.1](https://arxiv.org/pdf/1011.5666v4#page=38),
  for weak membership. -/
inductive Query (n : ℕ) where
  | separate (P : WellDescribed n) (y : QVec n)
  | optimize (P : WellDescribed n) (c : QVec n)
  | weakMem (K : CenteredBody n) (y : QVec n) (δ : ℚ) (pos : 0 < δ)
  | weakOpt (K : CenteredBody n) (c : QVec n) (δ : ℚ) (pos : 0 < δ)

/-- **Output alternatives for the four oracle queries.** A separation reply is a membership
flag or rational vector, a weak membership reply is Boolean, and a weak optimization reply
is an empty-erosion flag or rational vector.

Source: R. O'Donnell, *Ellipsoid II*, [Definitions 9.3–9.4 and §9.5.1](https://www.cs.cmu.edu/afs/cs.cmu.edu/academic/class/15859-f11/www/notes/lecture09.pdf#page=4),
for the membership, separation and weak optimization alternatives. -/
def Query.Answer {n : ℕ} : Query n → Type
  | .separate .. => Option (QVec n)
  | .optimize .. => StrongAnswer n
  | .weakMem .. => Bool
  | .weakOpt .. => Option (QVec n)

/-- **Correct rational answers to strong and weak convex oracle problems.** A strong separator
strictly separates the query from every real feasible point. Strong optimization reports
emptiness, an attained maximum, or an improving recession ray of a nonempty set. A weak yes
certifies membership in the outer $\delta$-neighborhood and a weak no excludes the inner
parallel set. A weak optimizer belongs to the outer neighborhood and loses at most $\delta$
against every inner point; emptiness of the inner set is an alternative correct answer.

Sources:
- O. Fercoq, *PageRank optimization applied to spam detection*,
  [§3, Definition 2](https://arxiv.org/pdf/1203.1457v1#page=3), for strong separation.
- D. Dadush, C. Peikert and S. Vempala, *Enumerative Lattice Algorithms in Any Norm via
  M-Ellipsoid Coverings*, [Appendix B.2, Eq. (B.4), Definitions B.1–B.2](https://arxiv.org/pdf/1011.5666v4#page=38),
  for the Euclidean neighborhoods and the overlapping weak membership answers.
- R. O'Donnell, *Ellipsoid II*, [Lecture 9, Definitions 9.3–9.4, pp. 4–6](https://www.cs.cmu.edu/afs/cs.cmu.edu/academic/class/15859-f11/www/notes/lecture09.pdf#page=6),
  for strong separation and the additive weak optimization contract. -/
def Query.Accepts {n : ℕ} : (q : Query n) → q.Answer → Prop
  | .separate P y, none => point y ∈ P.carrier
  | .separate P y, some c => ∀ x ∈ P.carrier, ⟪point c, x⟫ < ⟪point c, point y⟫
  | .optimize P _, .empty => P.carrier = ∅
  | .optimize P c, .maximizer x => point x ∈ P.carrier ∧
      ∀ v ∈ P.carrier, ⟪point c, v⟫ ≤ ⟪point c, point x⟫
  | .optimize P c, .ray z => P.carrier.Nonempty ∧ 0 < ⟪point c, point z⟫ ∧
      ∀ x ∈ P.carrier, ∀ t : ℝ, 0 ≤ t → x + t • point z ∈ P.carrier
  | .weakMem K y δ _, true => point y ∈ cthickening (δ : ℝ) (K.body : Set (Space n))
  | .weakMem K y δ _, false => point y ∉ erosion (K.body : Set (Space n)) δ
  | .weakOpt K _ δ _, none => erosion (K.body : Set (Space n)) δ = ∅
  | .weakOpt K c δ _, some y => point y ∈ cthickening (δ : ℝ) (K.body : Set (Space n)) ∧
      ∀ x ∈ erosion (K.body : Set (Space n)) δ, ⟪point c, x⟫ ≤ ⟪point c, point y⟫ + δ

/-- **Encoding size of a geometric oracle query.** For a well-described polyhedron use
$n+\varphi$, not the length of its row list. For a centered body use $n$ plus the binary
lengths of its two radii and inner center. Add the lengths of the rational query data.

Sources:
- O. Fercoq, *PageRank optimization applied to spam detection*,
  [§3, Definition 1](https://arxiv.org/pdf/1203.1457v1#page=3), for the unary $n+\varphi$.
- D. Dadush, C. Peikert and S. Vempala, *Enumerative Lattice Algorithms in Any Norm via
  M-Ellipsoid Coverings*, [Appendix B.2, p. 37](https://arxiv.org/pdf/1011.5666v4#page=38),
  for dependence on the lengths of the explicit rational body data. -/
def Query.bits {n : ℕ} : Query n → ℕ
  | .separate P y | .optimize P y => n + P.facetBits + vecBits y
  | .weakMem K y δ _ | .weakOpt K y δ _ =>
    n + ratBits K.R + ratBits K.r + vecBits K.center + vecBits y + ratBits δ

/-- **Oracle-polynomial resource bounds.** Across all dimensions, queries and allowed oracle
behaviors, the combined number of elementary steps and oracle calls is bounded by one
polynomial in the full input length. Infinite counts represent nontermination and cannot
satisfy the bound. This is a condition on run counts, not a running-time claim for a solver.

Source: D. Dadush, C. Peikert and S. Vempala, *Enumerative Lattice Algorithms in Any Norm via
M-Ellipsoid Coverings*, [Appendix B.2, pp. 37–38](https://arxiv.org/pdf/1011.5666v4#page=38),
for polynomial oracle runtimes with explicit rational data. The uniform power majorant and
separate run counters are the convention here. -/
def OraclePolynomial {Ω : Type*} (steps calls : (n : ℕ) → Query n → Ω → ℕ∞) : Prop :=
  ∃ C d : ℕ, ∀ n q ω, steps n q ω + calls n q ω ≤ ↑(C * (1 + q.bits)^d)

open scoped Matrix
open MathlibExt.Analysis.Convex
open MathlibExt.Geometry.LinearProgrammingWanted.ConvexGeometry.LinearProgram

private abbrev realVec {n : ℕ} (q : QVec n) := fun i ↦ (q i : ℝ)

private theorem inner_coords {n : ℕ} (c : QVec n) (x : Space n) :
    ⟪point c, x⟫ = realVec c ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl

private theorem exact_query {n : ℕ} (a y : QVec n) : ⟪point a, point y⟫ = ((a ⬝ᵥ y : ℚ) : ℝ) := by
  rw [inner_coords]; simp [dotProduct, point]

/-- **Strong separation by the first violated inequality.** Scanning a finite rational
half-space description at a rational point returns the normal of its first violated row,
or a membership answer if there is none. All comparisons in this scan are rational.

Sources:
- R. O'Donnell, *The Ellipsoid Algorithm*, [§8.2.2, step 2, p. 5](https://www.cs.cmu.edu/afs/cs.cmu.edu/academic/class/15859-f11/www/notes/lecture08.pdf#page=5),
  for separating by a violated row of an explicit system.
- R. O'Donnell, *Ellipsoid II*, [§9.3, pp. 3–4](https://www.cs.cmu.edu/afs/cs.cmu.edu/academic/class/15859-f11/www/notes/lecture09.pdf#page=4),
  for the existence of a strong separation oracle for an explicitly given polytope.
  Returning the first violated row in list order, and a membership answer when no row is
  violated, is the convention of this file. -/
def separateRows {n : ℕ} (y : QVec n) : List (QVec n × ℚ) → Option (QVec n)
  | [] => none
  | (a, b) :: rest => if b < a ⬝ᵥ y then some a else separateRows y rest

/-- **The row scan is a correct separation oracle with a facet-sized negative answer.** A
negative answer strictly separates the query from every feasible real point, and the binary
length of the returned vector is at most the promised whole-row length. The scan examines
an explicit description; its number of rows is not bounded here by the facet parameter.

Source: O. Fercoq, *PageRank optimization applied to spam detection*,
[§3, Definitions 1–2](https://arxiv.org/pdf/1203.1457v1#page=3), for the encoding bound and
strong separation problem. The scan's output-size guarantee follows here. -/
theorem separateRows_correct {n : ℕ} (P : WellDescribed n) (rows : List (QVec n × ℚ))
    (size : ∀ r ∈ rows, vecBits r.1 + ratBits r.2 ≤ P.facetBits)
    (desc : ∀ x, x ∈ P.carrier ↔ ∀ r ∈ rows, ⟪point r.1, x⟫ ≤ r.2) (y : QVec n) :
    (Query.separate P y).Accepts (separateRows y rows) ∧
      ∀ a, separateRows y rows = some a → vecBits a ≤ P.facetBits := by
  have scan (L : List (QVec n × ℚ)) :
      (separateRows y L = none → ∀ r ∈ L, r.1 ⬝ᵥ y ≤ r.2) ∧
      (∀ a, separateRows y L = some a → ∃ b, (a, b) ∈ L ∧ b < a ⬝ᵥ y) := by
    induction L with
    | nil => simp [separateRows]
    | cons r rs ih =>
      obtain ⟨a, b⟩ := r; by_cases h : b < a ⬝ᵥ y
      · simp [separateRows, h]
      · simp only [separateRows, ite_eq_right h, List.mem_cons]
        refine ⟨fun hn r hr ↦ ?_, fun v hv ↦ ?_⟩
        · rcases hr with rfl | hr
          · exact le_of_not_gt h
          · exact ih.1 hn r hr
        · obtain ⟨b, mem, lt⟩ := ih.2 v hv; exact ⟨b, Or.inr mem, lt⟩
  cases out : separateRows y rows with
  | none =>
    refine ⟨(desc _).mpr (fun r mem ↦ ?_), by simp⟩
    rw [exact_query]; exact_mod_cast (scan rows).1 out r mem
  | some a =>
    obtain ⟨b, mem, lt⟩ := (scan rows).2 a out
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · have left := (desc x).mp hx (a, b) mem; rw [exact_query]
      exact left.trans_lt (by exact_mod_cast lt)
    · rintro a' eq; obtain rfl := Option.some.inj eq
      have cap : vecBits a + ratBits b ≤ P.facetBits := size (a, b) mem
      omega

-- Compile free coordinates into a pair of nonnegative coordinates for the existing rational LP
-- certificate checker. The original space and its recession directions have NO sign constraint.
private def signedRow {n : ℕ} (a : QVec n) := Fin.append a (-a)
private def difference {n : ℕ} (w : QVec (n + n)) : QVec n :=
  fun i ↦ w (i.castAdd n) - w (Fin.natAdd n i)

private theorem signed_eval {n : ℕ} (a : QVec n) (w : Fin (n + n) → ℝ) :
    realVec (signedRow a) ⬝ᵥ w = realVec a ⬝ᵥ splitVar w := by
  simp only [dotProduct, Fin.sum_univ_add, signedRow, realVec, Fin.append_left, Fin.append_right,
    Pi.neg_apply, Rat.cast_neg, neg_mul, sum_neg_distrib, splitVar, mul_sub, sum_sub_distrib]
  ring

private theorem cast_difference {n : ℕ} (w : QVec (n + n)) :
    splitVar (realVec w) = realVec (difference w) := by ext; simp [splitVar, difference, realVec]

private theorem free_rational {n : ℕ} {I : Type*} [Finite I] (A : I → QVec n) (b : I → ℚ)
    (x : Fin n → ℝ) (hx : ∀ i, realVec (A i) ⬝ᵥ x ≤ (b i : ℝ)) :
    ∃ q : QVec n, ∀ i, A i ⬝ᵥ q ≤ b i := by
  let _ := Fintype.ofFinite I
  let L : Matrix I (Fin (n + n)) ℚ := Matrix.of (fun i ↦ signedRow (A i))
  have pass : (L.map (↑) : Matrix I _ ℝ) *ᵥ posNegSplit x ≤ (fun i ↦ (b i : ℝ)) := by
    intro i; change realVec (signedRow (A i)) ⬝ᵥ posNegSplit x ≤ _
    rw [signed_eval, splitVar_posNegSplit]; exact hx i
  obtain ⟨w, _, hw⟩ := LPBasic.exists_rat_nonneg_mulVec_le L b (posNegSplit_nonneg x) pass
  refine ⟨difference w, fun i ↦ ?_⟩
  have le := hw i; change signedRow (A i) ⬝ᵥ w ≤ b i at le
  convert le using 1
  simp only [signedRow, difference, dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Pi.neg_apply, neg_mul, sum_neg_distrib, mul_sub, sum_sub_distrib]; ring

private theorem maximize_bounded {m n : ℕ} (A : Fin m → QVec n) (b : QVec m) (c : QVec n)
    (nonempty : ∃ x, ∀ i, realVec (A i) ⬝ᵥ x ≤ (b i : ℝ))
    (bounded : ∃ U : ℝ, ∀ x, (∀ i, realVec (A i) ⬝ᵥ x ≤ (b i : ℝ)) → realVec c ⬝ᵥ x ≤ U) :
    ∃ q : QVec n, (∀ i, realVec (A i) ⬝ᵥ realVec q ≤ (b i : ℝ)) ∧
      ∀ x, (∀ i, realVec (A i) ⬝ᵥ x ≤ (b i : ℝ)) → realVec c ⬝ᵥ x ≤ realVec c ⬝ᵥ realVec q := by
  let L := Matrix.of (fun i : Fin m ↦ signedRow (A i))
  have val (w : Fin (n + n) → ℝ) (i) : ((L.map (↑) : Matrix _ _ ℝ) *ᵥ w) i =
      realVec (A i) ⬝ᵥ splitVar w := signed_eval (A i) w
  obtain ⟨x, hx⟩ := nonempty; obtain ⟨U, hU⟩ := bounded
  obtain ⟨w, d, cert⟩ := RationalLPCertificate.exists_checksLPGap_zero L b (signedRow c)
    ⟨posNegSplit x, posNegSplit_nonneg x, fun i ↦ by rw [val, splitVar_posNegSplit]; exact hx i⟩
    ⟨U, fun w _ hw ↦ (signed_eval c w).le.trans (hU _ (fun i ↦ (val w i) ▸ hw i))⟩
  obtain ⟨⟨_, hf⟩, _, best, _⟩ := RationalLPCertificate.optimal_of_checks_zero _ _ _ _ _ _ _ cert
  refine ⟨difference w, fun i ↦ ?_, fun z hz ↦ ?_⟩
  · rw [← cast_difference, ← val]; exact hf i
  · have h := best (posNegSplit z) (posNegSplit_nonneg z) (fun i ↦ by
      rw [val, splitVar_posNegSplit]; exact hz i)
    simpa only [signed_eval, splitVar_posNegSplit, cast_difference] using h

private theorem recession_alternative {m n : ℕ} (A : Fin m → QVec n) (b : QVec m) (c : QVec n) :
    (∃ U : ℝ, ∀ x, (∀ i, realVec (A i) ⬝ᵥ x ≤ (b i : ℝ)) → realVec c ⬝ᵥ x ≤ U) ∨
      ∃ z : QVec n, (∀ i, A i ⬝ᵥ z ≤ 0) ∧ 0 < c ⬝ᵥ z := by
  classical
  let B : Matrix (Fin m) (Fin n) ℝ := Matrix.of (fun i ↦ realVec (A i))
  by_cases feasible : ∃ y, (∀ i, 0 ≤ y i) ∧ Bᵀ *ᵥ y = realVec c
  · obtain ⟨y, hy, eq⟩ := feasible; left; refine ⟨y ⬝ᵥ realVec b, fun x hx ↦ ?_⟩
    have ident : realVec c ⬝ᵥ x = y ⬝ᵥ (B *ᵥ x) := by
      rw [← eq, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    rw [ident]; exact sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hx i) (hy i))
  · rw [Matrix.exists_nonneg_mulVec_eq_iff] at feasible
    push Not at feasible
    obtain ⟨v, hA, neg⟩ := feasible
    let d : Fin n → ℝ := fun j ↦ v j / (realVec c ⬝ᵥ v)
    have scale (a : Fin n → ℝ) : a ⬝ᵥ d = (a ⬝ᵥ v) / (realVec c ⬝ᵥ v) := by
      simp only [d, dotProduct, ← mul_div_assoc, ← Finset.sum_div]
    have rise : realVec c ⬝ᵥ d = 1 := (scale _).trans (div_self neg.ne)
    let G : Fin m ⊕ Unit → QVec n := Sum.elim A (fun _ ↦ -c)
    let rhs : Fin m ⊕ Unit → ℚ := Sum.elim (fun _ ↦ 0) (fun _ ↦ -1)
    obtain ⟨z, hz⟩ := free_rational G rhs d (by
      rintro (i|u)
      · change realVec (A i) ⬝ᵥ d ≤ (0 : ℚ); rw [scale, Rat.cast_zero]
        exact div_nonpos_of_nonneg_of_nonpos (hA i) neg.le
      · change realVec (-c) ⬝ᵥ d ≤ ((-1 : ℚ) : ℝ)
        simpa [realVec, dotProduct, neg_mul, Finset.sum_neg_distrib] using (neg_le_neg rise.ge))
    right; refine ⟨z, fun i ↦ hz (.inl i), ?_⟩
    have le := hz (.inr ()); change (-c) ⬝ᵥ z ≤ -1 at le; rw [neg_dotProduct] at le; linarith

/-- **Rational strong optimization is total, including for unbounded or lower-dimensional sets.**
Every rational objective on a well-described polyhedron has a valid strong answer. When
the set is nonempty and the objective is bounded above, there is a rational maximizer against
all real competitors. In the unbounded case a single rational improving direction works at
every feasible base point. No search-time bound follows from existence of these witnesses.

Source: R. O'Donnell, *Ellipsoid II*, [§9.5.3, Theorem 9.9, p. 9](https://www.cs.cmu.edu/afs/cs.cmu.edu/academic/class/15859-f11/www/notes/lecture09.pdf#page=9),
for exact optimization and feasibility/unboundedness testing on rational polyhedra with a
strong separation oracle. The totality statement, including the rational recession direction,
is proved here. -/
theorem strongOptimization_total {n : ℕ} (P : WellDescribed n) (c : QVec n) :
    ∃ ans, (Query.optimize P c).Accepts ans := by
  classical
  by_cases empty : P.carrier = ∅
  · exact ⟨.empty, empty⟩
  obtain ⟨rows, _, desc⟩ := P.description
  let A := fun i : Fin rows.length ↦ (rows.get i).1
  let b := fun i : Fin rows.length ↦ (rows.get i).2
  have sys (x : Space n) : x ∈ P.carrier ↔ ∀ i, realVec (A i) ⬝ᵥ x.ofLp ≤ (b i : ℝ) := by
    rw [desc]; simp only [inner_coords]; constructor
    · exact fun h i ↦ h _ (List.get_mem ..)
    · intro h r hr; obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr; exact h i
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr empty
  rcases recession_alternative A b c with bounded | ⟨z, inf, slope⟩
  · obtain ⟨q, hq, opt⟩ := maximize_bounded A b c ⟨x.ofLp, (sys x).mp hx⟩ bounded
    refine ⟨.maximizer q, (sys _).mpr hq, fun y hy ↦ ?_⟩
    rw [inner_coords, inner_coords]; exact opt y.ofLp ((sys y).mp hy)
  · refine ⟨.ray z, ⟨x, hx⟩, by rw [exact_query]; exact_mod_cast slope, ?_⟩
    intro x hx t ht; apply (desc _).mpr; intro r hr
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
    rw [inner_add_right, real_inner_smul_right, exact_query]
    have noRise : ((A i ⬝ᵥ z : ℚ) : ℝ) ≤ 0 := by exact_mod_cast inf i
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht noRise)).trans
      ((desc x).mp hx _ (List.get_mem ..))

private theorem dense_points (n : ℕ) : DenseRange (@point n) := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  have piDense :=
    DenseRange.piMap (fun _ : Fin n ↦ (Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ)))
  exact e.surjective.denseRange.comp piDense e.continuous

private theorem loss_le {n : ℕ} (c x y : Space n) : ⟪c, x⟫ - ⟪c, y⟫ ≤ ‖c‖ * dist x y := by
  rw [← inner_sub_right, dist_eq_norm]; exact real_inner_le_norm _ _

private theorem body_max {n : ℕ} (K : CenteredBody n) (c : Space n) :
    ∃ x ∈ K.body, ∀ z ∈ K.body, ⟪c, z⟫ ≤ ⟪c, x⟫ := by
  obtain ⟨x, hx, best⟩ := K.body.isCompact.exists_isMaxOn K.body.nonempty
    (f := fun z ↦ ⟪c, z⟫) (continuous_const.inner continuous_id).continuousOn
  exact ⟨x, hx, isMaxOn_iff.mp best⟩

/-- **Rational weak optimizers exist without an interior-grid hypothesis.** For every positive
rational tolerance, a centered compact convex body admits a rational point answer to weak
optimization, including when the eroded set is empty. Neither an exactly feasible rational
maximizer nor uniqueness of the correct answer is required.

Source: R. O'Donnell, *Ellipsoid II*, [§9.4, Definition 9.4, p. 6](https://www.cs.cmu.edu/afs/cs.cmu.edu/academic/class/15859-f11/www/notes/lecture09.pdf#page=6),
for the outer-point and inner-comparison tolerances. The existence of a rational answer is not
stated there and is proved here; it is not a complexity bound. -/
theorem rational_weak_optimizer {n : ℕ} (K : CenteredBody n) (c : QVec n) (δ : ℚ) (hp : 0 < δ) :
    ∃ y : QVec n, (Query.weakOpt K c δ hp).Accepts (some y) := by
  have hd : (0 : ℝ) < δ := by exact_mod_cast hp
  obtain ⟨x, hx, best⟩ := body_max K (point c)
  let L := ‖point c‖ + 1
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨y, close⟩ := (dense_points n).exists_dist_lt x (ε := (δ : ℝ) / L) (div_pos hd hL)
  have small := (lt_div_iff₀ hL).mp close
  have inside : dist x (point y) ≤ δ := by
    dsimp [L] at small
    nlinarith [norm_nonneg (point c), dist_nonneg (x := x) (y := point y)]
  have near : point y ∈ closedBall x (δ : ℝ) :=
    mem_closedBall.mpr ((dist_comm (point y) x).le.trans inside)
  refine ⟨y, closedBall_subset_cthickening hx _ near, ?_⟩
  intro z hz
  have h := best z (hz (mem_closedBall_self hd.le))
  have key := loss_le (point c) x (point y); dsimp [L] at small
  nlinarith [dist_nonneg (x := x) (y := point y)]

private theorem shrink_mem {n : ℕ} (K : CenteredBody n) {x : Space n} (hx : x ∈ K.body)
    {δ : ℝ} (hp : 0 < δ) (hle : δ ≤ K.r) :
    let b := δ / (K.r : ℝ)
    (1 - b) • x + b • point K.center ∈ erosion (K.body : Set (Space n)) δ := by
  intro b
  have hr : 0 < (K.r : ℝ) := by exact_mod_cast K.r_pos
  have hb : 0 < b := div_pos hp hr
  have ht : b ≤ 1 := (div_le_one hr).mpr hle
  let m := (1 - b) • x + b • point K.center
  intro y hy; change dist y m ≤ δ at hy
  let u := point K.center + b⁻¹ • (y - m)
  have close : dist u (point K.center) ≤ K.r := by
    rw [dist_eq_norm, show u - point K.center = b⁻¹ • (y - m) by dsimp [u]; abel, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb), ← div_eq_inv_mul, div_le_iff₀ hb,
      ← dist_eq_norm]
    calc dist y m ≤ δ := hy
         _ = (K.r : ℝ) * b := by dsimp [b]; field_simp
  have h := K.body.convex hx (K.inner_ball (mem_closedBall.mpr close)) (sub_nonneg.mpr ht) hb.le
    (show 1 - b + b = 1 by ring)
  have eq : (1 - b) • x + b • u = y := by
    dsimp [u]; rw [smul_add, smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
    dsimp [m]; abel
  exact eq ▸ h

/-- **Quantitative support bounds for every weak optimization answer.** Suppose the tolerance
satisfies $0<\delta\le r$, the supplied inradius. Then the empty-erosion flag is
incorrect. If $h$ is the exact maximum of $c^\top x$ on $K$, $a$ is the given center, and $y$
is any accepted weak optimizer, its score satisfies
$(1-\delta/r)h+(\delta/r)c^\top a-\delta\le c^\top y\le h+\delta\|c\|_2$.
The lower estimate includes the endpoint $\delta=r$; the upper estimate accounts for points
outside $K$ and is not an exact feasibility assertion.

Source: R. O'Donnell, *Ellipsoid II*, [Definitions 9.3–9.4 and Theorem 9.7, pp. 4–7](https://www.cs.cmu.edu/afs/cs.cmu.edu/academic/class/15859-f11/www/notes/lecture09.pdf#page=6),
for the weak optimization contract and supplied inner ball. These explicit two-sided score
bounds for arbitrary accepted answers are not stated there and are proved here. -/
theorem weak_score_bounds {n : ℕ} (K : CenteredBody n) (c : QVec n) (δ : ℚ)
    (hp : 0 < δ) (hle : δ ≤ K.r) :
    ¬ (Query.weakOpt K c δ hp).Accepts none ∧
    ∃ x ∈ K.body, (∀ z ∈ K.body, ⟪point c, z⟫ ≤ ⟪point c, x⟫) ∧
      ∀ y : QVec n, (Query.weakOpt K c δ hp).Accepts (some y) →
        let b := (δ : ℝ) / K.r
        (1 - b) * ⟪point c, x⟫ + b * ⟪point c, point K.center⟫ - δ ≤ ⟪point c, point y⟫ ∧
          ⟪point c, point y⟫ ≤ ⟪point c, x⟫ + (δ : ℝ)*‖point c‖ := by
  have hd : (0 : ℝ) < δ := by exact_mod_cast hp
  have le : (δ : ℝ) ≤ K.r := by exact_mod_cast hle
  obtain ⟨x, hx, best⟩ := body_max K (point c)
  have center : point K.center ∈ erosion (K.body : Set (Space n)) δ :=
    (closedBall_subset_closedBall le).trans K.inner_ball
  refine ⟨fun empty ↦ Set.nonempty_iff_ne_empty.mp ⟨_, center⟩ empty, x, hx, best, ?_⟩
  intro y answer b; obtain ⟨outer, inner⟩ := answer
  have lower := inner _ (shrink_mem K hx hd le)
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at lower
  rw [K.body.isCompact.cthickening_eq_biUnion_closedBall hd.le] at outer
  obtain ⟨v, hv, near⟩ := Set.mem_iUnion₂.mp outer
  have h := loss_le (point c) (point y) v
  have upper := mul_le_mul_of_nonneg_left (mem_closedBall.mp near) (norm_nonneg (point c))
  dsimp [b]; exact ⟨by linarith, by linarith [best v hv]⟩

/-- **All four rational oracle tasks admit a correct response.** Each of the four queries has at
least one accepted answer. This makes no claim about the number of oracle calls or elementary
steps needed to compute an answer. Rational answers to weak optimization are a separate result,
`rational_weak_optimizer`.

Sources:
- R. O'Donnell, *Ellipsoid II*, [Definitions 9.3–9.4 and Theorem 9.9, pp. 4–9](https://www.cs.cmu.edu/afs/cs.cmu.edu/academic/class/15859-f11/www/notes/lecture09.pdf#page=4),
  for the exact separation and optimization tasks and the weak optimization problem.
- D. Dadush, C. Peikert and S. Vempala, *Enumerative Lattice Algorithms in Any Norm via
  M-Ellipsoid Coverings*, [Appendix B.2, Definition B.1](https://arxiv.org/pdf/1011.5666v4#page=38),
  for overlapping weak membership answers.
  That every query admits a correct answer is not stated in these sources and is proved here. -/
theorem Query.exists_answer {n : ℕ} (q : Query n) : ∃ ans, q.Accepts ans := by
  cases q with
  | separate P y => obtain ⟨r, s, h⟩ := P.description; exact ⟨_, (separateRows_correct P r s h y).1⟩
  | optimize P c => exact strongOptimization_total P c
  | weakOpt K c δ pos => obtain ⟨y, hy⟩ := rational_weak_optimizer K c δ pos; exact ⟨some y, hy⟩
  | weakMem K y δ pos =>
    by_cases h : point y ∈ erosion (K.body : Set (Space _)) δ
    · have hd : (0 : ℝ) ≤ δ := by exact_mod_cast pos.le
      have near := mem_closedBall_self (x := point y) hd
      exact ⟨true, closedBall_subset_cthickening (h near) _ near⟩
    · exact ⟨false, h⟩

private theorem neg_width (a : ℚ) : ratBits (-a) = ratBits a := by simp [ratBits]

private theorem neg_normal {n : ℕ} (c : QVec n) : point (-c) = -point c := by
  ext i; change ((-c i : ℚ) : ℝ) = -(c i : ℝ); exact Rat.cast_neg _

/-- **Clipping a well-described polyhedron at an objective level.** Imposing
$c^\top x\ge\gamma$ adds one rational row. The new facet bound is the larger of the old
bound and the length of this whole row, not the sum of the two bounds.

Source: R. O'Donnell, *Ellipsoid II*, [§9.3, p. 4](https://www.cs.cmu.edu/afs/cs.cmu.edu/academic/class/15859-f11/www/notes/lecture09.pdf#page=4),
for the objective-level cut. The exact update for the stated encoding convention is derived here. -/
def WellDescribed.above {n : ℕ} (P : WellDescribed n) (c : QVec n) (γ : ℚ) : WellDescribed n where
  carrier := {x ∈ P.carrier | ↑γ ≤ ⟪point c, x⟫}
  facetBits := max P.facetBits (vecBits c + ratBits γ)
  posDim := P.posDim
  dim_le := P.dim_le.trans (le_max_left ..)
  description := by
    obtain ⟨rows, size, desc⟩ := P.description
    refine ⟨(-c,-γ) :: rows, ?_, ?_⟩
    · intro r hr; rcases List.mem_cons.mp hr with rfl | hr
      · simp [vecBits, neg_width]
      · exact (size r hr).trans (le_max_left ..)
    · intro x; change (x ∈ P.carrier ∧ _) ↔ _; rw [desc]
      simp [neg_normal, and_comm]

/-- **One-call separation after an objective cut.** If the rational query misses the
objective threshold, the negative cost vector is a separator without consulting the old
oracle. Otherwise any correct old separation answer works unchanged. This reduction uses
at most one old oracle answer, with no bound on the old oracle's internal work asserted.

Source: R. O'Donnell, *Ellipsoid II*, [§9.3, p. 4](https://www.cs.cmu.edu/afs/cs.cmu.edu/academic/class/15859-f11/www/notes/lecture09.pdf#page=4),
for the two-branch separator. -/
theorem separate_above {n : ℕ} (P : WellDescribed n) (c y : QVec n) (γ : ℚ) :
    (c ⬝ᵥ y < γ → (Query.separate (P.above c γ) y).Accepts (some (-c))) ∧
    (γ ≤ c ⬝ᵥ y → ∀ ans, (Query.separate P y).Accepts ans →
      (Query.separate (P.above c γ) y).Accepts ans) := by
  constructor
  · intro low x hx; change ⟪point (-c), x⟫ < ⟪point (-c), point y⟫
    rw [neg_normal, inner_neg_left, inner_neg_left, neg_lt_neg_iff, exact_query]
    exact (show ((c ⬝ᵥ y : ℚ) : ℝ) < γ by exact_mod_cast low).trans_le hx.2
  · rintro meets (_|a) h
    · exact ⟨h, by rw [exact_query]; exact_mod_cast meets⟩
    · exact fun x hx ↦ h x hx.1

/-- **Elementary steps and oracle calls can be bounded separately or together.** One
polynomial bound on their sum is equivalent to a polynomial bound for each counter, with
uniform constants and exponents across all input dimensions and all allowed runs.

Source: D. Dadush, C. Peikert and S. Vempala, *Enumerative Lattice Algorithms in Any Norm via
M-Ellipsoid Coverings*, [Appendix B.2](https://arxiv.org/pdf/1011.5666v4#page=38), for the
oracle complexity setting. Equivalence of these two resource conventions is shown here. -/
theorem oraclePolynomial_iff_separate {Ω : Type*} (steps calls : (n : ℕ) → Query n → Ω → ℕ∞) :
    OraclePolynomial steps calls ↔
      (∃ C d : ℕ, ∀ n q ω, steps n q ω ≤ ↑(C * (1 + q.bits)^d)) ∧
      (∃ C d : ℕ, ∀ n q ω, calls n q ω ≤ ↑(C * (1 + q.bits)^d)) := by
  constructor
  · rintro ⟨C, d, h⟩
    exact ⟨⟨C, d, fun n q w ↦ (le_self_add).trans (h n q w)⟩,
      ⟨C, d, fun n q w ↦ (le_add_self).trans (h n q w)⟩⟩
  · rintro ⟨⟨C, d, hs⟩, ⟨F, e, hc⟩⟩; refine ⟨C + F, max d e, fun n q w ↦ ?_⟩
    have hp {k : ℕ} (h : k ≤ max d e) : (1 + q.bits)^k ≤ (1 + q.bits)^max d e :=
      pow_le_pow_right₀ (by omega) h
    apply (add_le_add (hs n q w) (hc n q w)).trans
    rw [← ENat.natCast_add]; exact_mod_cast (show C * (1 + q.bits)^d + F * (1 + q.bits)^e ≤ _ by
      rw [add_mul]; exact add_le_add (Nat.mul_le_mul_left _ (hp (le_max_left ..)))
        (Nat.mul_le_mul_left _ (hp (le_max_right ..))))

open MathlibExt.Combinatorics.SimpleGraph.LovaszTheta

private def indicator {n : ℕ} (S : Finset (Fin n)) : QVec n := fun i ↦ if i ∈ S then 1 else 0

private theorem indicator_score {n : ℕ} (S : Finset (Fin n)) (x : Space n) :
    ⟪point (indicator S), x⟫ = ∑ v ∈ S, x.ofLp v := by
  rw [inner_coords]; simp [dotProduct, realVec, indicator, apply_ite (Rat.cast : ℚ → ℝ), ite_mul]

/-- **The clique relaxation has a short facet description and explicit separating witnesses.**
For an $n$-vertex graph with $n>0$, $\mathrm{QSTAB}(G)$ is a well-described polyhedron with facet
parameter $3(n+1)$ in the signed-fraction convention.
A rational query outside it either has a negative coordinate or gives some clique weight
greater than one. In the latter case that clique's indicator strictly separates the query.
This does not assert that finding the clique is fast.

Sources:
- D. Knuth, *The Sandwich Theorem*, [§2, immediately before (2.1), p. 5](https://arxiv.org/pdf/math/9312214v1#page=6),
  for the clique inequalities and the nonnegative orthant.
- O. Fercoq, *PageRank optimization applied to spam detection*,
  [§3, Definitions 1–2](https://arxiv.org/pdf/1203.1457v1#page=3), for whole-row facet complexity.
  The explicit bit bound and separating witnesses in this encoding are derived here. -/
theorem clique_relaxation_oracle {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n) :
    ∃ P : WellDescribed n, P.carrier = {x | x.ofLp ∈ qstab G} ∧ P.facetBits = 3 * (n + 1) ∧
      ∀ y : QVec n, point y ∉ P.carrier ↔ (∃ i, y i < 0) ∨
        ∃ S : Finset (Fin n), G.IsClique (S : Set _) ∧ 1 < ∑ i ∈ S, y i ∧
          (Query.separate P y).Accepts (some (fun i ↦ if i ∈ S then 1 else 0)) := by
  classical
  let K := {x : Space n | x.ofLp ∈ qstab G}
  let negRow (i : Fin n) : QVec n × ℚ := (-indicator {i}, 0)
  let clRow (S : Finset (Fin n)) : QVec n × ℚ := (indicator S, 1)
  let cl := Finset.univ.filter (fun S : Finset (Fin n) ↦ G.IsClique (S : Set _))
  let rs := Finset.univ.toList.map negRow ++ cl.toList.map clRow
  have width (S : Finset (Fin n)) : vecBits (indicator S) ≤ 3 * n := by
    calc
      _ ≤ ∑ _ : Fin n, 3 := sum_le_sum (fun i _ ↦ by
        change ratBits (if i ∈ S then 1 else 0) ≤ 3; split <;> decide)
      _ = _ := by simp [Nat.mul_comm]
  have siz (r : QVec n × ℚ) (hr : r ∈ rs) : vecBits r.1 + ratBits r.2 ≤ 3 * (n + 1) := by
    rcases List.mem_append.mp hr with h | h
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      have neg : vecBits (-indicator {i}) = vecBits (indicator {i}) := by simp [vecBits, neg_width]
      change vecBits (-indicator {i}) + ratBits 0 ≤ _
      rw [neg, show ratBits 0 = 2 by decide]; have := width {i}; omega
    · obtain ⟨S, _, rfl⟩ := List.mem_map.mp h
      change vecBits (indicator S) + ratBits 1 ≤ _
      rw [show ratBits 1 = 3 by decide]; have := width S; omega
  have descr (x : Space n) : x ∈ K ↔ ∀ r ∈ rs, ⟪point r.1, x⟫ ≤ r.2 := by
    change (0 ≤ x.ofLp ∧ ∀ S : Finset (Fin n), G.IsClique (S : Set _) → ∑ i ∈ S, x.ofLp i ≤ 1) ↔ _
    constructor
    · rintro ⟨pos, weights⟩ r hr; rcases List.mem_append.mp hr with h|h
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
        simpa [negRow, neg_normal, indicator_score] using pos i
      · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp h
        have clique : G.IsClique (S : Set _) := by simpa [cl] using hS
        simpa [clRow, indicator_score] using weights S clique
    · intro hall; constructor
      · intro i
        have bound := hall (negRow i) (List.mem_append_left _ (List.mem_map.mpr ⟨i, by simp, rfl⟩))
        simpa [negRow, neg_normal, indicator_score] using bound
      · intro S hc
        have bound := hall (clRow S)
          (List.mem_append_right _ (List.mem_map.mpr ⟨S, by simp [cl, hc], rfl⟩))
        simpa [clRow, indicator_score] using bound
  let P : WellDescribed n := ⟨K, 3 * (n + 1), hn, by omega, rs, siz, descr⟩
  refine ⟨P, rfl, rfl, fun y ↦ ?_⟩
  have mem : point y ∈ P.carrier ↔ (∀ i, 0 ≤ y i) ∧
      ∀ S : Finset (Fin n), G.IsClique (S : Set _) → ∑ i ∈ S, y i ≤ 1 := by
    change (0 ≤ realVec y ∧ _) ↔ _
    simp only [Pi.le_def, Pi.zero_apply, realVec, Rat.cast_nonneg, point,
      WithLp.ofLp_toLp, ← Rat.cast_sum]; norm_cast
  constructor
  · intro out; by_cases h : ∃ i, y i < 0
    · exact Or.inl h
    right; push Not at h
    have bad : ¬∀ S : Finset (Fin n), G.IsClique (S : Set _) → ∑ i ∈ S, y i ≤ 1 :=
      fun good ↦ out (mem.mpr ⟨h, good⟩)
    push Not at bad; obtain ⟨S, cs, wt⟩ := bad
    refine ⟨S, cs, wt, fun x hx ↦ ?_⟩
    change ⟪point (indicator S), x⟫ < ⟪point (indicator S), point y⟫
    rw [indicator_score, indicator_score]
    exact (hx.2 S cs).trans_lt (by change 1 < ∑ i ∈ S, (y i : ℝ); exact_mod_cast wt)
  · rintro (⟨i, h⟩|⟨S, cs, wt, _⟩) inside
    · exact h.not_ge ((mem.mp inside).1 i)
    · exact wt.not_ge ((mem.mp inside).2 S cs)

end MathlibExt.Analysis.Convex.ConvexOracle

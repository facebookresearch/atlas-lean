/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.FinCases
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# The Ihara–Bass determinant formula

Index the nonbacktracking matrix by Mathlib darts. The product of head and tail incidence
matrices allows all consecutive steps, so subtracting reversal excludes just the immediate
backtracks. Pairing each dart with its reverse reduces one determinant to two-by-two blocks.
-/

namespace SimpleGraph

open Matrix Finset Polynomial

variable {V R : Type*} (G : SimpleGraph V)

/-- **Nonbacktracking matrix of a graph.** Rows and columns are directed edges of a simple
graph. The entry is $1$ if the column dart follows the row dart without immediately
reversing it, and $0$ otherwise.

Source: S. Mohanty, R. O'Donnell and P. Paredes, *Explicit near-Ramanujan graphs of every
degree*, [§2.3, Definition 2.19, p. 10](https://arxiv.org/pdf/1909.06988#page=11),
crediting K. Hashimoto (1989) for the matrix. Here the graph is simple and unsigned;
forming the matrix does not require the vertex set to be finite. -/
@[expose] public def nonbacktrackingMatrix (R : Type*) [Zero R] [One R] [DecidableEq V] :
    Matrix G.Dart G.Dart R := by
  letI : DecidableRel G.DartAdj := fun d e => inferInstanceAs (Decidable (d.snd = e.fst))
  exact Matrix.of fun d e => if G.DartAdj d e ∧ d.symm ≠ e then 1 else 0

variable [DecidableEq V] [CommRing R]

private abbrev tails : Matrix V G.Dart R := Matrix.of fun v d => if d.fst = v then 1 else 0
private abbrev heads : Matrix G.Dart V R := Matrix.of fun d v => if d.snd = v then 1 else 0
private abbrev reversal := Function.Involutive.toPerm (Dart.symm : G.Dart → G.Dart)
  Dart.symm_involutive
private abbrev rev : Matrix G.Dart G.Dart R := (reversal G).toPEquiv.toMatrix

private lemma rev_mul [Fintype G.Dart] {ι : Type*} (M : Matrix G.Dart ι R) (d : G.Dart) (i : ι) :
    (rev (R := R) G * M) d i = M d.symm i := by
  rw [rev, PEquiv.toMatrix_toPEquiv_mul]; rfl

private lemma rev_sq [Fintype G.Dart] : rev G * rev G = (1 : Matrix G.Dart G.Dart R) := by
  ext d e; rw [rev_mul]; simp [Matrix.one_apply]

private lemma split_matrix [Fintype V] : G.nonbacktrackingMatrix R = heads G * tails G - rev G := by
  ext d e
  have eq : (heads G * tails G : Matrix _ _ R) d e = if d.snd = e.fst then 1 else 0 := by
    simp [heads, tails, Matrix.mul_apply, eq_comm]
  rw [Matrix.sub_apply, eq]; by_cases flip : d.symm = e
  · subst e; simp [nonbacktrackingMatrix, DartAdj]
  · simp [nonbacktrackingMatrix, DartAdj, flip]

variable [Fintype V] [DecidableRel G.Adj]

private lemma tails_heads : tails G * heads G = G.adjMatrix R := by
  ext v w; rw [Matrix.mul_apply]; by_cases adj : G.Adj v w
  · let d : G.Dart := ⟨(v, w), adj⟩
    rw [sum_eq_single d]
    · simp [d, tails, heads, adjMatrix_apply, adj]
    · intro e _ ne; change (if e.fst = v then 1 else 0) * (if e.snd = w then 1 else 0) = (0 : R)
      split_ifs with a b <;> simp_all [d, Dart.ext_iff, Prod.ext_iff]
    · simp
  · rw [adjMatrix_apply, ite_eq_right_iff.mpr (fun h => (adj h).elim)]; apply sum_eq_zero; intro d _
    change (if d.fst = v then 1 else 0) * (if d.snd = w then 1 else 0) = (0 : R)
    split_ifs with a b
    · exact (adj (a ▸ b ▸ d.adj)).elim
    all_goals simp

private lemma tails_rev_heads : tails G * (rev G * heads G) = G.degMatrix R := by
  ext v w
  rw [Matrix.mul_apply]; simp_rw [rev_mul]
  change ∑ d : G.Dart, (if d.fst = v then 1 else 0) * (if d.fst = w then 1 else 0) =
    (diagonal (fun x => (G.degree x : R))) v w
  by_cases eq : v = w
  · subst w; simp +contextual [← G.dart_fst_fiber_card_eq_degree v]
  · rw [diagonal_apply_ne _ eq]; apply sum_eq_zero; intro d _; split_ifs <;> simp_all

-- Choose one dart for each undirected edge only for the determinant computation.
private noncomputable def firstDart (e : G.edgeSet) : G.Dart :=
  ⟨e.val.out, by
    change s(e.val.out.1, e.val.out.2) ∈ G.edgeSet; rw [Sym2.mk_fst_out_snd_out]; exact e.prop⟩

omit [DecidableEq V] [Fintype V] [DecidableRel G.Adj] in
private lemma first_edge (e : G.edgeSet) : (firstDart G e).edge = e.val := Sym2.mk_fst_out_snd_out _

private noncomputable def pick (p : Fin 2 × G.edgeSet) : G.Dart :=
  if p.1 = 0 then firstDart G p.2 else (firstDart G p.2).symm

omit [DecidableEq V] [Fintype V] [DecidableRel G.Adj] in
private lemma pick_edge (p : Fin 2 × G.edgeSet) : (pick G p).edge = p.2.val := by
  unfold pick; split <;> simp [first_edge]

private noncomputable def dartPairs : (Fin 2 × G.edgeSet) ≃ G.Dart := Equiv.ofBijective (pick G) (by
  constructor
  · rintro ⟨i, e⟩ ⟨j, f⟩ h
    have eq : e = f := Subtype.ext
      ((pick_edge G _).symm.trans ((congrArg Dart.edge h).trans (pick_edge G _)))
    subst f; fin_cases i <;> fin_cases j <;> simp_all [pick, Dart.symm_ne, Ne.symm (Dart.symm_ne _)]
  · intro d; let e : G.edgeSet := ⟨d.edge, d.edge_mem⟩
    have eq : d.edge = (firstDart G e).edge := (first_edge G e).symm
    obtain same | flip := (dart_edge_eq_iff ..).mp eq
    · exact ⟨(0, e), by simpa [pick] using same.symm⟩
    · exact ⟨(1, e), by simpa [pick] using flip.symm⟩)

private lemma rev_det (t u : R) : (t • (1 : Matrix G.Dart G.Dart R) - u • rev G).det =
    (t ^ 2 - u ^ 2) ^ G.edgeFinset.card := by
  classical
  let M := t • (1 : Matrix G.Dart G.Dart R) - u • rev G
  let K : Matrix (Fin 2) (Fin 2) R := !![t, -u; -u, t]
  have block : reindex (dartPairs G).symm (dartPairs G).symm M =
      blockDiagonal (fun _ : G.edgeSet => K) := by
    ext ⟨i, e⟩ ⟨j, f⟩
    simp only [reindex_apply, Equiv.symm_symm, submatrix_apply, blockDiagonal_apply]
    change M (pick G (i, e)) (pick G (j, f)) = _
    by_cases eq : e = f
    · subst f; fin_cases i <;> fin_cases j <;>
        simp [M, K, pick, Dart.symm_ne, Ne.symm (Dart.symm_ne _)]
    · have ne : pick G (i, e) ≠ pick G (j, f) := fun h =>
        eq (Subtype.ext (by simpa only [pick_edge] using congrArg Dart.edge h))
      have nf : pick G (j, f) ≠ (pick G (i, e)).symm := fun h =>
        eq (Subtype.ext (by
          simpa only [Dart.edge_symm, pick_edge] using (congrArg Dart.edge h).symm))
      simp [M, ne, Ne.symm nf, eq]
  rw [← det_reindex_self (dartPairs G).symm, block, det_blockDiagonal]
  have hk : K.det = t ^ 2 - u ^ 2 := by simp [K, det_fin_two, pow_two]
  simp only [hk, prod_const, card_univ, card_edgeSet]

private lemma rectangular {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ R) (B : Matrix κ ι R) (c : R) :
    c ^ Fintype.card κ * (c • 1 - A * B).det = c ^ Fintype.card ι * (c • 1 - B * A).det := by
  have h := congrArg (Polynomial.eval c) (Matrix.charpoly_mul_comm' A B)
  simpa only [eval_mul, eval_pow, eval_X, eval_charpoly, scalar_apply, ← smul_one_eq_diagonal]
    using h

private abbrev vertexPencil (t u : R) : Matrix V V R :=
  (t ^ 2 - u ^ 2) • 1 - (t * u) • G.adjMatrix R + u ^ 2 • G.degMatrix R

private lemma regular_factor (t u : R) (reg : IsRegular (t ^ 2 - u ^ 2)) :
    let n := Fintype.card V; let m := G.edgeFinset.card; let c := t ^ 2 - u ^ 2
    c ^ (n - m) * (t • 1 - u • G.nonbacktrackingMatrix R).det =
      c ^ (m - n) * (vertexPencil G t u).det := by
  let c := t ^ 2 - u ^ 2
  let L := t • (1 : Matrix G.Dart G.Dart R) - u • rev G
  let Y := u • (tails G * L)
  let K := t • (1 : Matrix G.Dart G.Dart R) - u • G.nonbacktrackingMatrix R
  have prod : (t • (1 : Matrix G.Dart G.Dart R) + u • rev G) * L = c • 1 := by
    simp only [L, c, add_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul,
      mul_one, rev_sq, sub_smul, pow_two, mul_comm t u]; abel
  have dart : c • 1 - heads G * Y = K * L := by
    rw [show K = (t • 1 + u • rev G) - u • (heads G * tails G) by
      dsimp [K]; rw [split_matrix, smul_sub]; abel, sub_mul, prod]
    simp only [Y, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have vertex : c • 1 - Y * heads G = vertexPencil G t u := by
    simp only [Y, L, Matrix.smul_mul, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_smul, smul_sub, smul_smul, tails_heads, tails_rev_heads,
      vertexPencil, c, pow_two, mul_comm u t]; abel
  have eq := rectangular (heads G) Y c
  rw [dart, vertex, det_mul, show L.det = c ^ G.edgeFinset.card from rev_det G t u,
    G.dart_card_eq_twice_card_edges, two_mul, pow_add] at eq
  let n := Fintype.card V; let m := G.edgeFinset.card; let Z := (vertexPencil G t u).det
  change c ^ n * (K.det * c ^ m) = c ^ (m) * c ^ m * Z at eq
  change IsRegular c at reg
  have clear : c ^ n * K.det = c ^ m * Z := (reg.pow m).left (by
    change c ^ m * (c ^ n * K.det) = c ^ m * (c ^ m * Z)
    calc _ = c ^ n * (K.det * c ^ m) := by ac_rfl
         _ = c ^ m * c ^ m * Z := eq
         _ = _ := mul_assoc ..)
  change c ^ (n - m) * K.det = c ^ (m - n) * Z
  rcases le_total n m with le | le
  · rw [Nat.sub_eq_zero_of_le le, pow_zero, one_mul]
    apply (reg.pow n).left; change c ^ n * K.det = c ^ n * (c ^ (m - n) * Z)
    rw [← mul_assoc, ← pow_add, show n + (m - n) = m by omega]; exact clear
  · rw [Nat.sub_eq_zero_of_le le, pow_zero, one_mul]
    apply (reg.pow m).left; change c ^ m * (c ^ (n - m) * K.det) = c ^ m * Z
    rw [← mul_assoc, ← pow_add, show m + (n - m) = n by omega]; exact clear

-- Work with t indeterminate first. Then c is monic and cancellable even over a ring
-- with zero divisors. Specializing afterwards retains the exceptional values t=±u.
private lemma specialize {ι : Type*} [DecidableEq ι] [Fintype ι] (t : R) (M : Matrix ι ι R[X]) :
    M.det.eval t = (M.map (Polynomial.eval t)).det := (evalRingHom t).map_det _

/-- **Homogeneous Ihara–Bass determinant identity.** For a finite simple graph with $n$
vertices and $m$ edges, put $c=t^2-u^2$. Multiplying the dart determinant of $tI-uB$ by
$c^{\max(n-m,0)}$ gives $c^{\max(m-n,0)}$ times the vertex determinant of $cI-tuA+u^2D$.
Here $A$ is the adjacency matrix, $D$ the degree diagonal and $B$ the nonbacktracking matrix.
The identity holds over commutative rings, without dividing by $c$.

Sources:
- Y. Ihara, *On discrete subgroups of the two by two projective linear group over p-adic
  fields*, [Theorem 2, (10), p. 227](https://www.jstage.jst.go.jp/article/jmath1948/18/3/18_3_219/_pdf#page=9),
  for the regular arithmetic case.
- H. Bass’s irregular graph determinant, as stated in O. Angel, J. Friedman and S. Hoory,
  [§3, Theorem 3.3, p. 10](https://arxiv.org/pdf/0712.0192v1#page=10). The homogeneous
  identity with only nonnegative exponents over arbitrary commutative rings is derived here. -/
public theorem iharaBass_homogeneous (t u : R) :
    let n := Fintype.card V; let m := G.edgeFinset.card; let c := t ^ 2 - u ^ 2
    c ^ (n - m) * (t • 1 - u • G.nonbacktrackingMatrix R).det =
      c ^ (m - n) * (c • 1 - (t * u) • G.adjMatrix R + u ^ 2 • G.degMatrix R).det := by
  let U := Polynomial.C u
  have monic : (X ^ 2 - U ^ 2).Monic := by
    rw [show U ^ 2 = C (u ^ 2) from (map_pow ..).symm]; exact monic_X_pow_sub_C _ (by decide)
  have eq := regular_factor G X U monic.isRegular
  dsimp only at eq
  have ev := congrArg (Polynomial.eval t) eq
  simp only [eval_mul, eval_pow, eval_sub, eval_X, U, eval_C, specialize] at ev
  convert ev using 2 <;> congr 1 <;> ext i j <;>
    simp [vertexPencil, nonbacktrackingMatrix, Matrix.one_apply, Matrix.diagonal_apply,
      Matrix.map_apply, degMatrix, adjMatrix_apply, smul_eq_mul, mul_comm t u,
      apply_ite (Polynomial.eval t)]

/-- **Ihara–Bass formula for the nonbacktracking determinant.** Write $n$ for the number
of vertices and $m$ for the number of edges of a finite simple graph. With $c=1-u^2$, the
identity $c^{\max(n-m,0)}\det(I-uB)=c^{\max(m-n,0)}\det(I-uA+u^2(D-I))$ has only
nonnegative exponents. It also applies to forests, isolated vertices, and $u=1$ or $-1$.

Sources:
- H. Bass’s graph formula, following the work of Y. Ihara and K. Hashimoto, as stated in
  T. Hasegawa et al., [§2, Theorem 2.1, p. 4](https://arxiv.org/pdf/2005.09341v3#page=4),
  for the connected vertex determinant.
- Y. Watanabe and K. Fukumizu, [§3.1, (7)–(11), pp. 3–4](https://arxiv.org/pdf/1002.3307#page=4),
  give the dart and vertex determinants with scalar weights. The division-free formulation
  over commutative rings is derived here. -/
public theorem iharaBass_det (u : R) :
    (1 - u ^ 2) ^ (Fintype.card V - G.edgeFinset.card) * (1 - u • G.nonbacktrackingMatrix R).det =
      (1 - u ^ 2) ^ (G.edgeFinset.card - Fintype.card V) *
        (1 - u • G.adjMatrix R + u ^ 2 • (G.degMatrix R - 1)).det := by
  have eq := G.iharaBass_homogeneous (1 : R) u
  dsimp only at eq; simp only [one_pow, one_smul, one_mul] at eq
  convert eq using 2; congr 1; rw [smul_sub, sub_smul, one_smul]; abel

/-- **Characteristic polynomial of the nonbacktracking matrix.** For a finite simple
graph the dart characteristic polynomial is related to the vertex determinant of
$(X^2-1)I-XA+D$ by the edge–vertex excess. Factors of $X^2-1$ occur on the appropriate
side even when there are fewer edges than vertices.

Source: H. Bass’s irregular determinant, as stated in O. Angel, J. Friedman and S. Hoory,
[§3, Theorem 3.3, p. 10](https://arxiv.org/pdf/0712.0192v1#page=10), for the complex
characteristic polynomial. The form with nonnegative exponents over arbitrary coefficient
rings is derived here. -/
public theorem iharaBass_charpoly (R : Type*) [CommRing R] :
    (X ^ 2 - 1 : R[X]) ^ (Fintype.card V - G.edgeFinset.card) *
      (G.nonbacktrackingMatrix R).charpoly =
      (X ^ 2 - 1) ^ (G.edgeFinset.card - Fintype.card V) *
        ((X ^ 2 - 1 : R[X]) • (1 : Matrix V V R[X]) - (X : R[X]) • G.adjMatrix R[X] +
          G.degMatrix R[X]).det := by
  have eq := G.iharaBass_homogeneous (X : R[X]) 1
  dsimp only at eq; simp only [one_pow, one_smul, mul_one] at eq
  suffices h : (G.nonbacktrackingMatrix R).charmatrix = X • 1 - G.nonbacktrackingMatrix R[X] by
    simpa only [charpoly, h] using eq
  ext d e; simp [charmatrix, nonbacktrackingMatrix, Matrix.one_apply,
    diagonal_apply, apply_ite C]

private abbrev lapPencil (t : R) : Matrix V V R :=
  (t ^ 2 - 1) • 1 - t • G.adjMatrix R + G.degMatrix R

private abbrev liftMatrix (t : R) : Matrix G.Dart V R :=
  (t • (1 : Matrix G.Dart G.Dart R) - rev G) * heads G

private lemma aggregate_lift (t : R) :
    tails G * liftMatrix G t = t • G.adjMatrix R - G.degMatrix R := by
  simp only [liftMatrix, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_smul, tails_heads, tails_rev_heads]

private lemma pencil_factor (t : R) :
    lapPencil G t = (t ^ 2 - 1) • 1 - tails G * liftMatrix G t := by
  rw [aggregate_lift]; unfold lapPencil; abel

private lemma rev_pair (t : R) : (t • (1 : Matrix G.Dart G.Dart R) + rev G) * (t • 1 - rev G) =
    (t ^ 2 - 1) • 1 := by
  simp only [add_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, rev_sq,
    smul_smul, pow_two, sub_smul, one_smul]; abel

omit [DecidableRel G.Adj] in
private lemma dart_factor (t : R) : t • 1 - G.nonbacktrackingMatrix R =
    t • 1 + rev G - heads G * tails G := by rw [split_matrix]; abel

private lemma intertwine (t : R) :
    (t • 1 - G.nonbacktrackingMatrix R) * liftMatrix G t = heads G * lapPencil G t := by
  rw [dart_factor, Matrix.sub_mul, pencil_factor, Matrix.mul_sub, ← Matrix.mul_assoc]
  have eq := congrArg (fun M : Matrix G.Dart G.Dart R => M * heads G) (rev_pair G t)
  simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.one_mul] at eq
  simp only [liftMatrix, Matrix.mul_assoc, eq, Matrix.mul_smul, Matrix.mul_one]

private lemma recover (t : R) : liftMatrix G t * tails G +
    (t • 1 - rev G) * (t • 1 - G.nonbacktrackingMatrix R) = (t ^ 2 - 1) • 1 := by
  calc
    _ = (t • (1 : Matrix G.Dart G.Dart R) - rev G) * (t • 1 + rev G) := by
      rw [dart_factor, Matrix.mul_sub, liftMatrix, Matrix.mul_assoc]; abel
    _ = _ := by
      simp only [sub_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul, rev_sq, smul_smul,
        one_mul, mul_one, pow_two, sub_smul, one_smul]; abel

section Eigenspaces
variable {F : Type*} [Field F]

/-- **Nonexceptional nonbacktracking eigenspaces.** At $t^2\ne1$ over a field, the kernel of
$tI-B$ on darts is linearly isomorphic to the kernel of $(t^2-1)I-tA+D$ on vertices. The
forward map sums the values on darts leaving each vertex. The inverse sends $x$ to the
dart function $(t x_{\rm head}-x_{\rm tail})/(t^2-1)$.

Source: O. Angel, J. Friedman and S. Hoory, *The non-backtracking spectrum of the universal
cover of a graph*, [§3, proof of Theorem 1.5, pp. 11–12](https://arxiv.org/pdf/0712.0192v1#page=11),
for the outgoing sum and the vertex-to-dart map up to a scalar, already for irregular graphs.
The normalized inverse and the linear equivalence over arbitrary fields are proved here. -/
public noncomputable def iharaBassKernelEquiv (t : F) (ht : t ^ 2 ≠ 1) :
    LinearMap.ker (Matrix.toLin' (t • 1 - G.nonbacktrackingMatrix F)) ≃ₗ[F]
      LinearMap.ker (Matrix.toLin' ((t ^ 2 - 1) • 1 - t • G.adjMatrix F + G.degMatrix F)) := by
  let c := t ^ 2 - 1
  let K := t • 1 - G.nonbacktrackingMatrix F
  let L := liftMatrix G t
  let T := tails (R := F) G
  let Q := lapPencil G t
  have hc : c ≠ 0 := sub_ne_zero.mpr ht
  have back {w : G.Dart → F} (h : K *ᵥ w = 0) : L *ᵥ (T *ᵥ w) = c • w := by
    have eq := congrArg (fun M : Matrix G.Dart G.Dart F => M *ᵥ w) (recover G t)
    change (L * T + _ * K) *ᵥ w = _ at eq
    simpa only [add_mulVec, ← mulVec_mulVec, h, mulVec_zero, add_zero, smul_mulVec,
      one_mulVec] using eq
  have forward {x : V → F} (h : Q *ᵥ x = 0) : T *ᵥ (L *ᵥ x) = c • x := by
    change lapPencil G t *ᵥ x = 0 at h
    rw [pencil_factor, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, sub_eq_zero] at h
    exact h.symm
  refine { toFun := fun w => ⟨T *ᵥ w.val, ?_⟩
           invFun := fun x => ⟨c⁻¹ • (L *ᵥ x.val), ?_⟩
           left_inv := fun w => Subtype.ext (by
             change c⁻¹ • (L *ᵥ (T *ᵥ w.val)) = w.val
             rw [back w.prop, inv_smul_smul₀ hc])
           right_inv := fun x => Subtype.ext (by
             change T *ᵥ (c⁻¹ • (L *ᵥ x.val)) = x.val
             rw [mulVec_smul, forward x.prop, inv_smul_smul₀ hc])
           map_add' := fun x y => Subtype.ext (mulVec_add T x.val y.val)
           map_smul' := fun r x => Subtype.ext (mulVec_smul T r x.val) }
  · change lapPencil G t *ᵥ (T *ᵥ w.val) = 0
    rw [pencil_factor, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, back w.prop,
      mulVec_smul, sub_self]
  · change K *ᵥ (c⁻¹ • (L *ᵥ x.val)) = 0
    rw [mulVec_smul, mulVec_mulVec, show K * L = _ from intertwine G t, ← mulVec_mulVec,
      show lapPencil G t *ᵥ x.val = 0 from x.prop, mulVec_zero, smul_zero]

/-- **Dart values of the lifted vertex eigenvector.** For $t^2\ne1$ the inverse kernel
isomorphism has value $(t x_v-x_u)/(t^2-1)$ on the dart from $u$ to $v$.

Source: O. Angel, J. Friedman and S. Hoory, *The non-backtracking spectrum of the universal
cover of a graph*, [§3, proof of Theorem 1.5, pp. 11–12](https://arxiv.org/pdf/0712.0192v1#page=11),
for the irregular lift up to a scalar. Here it is normalized to invert the outgoing sum. -/
public theorem iharaBassKernelEquiv_symm_apply (t : F) (ht : t ^ 2 ≠ 1)
    (x : LinearMap.ker (Matrix.toLin' ((t ^ 2 - 1) • 1 - t • G.adjMatrix F + G.degMatrix F)))
    (d : G.Dart) : ((G.iharaBassKernelEquiv t ht).symm x).val d =
      (t * x.val d.snd - x.val d.fst) / (t ^ 2 - 1) := by
  change (t ^ 2 - 1)⁻¹ * ((liftMatrix G t) *ᵥ x.val) d = _
  have atHead (v : G.Dart) : (heads G *ᵥ x.val) v = x.val v.snd := by
    simp [Matrix.mulVec, dotProduct, heads, ite_mul, eq_comm]
  have atRev (v : G.Dart) (w : G.Dart → F) : (rev G *ᵥ w) v = w v.symm := by
    exact congrFun (PEquiv.toMatrix_toPEquiv_mulVec (reversal G) w) v
  rw [liftMatrix, ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, atHead, atRev, div_eq_inv_mul]; rfl

/-- **Regular graph spectral correspondence.** In a finite $d$-regular simple graph over
a field, away from $t=0$ and $t^2=1$, the dart characteristic polynomial vanishes at $t$
if and only if the adjacency characteristic polynomial vanishes at $t+(d-1)/t$.

Source: S. Mohanty, R. O'Donnell and P. Paredes, *Explicit near-Ramanujan graphs of every
degree*, [§2.3, discussion before Proposition 2.22, p. 10](https://arxiv.org/pdf/1909.06988#page=11),
for the regular spectral correspondence. The arbitrary-field formulation is proved here. -/
public theorem iharaBass_regular_root_iff {d : ℕ} (regular : G.IsRegularOfDegree d)
    (t : F) (nz : t ≠ 0) (ht : t ^ 2 ≠ 1) :
    (G.nonbacktrackingMatrix F).charpoly.eval t = 0 ↔
      (G.adjMatrix F).charpoly.eval (t + ((d : F) - 1) / t) = 0 := by
  let c := t ^ 2 - 1
  let a := t + ((d : F) - 1) / t
  have deg : G.degMatrix F = (d : F) • 1 := by
    ext i j; by_cases eq : i = j <;> simp [degMatrix, regular.degree_eq, eq]
  have quad : c • 1 - t • G.adjMatrix F + G.degMatrix F = t • (a • 1 - G.adjMatrix F) := by
    have ta : t * a = c + (d : F) := by dsimp [a, c]; field_simp; ring
    rw [deg, smul_sub, smul_smul, ta, add_smul]; abel
  have h := G.iharaBass_homogeneous t (1 : F)
  dsimp only at h; simp only [one_smul, one_pow, mul_one] at h
  change c ^ _ * _ = c ^ _ * (c • 1 - t • G.adjMatrix F + G.degMatrix F).det at h
  rw [quad, det_smul] at h
  simp only [eval_charpoly, scalar_apply, ← smul_one_eq_diagonal]
  have nn : c ≠ 0 := sub_ne_zero.mpr ht
  exact ⟨fun zero => by rw [zero, mul_zero] at h; simpa [nn, nz, a] using h.symm,
    fun zero => by
      change (a • 1 - G.adjMatrix F).det = 0 at zero
      rw [zero, mul_zero, mul_zero] at h; simpa [nn] using h⟩

end Eigenspaces
end SimpleGraph

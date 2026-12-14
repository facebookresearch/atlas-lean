/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import MathlibExt.LinearAlgebra.Matrix.Factorizations.Schur
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Norm limits of commutators of idempotent matrices

An exact commutator is similar to its negative. For a limit, only the algebraic multiplicities
at opposite eigenvalues must match. Perturbing a Schur diagonal separates all repeated roots
while preserving their signs in pairs; no correspondence between Jordan blocks is required.
-/

open Polynomial Finset Set
open scoped Matrix.Norms.L2Operator

namespace Matrix.IdempotentCommutator

private abbrev M (I : Type*) := Matrix I I ℂ
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

/-- **Commutators of two idempotent matrices.**

A matrix in this set has the form $PQ-QP$ with $P^2=P$ and $Q^2=Q$. Neither idempotent is
required to be self-adjoint.

Source: L. W. Marcoux, H. Radjavi and Y. Zhang, *Around the closures of the set of commutators
and the set of differences of idempotent elements of B(H)*,
J. Operator Theory 91 (2024), no. 1, 97–124,
[DOI](https://doi.org/10.7900/jot.2022feb07.2396), read in
[arXiv:2205.09043v1](https://arxiv.org/pdf/2205.09043v1#page=1), §1.1, pp. 1–2 (the set
$\mathcal C_{\mathcal E}$). -/
@[expose] public def commutators (I : Type*) [Fintype I] : Set (Matrix I I ℂ) :=
  {A | ∃ P Q : Matrix I I ℂ, P * P = P ∧ Q * Q = Q ∧ P * Q - Q * P = A}

private abbrev exactC (A : M I) := A ∈ commutators I
private abbrev parity (A : M I) :=
  ∀ z : ℂ, A.charpoly.eval (-z) = (-1) ^ Fintype.card I * A.charpoly.eval z

omit [DecidableEq I] in
private lemma zeroC : exactC (0 : M I) := ⟨0, 0, by simp⟩

private lemma zeroDiag : exactC (diagonal (0 : I → ℂ)) := by
  have e : diagonal (0 : I → ℂ) = (0 : M I) := by
    ext i j; change (if i = j then (0 : ℂ) else 0) = 0; simp
  rw [e]; exact zeroC

private lemma conjugate (A : M I) (h : exactC A) (S : (M I)ˣ) :
    exactC (S.val * A * (↑S⁻¹ : M I)) := by
  let c (X : M I) := S.val * X * (↑S⁻¹ : M I)
  have mul (X Y : M I) : c X * c Y = c (X * Y) := by
    dsimp only [c]; simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left]
  obtain ⟨P, Q, p, q, rfl⟩ := h; refine ⟨c P, c Q, ?_, ?_, ?_⟩
  · rw [mul, p]
  · rw [mul, q]
  · rw [mul, mul]; dsimp only [c]; rw [Matrix.mul_sub, Matrix.sub_mul]

private lemma charpoly_conj (A : M I) (S : (M I)ˣ) :
    (S.val * A * (↑S⁻¹ : M I)).charpoly = A.charpoly := by
  rw [charpoly_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

omit [DecidableEq I] [DecidableEq K] in
private lemma reidx (A : M I) (h : exactC A) (e : I ≃ K) : exactC (A.submatrix e.symm e.symm) := by
  classical
  let f := reindexAlgEquiv ℂ ℂ e
  obtain ⟨P, Q, p, q, rfl⟩ := h; refine ⟨f P, f Q, ?_, ?_, ?_⟩
  · rw [← map_mul, p]
  · rw [← map_mul, q]
  · change _ = f (P * Q - Q * P); rw [map_sub, map_mul, map_mul]

omit [DecidableEq I] [DecidableEq K] in
private lemma blocks (A : M I) (B : M K) (a : exactC A) (b : exactC B) :
    exactC (fromBlocks A 0 0 B) := by
  obtain ⟨P, Q, p, q, rfl⟩ := a; obtain ⟨R, S, r, s, rfl⟩ := b
  refine ⟨fromBlocks P 0 0 R, fromBlocks Q 0 0 S, ?_, ?_, ?_⟩ <;>
    simp only [fromBlocks_multiply, p, q, r, s, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, zero_add]
  ext (i | i) (j | j) <;> simp [Matrix.sub_apply]

/-- **An exact commutator of idempotents is conjugate to its negative by an involution.**

For $A=PQ-QP$, the matrix $2P-I$ squares to the identity and anticommutes with $A$.

Source: L. W. Marcoux, H. Radjavi and Y. Zhang, *Around the closures of the set of commutators
and the set of differences of idempotent elements of B(H)*,
J. Operator Theory 91 (2024), no. 1, 97–124,
[DOI](https://doi.org/10.7900/jot.2022feb07.2396), read in
[arXiv:2205.09043v1](https://arxiv.org/pdf/2205.09043v1#page=4), Proposition 2.2, p. 4.
They attribute the inclusion in the involutively sign-similar operators to Drnovšek, Radjavi
and Rosenthal [8, Theorem 1] (as attributed, not read). -/
public theorem exists_involution_neg {A : Matrix I I ℂ} (a : A ∈ commutators I) :
    ∃ S : (Matrix I I ℂ)ˣ, S * S = 1 ∧ S.val * A * (↑S⁻¹ : Matrix I I ℂ) = -A := by
  obtain ⟨P, Q, p, _, rfl⟩ := a; let S := P + P - 1
  have ss : S * S = 1 := by dsimp [S]; noncomm_ring [p]
  have sc : S * (P * Q - Q * P) = -(P * Q - Q * P) * S := by
    dsimp [S]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul,
      Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc P P, p, Matrix.mul_assoc Q P P]
    noncomm_ring
  refine ⟨⟨S, S, ss, ss⟩, Units.ext ss, ?_⟩
  change S * (P * Q - Q * P) * S = _; rw [sc, Matrix.mul_assoc, ss, Matrix.mul_one]

private lemma neg_eval (A : M I) (z : ℂ) :
    A.charpoly.eval (-z) = (-1) ^ Fintype.card I * (-A).charpoly.eval z := by
  rw [eval_charpoly, eval_charpoly, ← det_neg, map_neg]; congr 1; abel

private lemma necessary {A : M I} (a : exactC A) : parity A := by
  obtain ⟨S, _, e⟩ := exists_involution_neg a; intro z; rw [neg_eval, ← e, charpoly_conj]

private lemma closed_parity : IsClosed {A : M I | parity A} := by
  change IsClosed {A : M I | ∀ z : ℂ, _}; rw [Set.ofPred_forall]; apply isClosed_iInter; intro z
  apply isClosed_eq <;> simp only [eval_charpoly] <;> fun_prop

private lemma balanced (a : I → ℂ) (h : parity (diagonal a)) :
    (univ.val.map a).map Neg.neg = univ.val.map a := by
  let p := (diagonal a).charpoly
  have pe : p.comp (-X) = C ((-1 : ℂ) ^ Fintype.card I) * p := by
    apply Polynomial.funext; intro z; simpa [eval_comp] using h z
  have roots : p.roots = univ.val.map a := by
    dsimp only [p]; rw [charpoly_diagonal, ← roots_multiset_prod_X_sub_C (univ.val.map a),
      Multiset.map_map]; rfl
  rw [← roots, ← roots_comp_neg_X, pe, roots_C_mul _ (pow_ne_zero _ (by norm_num))]

-- An explicit pair of idempotents for one diagonal block, including z = ±i/2.
private lemma pairC (z : ℂ) : exactC (diagonal (![z, -z] : Fin 2 → ℂ)) := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (1 + 4 * z ^ 2) (by norm_num : 0 < 2)
  let a := (1 + d) / 2; have aa : a * a - a = z * z := by dsimp [a]; linear_combination hd / 4
  let P : M (Fin 2) := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
  let Q : M (Fin 2) := !![1 / 2, a - 1 / 2 - z; a - 1 / 2 + z, 1 / 2]
  refine ⟨P, Q, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [P, Q, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply] <;>
    first | linear_combination aa | ring

private inductive Paired : Multiset ℂ → Prop
  | empty : Paired 0
  | single : Paired {0}
  | pair (a : ℂ) {t} : Paired t → Paired (a ::ₘ (-a) ::ₘ t)

private lemma paired_of_balanced (s : Multiset ℂ) (h : s.map Neg.neg = s) : Paired s := by
  classical
  induction s using Multiset.strongInductionOn with
  | _ s ih =>
    have addpair (a : ℂ) (t : Multiset ℂ) (e : s = a ::ₘ (-a) ::ₘ t) : Paired s := by
      subst s
      have g : t.map Neg.neg = t := by
        simp only [Multiset.map_cons, neg_neg] at h
        rw [Multiset.cons_swap (-a) a, Multiset.cons_inj_right, Multiset.cons_inj_right] at h
        exact h
      have lt := (Multiset.lt_cons_self t (-a)).trans (Multiset.lt_cons_self _ a)
      exact Paired.pair _ (ih _ lt g)
    by_cases has : ∃ a ∈ s, a ≠ 0
    · obtain ⟨a, ha, ne⟩ := has
      have hn : -a ∈ s := h ▸ Multiset.mem_map_of_mem Neg.neg ha
      obtain ⟨t, et⟩ := Multiset.exists_cons_of_mem ha
      have na : -a ≠ a := by intro eq; exact ne (by linear_combination -eq / 2)
      rw [et, Multiset.mem_cons] at hn
      obtain ⟨r, er⟩ := Multiset.exists_cons_of_mem (hn.resolve_left na)
      exact addpair a r (by rw [et, er])
    · push Not at has
      rcases s.empty_or_exists_mem with rfl | ⟨a, ha⟩
      · exact Paired.empty
      obtain ⟨t, et⟩ := Multiset.exists_cons_of_mem ha
      have az := has a ha; subst a
      rcases t.empty_or_exists_mem with rfl | ⟨b, hb⟩
      · rw [et]; exact Paired.single
      · obtain ⟨r, er⟩ := Multiset.exists_cons_of_mem hb
        have bz := has b (et ▸ Multiset.mem_cons_of_mem hb); subst b
        exact addpair 0 r (by simp [et, er])

private abbrev realization (s : Multiset ℂ) (ε : ℝ) :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (a b : J → ℂ), univ.val.map a = s ∧
    Function.Injective b ∧ (∀ j, ‖a j - b j‖ < ε) ∧ exactC (diagonal b)

private lemma approx_pair (s : Multiset ℂ) (pairs : Paired s) (ε : ℝ) (pos : 0 < ε) :
    realization s ε := by
  classical
  induction pairs with
  | empty => exact ⟨Fin 0, inferInstance, inferInstance, 0, 0, by simp,
      fun _ _ _ ↦ Subsingleton.elim _ _, fun j ↦ Fin.elim0 j, zeroDiag⟩
  | single => exact ⟨Fin 1, inferInstance, inferInstance, 0, 0, by simp,
      fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ by simpa using pos, zeroDiag⟩
  | @pair z t _ ih =>
    obtain ⟨J, _, _, a, b, ea, inj, near, ex⟩ := ih
    -- The forbidden set includes both signs so the new pair can never collide with an old one.
    let F : Finset ℂ := insert 0 (univ.image b ∪ univ.image (fun j ↦ -b j))
    have inf := infinite_of_mem_nhds z (Metric.ball_mem_nhds _ pos)
    obtain ⟨v, hv, nv⟩ := inf.exists_notMem_finset F
    have vn : v ≠ 0 := by intro eq; exact nv (by simp [F, eq])
    have notb (j) : v ≠ b j := fun eq ↦ nv (by simp [F, eq])
    have notneg (j) : -v ≠ b j := by
      intro eq; apply nv; have e : v = -b j := by rw [← eq, neg_neg]
      exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨j, mem_univ _, e.symm⟩))
    let u : Fin 2 → ℂ := ![z, -z]; let w : Fin 2 → ℂ := ![v, -v]
    have disj (i j) : w i ≠ b j := by
      fin_cases i
      · exact notb j
      · exact notneg j
    have wi : Function.Injective w := by
      intro i j; fin_cases i <;> fin_cases j <;> try exact fun _ ↦ rfl
      · intro h; change v = -v at h; exact (vn (by linear_combination h / 2)).elim
      · intro h; change -v = v at h; exact (vn (by linear_combination -h / 2)).elim
    refine ⟨Fin 2 ⊕ J, inferInstance, inferInstance, Sum.elim u a, Sum.elim w b, ?_, ?_, ?_, ?_⟩
    · rw [← univ_disjSum_univ, val_disjSum, Multiset.map_disjSum]
      change univ.val.map u + univ.val.map a = _; rw [ea]
      have E : univ.val.map u = z ::ₘ (-z) ::ₘ 0 := by simp [u]; rfl
      rw [E]; simp only [Multiset.cons_add, zero_add]
    · rintro (i | i) (j | j) h
      · exact congrArg Sum.inl (wi h)
      · exact (disj _ _ h).elim
      · exact (disj _ _ h.symm).elim
      · exact congrArg Sum.inr (inj h)
    · rintro (i | j)
      · have d := Metric.mem_ball.mp hv; rw [dist_comm, dist_eq_norm] at d; fin_cases i
        · exact d
        · change ‖-z - -v‖ < ε; simpa only [neg_sub_neg, norm_sub_rev] using d
      · exact near j
    · rw [← fromBlocks_diagonal]; exact blocks _ _ (pairC v) ex

omit [DecidableEq I] [DecidableEq K] in
private lemma match_slots (u : I → ℂ) (v : K → ℂ) (h : univ.val.map u = univ.val.map v) :
    ∃ e : I ≃ K, ∀ i, v (e i) = u i := by
  classical
  have counts (z : ℂ) : Fintype.card {i // u i = z} = Fintype.card {j // v j = z} := by
    have e := congrArg (Multiset.count z) h
    simpa only [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def, Fintype.card_subtype,
      eq_comm (a := z)] using e
  let e := fun z ↦ Fintype.equivOfCardEq (counts z)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

private lemma perturb (d : I → ℂ) (h : parity (diagonal d)) {ε : ℝ} (pos : 0 < ε) :
    ∃ b : I → ℂ, Function.Injective b ∧ (∀ i, ‖d i - b i‖ < ε) ∧ exactC (diagonal b) := by
  obtain ⟨J, _, _, a, b, ea, inj, near, ex⟩ := approx_pair _ (paired_of_balanced _ (balanced d h))
    _ pos
  obtain ⟨e, eq⟩ := match_slots d a ea.symm
  refine ⟨b ∘ e, inj.comp e.injective, fun i ↦ ?_, ?_⟩
  · rw [← eq i]; exact near _
  · have z := reidx _ ex e.symm; simpa only [Equiv.symm_symm, submatrix_diagonal_equiv] using z

private lemma simple_diag (Y : M I) (b : I → ℂ) (inj : Function.Injective b)
    (cp : Y.charpoly = (diagonal b).charpoly) (dia : exactC (diagonal b)) : exactC Y := by
  classical
  have root (i) : Module.End.HasEigenvalue Y.toLin' (b i) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_toLin', cp, charpoly_diagonal,
      Polynomial.IsRoot.def, Polynomial.eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  choose v ev using fun i ↦ (root i).exists_hasEigenvector
  let V : M I := of fun i j ↦ v j i
  have inv : IsUnit V := linearIndependent_col_iff_isUnit.mp
    (Module.End.eigenvectors_linearIndependent' Y.toLin' b inj v ev)
  have intertw : Y * V = V * diagonal b := by
    ext i j; rw [mul_diagonal]; have h := Module.End.mem_eigenspace_iff.mp (ev j).1
    exact (congrFun h i).trans (mul_comm ..)
  obtain ⟨S, e⟩ := inv
  have ex := conjugate _ dia S
  have eY : S.val * diagonal b * (↑S⁻¹ : M I) = Y := by
    rw [e, ← intertw, ← e, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rwa [eY] at ex

private lemma suff {n : ℕ} (A : M (Fin n)) (h : parity A) : A ∈ closure (commutators (Fin n)) := by
  classical
  obtain ⟨U, T, tri, eq⟩ := A.exists_unitaryGroup_isUpperTriangular
  let S : (M (Fin n))ˣ := ⟨U.val, U.valᴴ, U.property.2, U.property.1⟩
  have cp : A.charpoly = T.charpoly := by rw [eq]; exact charpoly_conj T S
  have eqd : T.charpoly = (diagonal T.diag).charpoly := by
    rw [charpoly_of_isUpperTriangular _ tri, charpoly_diagonal]; rfl
  have pd : parity (diagonal T.diag) := by intro z; rw [← eqd, ← cp]; exact h z
  apply Metric.mem_closure_iff.mpr; intro ε pos
  obtain ⟨b, inj, near, dia⟩ := perturb T.diag pd pos
  let Y := T + diagonal (b - T.diag)
  have tY : Y.IsUpperTriangular := by
    intro i j lt; change T i j + diagonal _ i j = 0
    have ne : i ≠ j := ne_of_gt lt; simp [tri lt, ne]
  have db (i) : Y i i = b i := by simp [Y, Matrix.diag_apply]
  have cY : Y.charpoly = (diagonal b).charpoly := by
    rw [charpoly_of_isUpperTriangular _ tY, charpoly_diagonal]; simp_rw [db]
  refine ⟨S.val * Y * (↑S⁻¹ : M (Fin n)), conjugate Y (simple_diag Y b inj cY dia) S, ?_⟩
  rw [dist_eq_norm, eq]; change ‖U.val * T * U.valᴴ - U.val * Y * U.valᴴ‖ < ε
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]; change ‖U.val * (T - Y) * (star U).val‖ < ε
  rw [CStarRing.norm_mul_coe_unitary (U.val * (T - Y)) (star U),
    CStarRing.norm_coe_unitary_mul U (T - Y)]
  have sub : T - Y = -diagonal (b - T.diag) := by dsimp only [Y]; abel
  rw [sub, norm_neg, l2_opNorm_diagonal, pi_norm_lt_iff pos]; intro i
  rw [Pi.sub_apply, norm_sub_rev]; exact near i

/-- **Characteristic polynomial parity characterizes norm limits of idempotent commutators.**

For a complex $n\times n$ matrix $T$, let $\chi_T(z)=\det(zI-T)$. In the Euclidean operator
norm, $T$ belongs to the closure of $\{PQ-QP:P^2=P,\ Q^2=Q\}$ exactly when

$$\chi_T(-z)=(-1)^n\chi_T(z)\qquad\text{for every }z\in\mathbb C.$$

Nonzero eigenvalues occur in opposite pairs with equal algebraic multiplicities. Their
geometric multiplicities need not match, since this characterizes limits, not just exact
commutators.

Source: L. W. Marcoux, H. Radjavi and Y. Zhang, *Around the closures of the set of commutators
and the set of differences of idempotent elements of B(H)*,
J. Operator Theory 91 (2024), no. 1, 97–124,
[DOI](https://doi.org/10.7900/jot.2022feb07.2396), read in
[arXiv:2205.09043v1](https://arxiv.org/pdf/2205.09043v1#page=6), remark after Proposition 3.4
and Theorem 3.5, p. 6. They invoke Drnovšek, Radjavi and Rosenthal [8, Proposition 3] for the
paired diagonal case (as attributed, not read). -/
public theorem mem_closure_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A ∈ closure (commutators (Fin n)) ↔
      ∀ z : ℂ, A.charpoly.eval (-z) = (-1) ^ n * A.charpoly.eval z := by
  simpa only [parity, Fintype.card_fin] using
    (show A ∈ closure (commutators (Fin n)) ↔ parity A from
      ⟨fun h ↦ closure_minimal (fun _ ha ↦ necessary ha) closed_parity h, suff A⟩)

end Matrix.IdempotentCommutator

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.FoldedReedSolomon

/-!
# Sliding-window interpolation for folded Reed–Solomon words

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.3.1, Lemmas 17.3.1–17.3.2, Eqs. (17.5)–(17.6), pp. 353–355; the book proves interpolation
and a root identity for multiplicatively folded RS blocks; here the two steps are formalized
over any field, separately from list enumeration and its complexity. -/

@[expose] public section

namespace Cslib.CodingTheory.FoldedReedSolomon

open Polynomial Finset Module

variable {F : Type*} [Field F] {N m s k D : ℕ}

/-- **Sliding-window constraints.** Let $F$ be a field, $\gamma\in F^\times$, $N,m,s$ natural
numbers with $1\le s\le m$, and $y$ a received array of $N$ blocks of $m$ field symbols. For
$a,A_0,\ldots,A_{s-1}\in F[X]$, this says that the affine form $a(x)+\sum_{j<s}A_j(x)Y_j$
vanishes at every window: in block $b$ and offset $r=0,\ldots,m-s$, take
$x=\gamma^{mb+r}$ and $Y_j=y_{b,r+j}$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.3.1, Algorithm 17.3.1, Eq. (17.5), p. 354; Step 1 imposes an affine equation at every
length-s sliding window in each block; here the predicate uses offsets 0 through m−s inclusive
and evaluation point γ^(mb+r) for block b and offset r. -/
def WindowVanishes (γ : Fˣ) (y : Fin N → Fin m → F) (hs : 1 ≤ s ∧ s ≤ m)
    (a : F[X]) (A : Fin s → F[X]) : Prop :=
  ∀ (b : Fin N) (r : Fin (m - s + 1)), let x := (γ : F) ^ (m * b.val + r.val)
    a.eval x + ∑ j : Fin s, (A j).eval x * y b ⟨r.val + j.val, by omega⟩ = 0

/-- **Existence of a sliding-window interpolant.** Let $F$ be a field, $\gamma$ a unit, and $y$
an arbitrary array with $N$ blocks of length $m$. Fix natural parameters $D,k,s$ with $k\ge1$
and $1\le s\le m$. If $N(m-s+1)<D+k+s(D+1)$, there exist polynomials $a,A_j$ for
$0\le j<s$, not all zero, with $\deg a<D+k$ and $\deg A_j<D+1$. At every length-$s$ window
starting at position $r$ in block $b$, $a(x)+\sum_{j<s} A_j(x)y_{b,r+j}=0$ for $x=\gamma^{mb+r}$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.3.1, Lemma 17.3.1 and Eq. (17.5), pp. 353–354; the proof obtains a nonzero interpolant by
counting unknowns against window equations; here the sufficient condition N(m−s+1)<D+k+s(D+1) is
used directly for arbitrary received blocks; no operation count is proved. -/
theorem exists_window_interpolant (γ : Fˣ) (y : Fin N → Fin m → F) (hs : 1 ≤ s ∧ s ≤ m)
    (hk : 1 ≤ k) (hcount : N * (m - s + 1) < (s + 1) * (D + 1) + k - 1) :
    ∃ (a : F[X]) (A : Fin s → F[X]), (a ≠ 0 ∨ ∃ j, A j ≠ 0) ∧ a.degree < ↑(D + k) ∧
      (∀ j, (A j).degree < ↑(D + 1)) ∧ WindowVanishes γ y hs a A := by
  classical
  let V := ↥(degreeLT F (D + k)) × (Fin s → ↥(degreeLT F (D + 1)))
  let I := Fin N × Fin (m - s + 1)
  let node (i : I) := (γ : F) ^ (m * i.1.val + i.2.val)
  let window (i : I) (j : Fin s) := y i.1 ⟨i.2.val + j.val, by omega⟩
  let L : V →ₗ[F] (I → F) := {
    toFun := fun C i ↦ (C.1 : F[X]).eval (node i) +
      ∑ j, ((C.2 j : F[X]).eval (node i)) * window i j
    map_add' := by
      intro P Q; funext i
      change ((P.1 : F[X]) + Q.1).eval _ + (∑ j, ((P.2 j : F[X]) + Q.2 j).eval _ * _) = _
      simp [add_mul, sum_add_distrib]; ring
    map_smul' := by
      intro c P; funext i
      change (c • (P.1 : F[X])).eval _ + (∑ j, (c • (P.2 j : F[X])).eval _ * _) = _
      simp [smul_eq_C_mul, mul_add, mul_assoc, mul_sum] }
  let (l : ℕ) : Module.Finite F ↥(degreeLT F l) :=
    Module.Finite.of_surjective (degreeLTEquiv F l).symm.toLinearMap
      (degreeLTEquiv F l).symm.surjective
  have hdim (l : ℕ) : finrank F (degreeLT F l) = l :=
    (degreeLTEquiv F l).finrank_eq.trans (finrank_fin_fun F)
  have hlt : finrank F (I → F) < finrank F V := by
    simp only [I, V, finrank_pi, Fintype.card_prod, Fintype.card_fin, finrank_prod,
      finrank_pi_fintype, hdim, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]
    rw [Nat.add_sub_assoc hk, Nat.add_mul, Nat.one_mul] at hcount
    omega
  obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt
    (f := L) hlt)
  refine ⟨v.1, fun j ↦ v.2 j, ?_, mem_degreeLT.mp v.1.2, fun j ↦ mem_degreeLT.mp (v.2 j).2,
    fun b r ↦ congrFun (LinearMap.mem_ker.mp hv) (b, r)⟩
  by_contra! h
  exact hv₀ (Prod.ext (Subtype.ext h.1) (funext fun j ↦ Subtype.ext (h.2 j)))

private lemma degree_cap {p : F[X]} {d : ℕ} (hp : p.degree < d) : p.natDegree ≤ d-1 := by
  by_cases h : p = 0
  · simp [h]
  · exact Nat.le_pred_of_lt ((natDegree_lt_iff_degree_lt h).mpr hp)

/-- **Agreement forces the folded root identity.** Let $F$ be a field and $N,m,s,D,k$ natural
numbers, with $1\le s\le m$ and $k\ge1$. Suppose the unit $\gamma$ has finite multiplicative
order at least $Nm$ (a unit of infinite order is excluded), so all scalar evaluation nodes
are distinct. Let $a,A_j\in F[X]$ have degrees
below $D+k,D+1$ respectively and satisfy the sliding-window constraints on the received array
$y$. If a polynomial $f$ of degree below $k$ matches all $m$ symbols in each of $t$ distinct
blocks at the nodes $\gamma^{mb+r}$, and $t(1+m-s)\ge D+k$, then the polynomial
$a(X)+\sum_{j<s}A_j(X)f(\gamma^j X)$ is identically zero.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.3.1, Lemma 17.3.2, Eqs. (17.5)–(17.7), pp. 354–355; the residual has degree ≤D+k−1 and
enough agreeing whole blocks force it to vanish; here a finite order ord(γ)≥Nm and
t(m−s+1)≥D+k give the polynomial identity for degree-<k messages over any field. -/
theorem root_identity_of_block_agreement (γ : Fˣ) (horder : N * m ≤ orderOf γ)
    (y : Fin N → Fin m → F) (hs : 1 ≤ s ∧ s ≤ m) (hk : 1 ≤ k)
    (a : F[X]) (A : Fin s → F[X]) (ha : a.degree < ↑(D + k)) (hA : ∀ j, (A j).degree < ↑(D + 1))
    (hw : WindowVanishes γ y hs a A) (f : F[X]) (hf : f.degree < k) (T : Finset (Fin N))
    (hT : ∀ b ∈ T, foldedEncode γ (fun b ↦ γ ^ (m * b.val)) f b = y b)
    (ht : D + k - 1 < T.card * (m - s + 1)) :
    a + ∑ j : Fin s, A j * f.comp (C ((γ : F) ^ j.val) * X) = 0 := by
  classical
  let R := a + ∑ j : Fin s, A j * f.comp (C ((γ : F) ^ j.val) * X)
  have hdeg : R.natDegree ≤ D + k - 1 := by
    apply (natDegree_add_le _ _).trans (max_le (degree_cap ha) ?_)
    apply natDegree_sum_le_of_forall_le
    intro j _
    have hj := degree_cap (hA j)
    have hcx : (C ((γ : F) ^ j.val) * X).natDegree ≤ 1 :=
      natDegree_le_of_degree_le (degree_C_mul_X_le _)
    have hcomp := natDegree_comp_le (p := f) (q := C ((γ : F) ^ j.val) * X)
    have hf' := degree_cap hf
    have hc := (Nat.mul_le_mul_left f.natDegree hcx)
    apply natDegree_mul_le.trans
    omega
  let I := ↥T × Fin (m - s + 1)
  let emb (u : I) : Fin N × Fin m := (u.1.val, ⟨u.2.val, by omega⟩)
  let node (u : I) := (γ : F) ^ (m * u.1.val.val + u.2.val)
  have hemb : Function.Injective emb := by
    intro u v h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Fin.ext (congrArg (fun z ↦ z.2.val) h))
  have hnode : Function.Injective node := by
    have h := (foldedPoints_geometric_injective γ horder).comp (finProdFinEquiv.injective.comp hemb)
    intro u v huv
    apply h
    simpa [Function.comp_def, foldedPoints, emb, node, pow_add, mul_comm] using huv
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero R hnode _ (by simpa [I] using hdeg.trans_lt ht)
  intro u
  have matchAt (j : Fin s) : f.eval (((γ : F) ^ j.val) * node u) =
      y u.1 ⟨u.2.val + j.val, by omega⟩ := by
    have h := congrFun (hT u.1 u.1.2) (⟨u.2.val + j.val, by omega⟩ : Fin m)
    simpa only [foldedEncode_apply, Units.val_mul, Units.val_pow_eq_pow_val, node, pow_add,
      mul_assoc,
      mul_left_comm, mul_comm] using h
  simpa only [R, eval_add, eval_finsetSum, eval_mul, eval_comp, eval_C, eval_X, matchAt] using
    hw u.1 u.2

end Cslib.CodingTheory.FoldedReedSolomon

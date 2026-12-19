/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Basic.Complex.Basic
import Mathlib

/-! # The open-cell product for finite Whittaker functions -/

namespace MetaMathlibExt

open Matrix Finset
open scoped BigOperators

variable {F : Type*} [Field F]

private abbrev G (F : Type*) [Field F] :=
  Matrix.GeneralLinearGroup (Fin 2) F

private abbrev A (F : Type*) [Field F] :=
  MonoidAlgebra ℂ (G F)

private noncomputable def n (x : F) : G F :=
  GeneralLinearGroup.mkOfDetNeZero !![1, x; 0, 1] (by simp [Matrix.det_fin_two])

private noncomputable def b (c d : Fˣ) : G F :=
  GeneralLinearGroup.mkOfDetNeZero !![0, (d : F); (c : F), 0] (by simp [Matrix.det_fin_two])

private noncomputable def diag (c d : Fˣ) : G F :=
  GeneralLinearGroup.mkOfDetNeZero !![(c : F), 0; 0, (d : F)] (by simp [Matrix.det_fin_two])

private theorem n_add (s t : F) : n (s + t) = n s * n t := by
  apply GeneralLinearGroup.ext;
  intro i j;
  fin_cases i <;> fin_cases j <;>
    simp [n, GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private theorem n_zero : n (0 : F) = 1 := by
  apply GeneralLinearGroup.ext; intro i j;
  fin_cases i <;> fin_cases j <;> rfl

private noncomputable def pt (g : G F) : A F :=
  MonoidAlgebra.single g 1

private theorem pt_mul (g h : G F) : pt (g * h) = pt g * pt h := by
  simp [pt, MonoidAlgebra.single_mul_single]

variable [Fintype F]

private noncomputable def avg (ψ : AddChar F ℂ) : A F :=
  (Fintype.card F : ℂ)⁻¹ • ∑ s : F, ψ (-s) • pt (n s)

private noncomputable def cut (ψ : AddChar F ℂ) (g : G F) :=
  avg ψ * pt g * avg ψ

private theorem translate (ψ : AddChar F ℂ) (t : F) :
    avg ψ * pt (n t) = ψ t • avg ψ ∧ pt (n t) * avg ψ = ψ t • avg ψ := by
  classical
  have h : (∑ s : F, ψ (-s) • pt (n (s + t))) = ψ t • ∑ s : F, ψ (-s) • pt (n s) := by
    rw [Finset.smul_sum]
    calc
      _ = ∑ s : F, ψ t • (ψ (-(s + t)) • pt (n (s + t))) := by
        apply Finset.sum_congr rfl; intro s _
        rw [smul_smul, ← ψ.map_add_eq_mul]; congr 2; abel
      _ = _ := Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _ ↦ rfl)
  constructor
  · unfold avg; rw [smul_mul_assoc, Finset.sum_mul]
    simp_rw [smul_mul_assoc, ← pt_mul, ← n_add]; rw [h, smul_comm]
  · unfold avg; rw [mul_smul_comm, Finset.mul_sum]
    simp_rw [mul_smul_comm, ← pt_mul, ← n_add, add_comm t]; rw [h, smul_comm]

private theorem idem (ψ : AddChar F ℂ) : avg ψ * avg ψ = avg ψ := by
  classical
  conv_lhs => rhs; unfold avg
  rw [mul_smul_comm, Finset.mul_sum]
  simp_rw [mul_smul_comm, (translate ψ _).1, smul_smul, ← ψ.map_add_eq_mul, neg_add_cancel,
    ψ.map_zero_eq_one, one_smul]
  simp [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Fintype.card_ne_zero]

private theorem cut_shift (ψ : AddChar F ℂ) (s t : F) (g : G F) :
    cut ψ (n s * g * n t) = ψ (s + t) • cut ψ g := by
  simp only [cut, pt_mul, ψ.map_add_eq_mul]
  rw [← mul_assoc (avg ψ) (pt (n s) * pt g), ← mul_assoc (avg ψ) (pt (n s)),
    (translate ψ s).1, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, mul_assoc _ (pt (n t)),
    (translate ψ t).2, mul_smul_comm, smul_smul]

omit [Fintype F] in
private theorem diag_conj (c d : Fˣ) (x : F) :
    diag c d * n x = n ((c : F) / (d : F) * x) * diag c d := by
  apply GeneralLinearGroup.ext;
  intro i j;
  fin_cases i <;> fin_cases j <;>
      simp [diag, n, GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two] ;
    field_simp

private theorem cut_diag_zero (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (c d : Fˣ) (hcd : c ≠ d) :
    cut ψ (diag c d) = 0 := by
  obtain ⟨v, hv⟩ := not_forall.mp (mt ψ.eq_one_iff.mpr hψ)
  have h : (c : F) / (d : F) - 1 ≠ 0 := by
    intro h; apply hcd; apply Units.ext;
    apply (div_eq_one_iff_eq (Units.ne_zero d)).mp; linear_combination h
  let t := v / ((c : F) / (d : F) - 1)
  have te : (c : F) / (d : F) * t = v + t := by
    have eq : ((c : F) / (d : F) - 1) * t = v := by dsimp [t]; exact mul_div_cancel₀ _ h
    linear_combination eq
  have e : ψ t • cut ψ (diag c d) = ψ (v + t) • cut ψ (diag c d) := by
    calc
      _ = cut ψ (diag c d * n t) := by simpa [n_zero] using (cut_shift ψ 0 t (diag c d)).symm
      _ = _ := by rw [diag_conj, te]; simpa [n_zero] using cut_shift ψ (v + t) 0 (diag c d)
  have hv' : ψ t ≠ ψ (v + t) := by
    rw [ψ.map_add_eq_mul]; intro eq; apply hv;
    exact mul_right_cancel₀ (ψ.val_isUnit t).ne_zero (eq.symm.trans (one_mul _).symm)
  exact
    (smul_eq_zero.mp
          (by rw [sub_smul, e, sub_self] :
            (ψ t - ψ (v + t)) • cut ψ (diag c d) = 0)).resolve_left
      (sub_ne_zero.mpr hv')

omit [Fintype F] in
private theorem b_product (c d h j : Fˣ) (u : Fˣ) :
    b c d * n (u : F) * b h j =
      n ((d : F) / c / u) * b (c * h * u) (-d * j / u) * n ((j : F) / h / u) :=
  by
  apply GeneralLinearGroup.ext; intro i k;
  fin_cases i <;> fin_cases k <;>
        simp [b, n, GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp ;
    ring

omit [Fintype F] in
private theorem b_zero (c d h j : Fˣ) : b c d * b h j = diag (d * h) (c * j) := by
  apply GeneralLinearGroup.ext; intro i k;
  fin_cases i <;> fin_cases k <;>
    simp [b, diag, GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two]

private theorem cut_mul (ψ : AddChar F ℂ) (g k : G F) :
    (Fintype.card F : ℂ) • (cut ψ g * cut ψ k) = ∑ u : F, ψ (-u) • cut ψ (g * n u * k) := by
  have Q : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have assoc' : cut ψ g * cut ψ k = avg ψ * pt g * avg ψ * pt k * avg ψ := by
    dsimp [cut];
    rw [← mul_assoc, ← mul_assoc, mul_assoc (avg ψ * pt g) (avg ψ), idem]
  rw [assoc']; conv_lhs => arg 2; arg 1; arg 1; arg 2; unfold avg
  rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_smul, mul_inv_cancel₀ Q, one_smul,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro u _
  simp [cut, pt_mul, mul_assoc]

private abbrev Ix (F : Type*) [Field F] :=
  Fˣ ⊕ (Fˣ × Fˣ)

private noncomputable def rep : Ix F → G F
  | .inl a => diag a a
  | .inr (c, d) => b c d

omit [Fintype F] in
private theorem rep_diag (s t : F) (c d : Fˣ) :
    (n s * diag c d * n t).val = !![(c : F), (c : F) * t + s * d; 0, (d : F)] := by
  ext i j;
  fin_cases i <;> fin_cases j <;>
    simp [n, diag, GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two]

omit [Fintype F] in
private theorem rep_b (s t : F) (c d : Fˣ) :
    (n s * b c d * n t).val = !![s * c, (d : F) + s * c * t; (c : F), (c : F) * t] := by
  ext i j;
  fin_cases i <;> fin_cases j <;>
    simp [n, b, GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two,
      add_comm]

omit [Fintype F] in
private theorem cells (g : G F) :
    (∃ (s t : F) (i : Ix F), g = n s * rep i * n t) ∨
      ∃ (s : F) (a d : Fˣ), a ≠ d ∧ g = n s * diag a d * n 0 := by
  have h := (GeneralLinearGroup.det g).ne_zero
  change g.val.det ≠ 0 at h
  rw [Matrix.det_fin_two] at h
  let a := g.val 0 0; let b' := g.val 0 1; let c := g.val 1 0; let d := g.val 1 1
  change a * d - b' * c ≠ 0 at h
  by_cases hc : c = 0
  · rw [hc, mul_zero, sub_zero] at h
    let u := Units.mk0 a (left_ne_zero_of_mul h)
    let v := Units.mk0 d (right_ne_zero_of_mul h)
    have eq : g = n (b' / d) * diag u v * n 0 := by
      apply Units.ext; rw [rep_diag]; ext i j; fin_cases i <;> fin_cases j
      · rfl
      · change b' = a * 0 + b' / d * d; simp [right_ne_zero_of_mul h]
      · exact hc
      · rfl
    by_cases e : u = v
    · exact Or.inl ⟨_, _, .inl u, by simpa only [rep, ← e] using eq⟩
    · exact Or.inr ⟨_, u, v, e, eq⟩
  · let u := Units.mk0 c hc
    have hv : b' - a * d / c ≠ 0 := by
      intro hv; apply h; field_simp at hv;
      linear_combination -hv
    let v := Units.mk0 (b' - a * d / c) hv
    left; refine ⟨a / c, d / c, .inr (u, v), ?_⟩
    apply Units.ext; change g.val = (n _ * b u v * n _).val; rw [rep_b]
    ext i j; fin_cases i <;> fin_cases j
    · change a = a / c * c; field_simp
    · change b' = b' - a * d / c + (a / c) * c * (d / c); field_simp; ring
    · rfl
    · change d = c * (d / c); field_simp

omit [Fintype F] in
private theorem shift_eq (i j : Ix F) (s t : F) :
    n s * rep i * n t = rep j ↔
      i = j ∧
        (match i with
        | .inl _ => s + t = 0
        | .inr _ => s = 0 ∧ t = 0) := by
  cases i with
  | inl a =>
    cases j with
    | inl v =>
      rw [Units.ext_iff]; simp only [rep, rep_diag, Sum.inl.injEq]
      change !![(a : F), (a : F) * t + s * a; 0, (a : F)] = !![(v : F), 0; 0, (v : F)] ↔ _
      constructor
      · intro eq; have A := congrArg (fun m : Matrix (Fin 2) (Fin 2) F ↦ m 0 0) eq
        have B := congrArg (fun m : Matrix (Fin 2) (Fin 2) F ↦ m 0 1) eq
        change (a : F) * t + s * a = 0 at B; rw [mul_comm s, ← mul_add] at B
        exact ⟨Units.ext A, by rw [add_comm]; exact (mul_eq_zero.mp B).resolve_left a.ne_zero⟩
      · rintro ⟨rfl, h⟩;
        have hh : (a : F) * t + s * a = 0 := by linear_combination (a : F) * h
        rw [hh]
    | inr v =>
      rcases v with ⟨c, d⟩
      constructor
      · intro eq; exfalso
        have h := congrArg (fun x : G F ↦ x.val 1 0) eq
        dsimp only [rep] at h; change (n s * diag a a * n t).val 1 0 = _ at h
        rw [rep_diag] at h; exact c.ne_zero h.symm
      · rintro ⟨h, _⟩; cases h
  | inr v =>
    rcases v with ⟨c, d⟩
    cases j with
    | inl a =>
      constructor
      · intro eq; exfalso
        have h := congrArg (fun x : G F ↦ x.val 1 0) eq
        dsimp only [rep] at h; change (n s * b c d * n t).val 1 0 = _ at h
        rw [rep_b] at h; exact c.ne_zero h
      · rintro ⟨h, _⟩; cases h
    | inr w =>
      rcases w with ⟨h, j⟩; rw [Units.ext_iff];
      simp only [rep, rep_b, Sum.inr.injEq, Prod.mk.injEq]
      constructor
      · intro eq
        have get (i k : Fin 2) := congrArg (fun x : Matrix (Fin 2) (Fin 2) F ↦ x i k) eq
        have A : s * (c : F) = 0 := get 0 0
        have D : (c : F) * t = 0 := get 1 1
        obtain rfl := (mul_eq_zero.mp A).resolve_right c.ne_zero
        obtain rfl := (mul_eq_zero.mp D).resolve_left c.ne_zero
        have B := get 0 1
        change (d : F) + 0 * c * 0 = (j : F) at B
        exact ⟨⟨Units.ext (get 1 0), Units.ext (by simpa using B)⟩, rfl, rfl⟩
      · rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩; simp [b, GeneralLinearGroup.mkOfDetNeZero]

private theorem cut_expand (ψ : AddChar F ℂ) (g : G F) :
    cut ψ g =
      (Fintype.card F : ℂ)⁻¹ •
        (Fintype.card F : ℂ)⁻¹ • ∑ s : F, ∑ t : F, ψ (-(s + t)) • pt (n s * g * n t) := by
  unfold cut
  conv_lhs => arg 1; arg 1; unfold avg
  rw [smul_mul_assoc, smul_mul_assoc, Finset.sum_mul, Finset.sum_mul]
  congr 1
  rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro s _
  unfold avg; rw [mul_smul_comm, Finset.mul_sum]; congr 1
  apply Finset.sum_congr rfl; intro t _
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul, ← pt_mul, ← ψ.map_add_eq_mul]
  rw [neg_add_rev]

open Classical in
private theorem dual (ψ : AddChar F ℂ) (i j : Ix F) :
    (cut ψ (rep i)).coeff (rep j) =
      if i = j then
        (match i with
        | .inl _ => (Fintype.card F : ℂ)⁻¹
        | .inr _ => (Fintype.card F : ℂ)⁻¹ ^ 2)
      else 0 := by
  classical
  rw [cut_expand];
  simp only [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, MonoidAlgebra.coeff_sum,
    Finset.sum_apply, Finsupp.coe_finsetSum, pt, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, shift_eq]
  by_cases e : i = j
  · subst j;
    cases i with
    | inl
      a =>
      have h (s t : F) : s + t = 0 ↔ t = -s := by
        constructor <;> intro h <;> linear_combination h
      simp [h, Finset.sum_ite_eq', mul_ite, AddChar.map_zero_eq_one, Fintype.card_ne_zero]
    | inr a => simp [mul_ite, pow_two, ite_and]
  · simp [e]

private theorem spans (ψ : AddChar F ℂ) (hp : ψ ≠ 1) (g : G F) :
    cut ψ g ∈ Submodule.span ℂ (Set.range fun i : Ix F ↦ cut ψ (rep i)) := by
  rcases cells g with ⟨s, t, i, rfl⟩ | ⟨s, a, d, had, rfl⟩
  · rw [cut_shift]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · rw [cut_shift, cut_diag_zero ψ hp _ _ had, smul_zero]; exact Submodule.zero_mem _

private theorem lin (ψ : AddChar F ℂ) : LinearIndependent ℂ (fun i : Ix F ↦ cut ψ (rep i)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr; intro f h j
  have v := congrArg (fun x : A F ↦ x.coeff (rep j)) h
  simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_smul_apply,
    smul_eq_mul, dual, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at v
  cases j <;> simpa [Fintype.card_ne_zero] using v

private theorem span_corner (ψ : AddChar F ℂ) (hp : ψ ≠ 1) (x : A F) :
    x ∈ Submodule.span ℂ (Set.range fun i : Ix F ↦ cut ψ (rep i)) ↔ avg ψ * x * avg ψ = x := by
  constructor
  · intro hx;
    induction hx using Submodule.span_induction with
    | mem _ hi =>
      rcases hi with ⟨i, rfl⟩
      simp [cut, mul_assoc, ← mul_assoc (avg ψ) (avg ψ), idem]
    | zero => simp
    | add x y _ _ hx hy => simp [mul_add, add_mul, hx, hy]
    | smul a x _ h => simp [h]
  · intro hx; rw [← hx]; clear hx;
    induction x using MonoidAlgebra.induction_on with
    | of g => exact spans ψ hp g
    | add x y hx hy => simpa only [mul_add, add_mul] using Submodule.add_mem _ hx hy
    | smul a x h => simpa only [mul_smul_comm, smul_mul_assoc] using Submodule.smul_mem _ a h

open Classical in
private theorem prodOpen (ψ : AddChar F ℂ) (hp : ψ ≠ 1) (c d h j : Fˣ) :
    (Fintype.card F : ℂ) • (cut ψ (b c d) * cut ψ (b h j)) =
      (if d * h = c * j then cut ψ (diag (d * h) (d * h)) else 0) +
        ∑ u : Fˣ,
          ψ (((d : F) / c + (j : F) / h) / u - u) • cut ψ (b (c * h * u) (-d * j / u)) := by
  classical
  rw [cut_mul, Fintype.sum_eq_add_sum_subtype_ne _ 0, neg_zero, ψ.map_zero_eq_one, one_smul,
    n_zero, mul_one, b_zero]
  congr 1
  · split_ifs with e
    · rw [e]
    · exact cut_diag_zero ψ hp _ _ e
  · apply Fintype.sum_equiv unitsEquivNeZero.symm; intro u
    let w := unitsEquivNeZero.symm u
    change ψ (-(w : F)) • cut ψ (b c d * n (w : F) * b h j) = _
    rw [b_product, cut_shift, smul_smul, ← ψ.map_add_eq_mul]
    congr 2; change -(w : F) + (_ + _) = (_ + _) / (w : F) - (w : F); ring

private theorem central_mul (ψ : AddChar F ℂ) (a : Fˣ) (g : G F) :
    cut ψ (diag a a) * cut ψ g = cut ψ (diag a a * g) ∧
      cut ψ g * cut ψ (diag a a) = cut ψ (g * diag a a) := by
  have hz : Commute (pt (diag a a)) (avg ψ) := by
    change pt _ * _ = _ * pt _
    unfold avg; rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    congr 1; apply Finset.sum_congr rfl; intro t _
    rw [mul_smul_comm, smul_mul_assoc, ← pt_mul, ← pt_mul, diag_conj]; simp
  constructor <;> simp only [cut, pt_mul]
  · calc
      _ = avg ψ * ((pt (diag a a) * avg ψ) * avg ψ) * pt g * avg ψ := by simp [mul_assoc]
      _ = _ := by
        rw [hz.eq, mul_assoc (avg ψ) (pt _), hz.eq, ← mul_assoc, ← mul_assoc, idem, idem];
        simp [mul_assoc]
  · calc
      _ = avg ψ * pt g * (avg ψ * avg ψ) * (pt (diag a a) * avg ψ) := by simp [mul_assoc]
      _ = _ := by
        rw [idem, hz.eq, mul_assoc (avg ψ * pt g), ← mul_assoc (avg ψ) (avg ψ), idem, ← hz.eq]
        simp [mul_assoc]

omit [Fintype F] in
private theorem zz (a d : Fˣ) : diag a a * diag d d = diag (a * d) (a * d) := by
  apply GeneralLinearGroup.ext; intro i j;
  fin_cases i <;> fin_cases j <;>
    simp [diag, GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two]

omit [Fintype F] in
private theorem zb (a c d : Fˣ) :
    diag a a * b c d = b (a * c) (a * d) ∧ b c d * diag a a = b (a * c) (a * d) := by
  constructor <;> apply GeneralLinearGroup.ext <;> intro i j <;> fin_cases i <;>
      fin_cases j <;>
    simp [diag, b, GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two,
      mul_comm]

open Classical in
/-- **Multiplication in the finite Whittaker algebra**

For any nontrivial additive character of a finite field, average its inverse character over the
upper unipotent subgroup in the complex group algebra of the invertible two by two matrices.
Let $q$ be the field size, $n(t)=\begin{pmatrix}1&t\\0&1\end{pmatrix}$,
$e=q^{-1}\sum_t\psi(-t)\,n(t)$, $Z_a=e\,(aI)\,e$ and
$B_{c,d}=e\begin{pmatrix}0&d\\c&0\end{pmatrix}e$ for nonzero $a,c,d$. Then $e^2=e$, and the $Z_a$
and $B_{c,d}$ form a basis of $e\,\mathbb C[G]\,e$. Moreover $Z_aZ_d=Z_{ad}$ and
$Z_aB_{c,d}=B_{c,d}Z_a=B_{ac,ad}$, and $q\,B_{c,d}B_{h,j}=\mathbf 1[dh=cj]\,Z_{dh}
+\sum_{u\ne0}\psi\bigl((d/c+j/h)/u-u\bigr)B_{chu,\,-dj/u}$.

Source: Paul Garrett, [Representations of GL(2) and SL(2) over finite fields](https://www-users.cse.umn.edu/~garrett/m/v/toy_GL2.pdf#page=16),
Theorem 4.0.3 and its proof, pp. 16–18, for the supporting double cosets. The multiplication
coefficients for the normalized basis are derived here. -/
public theorem open_cell_products_in_the_finite_whittaker_algebra (F : Type*) [Field F]
    [Fintype F] (ψ : AddChar F ℂ) (hp : ψ ≠ 1) :
    let G := Matrix.GeneralLinearGroup (Fin 2) F
    let A := MonoidAlgebra ℂ G
    ∃ (n : F → G) (z : Fˣ → G) (b : Fˣ → Fˣ → G),
      (∀ t, (n t).val = !![1, t; 0, 1]) ∧
        (∀ a, (z a).val = !![(a : F), 0; 0, (a : F)]) ∧
          (∀ c d, (b c d).val = !![0, (d : F); (c : F), 0]) ∧
            let pt (g : G) : A := MonoidAlgebra.single g 1
            let e := (Fintype.card F : ℂ)⁻¹ • ∑ t : F, ψ (-t) • pt (n t)
            let Z (a : Fˣ) := e * pt (z a) * e
            let B (c d : Fˣ) := e * pt (b c d) * e
            let V := Sum.elim Z (fun x : Fˣ × Fˣ ↦ B x.1 x.2)
            e * e = e ∧
              LinearIndependent ℂ V ∧
                Fintype.card (Fˣ ⊕ (Fˣ × Fˣ)) = Fintype.card F * (Fintype.card F - 1) ∧
                  (∀ x : A, x ∈ Submodule.span ℂ (Set.range V) ↔ e * x * e = x) ∧
                    (∀ a c d : Fˣ,
                        Z a * Z d = Z (a * d) ∧
                          Z a * B c d = B (a * c) (a * d) ∧ B c d * Z a = B (a * c) (a * d)) ∧
                      ∀ c d h j : Fˣ,
                        (Fintype.card F : ℂ) • (B c d * B h j) =
                          (if d * h = c * j then Z (d * h) else 0) +
                            ∑ u : Fˣ,
                              ψ (((d : F) / c + (j : F) / h) / u - u) •
                                B (c * h * u) (-d * j / u) := by
  dsimp only
  refine
    ⟨n, fun a ↦ diag a a, b, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, idem ψ, ?_, ?_, ?_, ?_,
      prodOpen ψ hp⟩
  · convert lin ψ using 1
    funext i; cases i <;> rfl
  · classical
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_units]
    have h := Fintype.card_pos (α := F); rcases e : Fintype.card F with _ | k
    · omega
    · simp; ring
  · intro x; convert span_corner ψ hp x using 2
    · congr 2; funext i; cases i <;> rfl
    · rfl
  · intro a c d
    exact
      ⟨(central_mul ψ a _).1.trans (congrArg (cut ψ) (zz a d)),
        (central_mul ψ a _).1.trans (congrArg (cut ψ) (zb a c d).1),
        (central_mul ψ a _).2.trans (congrArg (cut ψ) (zb a c d).2)⟩

end MetaMathlibExt

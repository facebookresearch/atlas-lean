/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.EigenformWith
public import Mathlib.NumberTheory.ModularForms.NormTrace
public import Mathlib.NumberTheory.ModularForms.Petersson
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure

/-!
# Primitive forms of type `(k, ε)` on `Γ₀(N)`

Let `N ≥ 1`, `k` an integer and `ε` a Dirichlet character mod `N`. This file defines, for cusp forms
of weight `k` on `Γ₁(N)`:

* `CuspForm.typeSubmodule N k ε`: the space `S_k(N, ε)` of cusp forms of type `(k, ε)` on `Γ₀(N)`;
* `CuspForm.levelRaise`: the cusp form `z ↦ d^(k-1) g(dz)` on `Γ₁(N)` of a cusp form `g` on `Γ₁(M)`,
  for `M d ∣ N`;
* `CuspForm.oldSubmodule N k ε`: the old forms of `S_k(N, ε)`, spanned by the `g(dz)` for the proper
  divisors `M` of `N` mod which `ε` is defined, `g ∈ S_k(M, ε_M)` and `d ∣ N / M`;
* `CuspForm.petersson`: the Petersson inner product, through Mathlib's `UpperHalfPlane.petersson`,
the
  standard fundamental domain `ModularGroup.fd` and the right cosets of `Γ₁(N)` in `SL₂(ℤ)`;
* `CuspForm.IsNewform ε f`: `f ∈ S_k(N, ε)` is orthogonal to the old forms;
* `CuspForm.IsNormalizedNewform ε f`: `f` is a primitive form (normalized newform) of type `(k, ε)`,
  a nonzero new form that is an eigenvector of the Hecke operators `T_p`, `p ∤ N`, with `a₁ = 1`.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530: §1.5 (forms of type `(k, ε)`), formula (1.6.1) (`T_p`), §1.7 (primitive forms).
-/

@[expose] public section

set_option autoImplicit false

open CongruenceSubgroup ModularFormClass UpperHalfPlane Matrix.SpecialLinearGroup
open scoped MatrixGroups Pointwise

namespace CuspForm

variable {N : ℕ} {k : ℤ}

/-- **The cusp forms of type $(k, \varepsilon)$ on $\Gamma_0(N)$**, $S_k(N, \varepsilon)$, as a
$\mathbb{C}$-subspace of the cusp forms of weight $k$ on $\Gamma_1(N)$: the $f$ with
`CuspForm.HasNebentypus ε f`, that is,
$f((az + b)/(cz + d)) = \varepsilon(d) (cz + d)^k f(z)$ for $\begin{pmatrix} a & b \\ c & d
\end{pmatrix} \in \Gamma_0(N)$.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
(1974), 507–530, §1.5. -/
def typeSubmodule (N : ℕ) (k : ℤ) (ε : DirichletCharacter ℂ N) :
    Submodule ℂ (CuspForm (Gamma1 N) k) where
  carrier := {f | HasNebentypus ε f}
  add_mem' {f g} hf hg γ hγ τ := by
    change f (γ • τ) + g (γ • τ) = _ * (_ * (f τ + g τ))
    rw [hf γ hγ τ, hg γ hγ τ]
    ring
  zero_mem' γ _ τ := by simp
  smul_mem' c f hf γ hγ τ := by
    change c * f (γ • τ) = _ * (_ * (c * f τ))
    rw [hf γ hγ τ]
    ring

/-- The matrix $\begin{pmatrix} d & 0 \\ 0 & 1 \end{pmatrix} \in \mathrm{GL}_2(\mathbb{R})$ for an
integer
$d > 0$, which acts on the upper half-plane by $z \mapsto dz$. -/
noncomputable def diagNat (d : ℕ) (hd : 0 < d) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(d : ℝ), 0; 0, 1]
    (by
      simp only [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero, ne_eq, Nat.cast_eq_zero]
      exact hd.ne')

/-- For $d > 0$ and $Md \mid N$, $\Gamma_1(N) \subseteq \delta^{-1} \Gamma_1(M) \delta$ with
$\delta = \begin{pmatrix} d & 0 \\ 0 & 1 \end{pmatrix}$: conjugating
$\begin{pmatrix} a & b \\ c & e \end{pmatrix} \in \Gamma_1(N)$ by $\delta$ gives
$\begin{pmatrix} a & db \\ c/d & e \end{pmatrix} \in \Gamma_1(M)$. -/
theorem gamma1_le_conj {M d : ℕ} (hd : 0 < d) (hMd : M * d ∣ N) :
    (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct (diagNat d hd)⁻¹ • (Gamma1 M : Subgroup (GL (Fin 2) ℝ)) := by
  intro x hx
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.1 hx
  rw [Gamma1_mem] at hγ
  obtain ⟨h00, h11, h10⟩ := hγ
  have hdN : (d : ℤ) ∣ (γ 1 0 : ℤ) := by
    have : ((N : ℕ) : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h10
    exact (Int.natCast_dvd_natCast.2 (Dvd.dvd.trans (Dvd.intro_left M rfl) hMd)).trans this
  obtain ⟨c', hc'⟩ := hdN
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  let γ' : SL(2, ℤ) := ⟨!![γ 0 0, d * γ 0 1; c', γ 1 1], by
    have hdet := γ.2
    rw [Matrix.det_fin_two] at hdet
    rw [Matrix.det_fin_two_of]
    rw [hc'] at hdet
    linear_combination hdet⟩
  have hNM : (M : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.2 ((Dvd.intro d rfl).trans hMd)
  have key : ∀ a : ℤ, (a : ZMod N) = 1 → (a : ZMod M) = 1 := fun a ha => by
    have h1 : ((a : ℤ) : ZMod N) = ((1 : ℤ) : ZMod N) := by simpa using ha
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
    have h2 : ((a : ℤ) : ZMod M) = ((1 : ℤ) : ZMod M) := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]; exact hNM.trans h1
    simpa using h2
  refine Subgroup.mem_map.2 ⟨γ', ?_, ?_⟩
  · rw [Gamma1_mem]
    refine ⟨key _ h00, key _ h11, ?_⟩
    change ((c' : ℤ) : ZMod M) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h1 : ((N : ℕ) : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h10
    rw [hc'] at h1
    have h2 : (M : ℤ) * d ∣ d * c' :=
      (Int.natCast_dvd_natCast.2 hMd |>.trans (by exact_mod_cast h1))
    rw [mul_comm (M : ℤ)] at h2
    exact (Int.dvd_of_mul_dvd_mul_left hd' h2)
  · rw [← ConjAct.toConjAct_inv, inv_inv, ConjAct.toConjAct_smul, eq_mul_inv_iff_mul_eq]
    ext i j
    simp only [Units.val_mul, diagNat, Matrix.GeneralLinearGroup.val_mkOfDetNeZero,
      Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe]
    have e00 : (γ' : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = γ 0 0 := rfl
    have e01 : (γ' : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = d * γ 0 1 := rfl
    have e10 : (γ' : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = c' := rfl
    have e11 : (γ' : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = γ 1 1 := rfl
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, e00, e01, e10, e11, hc'] <;> ring

/-- Membership in $S_k(N, \varepsilon)$ is `CuspForm.HasNebentypus ε f`. -/
theorem mem_typeSubmodule {ε : DirichletCharacter ℂ N} {f : CuspForm (Gamma1 N) k} :
    f ∈ typeSubmodule N k ε ↔ HasNebentypus ε f :=
  Iff.rfl

/-- The determinant of $\begin{pmatrix} d & 0 \\ 0 & 1 \end{pmatrix}$ is $d > 0$. -/
theorem det_diagNat_pos {d : ℕ} (hd : 0 < d) :
    (0 : ℝ) < (Matrix.GeneralLinearGroup.det (diagNat d hd) : ℝ) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, diagNat,
    Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.det_fin_two_of]
  simp only [mul_one, mul_zero, sub_zero]
  exact_mod_cast hd

/-- $\begin{pmatrix} d & 0 \\ 0 & 1 \end{pmatrix}$ acts on the upper half-plane by $z \mapsto dz$.
-/
theorem coe_diagNat_smul {d : ℕ} (hd : 0 < d) (τ : ℍ) :
    ((diagNat d hd • τ : ℍ) : ℂ) = d * τ := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (det_diagNat_pos hd)]
  simp [diagNat, UpperHalfPlane.num, UpperHalfPlane.denom]

/-- **Raising the level by $z \mapsto dz$.** For $d > 0$ and $Md \mid N$, a cusp form $g$ of weight
$k$ on $\Gamma_1(M)$ gives the cusp form $g \mid_k \begin{pmatrix} d & 0 \\ 0 & 1 \end{pmatrix}$ of
weight $k$
on $\Gamma_1(N)$, which is $z \mapsto d^{k-1} g(dz)$ (`CuspForm.levelRaise_apply`); it is Mathlib's
`CuspForm.translate`, restricted to $\Gamma_1(N)$ by `CuspForm.gamma1_le_conj`. -/
noncomputable def levelRaise {M d : ℕ} (hd : 0 < d) (hMd : M * d ∣ N)
    (g : CuspForm (Gamma1 M) k) : CuspForm (Gamma1 N) k :=
  (CuspForm.translate g (diagNat d hd)).restrict (gamma1_le_conj hd hMd)

/-- `levelRaise hd hMd g` is $z \mapsto d^{k-1} g(dz)$. -/
theorem levelRaise_apply {M d : ℕ} (hd : 0 < d) (hMd : M * d ∣ N)
    (g : CuspForm (Gamma1 M) k) (τ : ℍ) :
    levelRaise hd hMd g τ = (d : ℂ) ^ (k - 1) * g (diagNat d hd • τ) := by
  rw [levelRaise, CuspForm.coe_restrict, CuspForm.coe_translate, ModularForm.slash_def]
  have hdet := det_diagNat_pos hd
  simp only [UpperHalfPlane.σ, hdet, ↓reduceIte]
  simp [diagNat, Matrix.det_fin_two_of, UpperHalfPlane.denom]
  ring

/-- **The old forms of $S_k(N, \varepsilon)$.** The subspace spanned by the forms $z \mapsto g(dz)$,
up to the factor $d^{k-1}$ (`CuspForm.levelRaise`), for every $M \neq N$ dividing $N$ such that
$\varepsilon$ is defined mod $M$, $\varepsilon = $ `DirichletCharacter.changeLevel hM εM` for a
Dirichlet
character $\varepsilon_M$ mod $M$, every $g \in S_k(M, \varepsilon_M)$, and every $d > 0$ dividing
$N/M$
(that is, $Md \mid N$). -/
def oldSubmodule (N : ℕ) (k : ℤ) (ε : DirichletCharacter ℂ N) :
    Submodule ℂ (CuspForm (Gamma1 N) k) :=
  Submodule.span ℂ {h | ∃ (M d : ℕ) (hd : 0 < d) (hMd : M * d ∣ N), M ≠ N ∧
    ∃ (hM : M ∣ N) (εM : DirichletCharacter ℂ M), ε = DirichletCharacter.changeLevel hM εM ∧
      ∃ g ∈ typeSubmodule M k εM, h = levelRaise hd hMd g}

/-- **The Petersson inner product on cusp forms on $\Gamma_1(N)$.** For cusp forms $f$, $g$ of
weight $k$ on $\Gamma_1(N)$,
$$\langle f, g \rangle = \sum_{r \in \Gamma_1(N) \backslash \mathrm{SL}_2(\mathbb{Z})}
\int_{\mathcal{D}}
(f \mid_k r)(z)\, \overline{(g \mid_k r)(z)}\, y^k \, \frac{dx\, dy}{y^2},$$
with $\mathcal{D}$ the standard fundamental domain `ModularGroup.fd` of
$\mathrm{SL}_2(\mathbb{Z})$, $z = x + iy$, the
hyperbolic measure of Mathlib's `MeasureSpace ℍ`, and a representative $r$ of each right coset. The
integrand is `UpperHalfPlane.petersson k (g ∣[k] r) (f ∣[k] r)`, equal to
$f(rz) \overline{g(rz)} \operatorname{Im}(rz)^k$, so this is the integral of $f \bar g y^k$ over
the union of the
translates $r \mathcal{D}$, which cover a fundamental domain for $\Gamma_1(N)$. -/
noncomputable def petersson (f g : CuspForm (Gamma1 N) k) : ℂ :=
  ∑ᶠ r : Quotient (QuotientGroup.rightRel (Gamma1 N)),
    ∫ τ in ModularGroup.fd, UpperHalfPlane.petersson k (SlashAction.map k (mapGL ℝ r.out) ⇑g)
      (SlashAction.map k (mapGL ℝ r.out) ⇑f) τ

/-- **New forms of type $(k, \varepsilon)$.** $f$ lies in $S_k(N, \varepsilon)^{\mathrm{new}}$: it
lies in
$S_k(N, \varepsilon)$ and is orthogonal, $\langle f, h \rangle = 0$, to every old form $h$
(`CuspForm.oldSubmodule`) for the Petersson inner product `CuspForm.petersson`. -/
def IsNewform (ε : DirichletCharacter ℂ N) (f : CuspForm (Gamma1 N) k) : Prop :=
  f ∈ typeSubmodule N k ε ∧ ∀ h ∈ oldSubmodule N k ε, petersson f h = 0

/-- **Primitive forms of type $(k, \varepsilon)$ on $\Gamma_0(N)$.** A primitive form (normalized
newform) is a nonzero new form $f = \sum_{n \ge 1} a_n q^n$ of type $(k, \varepsilon)$
(`CuspForm.IsNewform`) that is an eigenvector of all the Hecke operators $T_p$, $p \nmid N$, given
on
$q$-expansions by Deligne and Serre's formula (1.6.1),
$$a_{pn} + \varepsilon(p)\, p^{k-1} a_{n/p} = \lambda_p\, a_n \qquad (n \ge 0,\ a_{n/p} = 0 \text{
if } p \nmid n),$$
and normalized by $a_1 = 1$. Here $a_n$ is `ModularFormClass.qCoeff f n`.

`CuspForm.IsPrimitiveForm` states a different condition: a normalized eigenform for all the $T_p$
and $U_\ell$ whose system of eigenvalues does not occur at a proper divisor of the level. This
predicate states the definition by new forms and the Petersson inner product instead. The two
notions agree by Atkin–Lehner–Li theory; that equivalence is not proved here.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
(1974), 507–530, §1.7 ("On renvoie à [2] (dans le cas ε = 1) et à [6], [12], [13] (dans le
cas général) pour la définition des formes paraboliques primitives (« newforms ») de type (k, ε)
sur Γ₀(N). Si f = Σ aₙ qⁿ est une telle forme, on a a₁ = 1"); formula (1.6.1) for $T_p$. -/
def IsNormalizedNewform (ε : DirichletCharacter ℂ N) (f : CuspForm (Gamma1 N) k) : Prop :=
  IsNewform ε f ∧ f ≠ 0 ∧
    (∃ a : ℕ → ℂ, ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ n : ℕ,
      qCoeff f (p * n) + ε (p : ZMod N) * (p : ℂ) ^ (k - 1) *
          (if p ∣ n then qCoeff f (n / p) else 0) =
        a p * qCoeff f n) ∧
    qCoeff f 1 = 1

/-- For a primitive form the eigenvalue of $T_p$, $p \nmid N$, is $a_p$:
$a_{pn} + \varepsilon(p) p^{k-1} a_{n/p} = a_p a_n$, the case $n = 1$ of the eigenvector condition
giving
$\lambda_p = a_p$. -/
theorem IsNormalizedNewform.hecke_recurrence {ε : DirichletCharacter ℂ N}
    {f : CuspForm (Gamma1 N) k} (hf : IsNormalizedNewform ε f) {p : ℕ} (hp : p.Prime)
    (hpN : ¬ p ∣ N) (n : ℕ) :
    qCoeff f (p * n) + ε (p : ZMod N) * (p : ℂ) ^ (k - 1) *
        (if p ∣ n then qCoeff f (n / p) else 0) =
      qCoeff f p * qCoeff f n := by
  obtain ⟨-, -, ⟨a, ha⟩, h1⟩ := hf
  have hap : a p = qCoeff f p := by
    have := ha p hp hpN 1
    simp only [mul_one, h1, Nat.Prime.not_dvd_one hp, ↓reduceIte, mul_zero, add_zero] at this
    exact this.symm
  rw [ha p hp hpN n, hap]

end CuspForm

end

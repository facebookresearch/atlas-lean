/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.DoubleCosetDecomposition
public import Mathlib.NumberTheory.ModularForms.NormTrace

/-!
# The double coset operator `[Γ α Γ]_k` on cusp forms

For an arithmetic subgroup `Γ` of `GL₂(ℝ)`, `k : ℤ` and `α ∈ GL₂(ℚ)`:

* `CuspForm.doubleCosetMap Γ α`: `f ↦ f ∣ [Γ α Γ]_k = ∑_β f ∣[k] α β`, over representatives `β`
  of the right cosets of `Γ ∩ α⁻¹ Γ α` in `Γ`, defined as Mathlib's trace of the translate
  `f ∣[k] α`;
* `CuspForm.coe_doubleCosetMap_eq_sum`: it is `∑_{a ∈ t} f ∣[k] a` for any finite set `t` with
  `Γ α Γ` the disjoint union of the `Γ a`, so it does not depend on the representatives, and
  `CuspForm.doubleCosetMap_eq_of_eq`: it depends only on the double coset `Γ α Γ`;
* `CuspForm.doubleCosetOperator Γ α hα`: for `Γ` with all determinants `1` and `det α > 0`, the
  `ℂ`-linear map `S_k(Γ) → S_k(Γ)` it defines.

For `k = 2` and `det α > 0` the slash action agrees with Shimura's `[α]_2`, so on a group of
level `N` this recovers his double coset operator `[Γ α Γ]_2`.

## References

* G. Shimura, *On the factors of the jacobian variety of a modular function field*, J. Math. Soc.
  Japan 25 (1973), 523–544: §1, p. 525; §2, p. 527.
* J. S. Milne, *Modular Functions and Modular Forms*, version 1.31 (2017): Chapter I, §5,
  Lemma 5.30, p. 80, and p. 83.
-/

@[expose] public section

set_option autoImplicit false

open Matrix ConjAct Pointwise ModularForm

namespace CuspForm

variable {k : ℤ}

/- The conjugate `α⁻¹ Γ α` meets `Γ` in a subgroup of finite index in `Γ`, in the form
`Subgroup.IsFiniteRelIndex` that `CuspForm.trace` needs; the public statement is
`Subgroup.IsArithmetic.relIndex_inf_conj_ne_zero`. -/
private theorem isFiniteRelIndex_conj (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic]
    (α : GL (Fin 2) ℚ) :
    (toConjAct (GeneralLinearGroup.map (Rat.castHom ℝ) α)⁻¹ • Γ).IsFiniteRelIndex Γ :=
  ⟨by
    rw [← Subgroup.inf_relIndex_right, inf_comm]
    exact Subgroup.IsArithmetic.relIndex_inf_conj_ne_zero Γ α⟩

/-- **The double coset operator $[\Gamma \alpha \Gamma]_k$, as a map.** Let $\Gamma$ be an
arithmetic subgroup of $\mathrm{GL}_2(\mathbb{R})$, $k \in \mathbb{Z}$ and
$\alpha \in \mathrm{GL}_2(\mathbb{Q})$. For a cusp form $f$ of weight $k$ for $\Gamma$,
$f \mid [\Gamma \alpha \Gamma]_k$ is the cusp form of weight $k$ for $\Gamma$
$$f \mid [\Gamma \alpha \Gamma]_k = \sum_{\beta} f \mid_k \alpha \beta,$$
the sum over a set of representatives $\beta$ of the right cosets of
$\Gamma \cap \alpha^{-1} \Gamma \alpha$ in $\Gamma$, where $\mid_k$ is Mathlib's weight-$k$ slash
action, $(f \mid_k g)(\tau) = \det(g)^{k-1} (c\tau + d)^{-k} f(g\tau)$ for
$g = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ with $\det g > 0$. It is defined as Mathlib's
trace (`CuspForm.trace`) from $\alpha^{-1} \Gamma \alpha$ to $\Gamma$ of the translate
$f \mid_k \alpha$ (`CuspForm.translate`); `coe_doubleCosetMap_eq_sum` expresses it as the sum over
any decomposition of $\Gamma \alpha \Gamma$ into right cosets. For $k = 2$ and $\det \alpha > 0$ the
slash action agrees with Shimura's $[\alpha]_2$,
$(f \mid [\alpha]_2)(z) = \det(\alpha)\,(cz + d)^{-2} f(\alpha z)$, so on a group of level $N$
the map recovers Shimura's double coset operator $[\Gamma \alpha \Gamma]_2$; for other $k$ the
factor $\det(g)^{k-1}$ differs from Shimura's $\det(g)^{k/2}$, and for $\det \alpha < 0$ Mathlib's
slash involves complex conjugation. Milne's (9) for weight $2r$ carries an outer factor
$\det(\alpha)^{r-1}$; in his setting, a group of determinant one and $\det \alpha > 0$, every
representative has determinant $\det \alpha$, so that factor combines with the power $\det^{r}$
of his slash into the power $\det^{2r-1}$ of Mathlib's, and the sum here needs no extra factor.

Source: G. Shimura, *On the factors of the jacobian variety of a modular function field*, J. Math.
Soc. Japan 25 (1973), 523–544, §1, p. 525 ($[\Gamma' \alpha \Gamma]_k$) and §2, p. 527 (the
definition of $f \mid [\alpha]_k$, for $\det \alpha > 0$); J. S. Milne, *Modular Functions and
Modular Forms*, course notes, version 1.31 (2017),
<https://www.jmilne.org/math/CourseNotes/MF.pdf>, Chapter I, §5, p. 83, the action (9) of a double
coset as a sum over the right cosets it contains. -/
noncomputable def doubleCosetMap (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic]
    (α : GL (Fin 2) ℚ) (f : CuspForm Γ k) : CuspForm Γ k :=
  haveI : (toConjAct (GeneralLinearGroup.map (Rat.castHom ℝ) α)⁻¹ • Γ).IsFiniteRelIndex Γ :=
    ⟨by
      rw [← Subgroup.inf_relIndex_right, inf_comm]
      exact Subgroup.IsArithmetic.relIndex_inf_conj_ne_zero Γ α⟩
  CuspForm.trace Γ (CuspForm.translate f (GeneralLinearGroup.map (Rat.castHom ℝ) α))

/-- **The double coset operator does not depend on the representatives.** Let $\Gamma$ be an
arithmetic subgroup of $\mathrm{GL}_2(\mathbb{R})$ and $\alpha \in \mathrm{GL}_2(\mathbb{Q})$, and
let
$t$ be a finite set with $\Gamma \alpha \Gamma = \bigcup_{a \in t} \Gamma a$, the right cosets
$\Gamma a$, $a \in t$, being pairwise disjoint. Then for every cusp form $f$ of weight $k$ for
$\Gamma$,
$$f \mid [\Gamma \alpha \Gamma]_k = \sum_{a \in t} f \mid_k a.$$

Source: J. S. Milne, *Modular Functions and Modular Forms*, course notes, version 1.31 (2017),
<https://www.jmilne.org/math/CourseNotes/MF.pdf>, Chapter I, §5, Lemma 5.30 and its proof, p. 80,
and p. 83, the action (9). In Milne's setting, a group of determinant one and $\det \alpha > 0$,
every $a \in t$ has determinant $\det \alpha$, so his outer factor $\det(\alpha)^{r-1}$ for weight
$2r$ is absorbed by Mathlib's slash. -/
-- The sum over the cosets of `Γ ∩ α⁻¹ Γ α` in `Γ` that defines the trace of a translate
-- `f ∣[k] α` is `∑_{a ∈ t} f ∣[k] a` for any decomposition of `Γ α Γ` into disjoint right cosets
-- `Γ a`, `a ∈ t`. It is stated for any form `f'` whose function is `f ∣[k] α`, so that it serves
-- both `CuspForm.coe_doubleCosetMap_eq_sum` and `ModularForm.coe_doubleCosetMap_eq_sum`.
theorem _root_.ModularForm.sum_quotientFunc_translate_eq_sum (Γ : Subgroup (GL (Fin 2) ℝ))
    [Γ.IsArithmetic] (α : GL (Fin 2) ℚ) {F : Type*} [FunLike F UpperHalfPlane ℂ]
    [SlashInvariantFormClass F
      (toConjAct (GeneralLinearGroup.map (Rat.castHom ℝ) α)⁻¹ • Γ) k]
    [(toConjAct (GeneralLinearGroup.map (Rat.castHom ℝ) α)⁻¹ • Γ).IsFiniteRelIndex Γ]
    (f' : F) {f : UpperHalfPlane → ℂ}
    (hf' : ⇑f' = f ∣[k] GeneralLinearGroup.map (Rat.castHom ℝ) α)
    (hf : ∀ δ ∈ Γ, f ∣[k] δ = f) {t : Finset (GL (Fin 2) ℝ)}
    (ht : (Γ : Set (GL (Fin 2) ℝ)) * {GeneralLinearGroup.map (Rat.castHom ℝ) α} *
        (Γ : Set (GL (Fin 2) ℝ)) = ⋃ a ∈ t, (Γ : Set (GL (Fin 2) ℝ)) * {a})
    (hdisj : ∀ a ∈ t, ∀ a' ∈ t,
      (((Γ : Set (GL (Fin 2) ℝ)) * {a}) ∩ ((Γ : Set (GL (Fin 2) ℝ)) * {a'})).Nonempty → a = a') :
    haveI := Fintype.ofFinite
      (↥Γ ⧸ (toConjAct (GeneralLinearGroup.map (Rat.castHom ℝ) α)⁻¹ • Γ).subgroupOf Γ)
    ∑ q, SlashInvariantForm.quotientFunc (ℋ := Γ) f' q = ∑ a ∈ t, f ∣[k] a := by
  classical
  set g := GeneralLinearGroup.map (Rat.castHom ℝ) α with hg
  have hmem : ∀ a ∈ t, ∃ δ ∈ Γ, ∃ γ ∈ Γ, a = δ * g * γ := by
    intro a ha
    have : a ∈ (Γ : Set (GL (Fin 2) ℝ)) * {g} * (Γ : Set (GL (Fin 2) ℝ)) := by
      rw [ht]
      exact Set.mem_biUnion ha ⟨1, Γ.one_mem, a, rfl, one_mul a⟩
    obtain ⟨_, ⟨δ, hδ, _, rfl, rfl⟩, γ, hγ, rfl⟩ := this
    exact ⟨δ, hδ, γ, hγ, rfl⟩
  choose δ hδ γ hγ hrep using hmem
  have hconj : ∀ x : GL (Fin 2) ℝ, x ∈ toConjAct g⁻¹ • Γ ↔ g * x * g⁻¹ ∈ Γ := by
    intro x
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, toConjAct_smul]
  let _ := Fintype.ofFinite (Γ ⧸ (toConjAct g⁻¹ • Γ).subgroupOf Γ)
  refine (Finset.sum_bij (fun a ha => (QuotientGroup.mk (⟨(γ a ha)⁻¹, Γ.inv_mem (hγ a ha)⟩ : Γ) :
      Γ ⧸ (toConjAct g⁻¹ • Γ).subgroupOf Γ)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_).symm
  · intro a ha a' ha' heq
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at heq
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv] at heq
    have hε := (hconj _).1 heq
    refine hdisj a ha a' ha' ⟨a, ⟨1, Γ.one_mem, a, rfl, one_mul a⟩,
      δ a ha * (g * (γ a ha * (γ a' ha')⁻¹) * g⁻¹) * (δ a' ha')⁻¹,
      Γ.mul_mem (Γ.mul_mem (hδ a ha) hε) (Γ.inv_mem (hδ a' ha')), a', rfl, ?_⟩
    beta_reduce
    conv_lhs => arg 2; rw [hrep a' ha']
    conv_rhs => rw [hrep a ha]
    group
  · intro q _
    induction q using QuotientGroup.induction_on with
    | H h =>
      have hx : g * (h : GL (Fin 2) ℝ)⁻¹ ∈ (Γ : Set (GL (Fin 2) ℝ)) * {g} * (Γ : Set _) :=
        ⟨g, ⟨1, Γ.one_mem, g, rfl, one_mul g⟩, (h : GL (Fin 2) ℝ)⁻¹, Γ.inv_mem h.2, rfl⟩
      rw [ht, Set.mem_iUnion₂] at hx
      obtain ⟨a, ha, ζ, hζ, y, hy, hζa⟩ := hx
      rw [Set.mem_singleton_iff.1 hy] at hζa
      refine ⟨a, ha, ?_⟩
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
      have e : ((((⟨(γ a ha)⁻¹, Γ.inv_mem (hγ a ha)⟩ : Γ))⁻¹ * h : Γ) : GL (Fin 2) ℝ) =
          γ a ha * h := by
        simp
      rw [e, hconj]
      have h2 : g * γ a ha = (ζ * δ a ha)⁻¹ * (g * (h : GL (Fin 2) ℝ)⁻¹) := by
        have hz : ζ * (δ a ha * g * γ a ha) = g * (h : GL (Fin 2) ℝ)⁻¹ := by
          rw [← hrep a ha]
          exact hζa
        rw [← hz]
        group
      have h3 : g * (γ a ha * (h : GL (Fin 2) ℝ)) * g⁻¹ = (ζ * δ a ha)⁻¹ := by
        calc g * (γ a ha * (h : GL (Fin 2) ℝ)) * g⁻¹ = (g * γ a ha) * h * g⁻¹ := by group
          _ = (ζ * δ a ha)⁻¹ * (g * (h : GL (Fin 2) ℝ)⁻¹) * h * g⁻¹ := by rw [h2]
          _ = (ζ * δ a ha)⁻¹ := by group
      rw [h3]
      exact Γ.inv_mem (Γ.mul_mem hζ (hδ a ha))
  · intro a ha
    change _ = ⇑f' ∣[k] ((⟨(γ a ha)⁻¹, Γ.inv_mem (hγ a ha)⟩ : Γ) : GL (Fin 2) ℝ)⁻¹
    conv_lhs => rw [hrep a ha]
    rw [hf', SlashAction.slash_mul, SlashAction.slash_mul, hf _ (hδ a ha),
      ← SlashAction.slash_mul]
    simp only [inv_inv]
    rw [SlashAction.slash_mul]


theorem coe_doubleCosetMap_eq_sum (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic]
    (α : GL (Fin 2) ℚ) (f : CuspForm Γ k) {t : Finset (GL (Fin 2) ℝ)}
    (ht : (Γ : Set (GL (Fin 2) ℝ)) * {GeneralLinearGroup.map (Rat.castHom ℝ) α} *
        (Γ : Set (GL (Fin 2) ℝ)) = ⋃ a ∈ t, (Γ : Set (GL (Fin 2) ℝ)) * {a})
    (hdisj : ∀ a ∈ t, ∀ a' ∈ t,
      (((Γ : Set (GL (Fin 2) ℝ)) * {a}) ∩ ((Γ : Set (GL (Fin 2) ℝ)) * {a'})).Nonempty → a = a') :
    ⇑(doubleCosetMap Γ α f) = ∑ a ∈ t, ⇑f ∣[k] a := by
  have := isFiniteRelIndex_conj Γ α
  rw [doubleCosetMap, CuspForm.coe_trace]
  exact ModularForm.sum_quotientFunc_translate_eq_sum Γ α _ (CuspForm.coe_translate f _)
    (fun δ hδ => SlashInvariantFormClass.slash_action_eq f δ hδ) ht hdisj

end CuspForm

namespace CuspForm

variable {k : ℤ}

/- `Subgroup.IsArithmetic.exists_finset_mul_singleton_mul_eq_iUnion`, rewritten for
`coe_doubleCosetMap_eq_sum` with the representatives `α β` in place of the multipliers `β`. -/
private theorem exists_finset_eq_iUnion (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic]
    (α : GL (Fin 2) ℚ) :
    ∃ t : Finset (GL (Fin 2) ℝ),
      (Γ : Set (GL (Fin 2) ℝ)) * {GeneralLinearGroup.map (Rat.castHom ℝ) α} *
          (Γ : Set (GL (Fin 2) ℝ)) = ⋃ a ∈ t, (Γ : Set (GL (Fin 2) ℝ)) * {a} ∧
      (∀ a ∈ t, ∀ a' ∈ t,
        (((Γ : Set (GL (Fin 2) ℝ)) * {a}) ∩ ((Γ : Set (GL (Fin 2) ℝ)) * {a'})).Nonempty →
          a = a') ∧
      ∀ a ∈ t, ∃ β ∈ Γ, a = GeneralLinearGroup.map (Rat.castHom ℝ) α * β := by
  classical
  obtain ⟨s, hs, heq, hdisj⟩ := Subgroup.IsArithmetic.exists_finset_mul_singleton_mul_eq_iUnion Γ α
  refine ⟨s.image (GeneralLinearGroup.map (Rat.castHom ℝ) α * ·), ?_, ?_, ?_⟩
  · rw [heq, Finset.set_biUnion_finset_image]
  · simp only [Finset.mem_image]
    rintro _ ⟨β, hβ, rfl⟩ _ ⟨β', hβ', rfl⟩ hne
    rw [hdisj β hβ β' hβ' hne]
  · simp only [Finset.mem_image]
    rintro _ ⟨β, hβ, rfl⟩
    exact ⟨β, hs hβ, rfl⟩

/-- For $\Gamma$ with all determinants $1$, $\alpha \in \mathrm{GL}_2(\mathbb{Q})$ with
$\det \alpha > 0$ and $\beta \in \Gamma$, the matrix $\alpha \beta$ has positive determinant,
so Mathlib's `UpperHalfPlane.σ` of it is the identity of $\mathbb{C}$. -/
theorem σ_map_mul (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.HasDetOne] {α : GL (Fin 2) ℚ}
    (hα : 0 < (α : Matrix (Fin 2) (Fin 2) ℚ).det) {β : GL (Fin 2) ℝ} (hβ : β ∈ Γ) :
    UpperHalfPlane.σ (GeneralLinearGroup.map (Rat.castHom ℝ) α * β) =
      ContinuousAlgEquiv.refl ℝ ℂ := by
  have h1 : (GeneralLinearGroup.det β : ℝ) = 1 := by
    rw [Subgroup.HasDetOne.det_eq hβ, Units.val_one]
  have h2 : 0 < (GeneralLinearGroup.det (GeneralLinearGroup.map (Rat.castHom ℝ) α * β) : ℝ) := by
    rw [map_mul, Units.val_mul, h1, mul_one, GeneralLinearGroup.val_det_apply,
      GeneralLinearGroup.val_map_apply]
    have := RingHom.map_det (Rat.castHom ℝ) (α : Matrix (Fin 2) (Fin 2) ℚ)
    rw [RingHom.mapMatrix_apply] at this
    rw [← this, Rat.coe_castHom]
    exact_mod_cast hα
  rw [UpperHalfPlane.σ, ite_eq_left h2]

/-- **The double coset operator $[\Gamma \alpha \Gamma]_k$ on cusp forms.** Let $\Gamma$ be an
arithmetic subgroup of $\mathrm{GL}_2(\mathbb{R})$ all of whose elements have determinant $1$, for
instance the image of a group of level $N$ (a subgroup of $\mathrm{SL}_2(\mathbb{Z})$ between
$\Gamma_1(N)$ and $\Gamma_0(N)$), and let $\alpha \in \mathrm{GL}_2(\mathbb{Q})$ with
$\det \alpha > 0$. The double coset operator is the $\mathbb{C}$-linear map
$$S_k(\Gamma) \to S_k(\Gamma), \qquad
f \mapsto f \mid [\Gamma \alpha \Gamma]_k = \sum_\nu f \mid_k \alpha_\nu$$
for any decomposition $\Gamma \alpha \Gamma = \bigsqcup_\nu \Gamma \alpha_\nu$ into right cosets
(`coe_doubleCosetMap_eq_sum`). For $k = 2$, as $\det \alpha > 0$, on a group of level $N$ it is
Shimura's $[\Gamma \alpha \Gamma]_2$.

Source: G. Shimura, *On the factors of the jacobian variety of a modular function field*, J. Math.
Soc. Japan 25 (1973), 523–544, §1, p. 525, and §2, p. 527; J. S. Milne, *Modular Functions and
Modular Forms*, course notes, version 1.31 (2017),
<https://www.jmilne.org/math/CourseNotes/MF.pdf>, Chapter I, §5, p. 83. -/
noncomputable def doubleCosetOperator (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic]
    [Γ.HasDetOne] (α : GL (Fin 2) ℚ) (hα : 0 < (α : Matrix (Fin 2) (Fin 2) ℚ).det) :
    CuspForm Γ k →ₗ[ℂ] CuspForm Γ k where
  toFun := doubleCosetMap Γ α
  map_add' f f' := by
    obtain ⟨t, ht, hdisj, -⟩ := exists_finset_eq_iUnion Γ α
    ext τ
    simp only [FunLike.coe_add, Pi.add_apply, coe_doubleCosetMap_eq_sum Γ α _ ht hdisj,
      Finset.sum_apply, SlashAction.add_slash, ← Finset.sum_add_distrib]
  map_smul' c f := by
    obtain ⟨t, ht, hdisj, hrep⟩ := exists_finset_eq_iUnion Γ α
    ext τ
    simp only [FunLike.coe_smul, Pi.smul_apply, coe_doubleCosetMap_eq_sum Γ α _ ht hdisj,
      Finset.sum_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨β, hβ, rfl⟩ := hrep a ha
    rw [ModularForm.smul_slash, σ_map_mul Γ hα hβ]
    rfl

/-- `doubleCosetOperator Γ α hα` acts by `doubleCosetMap Γ α`. -/
theorem coe_doubleCosetOperator (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic]
    [Γ.HasDetOne] (α : GL (Fin 2) ℚ) (hα : 0 < (α : Matrix (Fin 2) (Fin 2) ℚ).det)
    (f : CuspForm Γ k) : doubleCosetOperator Γ α hα f = doubleCosetMap Γ α f := rfl

/-- **The double coset operator depends only on the double coset.** If
$\Gamma \alpha \Gamma = \Gamma \alpha' \Gamma$, then
$[\Gamma \alpha \Gamma]_k = [\Gamma \alpha' \Gamma]_k$. -/
theorem doubleCosetMap_eq_of_eq (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic]
    {α α' : GL (Fin 2) ℚ}
    (h : (Γ : Set (GL (Fin 2) ℝ)) * {GeneralLinearGroup.map (Rat.castHom ℝ) α} *
        (Γ : Set (GL (Fin 2) ℝ)) =
      (Γ : Set (GL (Fin 2) ℝ)) * {GeneralLinearGroup.map (Rat.castHom ℝ) α'} *
        (Γ : Set (GL (Fin 2) ℝ))) (f : CuspForm Γ k) :
    doubleCosetMap Γ α f = doubleCosetMap Γ α' f := by
  obtain ⟨t, ht, hdisj, -⟩ := exists_finset_eq_iUnion Γ α
  ext τ
  rw [coe_doubleCosetMap_eq_sum Γ α f ht hdisj, coe_doubleCosetMap_eq_sum Γ α' f (h ▸ ht) hdisj]

end CuspForm

end

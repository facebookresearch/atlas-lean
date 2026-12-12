/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPolynomial.Ideal
public import MathlibExt.Combinatorics.EulerianComplexDehnSommerville
public import MathlibExt.Combinatorics.StanleyReisner.Basic
public import MathlibExt.RingTheory.MvPolynomial.HilbertSeriesRegularSequence

/-!
# Hilbert function of the face ring modulo a regular sequence of linear forms

Let `K` be a finite simplicial complex with `n` vertices and `k` a field. The Stanley–Reisner
ideal is a monomial ideal, so the face ring `k[K]` has a basis of monomials, those whose support
is a face of `K`. Counting them gives the Hilbert series
`∑_{σ ∈ K} (t / (1 - t))^{#σ}` of `k[K]` (`hilbertSeries_stanleyReisnerIdeal`): in degree `0`
the dimension is the number of empty faces, and in degree `m ≥ 1` it is
`∑_{σ ∈ K, σ ≠ ∅} C(m - 1, #σ - 1)`.

If `θ₁, …, θ_d` is a regular sequence of linear forms on `k[K]` and every face of `K` has at
most `d` vertices, cutting down by the `θᵢ` multiplies the Hilbert series by `(1 - t)^d`, so the
degree-`j` piece of `k[K] ⧸ (θ₁, …, θ_d)` has dimension `h_j(K)`
(`finrank_faceRingQuotientGradedPiece_eq_hVector`). That quotient is spanned by monomials in
`n - d` variables, which gives `h_j(K) ≤ C(n - d + j - 1, j)`
(`hVector_le_choose_of_isLinearRegularSequence`), the algebraic core of Stanley's proof of the
Upper Bound Theorem for simplicial spheres.

## References

* R. P. Stanley, *Combinatorics and Commutative Algebra*, 2nd ed., Progress in Mathematics 41,
  Birkhäuser, 1996, Chapter II, §§1–3.
* R. P. Stanley, *The upper bound conjecture and Cohen–Macaulay rings*, Studies in Applied
  Mathematics 54 (1975), 135–142.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.StanleyReisner

open MvPolynomial Module
open MathlibExt.Combinatorics.RationalSimplicialHomologyShared

variable {k : Type*}

/-- For a face $\sigma$ of $K$ and an exponent $a$ on the vertices of $K$, the support of $a$,
read as a subset of $\mathbb{N}$, is $\sigma$ exactly when it is $\sigma$ read as a set of
vertices of $K$. -/
theorem map_support_eq_iff {K : Finset (Finset ℕ)} {σ : Finset ℕ} (hσ : σ ∈ K)
    (a : vertexSet K →₀ ℕ) :
    a.support.map (Function.Embedding.subtype _) = σ ↔
      a.support = σ.subtype (· ∈ vertexSet K) := by
  conv_lhs => rw [← Finset.subtype_map_of_mem (p := (· ∈ vertexSet K))
    fun x hx => subset_vertexSet hσ hx]
  exact Finset.map_inj

/-- The homogeneous polynomials of degree $m$ in the Stanley–Reisner ideal of a simplicial
complex $K$ are the combinations of the monomials of degree $m$ whose support is not a face of
$K$. -/
theorem homogeneousSubmodule_inf_stanleyReisnerIdeal [CommSemiring k] {K : Finset (Finset ℕ)}
    (hK : IsSimplicialComplex K) (m : ℕ) :
    homogeneousSubmodule (vertexSet K) k m ⊓ (stanleyReisnerIdeal k K).restrictScalars k =
      AddMonoidAlgebra.supported k k
        ((((Finset.univ : Finset (vertexSet K)).finsuppAntidiag m).filter
          fun a => a.support.map (Function.Embedding.subtype _) ∉ K : Finset _) :
            Set ((vertexSet K) →₀ ℕ)) := by
  ext f
  rw [Submodule.mem_inf, homogeneousSubmodule_eq_finsupp_supported,
    Submodule.restrictScalars_mem, mem_stanleyReisnerIdeal_iff hK,
    AddMonoidAlgebra.mem_supported, AddMonoidAlgebra.mem_supported, Finset.coe_filter,
    ← coe_finsuppAntidiag_univ]
  constructor
  · rintro ⟨h1, h2⟩ a ha
    exact ⟨h1 ha, h2 a ha⟩
  · intro h
    exact ⟨fun a ha => (h ha).1, fun a ha => (h ha).2⟩

section Field

variable [Field k]

/-! ### The Hilbert function of the face ring -/

/-- **Monomial basis of the face ring.** For a simplicial complex $K$ and a field $k$, the
degree-$m$ piece of the face ring $k[K]$ has dimension equal to the number of monomials of
degree $m$ in the vertices of $K$ whose support is a face of $K$. -/
theorem finrank_gradedPiece_stanleyReisnerIdeal {K : Finset (Finset ℕ)}
    (hK : IsSimplicialComplex K) (m : ℕ) :
    finrank k (gradedPiece (stanleyReisnerIdeal k K) m) =
      (((Finset.univ : Finset (vertexSet K)).finsuppAntidiag m).filter
        fun a => a.support.map (Function.Embedding.subtype _) ∈ K).card := by
  have h := finrank_gradedPiece_add_finrank_inf (stanleyReisnerIdeal k K) m
  rw [homogeneousSubmodule_inf_stanleyReisnerIdeal hK, finrank_supported_finset,
    finrank_homogeneousSubmodule] at h
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (vertexSet K)).finsuppAntidiag m)
    (fun a => a.support.map (Function.Embedding.subtype _) ∈ K)
  omega

/-- **Hilbert series of the face ring.** For a simplicial complex $K$ and a field $k$, the
Hilbert series of the face ring $k[K]$ is
$$\sum_{m \ge 0} \dim_k k[K]_m \, t^m =
  \sum_{\sigma \in K} \left(\frac{t}{1 - t}\right)^{\#\sigma}.$$ -/
theorem hilbertSeries_stanleyReisnerIdeal {K : Finset (Finset ℕ)} (hK : IsSimplicialComplex K) :
    hilbertSeries (stanleyReisnerIdeal k K) =
      ∑ σ ∈ K, (PowerSeries.X * PowerSeries.mk 1 : PowerSeries ℤ) ^ σ.card := by
  ext m
  rw [hilbertSeries, PowerSeries.coeff_mk, map_sum, finrank_gradedPiece_stanleyReisnerIdeal hK,
    Finset.card_eq_sum_card_fiberwise
      (f := fun a => a.support.map (Function.Embedding.subtype _)) (t := K)
      (s := ((Finset.univ : Finset (vertexSet K)).finsuppAntidiag m).filter
        fun a => a.support.map (Function.Embedding.subtype _) ∈ K)
      (fun a ha => (Finset.mem_filter.mp ha).2)]
  push_cast
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hcard : (σ.subtype (· ∈ vertexSet K)).card = σ.card := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem fun x hx => subset_vertexSet hσ hx]
  rw [← hcard, ← PowerSeries.card_filter_support_eq_coeff, Finset.filter_filter]
  congr 2
  ext a
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨ha, -, h⟩
    exact ⟨ha, (map_support_eq_iff hσ a).mp h⟩
  · rintro ⟨ha, h⟩
    have h' := (map_support_eq_iff hσ a).mpr h
    exact ⟨ha, h' ▸ hσ, h'⟩

/-- **Degree zero of the face ring.** For a simplicial complex $K$ and a field $k$,
$\dim_k k[K]_0$ is the number of faces of $K$ with $0$ vertices ($1$ if $\emptyset \in K$,
$0$ otherwise). -/
theorem finrank_gradedPiece_stanleyReisnerIdeal_zero {K : Finset (Finset ℕ)}
    (hK : IsSimplicialComplex K) :
    finrank k (gradedPiece (stanleyReisnerIdeal k K) 0) = (facesOfCard K 0).card := by
  have h := congrArg (PowerSeries.coeff 0) (hilbertSeries_stanleyReisnerIdeal (k := k) hK)
  rw [hilbertSeries, PowerSeries.coeff_mk, map_sum] at h
  have : ∀ σ ∈ K, PowerSeries.coeff 0 ((PowerSeries.X * PowerSeries.mk 1 : PowerSeries ℤ) ^
      σ.card) = if σ.card = 0 then 1 else 0 := by
    intro σ _
    rcases Nat.eq_zero_or_eq_succ_pred σ.card with h0 | h0
    · simp [h0]
    · rw [h0, PowerSeries.coeff_zero_X_mul_mk_one_pow_succ, ite_eq_right (Nat.succ_ne_zero _)]
  rw [Finset.sum_congr rfl this, Finset.sum_boole] at h
  exact_mod_cast h

/-- **Positive degrees of the face ring.** For a simplicial complex $K$, a field $k$ and
$m \ge 1$,
$$\dim_k k[K]_m = \sum_{\sigma \in K,\ \sigma \neq \emptyset} \binom{m - 1}{\#\sigma - 1}.$$ -/
theorem finrank_gradedPiece_stanleyReisnerIdeal_of_pos {K : Finset (Finset ℕ)}
    (hK : IsSimplicialComplex K) {m : ℕ} (hm : 1 ≤ m) :
    finrank k (gradedPiece (stanleyReisnerIdeal k K) m) =
      ∑ σ ∈ K with σ.Nonempty, (m - 1).choose (σ.card - 1) := by
  have h := congrArg (PowerSeries.coeff m) (hilbertSeries_stanleyReisnerIdeal (k := k) hK)
  rw [hilbertSeries, PowerSeries.coeff_mk, map_sum] at h
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have : ∀ σ ∈ K, PowerSeries.coeff (m + 1)
      ((PowerSeries.X * PowerSeries.mk 1 : PowerSeries ℤ) ^ σ.card) =
      if σ.Nonempty then (m.choose (σ.card - 1) : ℤ) else 0 := by
    intro σ _
    rcases σ.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨i, hi⟩ : ∃ i, σ.card = i + 1 := ⟨σ.card - 1, by have := hne.card_pos; omega⟩
      rw [hi, PowerSeries.coeff_succ_X_mul_mk_one_pow_succ, ite_eq_left hne, Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl this, ← Finset.sum_filter] at h
  rw [Nat.add_sub_cancel]
  exact_mod_cast h

/-! ### Cutting the face ring down by a regular sequence of linear forms -/

/-- **Regularity, unfolded.** If $\ell = [\ell_0, \dots, \ell_{r-1}]$ is a regular sequence of
linear forms on the face ring $k[K]$, then for each $i < r$ and every polynomial $h$, if
$\ell_i h \in I_K + (\ell_0, \dots, \ell_{i-1})$ then $h \in I_K + (\ell_0, \dots, \ell_{i-1})$,
where $I_K$ is the Stanley–Reisner ideal. -/
theorem IsLinearRegularSequence.mem_of_mul_mem {K : Finset (Finset ℕ)}
    {ℓ : List (MvPolynomial (vertexSet K) k)} (hℓ : IsLinearRegularSequence k K ℓ)
    (i : ℕ) (hi : i < ℓ.length) (h : MvPolynomial (vertexSet K) k)
    (hmem : ℓ[i] * h ∈ stanleyReisnerIdeal k K ⊔ Ideal.ofList (ℓ.take i)) :
    h ∈ stanleyReisnerIdeal k K ⊔ Ideal.ofList (ℓ.take i) := by
  set I := stanleyReisnerIdeal k K
  have hreg := hℓ.2.regular_mod_prev i (by simpa using hi)
  have hJ : (Ideal.ofList ((ℓ.map (Ideal.Quotient.mk I)).take i) • ⊤ :
      Submodule (faceRing k K) (faceRing k K)) =
      (Ideal.map (Ideal.Quotient.mk I) (Ideal.ofList (ℓ.take i))) := by
    rw [← List.map_take, ← Ideal.map_ofList, Ideal.smul_eq_mul, Ideal.mul_top]
  have key : Ideal.Quotient.mk I h ∈
      Ideal.map (Ideal.Quotient.mk I) (Ideal.ofList (ℓ.take i)) := by
    rw [← hJ, ← Submodule.Quotient.mk_eq_zero]
    apply hreg
    simp only [smul_zero, List.getElem_map]
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hJ, smul_eq_mul, ← map_mul]
    have := Ideal.mem_map_of_mem (Ideal.Quotient.mk I) hmem
    rwa [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq] at this
  have := Ideal.mem_comap.mpr key
  rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker, sup_comm] at this

/-- **Degree piece of the face ring modulo linear forms.** For a field $k$, a finite family $K$
of finite subsets of $\mathbb{N}$, a list $\ell$ of polynomials in the vertices of $K$ and
$m \in \mathbb{N}$, the degree-$m$ piece of $k[K] / (\ell)$, the quotient of the face ring by
the ideal generated by the images of the members of $\ell$: the image of the homogeneous
polynomials of degree $m$ under the quotient map $k[x] \to k[K] \to k[K] / (\ell)$. -/
noncomputable def faceRingQuotientGradedPiece (k : Type*) [Field k] (K : Finset (Finset ℕ))
    (ℓ : List (MvPolynomial (vertexSet K) k)) (m : ℕ) :
    Submodule k (faceRing k K ⧸
      Ideal.ofList (ℓ.map (Ideal.Quotient.mk (stanleyReisnerIdeal k K)))) :=
  (homogeneousSubmodule (vertexSet K) k m).map
    ((Ideal.Quotient.mkₐ k _).comp (Ideal.Quotient.mkₐ k (stanleyReisnerIdeal k K))).toLinearMap

/-- The kernel of the quotient map $k[x] \to k[K] \to k[K] / (\ell)$ is $I_K + (\ell)$, where
$I_K$ is the Stanley–Reisner ideal. -/
theorem ker_faceRingQuotient (K : Finset (Finset ℕ)) (ℓ : List (MvPolynomial (vertexSet K) k)) :
    RingHom.ker ((Ideal.Quotient.mkₐ k (Ideal.ofList
        (ℓ.map (Ideal.Quotient.mk (stanleyReisnerIdeal k K))))).comp
        (Ideal.Quotient.mkₐ k (stanleyReisnerIdeal k K))) =
      stanleyReisnerIdeal k K ⊔ Ideal.ofList ℓ := by
  ext f
  rw [RingHom.mem_ker, AlgHom.coe_comp, Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.map_ofList,
    ← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_comm]

/-- The degree-$m$ piece of $k[K] / (\ell)$ has the same dimension as the degree-$m$ piece of
$k[x] / (I_K + (\ell))$, where $I_K$ is the Stanley–Reisner ideal. -/
theorem finrank_faceRingQuotientGradedPiece (K : Finset (Finset ℕ))
    (ℓ : List (MvPolynomial (vertexSet K) k)) (m : ℕ) :
    finrank k (faceRingQuotientGradedPiece k K ℓ m) =
      finrank k (gradedPiece (stanleyReisnerIdeal k K ⊔ Ideal.ofList ℓ) m) := by
  unfold faceRingQuotientGradedPiece
  have := finrank_map_homogeneousSubmodule_of_ker_eq (σ := vertexSet K) (k := k)
    (A := faceRing k K ⧸ Ideal.ofList (ℓ.map (Ideal.Quotient.mk (stanleyReisnerIdeal k K))))
    ((Ideal.Quotient.mkₐ k _).comp (Ideal.Quotient.mkₐ k (stanleyReisnerIdeal k K)))
    (J := stanleyReisnerIdeal k K ⊔ Ideal.ofList ℓ) (ker_faceRingQuotient K ℓ) m
  exact this

/-- **Hilbert series of the face ring modulo a regular sequence of linear forms.** For a
simplicial complex $K$, a field $k$ and a regular sequence $\ell$ of linear forms on $k[K]$ of
length $r$, the Hilbert series of $k[x] / (I_K + (\ell))$ is
$$(1 - t)^r \sum_{\sigma \in K} \left(\frac{t}{1 - t}\right)^{\#\sigma}.$$ -/
theorem hilbertSeries_stanleyReisnerIdeal_sup_ofList {K : Finset (Finset ℕ)}
    (hK : IsSimplicialComplex K) {ℓ : List (MvPolynomial (vertexSet K) k)}
    (hℓ : IsLinearRegularSequence k K ℓ) :
    hilbertSeries (stanleyReisnerIdeal k K ⊔ Ideal.ofList ℓ) =
      (1 - PowerSeries.X) ^ ℓ.length *
        ∑ σ ∈ K, (PowerSeries.X * PowerSeries.mk 1 : PowerSeries ℤ) ^ σ.card := by
  rw [hilbertSeries_sup_ofList (isHomogeneous_stanleyReisnerIdeal K) hℓ.1 hℓ.mem_of_mul_mem,
    hilbertSeries_stanleyReisnerIdeal hK]

/-- If every member of $K$ has at most $d$ elements, the coefficient of $t^j$ in
$(1 - t)^d \sum_{\sigma \in K} (t / (1 - t))^{\#\sigma}$ is the $h$-number $h_j(K)$ (with
$h$-vector taken relative to $d$). -/
theorem coeff_one_sub_X_pow_mul_sum_X_mul_mk_one_pow {K : Finset (Finset ℕ)} {d : ℕ}
    (hdim : ∀ σ ∈ K, σ.card ≤ d) (j : ℕ) :
    PowerSeries.coeff j ((1 - PowerSeries.X : PowerSeries ℤ) ^ d *
        ∑ σ ∈ K, (PowerSeries.X * PowerSeries.mk 1) ^ σ.card) =
      MathlibExt.Combinatorics.EulerianComplex.hVector K d j := by
  rw [Finset.mul_sum, map_sum]
  have h1 : ∀ σ ∈ K, PowerSeries.coeff j ((1 - PowerSeries.X : PowerSeries ℤ) ^ d *
      (PowerSeries.X * PowerSeries.mk 1) ^ σ.card) =
      if σ.card ≤ j then (-1) ^ (j - σ.card) * ((d - σ.card).choose (j - σ.card) : ℤ)
      else 0 := by
    intro σ hσ
    rw [PowerSeries.one_sub_X_pow_mul_X_mul_mk_one_pow (hdim σ hσ), PowerSeries.coeff_X_pow_mul']
    split_ifs
    · exact PowerSeries.coeff_one_sub_X_pow _ _
    · rfl
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter,
    ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (j + 1))
      (fun σ hσ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hσ).2)),
    MathlibExt.Combinatorics.EulerianComplex.hVector]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Finset.filter_filter, Finset.sum_congr rfl (g := fun _ =>
      (-1) ^ (j - i) * ((d - i).choose (j - i) : ℤ)) (fun σ hσ => by
        rw [(Finset.mem_filter.mp hσ).2.2]),
    Finset.sum_const, nsmul_eq_mul, mul_comm, facesOfCard]
  congr 3
  ext σ
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h, -, h'⟩
    exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩
    exact ⟨h, h' ▸ hij, h'⟩

/-- **Dimensions of $k[x] / (I_K + (\ell))$ are the $h$-numbers.** Let $K$ be a simplicial
complex whose members all have at most $d$ elements, $k$ a field and $\ell$ a regular sequence of
linear forms on $k[K]$ of length $d$. Then for every $j$,
$\dim_k (k[x] / (I_K + (\ell)))_j = h_j(K)$. -/
theorem finrank_gradedPiece_stanleyReisnerIdeal_sup_ofList {K : Finset (Finset ℕ)}
    (hK : IsSimplicialComplex K) {d : ℕ} (hdim : ∀ σ ∈ K, σ.card ≤ d)
    {ℓ : List (MvPolynomial (vertexSet K) k)} (hℓ : IsLinearRegularSequence k K ℓ)
    (hlen : ℓ.length = d) (j : ℕ) :
    (finrank k (gradedPiece (stanleyReisnerIdeal k K ⊔ Ideal.ofList ℓ) j) : ℤ) =
      MathlibExt.Combinatorics.EulerianComplex.hVector K d j := by
  have h := congrArg (PowerSeries.coeff j) (hilbertSeries_stanleyReisnerIdeal_sup_ofList hK hℓ)
  rwa [hilbertSeries, PowerSeries.coeff_mk, hlen,
    coeff_one_sub_X_pow_mul_sum_X_mul_mk_one_pow hdim] at h

/-- **The $h$-vector as a Hilbert function.** Let $K$ be a simplicial complex whose members all
have at most $d$ elements, $k$ a field and $\theta_1, \dots, \theta_d$ a regular sequence of
linear forms on the face ring $k[K]$. Then for every $j$, the degree-$j$ piece of
$k[K] / (\theta_1, \dots, \theta_d)$ has dimension $h_j(K)$, where
$h_j = \sum_{i \le j} (-1)^{j-i} \binom{d-i}{j-i} f_{i}$ and $f_i$ is the number of faces with
$i$ vertices. -/
theorem finrank_faceRingQuotientGradedPiece_eq_hVector {K : Finset (Finset ℕ)}
    (hK : IsSimplicialComplex K) {d : ℕ} (hdim : ∀ σ ∈ K, σ.card ≤ d)
    {ℓ : List (MvPolynomial (vertexSet K) k)} (hℓ : IsLinearRegularSequence k K ℓ)
    (hlen : ℓ.length = d) (j : ℕ) :
    (finrank k (faceRingQuotientGradedPiece k K ℓ j) : ℤ) =
      MathlibExt.Combinatorics.EulerianComplex.hVector K d j := by
  rw [finrank_faceRingQuotientGradedPiece,
    finrank_gradedPiece_stanleyReisnerIdeal_sup_ofList hK hdim hℓ hlen]

/-- **Dimension bound for the face ring modulo a regular sequence of linear forms.** Let $K$ be
a finite family of finite subsets of $\mathbb{N}$ with $n$ vertices, $k$ a field and
$\theta_1, \dots, \theta_d$ a regular sequence of linear forms on $k[K]$. Then for every $j$,
the degree-$j$ piece of $k[K] / (\theta_1, \dots, \theta_d)$ has dimension at most
$\binom{n - d + j - 1}{j}$, with natural-number (truncated) subtraction (so the bound is $0$ when
$d = n$ and $j \ge 1$). -/
theorem finrank_faceRingQuotientGradedPiece_le {K : Finset (Finset ℕ)} {d : ℕ}
    {ℓ : List (MvPolynomial (vertexSet K) k)} (hℓ : IsLinearRegularSequence k K ℓ)
    (hlen : ℓ.length = d) (j : ℕ) :
    finrank k (faceRingQuotientGradedPiece k K ℓ j) ≤
      ((vertexSet K).card - d + j - 1).choose j := by
  rw [finrank_faceRingQuotientGradedPiece, ← hlen, ← Fintype.card_coe]
  exact finrank_gradedPiece_sup_ofList_le hℓ.1 hℓ.mem_of_mul_mem j

/-- **Upper bound for the $h$-vector.** Let $K$ be a simplicial complex with $n$ vertices whose
members all have at most $d$ elements, and suppose its face ring $k[K]$ over a field $k$ admits
a regular sequence of $d$ linear forms. Then for every $j$,
$$h_j(K) \le \binom{n - d + j - 1}{j},$$
with natural-number (truncated) subtraction, so the bound is $0$ when $d = n$ and $j \ge 1$.
This is the inequality behind Stanley's Upper Bound Theorem for simplicial spheres, whose face
rings are Cohen–Macaulay. -/
theorem hVector_le_choose_of_isLinearRegularSequence {K : Finset (Finset ℕ)}
    (hK : IsSimplicialComplex K) {d : ℕ} (hdim : ∀ σ ∈ K, σ.card ≤ d)
    {ℓ : List (MvPolynomial (vertexSet K) k)} (hℓ : IsLinearRegularSequence k K ℓ)
    (hlen : ℓ.length = d) (j : ℕ) :
    MathlibExt.Combinatorics.EulerianComplex.hVector K d j ≤
      (((vertexSet K).card - d + j - 1).choose j : ℤ) := by
  rw [← finrank_faceRingQuotientGradedPiece_eq_hVector hK hdim hℓ hlen]
  exact_mod_cast finrank_faceRingQuotientGradedPiece_le hℓ hlen j

end Field

end MathlibExt.Combinatorics.StanleyReisner

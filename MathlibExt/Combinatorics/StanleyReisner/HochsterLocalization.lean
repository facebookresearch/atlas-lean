/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyReisner.Basic
public import MathlibExt.RingTheory.CechComplex.Basic
public import MathlibExt.RingTheory.MvPolynomial.HilbertSeriesRegularSequence

/-!
# Fractions in the localizations of a face ring

Let `K` be a finite simplicial complex on `ℕ` and `ℚ[K]` its face ring, a quotient of the
polynomial ring in the vertices of `K`. We index the variables by `ℕ`, putting `x_n = 0` when
`n` is not a vertex (`vertexVar`), and describe the fractions `p / x_T^t` in the localization of
`ℚ[K]` at `x_T = ∏_{n ∈ T} x_n` by their Laurent coefficients.

* `MathlibExt.Combinatorics.StanleyReisner.mem_stanleyReisnerIdeal_iff_forall_coeff_eq_zero`:
  a polynomial lies in the Stanley–Reisner ideal iff its coefficients at the monomials supported
  on faces vanish.
* `MathlibExt.Combinatorics.StanleyReisner.faceRingFrac_eq_faceRingFrac_iff`:
  `p / x_T^u = q / x_T^w` iff the Laurent coefficients of the two fractions agree at every
  integer vector `a` whose support, together with `T`, is a face.
* `MathlibExt.Combinatorics.StanleyReisner.d_faceRingFrac`: the Čech differential on fractions
  with a common exponent.

## References

* R. P. Stanley, *Combinatorics and Commutative Algebra*, 2nd ed., Progress in Mathematics 41,
  Birkhäuser, 1996, Chapter II.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.StanleyReisner

open MvPolynomial LocalizedModule
open MathlibExt.Combinatorics.RationalSimplicialHomologyShared
open MathlibExt.RingTheory.CechComplex



section FaceRing

variable {k : Type*} {K : Finset (Finset ℕ)}

/-- **Coefficient criterion for the Stanley–Reisner ideal.** For a simplicial complex `K`, a
polynomial lies in the Stanley–Reisner ideal of `K` iff its coefficient at every monomial whose
support is a face of `K` vanishes. -/
theorem mem_stanleyReisnerIdeal_iff_forall_coeff_eq_zero [CommSemiring k]
    (hK : IsSimplicialComplex K) (p : MvPolynomial (vertexSet K) k) :
    p ∈ stanleyReisnerIdeal k K ↔
      ∀ b : vertexSet K →₀ ℕ, b.support.map (Function.Embedding.subtype _) ∈ K →
        p.coeff b = 0 := by
  rw [mem_stanleyReisnerIdeal_iff hK]
  exact ⟨fun h b hb => by_contra fun hne => h b (mem_support_iff.mpr hne) hb,
    fun h b hb hface => mem_support_iff.mp hb (h b hface)⟩

/-- Two polynomials have the same image in the face ring iff their coefficients agree at every
monomial whose support is a face. -/
theorem mk_eq_mk_iff [CommRing k] (hK : IsSimplicialComplex K)
    (p q : MvPolynomial (vertexSet K) k) :
    Ideal.Quotient.mk (stanleyReisnerIdeal k K) p = Ideal.Quotient.mk (stanleyReisnerIdeal k K) q ↔
      ∀ b : vertexSet K →₀ ℕ, b.support.map (Function.Embedding.subtype _) ∈ K →
        p.coeff b = q.coeff b := by
  rw [Ideal.Quotient.eq, mem_stanleyReisnerIdeal_iff_forall_coeff_eq_zero hK]
  simp [sub_eq_zero]

/-- The module structure of the face ring over the polynomial ring is multiplication:
`r • [p] = [r p]`. -/
theorem smul_faceRing_mk [CommRing k] (r p : MvPolynomial (vertexSet K) k) :
    r • Ideal.Quotient.mk (stanleyReisnerIdeal k K) p =
      Ideal.Quotient.mk (stanleyReisnerIdeal k K) (r * p) := by
  rfl

end FaceRing

section Cech

variable {K : Finset (Finset ℕ)}

/-- **Variables of the face ring indexed by `ℕ`.** The variable `x_n` of the polynomial ring of
the face ring of `K` when `n` is a vertex of `K`, and `0` otherwise. -/
noncomputable def vertexVar (K : Finset (Finset ℕ)) (n : ℕ) : MvPolynomial (vertexSet K) ℚ :=
  if h : n ∈ vertexSet K then X ⟨n, h⟩ else 0

/-- The exponent vector of the squarefree monomial on the vertices of `K` lying in `S`. -/
noncomputable def indExp (K : Finset (Finset ℕ)) (S : Finset ℕ) : vertexSet K →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => if v.1 ∈ S then 1 else 0

/-- The entries of `indExp K S` are the indicator of `S`. -/
@[simp] theorem indExp_apply (S : Finset ℕ) (v : vertexSet K) :
    indExp K S v = if v.1 ∈ S then 1 else 0 := by
  simp [indExp]

/-- The integer indicator vector of the vertices of `K` lying in `S`. -/
def indZ (K : Finset (Finset ℕ)) (S : Finset ℕ) : vertexSet K → ℤ :=
  fun v => if v.1 ∈ S then 1 else 0

/-- The integer vector of `t • indExp K S` is `t • indZ K S`. -/
theorem cast_smul_indExp (S : Finset ℕ) (t : ℕ) :
    (fun v => (((t • indExp K S) v : ℕ) : ℤ)) = (t : ℤ) • indZ K S := by
  funext v
  simp only [Finsupp.smul_apply, indExp_apply, smul_eq_mul, Pi.smul_apply, indZ]
  split_ifs <;> simp

/-- For a set `S` of vertices, `∏_{n ∈ S} x_n` is the squarefree monomial on `S`. -/
theorem prod_vertexVar {S : Finset ℕ} (hS : S ⊆ vertexSet K) :
    ∏ n ∈ S, vertexVar K n = monomial (indExp K S) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have : indExp K ∅ = 0 := by ext v; simp
    rw [Finset.prod_empty, this, ← C_1, ← monomial_zero']
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, ih ((Finset.subset_insert _ _).trans hS)]
    have haV : a ∈ vertexSet K := hS (Finset.mem_insert_self _ _)
    rw [vertexVar, dite_eq_left haV, X, monomial_mul_monomial, one_mul]
    suffices key : Finsupp.single ⟨a, haV⟩ 1 + indExp K S = indExp K (insert a S) by rw [key]
    ext v
    simp only [Finsupp.add_apply, Finsupp.single_apply, indExp_apply, Finset.mem_insert]
    by_cases hv : v.1 = a
    · have hvS : v.1 ∉ S := hv ▸ ha
      have : (⟨a, haV⟩ : vertexSet K) = v := Subtype.ext hv.symm
      simp [this, hv, ha]
    · have : (⟨a, haV⟩ : vertexSet K) ≠ v := fun e => hv (congrArg Subtype.val e).symm
      simp [this, hv]

/-- For a set `S` of vertices, `(∏_{n ∈ S} x_n)^t` is the monomial with exponent `t • 1_S`. -/
theorem prod_vertexVar_pow {S : Finset ℕ} (hS : S ⊆ vertexSet K) (t : ℕ) :
    (∏ n ∈ S, vertexVar K n) ^ t = monomial (t • indExp K S) 1 := by
  rw [prod_vertexVar hS, monomial_pow, one_pow]

/-- If `S` contains a non-vertex, its Čech submonoid contains `0`. -/
theorem zero_mem_submonoid {S : Finset ℕ} (hS : ¬ S ⊆ vertexSet K) :
    (0 : MvPolynomial (vertexSet K) ℚ) ∈ submonoid (vertexVar K) S := by
  obtain ⟨n, hnS, hnV⟩ := Finset.not_subset.mp hS
  refine ⟨1, ?_⟩
  rw [Finset.prod_eq_zero hnS (by simp [vertexVar, hnV])]
  simp

/-- If `S` contains a non-vertex, the localization of the face ring at `x_S` is zero. -/
theorem subsingleton_of_not_subset {S : Finset ℕ} (hS : ¬ S ⊆ vertexSet K) :
    Subsingleton (LocalizedModule (submonoid (vertexVar K) S) (faceRing ℚ K)) :=
  LocalizedModule.subsingleton (zero_mem_submonoid hS)

/-- The fraction `p / x_T^t` in the localization of the face ring at `x_T`. -/
noncomputable def faceRingFrac (T : Finset ℕ) (p : MvPolynomial (vertexSet K) ℚ) (t : ℕ) :
    LocalizedModule (submonoid (vertexVar K) T) (faceRing ℚ K) :=
  mk (Ideal.Quotient.mk _ p) ⟨_, pow_mem_submonoid (vertexVar K) T t⟩

/-- The support of an integer vector on the vertices of `K`, as a subset of `ℕ`. -/
def suppN (a : vertexSet K → ℤ) : Finset ℕ :=
  (Finset.univ.filter fun v => a v ≠ 0).map (Function.Embedding.subtype _)

/-- Membership in the support of an integer vector. -/
theorem mem_suppN {a : vertexSet K → ℤ} {n : ℕ} :
    n ∈ suppN a ↔ ∃ h : n ∈ vertexSet K, a ⟨n, h⟩ ≠ 0 := by
  simp [suppN]

/-- If `P` and `Q` have the same coefficients at the monomials supported on faces, they have the
same Laurent coefficient at every vector `A` supported in a face `G`. -/
theorem laurentCoeff_eq_lcoeff_of_coeff (hK : IsSimplicialComplex K) {A : vertexSet K → ℤ}
    {P Q : MvPolynomial (vertexSet K) ℚ}
    (hPQ : ∀ b : vertexSet K →₀ ℕ, b.support.map (Function.Embedding.subtype _) ∈ K →
      P.coeff b = Q.coeff b)
    {G : Finset ℕ} (hG : G ∈ K) (hAG : ∀ v : vertexSet K, A v ≠ 0 → v.1 ∈ G) :
    laurentCoeff A P = laurentCoeff A Q := by
  unfold laurentCoeff
  split_ifs with hA
  · refine hPQ _ (hK _ hG _ fun n hn => ?_)
    simp only [Finset.mem_map, Finsupp.mem_support_iff, toNatExp_apply,
      Function.Embedding.coe_subtype] at hn
    obtain ⟨v, hv, rfl⟩ := hn
    exact hAG v fun h => hv (by simp [h])
  · rfl

/-- **Equality of fractions in the localized face ring.** For a simplicial complex `K` and a set
`T` of vertices, `p / x_T^u = q / x_T^w` in the localization of the face ring at `x_T` iff the
Laurent coefficients of `p / x_T^u` and `q / x_T^w` agree at every integer vector `a` whose
support together with `T` is a face of `K`. -/
theorem faceRingFrac_eq_faceRingFrac_iff (hK : IsSimplicialComplex K) {T : Finset ℕ}
    (hT : T ⊆ vertexSet K)
    (p q : MvPolynomial (vertexSet K) ℚ) (u w : ℕ) :
    faceRingFrac T p u = faceRingFrac T q w ↔ ∀ a : vertexSet K → ℤ, suppN a ∪ T ∈ K →
      laurentCoeff (a + (u : ℤ) • indZ K T) p = laurentCoeff (a + (w : ℤ) • indZ K T) q := by
  classical
  have hshift : ∀ (a : vertexSet K → ℤ) (k : ℕ) (P : MvPolynomial (vertexSet K) ℚ),
      laurentCoeff (a + (k : ℤ) • indZ K T) ((∏ n ∈ T, vertexVar K n) ^ k * P) =
        laurentCoeff a P := by
    intro a k P
    rw [prod_vertexVar_pow hT, ← cast_smul_indExp, laurentCoeff_monomial_mul]
  unfold faceRingFrac
  rw [mk_eq]
  constructor
  · rintro ⟨e, he⟩ a ha
    obtain ⟨r, e', he'⟩ := e.2
    simp only [Submonoid.smul_def, smul_faceRing_mk] at he
    have he2 := congrArg (fun z => Ideal.Quotient.mk (stanleyReisnerIdeal ℚ K) e' * z) he
    simp only [← map_mul] at he2
    rw [mk_eq_mk_iff hK] at he2
    have hrw : ∀ k (P : MvPolynomial (vertexSet K) ℚ),
        e' * ((e : MvPolynomial (vertexSet K) ℚ) * ((∏ n ∈ T, vertexVar K n) ^ k * P)) =
          (∏ n ∈ T, vertexVar K n) ^ (r + k) * P := by
      intro k P
      rw [pow_add, he']
      ring
    rw [hrw, hrw] at he2
    rw [← hshift (a + (u : ℤ) • indZ K T) (r + w), ← hshift (a + (w : ℤ) • indZ K T) (r + u)]
    have hidx : a + (u : ℤ) • indZ K T + ((r + w : ℕ) : ℤ) • indZ K T =
        a + (w : ℤ) • indZ K T + ((r + u : ℕ) : ℤ) • indZ K T := by
      funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [hidx]
    refine laurentCoeff_eq_lcoeff_of_coeff hK he2 ha fun v hv => ?_
    by_cases hvT : v.1 ∈ T
    · exact Finset.mem_union_right _ hvT
    · refine Finset.mem_union_left _ (mem_suppN.mpr ⟨v.2, ?_⟩)
      simpa [indZ, hvT] using hv
  · intro h
    refine ⟨⟨∏ n ∈ T, vertexVar K n, ⟨1, by simp⟩⟩, ?_⟩
    simp only [Submonoid.smul_def, smul_faceRing_mk]
    rw [mk_eq_mk_iff hK]
    intro b hb
    have hrw : ∀ k (P : MvPolynomial (vertexSet K) ℚ),
        (∏ n ∈ T, vertexVar K n) * ((∏ n ∈ T, vertexVar K n) ^ k * P) =
          (∏ n ∈ T, vertexVar K n) ^ (1 + k) * P := by
      intro k P; ring
    rw [hrw, hrw, ← laurentCoeff_natCast, ← laurentCoeff_natCast]
    set a : vertexSet K → ℤ := (fun v => (b v : ℤ)) - ((1 + u + w : ℕ) : ℤ) • indZ K T with ha
    have hb1 : (fun v => (b v : ℤ)) = a + (u : ℤ) • indZ K T + ((1 + w : ℕ) : ℤ) • indZ K T := by
      funext v; simp only [ha, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; ring
    have hb2 : (fun v => (b v : ℤ)) = a + (w : ℤ) • indZ K T + ((1 + u : ℕ) : ℤ) • indZ K T := by
      funext v; simp only [ha, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; ring
    conv_lhs => rw [hb1]
    conv_rhs => rw [hb2]
    rw [hshift, hshift]
    by_cases hTb : ∀ n ∈ T, ∃ h : n ∈ vertexSet K, b ⟨n, h⟩ ≠ 0
    · refine h a (hK _ hb _ fun n hn => ?_)
      have hbn : ∀ (v : vertexSet K), b v ≠ 0 →
          v.1 ∈ b.support.map (Function.Embedding.subtype _) :=
        fun v hv => Finset.mem_map.mpr ⟨v, Finsupp.mem_support_iff.mpr hv, rfl⟩
      rcases Finset.mem_union.mp hn with hn | hn
      · obtain ⟨hnV, hna⟩ := mem_suppN.mp hn
        by_cases hnT : n ∈ T
        · obtain ⟨h', hb'⟩ := hTb n hnT
          exact hbn _ hb'
        · refine hbn ⟨n, hnV⟩ fun h0 => hna ?_
          simp [ha, indZ, hnT, h0]
      · obtain ⟨h', hb'⟩ := hTb n hn
        exact hbn _ hb'
    · push Not at hTb
      obtain ⟨n, hnT, hn0⟩ := hTb
      have hnV := hT hnT
      rw [laurentCoeff_of_not_nonneg, laurentCoeff_of_not_nonneg]
      · intro h0
        have := h0 ⟨n, hnV⟩
        simp [ha, indZ, hnT, hn0 hnV] at this
        omega
      · intro h0
        have := h0 ⟨n, hnV⟩
        simp [ha, indZ, hnT, hn0 hnV] at this
        omega

end Cech

section Reps

variable {K : Finset (Finset ℕ)}

/-- Fractions with a common denominator add numerators. -/
theorem faceRingFrac_add (T : Finset ℕ) (p q : MvPolynomial (vertexSet K) ℚ) (t : ℕ) :
    faceRingFrac T p t + faceRingFrac T q t = faceRingFrac T (p + q) t := by
  unfold faceRingFrac
  rw [mk_add_mk, ← smul_add, mk_cancel_common_left, map_add]

/-- The fraction with numerator `0` is `0`. -/
theorem faceRingFrac_zero (T : Finset ℕ) (t : ℕ) :
    faceRingFrac T (0 : MvPolynomial (vertexSet K) ℚ) t = 0 := by
  unfold faceRingFrac
  rw [map_zero, zero_mk]

/-- Finite sums of fractions with a common denominator. -/
theorem faceRingFrac_sum {α : Type*} (s : Finset α) (T : Finset ℕ)
    (p : α → MvPolynomial (vertexSet K) ℚ)
    (t : ℕ) : ∑ j ∈ s, faceRingFrac T (p j) t = faceRingFrac T (∑ j ∈ s, p j) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [faceRingFrac_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, ih, faceRingFrac_add]

/-- Scalar multiplication of a fraction multiplies its numerator. -/
theorem smul_faceRingFrac (T : Finset ℕ) (r p : MvPolynomial (vertexSet K) ℚ) (t : ℕ) :
    r • faceRingFrac T p t = faceRingFrac T (r * p) t := by
  unfold faceRingFrac
  rw [smul'_mk, smul_faceRing_mk]

/-- Raising the exponent of the denominator: `p / x_T^t = x_T^k p / x_T^{t+k}`. -/
theorem faceRingFrac_raise (T : Finset ℕ) (p : MvPolynomial (vertexSet K) ℚ) (t k : ℕ) :
    faceRingFrac T p t = faceRingFrac T ((∏ n ∈ T, vertexVar K n) ^ k * p) (t + k) := by
  unfold faceRingFrac
  rw [← mk_cancel_common_left ⟨_, pow_mem_submonoid (vertexVar K) T k⟩, Submonoid.mk_smul,
    smul_faceRing_mk]
  congr 1
  apply Subtype.ext
  simp [pow_add, mul_comm]

/-- Every element of the localization of the face ring at `x_T` is a fraction `p / x_T^t`. -/
theorem exists_eq_faceRingFrac {T : Finset ℕ}
    (y : LocalizedModule (submonoid (vertexVar K) T) (faceRing ℚ K)) :
    ∃ p t, y = faceRingFrac T p t := by
  induction y using LocalizedModule.induction_on with
  | h n s =>
    obtain ⟨t, e, he⟩ := s.2
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective n
    refine ⟨e * p, t, ?_⟩
    unfold faceRingFrac
    rw [mk_eq]
    refine ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def, smul_faceRing_mk]
    congr 1
    rw [he]
    ring

/-- The components of a Čech cochain of the face ring at the sets of a finite family are fractions
with a common exponent. -/
theorem exists_common_faceRingFrac (c : Cochain (vertexVar K) (faceRing ℚ K))
    (s : Finset (Finset ℕ)) :
    ∃ t, ∀ S ∈ s, ∃ p, c S = faceRingFrac S p t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert S₀ s _ ih =>
    obtain ⟨t₁, h₁⟩ := ih
    obtain ⟨p₀, t₀, h₀⟩ := exists_eq_faceRingFrac (c S₀)
    refine ⟨t₀ + t₁, fun S hS => ?_⟩
    rcases Finset.mem_insert.mp hS with rfl | hS
    · exact ⟨_, h₀.trans (faceRingFrac_raise S p₀ t₀ t₁)⟩
    · obtain ⟨p, hp⟩ := h₁ S hS
      exact ⟨_, hp.trans ((faceRingFrac_raise S p t₁ t₀).trans (by rw [add_comm]))⟩

/-- For `v ∈ T`, the localization map sends `p / x_{T \ {v}}^t` to `x_v^t p / x_T^t`. -/
theorem restrict_faceRingFrac {T : Finset ℕ} {v : ℕ} (hv : v ∈ T) (p : MvPolynomial (vertexSet K) ℚ)
    (t : ℕ) :
    restrict (vertexVar K) (faceRing ℚ K) (Finset.erase_subset v T)
        (faceRingFrac (T.erase v) p t) =
      faceRingFrac T (vertexVar K v ^ t * p) t := by
  unfold faceRingFrac
  rw [restrict_mk]
  have hmem : vertexVar K v ^ t ∈ submonoid (vertexVar K) T :=
    ⟨t, pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hv) t⟩
  rw [← mk_cancel_common_left ⟨_, hmem⟩, Submonoid.mk_smul, smul_faceRing_mk]
  congr 1
  apply Subtype.ext
  simp only [Submonoid.coe_mul]
  rw [← mul_pow, Finset.mul_prod_erase _ _ hv]

/-- The Čech differential of a cochain of fractions `p_S / x_S^t` with a common exponent `t`. -/
theorem d_faceRingFrac {c : Cochain (vertexVar K) (faceRing ℚ K)}
    {p : Finset ℕ → MvPolynomial (vertexSet K) ℚ} {t : ℕ}
    (hc : ∀ S ⊆ vertexSet K, c S = faceRingFrac S (p S) t) {T : Finset ℕ}
    (hT : T ⊆ vertexSet K) :
    d (vertexVar K) (faceRing ℚ K) c T =
      faceRingFrac T (∑ v ∈ T, (sign v T : MvPolynomial (vertexSet K) ℚ) *
        (vertexVar K v ^ t * p (T.erase v))) t := by
  rw [d_apply, ← faceRingFrac_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [hc _ ((Finset.erase_subset v T).trans hT), restrict_faceRingFrac hv, smul_faceRingFrac]

end Reps

end MathlibExt.Combinatorics.StanleyReisner

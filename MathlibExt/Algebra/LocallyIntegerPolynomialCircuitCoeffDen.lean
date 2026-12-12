/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Ideal.Span
public import MathlibExt.Algebra.Polynomial.FactorialEvalBound
public import MathlibExt.Algebra.Polynomial.InterpolationPolyExchange
public import MathlibExt.Algebra.Polynomial.LocallyIntegerPolynomial
public import MathlibExt.Algebra.Polynomial.LowDegreeInterpolant
public import MathlibExt.Data.Nat.ProgressionIntersection

/-!
# Denominator of the top coefficient on a circuit

The top interpolation coefficient of a circuit has a nontrivial denominator that divides
all differences of its nodes. A function `f : ℤ → ℤ` that is locally integer polynomial on
both of two intersecting arithmetic progressions with nonnegative starts and positive steps
is also locally integer polynomial on their union. On a subset of the integers with finite
complement, a function is locally integer polynomial if and only if each point has a cofinite
neighborhood within that subset on which the function is locally integer polynomial.

## References

- Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025), Article A41,
  pp. 1–16, https://doi.org/10.5281/zenodo.15283731. The circuit statement is Lemma 7 (p. 11).
  Corollary 6 (p. 15) uses Lemma 9 (p. 15); the integer-cofinite case of Corollary 4 (p. 14)
  uses the fact that every infinite progression meets every cofinite set infinitely often.
  Both gluing results use the two-set argument in the proof of Theorem 9 (p. 13), with the
  exchange formula from Lemma 6 (p. 11) and integrality of low-degree interpolants from Lemma 2.
-/

open Polynomial

namespace MetaMathlibExt

private theorem interpolationPoly_sub_erase (f : ℤ → ℤ) (S : Finset ℤ) {a : ℤ}
    (ha : a ∈ S) :
    interpolationPoly S f -
      C ((interpolationPoly S f).coeff (S.card - 1)) *
        Lagrange.nodal (S.erase a) (fun z : ℤ => (z : ℚ)) =
      interpolationPoly (S.erase a) f := by
  have hcard : (S.erase a).card = S.card - 1 := Finset.card_erase_of_mem ha
  refine eq_of_degrees_lt_of_eval_index_eq (S.erase a)
    (v := fun z : ℤ => (z : ℚ)) Int.cast_injective.injOn ?_
    (degree_interpolationPoly_lt _ _) ?_
  · rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_sub, coeff_C_mul]
    rcases hm.eq_or_lt with rfl | hlt
    · have hmonic : (Lagrange.nodal (S.erase a) fun z : ℤ => (z : ℚ)).coeff
          (S.erase a).card = 1 := by
        simpa only [Lagrange.natDegree_nodal] using
          (Lagrange.nodal_monic (s := S.erase a) (v := fun z : ℤ => (z : ℚ))).coeff_natDegree
      rw [hmonic, hcard, mul_one, sub_self]
    · have hP : (interpolationPoly S f).coeff m = 0 := by
        apply coeff_eq_zero_of_degree_lt
        refine (degree_interpolationPoly_lt S f).trans_le ?_
        have hpos := Finset.card_pos.mpr ⟨a, ha⟩
        exact_mod_cast (by omega : S.card ≤ m)
      have hN : (Lagrange.nodal (S.erase a) fun z : ℤ => (z : ℚ)).coeff m = 0 := by
        apply coeff_eq_zero_of_degree_lt
        rw [Lagrange.degree_nodal]
        exact_mod_cast hlt
      rw [hP, hN, mul_zero, sub_zero]
  · intro z hz
    rw [eval_sub, eval_mul, eval_C, Lagrange.eval_nodal_at_node hz, mul_zero, sub_zero,
      eval_interpolationPoly f (Finset.mem_of_mem_erase hz), eval_interpolationPoly f hz]

-- One integral erasure and an integral top coefficient recover the full interpolant.
private theorem interpolationPoly_mem_lifts_of_erase (f : ℤ → ℤ) (S : Finset ℤ) {a : ℤ}
    (ha : a ∈ S) (hS : interpolationPoly (S.erase a) f ∈ Polynomial.lifts (Int.castRingHom ℚ))
    {c : ℤ} (hc : (c : ℚ) = (interpolationPoly S f).coeff (S.card - 1)) :
    interpolationPoly S f ∈ Polynomial.lifts (Int.castRingHom ℚ) := by
  obtain ⟨p, hp⟩ := (mem_lifts _).mp hS
  refine (mem_lifts _).mpr ⟨p + C c * Lagrange.nodal (S.erase a) id, ?_⟩
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hp]
  have hmap : (Lagrange.nodal (S.erase a) id : ℤ[X]).map (Int.castRingHom ℚ) =
      Lagrange.nodal (S.erase a) (fun z : ℤ => (z : ℚ)) := by
    simp [Lagrange.nodal, Polynomial.map_prod]
  change _ + C (c : ℚ) * _ = _
  rw [hmap, hc, ← interpolationPoly_sub_erase f S ha, sub_add_cancel]

@[expose] public section

/-- **Denominator of the top coefficient on a circuit.** Let $f : \mathbb{Z} \to \mathbb{Z}$, and
for a finite set $Y \subseteq \mathbb{Z}$ write $f_Y \in \mathbb{Q}[x]$ for the interpolation
polynomial of $f$ on $Y$. Let $X \subseteq \mathbb{Z}$ be a finite circuit for $f$: $f_X$ does not
have integer coefficients, but $f_{X \setminus \{a\}}$ has integer coefficients for every
$a \in X$. Let $c$ be the coefficient of $x^{|X|-1}$ in $f_X$ and let $q \ge 1$ be the denominator
of $c$ in lowest terms. Then $q \ne 1$, so $c$ is not an integer, and $q$ divides $a - b$ for all
$a, b \in X$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Lemma 7 (`integers-2025-A41-lem-7`), with the circuit definition preceding it. -/
public theorem circuit_coeff_den (f : ℤ → ℤ) (X : Finset ℤ)
    (hX : interpolationPoly X f ∉ Polynomial.lifts (Int.castRingHom ℚ))
    (hmin : ∀ a ∈ X, interpolationPoly (X.erase a) f ∈ Polynomial.lifts (Int.castRingHom ℚ)) :
    ((interpolationPoly X f).coeff (X.card - 1)).den ≠ 1 ∧
      ∀ a ∈ X, ∀ b ∈ X, (((interpolationPoly X f).coeff (X.card - 1)).den : ℤ) ∣ a - b := by
  have hne : X.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hX
    exact hX (by simp [interpolationPoly, Lagrange.interpolate])
  obtain ⟨a₀, ha₀⟩ := hne
  constructor
  · intro hc
    have hcint : (Int.castRingHom ℚ) ((interpolationPoly X f).coeff (X.card - 1)).num =
        (interpolationPoly X f).coeff (X.card - 1) := Rat.intCast_num_of_den_eq_one hc
    exact hX (interpolationPoly_mem_lifts_of_erase f X ha₀ (hmin a₀ ha₀) hcint)
  · intro a ha b hb
    by_cases hab : a = b
    · simp [hab]
    let S := (X.erase a).erase b
    have hb' : b ∈ X.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩
    have hSa : a ∉ S := by simp [S]
    have hSb : b ∉ S := by simp [S]
    have hBa : insert b S = X.erase a := Finset.insert_erase hb'
    have hAB : insert a (insert b S) = X := by rw [hBa, Finset.insert_erase ha]
    have hAa : insert a S = X.erase b := by
      dsimp [S]
      rw [Finset.erase_right_comm, Finset.insert_erase (Finset.mem_erase.mpr ⟨hab, ha⟩)]
    have hcard : S.card + 1 = X.card - 1 := by
      have h₁ := Finset.card_erase_of_mem ha
      have h₂ := Finset.card_erase_of_mem hb'
      have hpos := Finset.card_pos.mpr ⟨b, hb'⟩
      dsimp [S]
      omega
    have hex := interpolationPoly_exchange S hSa hSb f
    rw [hAB, hAa, hBa, hcard] at hex
    have hN : (∏ z ∈ S, (Polynomial.X - C (z : ℚ))).coeff S.card = 1 := by
      simpa only [← Lagrange.nodal_eq, Lagrange.natDegree_nodal] using
        (Lagrange.nodal_monic (s := S) (v := fun z : ℤ => (z : ℚ))).coeff_natDegree
    have hcoeff := congrArg (fun p : ℚ[X] => p.coeff S.card) hex
    rw [coeff_add, coeff_C_mul, hN, mul_one] at hcoeff
    obtain ⟨u, hu⟩ := (lifts_iff_coeff_lifts _).mp (hmin b hb) S.card
    obtain ⟨v, hv⟩ := (lifts_iff_coeff_lifts _).mp (hmin a ha) S.card
    change (u : ℚ) = _ at hu
    change (v : ℚ) = _ at hv
    have hmul : (interpolationPoly X f).coeff (X.card - 1) * ((a - b : ℤ) : ℚ) =
        ((u - v : ℤ) : ℚ) := by
      rw [Int.cast_sub, Int.cast_sub, hu, hv]
      exact (eq_sub_iff_add_eq).mpr (by simpa only [add_comm] using hcoeff.symm)
    have hdiff : ((a - b : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hab)
    have hc : (interpolationPoly X f).coeff (X.card - 1) = Rat.divInt (u - v) (a - b) := by
      rw [Rat.divInt_eq_div]
      exact (eq_div_iff hdiff).mpr hmul
    rw [hc]
    exact Rat.den_dvd _ _

end

private theorem interpolationPoly_mem_lifts_of_lip {U : Set ℤ} {f : ℤ → ℤ}
    (hf : U.domRestrict f ∈ lipSubring U) (S : Finset ℤ) (hS : (S : Set ℤ) ⊆ U) :
    interpolationPoly S f ∈ Polynomial.lifts (Int.castRingHom ℚ) := by
  classical
  obtain ⟨p, hp⟩ := mem_lipSubring_iff.mp hf (S.subtype (· ∈ U))
  refine mem_lifts_of_degree_lt_of_eval_eq S _ (degree_interpolationPoly_lt S f) p fun x hx ↦ ?_
  rw [eval_interpolationPoly f hx]
  exact congrArg (fun z : ℤ ↦ (z : ℚ)) (hp ⟨x, hS hx⟩ (Finset.mem_subtype.mpr hx)).symm

-- Apply the exchange formula to (a,b), (a,w), and (b,w), all on the same base Y.
-- Comparing the coefficient of degree Y.card cancels the common monic nodal polynomial.
private theorem topCoeff_integral_of_replacement (f : ℤ → ℤ) (Y : Finset ℤ) {a b w m : ℤ}
    (ha : a ∉ Y) (hb : b ∉ Y) (hw : w ∉ Y) (hab : a ≠ b) (hm : w = a + (b - a) * m)
    (hAw : interpolationPoly (insert a (insert w Y)) f ∈ Polynomial.lifts (Int.castRingHom ℚ))
    (hBw : interpolationPoly (insert b (insert w Y)) f ∈ Polynomial.lifts (Int.castRingHom ℚ)) :
    ∃ c : ℤ, (c : ℚ) = (interpolationPoly (insert a (insert b Y)) f).coeff (Y.card + 1) := by
  have hN : (∏ z ∈ Y, (Polynomial.X - C (z : ℚ))).coeff Y.card = 1 := by
    simpa only [← Lagrange.nodal_eq, Lagrange.natDegree_nodal] using
      (Lagrange.nodal_monic (s := Y) (v := fun z : ℤ ↦ (z : ℚ))).coeff_natDegree
  have exchange {u v : ℤ} (hu : u ∉ Y) (hv : v ∉ Y) :
      (interpolationPoly (insert u Y) f).coeff Y.card =
        (interpolationPoly (insert v Y) f).coeff Y.card +
          (interpolationPoly (insert u (insert v Y)) f).coeff (Y.card + 1) * ((u : ℚ) - v) := by
    simpa only [coeff_add, coeff_C_mul, hN, mul_one] using
      congrArg (fun p : ℚ[X] ↦ p.coeff Y.card) (interpolationPoly_exchange Y hu hv f)
  obtain ⟨s, hs⟩ := (lifts_iff_coeff_lifts _).mp hAw (Y.card + 1)
  obtain ⟨t, ht⟩ := (lifts_iff_coeff_lifts _).mp hBw (Y.card + 1)
  change (s : ℚ) = _ at hs
  change (t : ℚ) = _ at ht
  have hAB := exchange ha hb
  have hAW := exchange ha hw
  have hBW := exchange hb hw
  have hwq : (w : ℚ) = a + ((b : ℚ) - a) * m := by exact_mod_cast hm
  rw [← hs, hwq] at hAW
  rw [← ht, hwq] at hBW
  refine ⟨s * m - t * (m - 1), ?_⟩
  push_cast
  apply mul_right_cancel₀ (sub_ne_zero.mpr (Int.cast_injective.ne hab : (a : ℚ) ≠ b))
  linear_combination hAB - hAW + hBW

/-- **Gluing locally integer polynomial functions on two sets.** Let $U,V \subseteq \mathbb{Z}$
and let $f : \mathbb{Z} \to \mathbb{Z}$ be locally integer polynomial on each set. Suppose that
for every $a \in U$ and $b \in V$ with $a \ne b$, the intersection $U \cap V$ contains infinitely
many points of the progression $a+(b-a)\mathbb{Z}$. Then $f$ is locally integer polynomial on
$U \cup V$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025), Article A41,
the two-set argument in the proof of Theorem 9 (p. 13). -/
public theorem lip_union_of_infinite_progression_intersections {U V : Set ℤ} (f : ℤ → ℤ)
    (hU : U.domRestrict f ∈ lipSubring U) (hV : V.domRestrict f ∈ lipSubring V)
    (hUV : ∀ a ∈ U, ∀ b ∈ V, a ≠ b →
      (U ∩ V ∩ {w | ∃ m : ℤ, w = a + (b - a) * m}).Infinite) :
    (U ∪ V).domRestrict f ∈ lipSubring (U ∪ V) := by
  classical
  let outside (S : Finset ℤ) := S.filter (· ∉ U ∩ V)
  have integral (S : Finset ℤ) (hS : (S : Set ℤ) ⊆ U ∪ V) :
      interpolationPoly S f ∈ Polynomial.lifts (Int.castRingHom ℚ) := by
    induction S using (measure fun S ↦ (outside S).card).wf.induction with
    | h S ih =>
      by_cases hSU : (S : Set ℤ) ⊆ U
      · exact interpolationPoly_mem_lifts_of_lip hU S hSU
      by_cases hSV : (S : Set ℤ) ⊆ V
      · exact interpolationPoly_mem_lifts_of_lip hV S hSV
      obtain ⟨a, haS, haV⟩ := Set.not_subset.mp hSV
      obtain ⟨b, hbS, hbU⟩ := Set.not_subset.mp hSU
      have haU : a ∈ U := (hS haS).resolve_right haV
      have hbV : b ∈ V := (hS hbS).resolve_left hbU
      have hab : a ≠ b := fun h ↦ haV (h ▸ hbV)
      obtain ⟨w, ⟨hwUV, m, hm⟩, hwS⟩ :=
        (hUV a haU b hbV hab).exists_notMem_finite S.finite_toSet
      have smaller {d : ℤ} (hdS : d ∈ S) (hd : d ∉ U ∩ V) {T : Finset ℤ}
          (hT : T ⊆ insert w (S.erase d)) : (outside T).card < (outside S).card := by
        refine (Finset.card_le_card (t := (outside S).erase d) ?_).trans_lt
          (Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨hdS, hd⟩))
        intro x hx
        obtain ⟨hxT, hxUV⟩ := Finset.mem_filter.mp hx
        rcases Finset.mem_insert.mp (hT hxT) with rfl | hxS
        · exact (hxUV hwUV).elim
        obtain ⟨hxd, hxS⟩ := Finset.mem_erase.mp hxS
        exact Finset.mem_erase.mpr ⟨hxd, Finset.mem_filter.mpr ⟨hxS, hxUV⟩⟩
      have support (d : ℤ) : (↑(insert w (S.erase d)) : Set ℤ) ⊆ U ∪ V := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Or.inl hwUV.1
        · exact hS (Finset.mem_of_mem_erase hx)
      have hErase : interpolationPoly (S.erase a) f ∈ Polynomial.lifts (Int.castRingHom ℚ) :=
        ih _ (smaller haS (fun h ↦ haV h.2) (Finset.subset_insert _ _))
          ((Finset.coe_subset.mpr (Finset.subset_insert _ _)).trans (support a))
      have hReplaceA := ih (insert w (S.erase a)) (smaller haS (fun h ↦ haV h.2) Finset.Subset.rfl)
        (support a)
      have hReplaceB := ih (insert w (S.erase b)) (smaller hbS (fun h ↦ hbU h.1) Finset.Subset.rfl)
        (support b)
      let Y := (S.erase a).erase b
      have haY : a ∉ Y := by simp [Y]
      have hbY : b ∉ Y := by simp [Y]
      have hwY : w ∉ Y := fun h ↦ hwS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      have hYa : insert a Y = S.erase b := by
        dsimp only [Y]
        rw [Finset.erase_right_comm, Finset.insert_erase (Finset.mem_erase.mpr ⟨hab, haS⟩)]
      have hYb : insert b Y = S.erase a :=
        Finset.insert_erase (Finset.mem_erase.mpr ⟨hab.symm, hbS⟩)
      have hS_eq : insert a (insert b Y) = S := by rw [hYb, Finset.insert_erase haS]
      rw [← hYa, Finset.insert_comm] at hReplaceB
      rw [← hYb, Finset.insert_comm] at hReplaceA
      obtain ⟨c, hc⟩ := topCoeff_integral_of_replacement f Y haY hbY hwY hab hm hReplaceB hReplaceA
      have hcard : S.card - 1 = Y.card + 1 := by
        rw [← hS_eq, Finset.card_insert_of_notMem (by simp [hab, haY]),
          Finset.card_insert_of_notMem hbY]
        omega
      rw [hS_eq] at hc
      exact interpolationPoly_mem_lifts_of_erase f S haS hErase (by simpa only [hcard] using hc)
  rw [mem_lipSubring_iff]
  intro T
  let S := T.map (Function.Embedding.subtype (· ∈ U ∪ V))
  obtain ⟨p, hp⟩ := (mem_lifts _).mp (integral S (Finset.map_subtype_subset T))
  refine ⟨p, fun x hx ↦ ?_⟩
  have hxS : (x : ℤ) ∈ S := Finset.mem_map_of_mem _ hx
  have h := eval_interpolationPoly f hxS
  rw [← hp, eval_intCast_map] at h
  change ((p.eval (x : ℤ) : ℤ) : ℚ) = (f (x : ℤ) : ℚ) at h
  exact Int.cast_injective h

private theorem image_natProgression (a d : ℕ) :
    (Nat.cast : ℕ → ℤ) '' {x | ∃ n : ℕ, x = a + d * n} =
      ({x | ∃ n : ℕ, x = a + d * n} : Set ℤ) := by
  ext z
  constructor
  · rintro ⟨x, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, by push_cast; rfl⟩
  · rintro ⟨n, hz⟩
    exact ⟨a + d * n, ⟨n, rfl⟩, by push_cast; exact hz.symm⟩

/-- **Gluing LIP functions on two intersecting progressions.** Let $a_1, a_2 \ge 0$ and
$d_1, d_2 \ge 1$ be integers, let $U_i = \{a_i + d_i n : n \in \mathbb{Z}, n \ge 0\}$ for
$i = 1, 2$, and suppose $U_1 \cap U_2$ is nonempty. If $f : \mathbb{Z} \to \mathbb{Z}$ restricts
to an element of $\mathrm{LIP}(U_1)$ on $U_1$ and to an element of $\mathrm{LIP}(U_2)$ on $U_2$,
then the restriction of $f$ to $U_1 \cup U_2$ lies in $\mathrm{LIP}(U_1 \cup U_2)$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Corollary 6 (`integers-2025-A41-cor-6`). -/
public theorem lip_union_natProgression (a₁ a₂ d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (f : ℤ → ℤ)
    (hne : ({x | ∃ n : ℕ, x = a₁ + d₁ * n} ∩ {x | ∃ n : ℕ, x = a₂ + d₂ * n} : Set ℤ).Nonempty)
    (h₁ : ({x | ∃ n : ℕ, x = a₁ + d₁ * n} : Set ℤ).domRestrict f ∈
      lipSubring {x | ∃ n : ℕ, x = a₁ + d₁ * n})
    (h₂ : ({x | ∃ n : ℕ, x = a₂ + d₂ * n} : Set ℤ).domRestrict f ∈
      lipSubring {x | ∃ n : ℕ, x = a₂ + d₂ * n}) :
    ({x | ∃ n : ℕ, x = a₁ + d₁ * n} ∪ {x | ∃ n : ℕ, x = a₂ + d₂ * n} : Set ℤ).domRestrict f ∈
      lipSubring ({x | ∃ n : ℕ, x = a₁ + d₁ * n} ∪ {x | ∃ n : ℕ, x = a₂ + d₂ * n}) := by
  have hinj : Function.Injective (Nat.cast : ℕ → ℤ) := Nat.cast_injective
  rw [← image_natProgression, ← image_natProgression, ← Set.image_inter hinj,
    Set.image_nonempty] at hne
  refine lip_union_of_infinite_progression_intersections f h₁ h₂ ?_
  intro x hx y hy hxy
  rw [← image_natProgression] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  have hab' : a ≠ b := fun h ↦ hxy (congrArg (Nat.cast : ℕ → ℤ) h)
  have h := natProgression_inter_infinite a₁ a₂ d₁ d₂ a b hd₁ hd₂ ha hb hne hab'
  refine (h.image hinj.injOn).mono ?_
  rintro _ ⟨w, ⟨⟨hw₁, hw₂⟩, n, hwn⟩, rfl⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [← image_natProgression]
    exact Set.mem_image_of_mem _ hw₁
  · rw [← image_natProgression]
    exact Set.mem_image_of_mem _ hw₂
  rcases lt_or_gt_of_ne hab' with hab | hab
  · refine ⟨(n : ℤ), ?_⟩
    rw [min_eq_left hab.le, max_eq_right hab.le] at hwn
    rw [hwn, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hab.le]
  · refine ⟨1 - (n : ℤ), ?_⟩
    rw [min_eq_right hab.le, max_eq_left hab.le] at hwn
    rw [hwn, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hab.le]
    ring

/-- **Locally integer polynomial functions on cofinite subsets of the integers.** Let
$U \subseteq \mathbb{Z}$ have finite complement, let $f : \mathbb{Z} \to \mathbb{Z}$, and for
$S \subseteq \mathbb{Z}$ write $\mathrm{LIP}(S)$ for the ring of locally integer polynomial (LIP)
functions $S \to \mathbb{Z}$. Then the restriction of $f$ to $U$ lies in $\mathrm{LIP}(U)$ if and
only if every $a \in U$ lies in some $W \subseteq U$ with finite complement in $\mathbb{Z}$ such
that the restriction of $f$ to $W$ lies in $\mathrm{LIP}(W)$.

In the cofinite topology on $\mathbb{Z}$ the nonempty open sets are the sets with finite
complement, so this says that a function which is LIP on an open neighbourhood of each point of
a nonempty open set $U$ is LIP on $U$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Corollary 4 (`integers-2025-A41-cor-4`). -/
public theorem lip_sheaf_cofinite_int (U : Set ℤ) (hU : Uᶜ.Finite) (f : ℤ → ℤ) :
    (∀ a ∈ U, ∃ W ⊆ U, a ∈ W ∧ Wᶜ.Finite ∧ W.domRestrict f ∈ lipSubring W) ↔
      U.domRestrict f ∈ lipSubring U := by
  classical
  constructor
  · intro h
    rw [mem_lipSubring_iff]
    intro S
    have hUne : U.Nonempty := (by simpa using hU.infinite_compl : U.Infinite).nonempty
    obtain ⟨a, ha⟩ := hUne
    obtain ⟨W₀, _, _, hW₀fin, hW₀lip⟩ := h a ha
    have cover (T : Finset U) : ∃ W : Set ℤ, Wᶜ.Finite ∧
        W.domRestrict f ∈ lipSubring W ∧ ∀ x ∈ T, (x : ℤ) ∈ W := by
      induction T using Finset.induction_on with
      | empty => exact ⟨W₀, hW₀fin, hW₀lip, by simp⟩
      | insert x T _ ih =>
        obtain ⟨V, hVfin, hVlip, hVT⟩ := ih
        obtain ⟨W, _, hxW, hWfin, hWlip⟩ := h x x.property
        have hVW : (V ∪ W)ᶜ.Finite :=
          hVfin.subset (Set.compl_subset_compl.mpr Set.subset_union_left)
        refine ⟨V ∪ W, hVW, lip_union_of_infinite_progression_intersections f hVlip hWlip ?_, ?_⟩
        · intro b _ c _ hbc
          have hinj : Function.Injective (fun n : ℤ => b + (c - b) * n) :=
            fun _ _ hEq => mul_left_cancel₀ (sub_ne_zero.mpr hbc.symm) (add_left_cancel hEq)
          refine ((Set.infinite_range_of_injective hinj).sdiff (hVfin.union hWfin)).mono ?_
          rintro _ ⟨⟨n, rfl⟩, hn⟩
          have hmem := not_or.mp hn
          exact ⟨⟨not_not.mp hmem.1, not_not.mp hmem.2⟩, n, rfl⟩
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact Or.inr hxW
          · exact Or.inl (hVT y hy)
    obtain ⟨W, _, hWlip, hWS⟩ := cover S
    let e : {x // x ∈ S} ↪ W :=
      ⟨fun x => ⟨(x.val : ℤ), hWS x.val x.property⟩,
        fun _ _ hEq => Subtype.ext (Subtype.ext (congrArg (fun z : W => (z : ℤ)) hEq))⟩
    obtain ⟨p, hp⟩ := mem_lipSubring_iff.mp hWlip (S.attach.map e)
    exact ⟨p, fun x hx => hp (e ⟨x, hx⟩) (Finset.mem_map_of_mem _ (Finset.mem_attach _ _))⟩
  · intro h a ha
    exact ⟨U, Set.Subset.rfl, ha, hU, h⟩

end MetaMathlibExt

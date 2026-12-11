/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.JacobiAgreementCoprimeLift
import MathlibExt.NumberTheory.UnitWeightedZeroSumPrimePower
import MathlibExt.NumberTheory.QuadraticResidueWeightedZeroSumConstants
import MathlibExt.NumberTheory.UnitSquareThreeSumset

/-!
# Consecutive Jacobi–Legendre weighted zero sums

For distinct primes at least seven, the Jacobi–Legendre agreement weights have
consecutive zero-sum constant six. The proof uses Chinese remainder coordinates
and the unit and unit-square weighted zero-sum results over the prime fields.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to
the Jacobi Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7
(arXiv:2111.14477), Theorem 36 (`jis-2024-24.1.7-thm-36`).
-/

namespace MetaMathlibExt

private lemma agreement_square_reduction {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : ZMod (p * q)) (hx : x ∈ jacobiEqSet (p * q) p) :
    ZMod.castHom (dvd_mul_left q p) (ZMod q) x ∈ squareSet q := by
  let f := ZMod.castHom (dvd_mul_right p q) (ZMod p)
  let g := ZMod.castHom (dvd_mul_left q p) (ZMod q)
  obtain ⟨hu, hj⟩ := mem_jacobiEqSet_iff.mp hx
  have hpj : jacobiSym x.val p ≠ 0 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, ne_eq, legendreSym.eq_zero_iff,
      Int.cast_natCast]
    simpa only [f, ZMod.castHom_apply, ZMod.cast_eq_val] using (hu.map f).ne_zero
  have hqj : jacobiSym x.val q = 1 := by
    rw [jacobiSym.mul_right] at hj
    exact mul_left_cancel₀ hpj (hj.trans (mul_one _).symm)
  have hsq : IsSquare (g x) := by
    simpa only [g, ZMod.castHom_apply, ZMod.cast_eq_val, Int.cast_natCast] using
      ZMod.isSquare_of_jacobiSym_eq_one hqj
  obtain ⟨r, hr⟩ := hsq
  exact mem_squareSet_iff.mpr ⟨(hu.map g).ne_zero, r, by simpa only [sq] using hr⟩

private lemma lift_interval_weights {p q k : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hcop : p.Coprime q) (x : Fin k → ZMod (p * q)) (s t : Fin k) (hst : s ≤ t)
    (a : Fin k → ZMod p) (b : Fin k → ZMod q)
    (ha : ∀ i ∈ Finset.Icc s t, IsUnit (a i))
    (hb : ∀ i ∈ Finset.Icc s t, ∃ r : ZMod q, IsUnit r ∧ r ^ 2 = b i)
    (hs : ∑ i ∈ Finset.Icc s t,
      a i * ZMod.castHom (dvd_mul_right p q) (ZMod p) (x i) = 0)
    (ht : ∑ i ∈ Finset.Icc s t,
      b i * ZMod.castHom (dvd_mul_left q p) (ZMod q) (x i) = 0) :
    ∃ s t : Fin k, s ≤ t ∧ ∃ w : Fin k → ZMod (p * q),
      (∀ i ∈ Finset.Icc s t, w i ∈ jacobiEqSet (p * q) p) ∧
        ∑ i ∈ Finset.Icc s t, w i * x i = 0 := by
  let f := ZMod.castHom (dvd_mul_right p q) (ZMod p)
  let g := ZMod.castHom (dvd_mul_left q p) (ZMod q)
  let e := ZMod.chineseRemainder hcop
  have he : e.toRingHom = f.prod g := Subsingleton.elim _ _
  let w (i : Fin k) := e.symm (a i, b i)
  have hw (i : Fin k) : f (w i) = a i ∧ g (w i) = b i := by
    have h := e.apply_symm_apply (a i, b i)
    change e.toRingHom (w i) = (a i, b i) at h
    rw [he] at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  refine ⟨s, t, hst, w, ?_, ?_⟩
  · intro i hi
    obtain ⟨r, hr, hrb⟩ := hb i hi
    have hbu : IsUnit (b i) := hrb ▸ hr.pow 2
    have hwu : IsUnit (w i) := by
      apply (Prod.isUnit_iff.mpr ⟨ha i hi, hbu⟩).map e.symm.toRingHom
    have hval : ((w i).val : ZMod q) = b i := by
      simpa only [g, ZMod.castHom_apply, ZMod.cast_eq_val] using (hw i).2
    have hjq : jacobiSym (w i).val q = 1 := by
      rw [← jacobiSym.legendreSym.to_jacobiSym]
      apply (legendreSym.eq_one_iff' q ?_).mpr
      · rw [hval, ← hrb]
        exact IsSquare.sq r
      · rw [hval]
        exact hbu.ne_zero
    exact mem_jacobiEqSet_iff.mpr ⟨hwu, by rw [jacobiSym.mul_right, hjq, mul_one]⟩
  · apply e.injective
    change e.toRingHom (∑ i ∈ Finset.Icc s t, w i * x i) = e.toRingHom 0
    rw [he]
    apply Prod.ext
    · change f (∑ i ∈ Finset.Icc s t, w i * x i) = f 0
      simpa only [map_sum, map_mul, (hw _).1, map_zero] using hs
    · change g (∑ i ∈ Finset.Icc s t, w i * x i) = g 0
      simpa only [map_sum, map_mul, (hw _).2, map_zero] using ht

private lemma interval_of_embedding {n k m : ℕ} (A : Set (ZMod n))
    (x : Fin k → ZMod n) (f : Fin m ↪ Fin k) (hf : Monotone f)
    (hmap : ∀ s t, (Finset.Icc s t).map f = Finset.Icc (f s) (f t))
    (h : ∃ s t : Fin m, s ≤ t ∧ ∃ a : Fin m → ZMod n,
      (∀ i ∈ Finset.Icc s t, a i ∈ A) ∧ ∑ i ∈ Finset.Icc s t, a i * x (f i) = 0) :
    ∃ s t : Fin k, s ≤ t ∧ ∃ a : Fin k → ZMod n,
      (∀ i ∈ Finset.Icc s t, a i ∈ A) ∧ ∑ i ∈ Finset.Icc s t, a i * x i = 0 := by
  classical
  obtain ⟨s, t, hst, a, ha, hs⟩ := h
  let b := Function.extend f a (fun _ => 1)
  have hb (i : Fin m) : b (f i) = a i := f.injective.extend_apply a _ i
  refine ⟨f s, f t, hf hst, b, ?_, ?_⟩
  · intro j hj
    rw [← hmap] at hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    rw [hb]
    exact ha i hi
  · simpa only [← hmap, Finset.sum_map, hb] using hs

private lemma shifted_interval {k m d : ℕ} (hd : d + m ≤ k) (s t : Fin m) :
    (Finset.Icc s t).map ((Fin.natAddEmb d).trans (Fin.castLEEmb hd)) =
      Finset.Icc (Fin.castLE hd (s.natAdd d)) (Fin.castLE hd (t.natAdd d)) := by
  rw [← Finset.map_map, Fin.map_natAddEmb_Icc, Fin.map_castLEEmb_Icc]

private lemma zero_projection_triple {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hq2 : q ≠ 2) (hcop : p.Coprime q) (x : Fin 3 → ZMod (p * q))
    (hx : ∀ i, ZMod.castHom (dvd_mul_right p q) (ZMod p) (x i) = 0) :
    ∃ s t : Fin 3, s ≤ t ∧ ∃ a : Fin 3 → ZMod (p * q),
      (∀ i ∈ Finset.Icc s t, a i ∈ jacobiEqSet (p * q) p) ∧
        ∑ i ∈ Finset.Icc s t, a i * x i = 0 := by
  obtain ⟨s, t, hst, b, hb, hs⟩ :=
    (quadratic_residue_weighted_zero_sum_constants q Fact.out hq2).1.1.2
      (fun i => ZMod.castHom (dvd_mul_left q p) (ZMod q) (x i))
  exact lift_interval_weights hcop x s t hst (fun _ => 1) b
    (fun _ _ => isUnit_one) hb (by simp only [hx, mul_zero, Finset.sum_const_zero]) hs

private lemma zero_projection_pair {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hcop : p.Coprime q) (x : Fin 2 → ZMod (p * q))
    (hx : ∀ i, ZMod.castHom (dvd_mul_left q p) (ZMod q) (x i) = 0) :
    ∃ s t : Fin 2, s ≤ t ∧ ∃ a : Fin 2 → ZMod (p * q),
      (∀ i ∈ Finset.Icc s t, a i ∈ jacobiEqSet (p * q) p) ∧
        ∑ i ∈ Finset.Icc s t, a i * x i = 0 := by
  classical
  let f := ZMod.castHom (dvd_mul_right p q) (ZMod p)
  by_cases hz : ∃ i, f (x i) = 0
  · obtain ⟨i, hi⟩ := hz
    exact lift_interval_weights hcop x i i le_rfl (fun _ => 1) (fun _ => 1)
      (fun _ _ => isUnit_one) (fun _ _ => ⟨1, isUnit_one, one_pow _⟩)
      (by simpa only [Finset.Icc_self, Finset.sum_singleton, one_mul] using hi)
      (by simp only [hx, mul_zero, Finset.sum_const_zero])
  have hn (i) : f (x i) ≠ 0 := fun h => hz ⟨i, h⟩
  let a : Fin 2 → ZMod p := ![f (x 1), -f (x 0)]
  apply lift_interval_weights hcop x 0 1 (by decide) a (fun _ => 1)
  · intro i _
    fin_cases i
    · exact isUnit_iff_ne_zero.mpr (hn 1)
    · exact (isUnit_iff_ne_zero.mpr (hn 0)).neg
  · exact fun _ _ => ⟨1, isUnit_one, one_pow _⟩
  · have hI : Finset.Icc (0 : Fin 2) 1 = Finset.univ := by decide
    rw [hI]
    simp [Fin.sum_univ_two, a, f, mul_comm]
  · simp only [hx, mul_zero, Finset.sum_const_zero]

private lemma sparse_triple (P : Fin 6 → Prop) [DecidablePred P]
    (h : (Finset.univ.filter P).card < 2) :
    ∃ d : ℕ, ∃ hd : d + 3 ≤ 6, ∀ i : Fin 3, ¬P ⟨d + i.val, by omega⟩ := by
  classical
  by_cases hz : ∀ i : Fin 3, ¬P ⟨i.val, by omega⟩
  · exact ⟨0, by decide, by simpa only [Nat.zero_add] using hz⟩
  push Not at hz
  obtain ⟨i, hi⟩ := hz
  refine ⟨3, by decide, fun j hj => ?_⟩
  have hne : (⟨i.val, by omega⟩ : Fin 6) ≠ ⟨3 + j.val, by omega⟩ := by
    intro heq
    simp only [Fin.mk.injEq] at heq
    omega
  have htwo : 1 < (Finset.univ.filter P).card := Finset.one_lt_card.mpr
    ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
      ⟨3 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, hne⟩
  omega

private lemma sparse_pair (P : Fin 6 → Prop) [DecidablePred P]
    (h : (Finset.univ.filter P).card < 3) :
    ∃ d : ℕ, ∃ hd : d + 2 ≤ 6, ∀ i : Fin 2, ¬P ⟨d + i.val, by omega⟩ := by
  classical
  by_contra! hn
  obtain ⟨i, hi⟩ := hn 0 (by decide)
  obtain ⟨j, hj⟩ := hn 2 (by decide)
  obtain ⟨l, hl⟩ := hn 4 (by decide)
  let a : Fin 6 := ⟨i.val, by omega⟩
  let b : Fin 6 := ⟨2 + j.val, by omega⟩
  let c : Fin 6 := ⟨4 + l.val, by omega⟩
  have hab : a ≠ b := by intro heq; have := congrArg Fin.val heq; dsimp [a, b] at this; omega
  have hac : a ≠ c := by intro heq; have := congrArg Fin.val heq; dsimp [a, c] at this; omega
  have hbc : b ≠ c := by intro heq; have := congrArg Fin.val heq; dsimp [b, c] at this; omega
  have hsub : ({a, b, c} : Finset (Fin 6)) ⊆ Finset.univ.filter P := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [a, Nat.zero_add] using hi⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
  have hcard := Finset.card_le_card hsub
  have hc : ({a, b, c} : Finset (Fin 6)).card = 3 := by simp [hab, hac, hbc]
  rw [hc] at hcard
  omega

private lemma six_forces_interval {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (h7q : 7 ≤ q) (hcop : p.Coprime q)
    (x : Fin 6 → ZMod (p * q)) :
    ∃ s t : Fin 6, s ≤ t ∧ ∃ a : Fin 6 → ZMod (p * q),
      (∀ i ∈ Finset.Icc s t, a i ∈ jacobiEqSet (p * q) p) ∧
        ∑ i ∈ Finset.Icc s t, a i * x i = 0 := by
  classical
  let f := ZMod.castHom (dvd_mul_right p q) (ZMod p)
  let g := ZMod.castHom (dvd_mul_left q p) (ZMod q)
  by_cases hpcount : 2 ≤ (Finset.univ.filter fun i => f (x i) ≠ 0).card
  · by_cases hqcount : 3 ≤ (Finset.univ.filter fun i => g (x i) ≠ 0).card
    · have hu := unit_weighted_zero_sum_prime_power p 1 6 Fact.out hp2
      rw [pow_one] at hu
      simp only [Set.mem_ofPred_eq, ← ZMod.isUnit_iff_coprime,
        ZMod.natCast_zmod_val, isUnit_iff_ne_zero] at hu
      obtain ⟨a, ha, hs⟩ := hu (fun i => f (x i)) hpcount
      have hsq := unit_square_weighted_zero_sum_prime_power q 1 6 Fact.out h7q
      rw [pow_one] at hsq
      simp only [isUnit_iff_ne_zero] at hsq
      obtain ⟨b, hb, ht⟩ := hsq (fun i => g (x i)) hqcount
      have hI : Finset.Icc (0 : Fin 6) 5 = Finset.univ := by decide
      exact lift_interval_weights hcop x 0 5 (by decide) a b
        (fun i _ => isUnit_iff_ne_zero.mpr (ha i))
        (fun i _ => by
          obtain ⟨r, hr, hrb⟩ := hb i
          exact ⟨r, isUnit_iff_ne_zero.mpr hr, hrb⟩)
        (by simpa only [hI] using hs) (by simpa only [hI] using ht)
    · obtain ⟨d, hd, hz⟩ := sparse_pair (fun i => g (x i) ≠ 0) (by omega)
      let e := (Fin.natAddEmb d).trans (Fin.castLEEmb hd)
      apply interval_of_embedding (jacobiEqSet (p * q) p) x e
      · intro i j hij
        change d + i.val ≤ d + j.val
        exact Nat.add_le_add_left hij d
      · exact shifted_interval hd
      · apply zero_projection_pair hcop (fun i => x (e i))
        intro i
        exact not_ne_iff.mp (hz i)
  · obtain ⟨d, hd, hz⟩ := sparse_triple (fun i => f (x i) ≠ 0) (by omega)
    let e := (Fin.natAddEmb d).trans (Fin.castLEEmb hd)
    apply interval_of_embedding (jacobiEqSet (p * q) p) x e
    · intro i j hij
      change d + i.val ≤ d + j.val
      exact Nat.add_le_add_left hij d
    · exact shifted_interval hd
    · apply zero_projection_triple hq2 hcop (fun i => x (e i))
      intro i
      exact not_ne_iff.mp (hz i)

private lemma exists_bad_five {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hq2 : q ≠ 2) (hcop : p.Coprime q) :
    ∃ x : Fin 5 → ZMod (p * q), ∀ s t : Fin 5, s ≤ t →
      ∀ a : Fin 5 → ZMod (p * q), (∀ i ∈ Finset.Icc s t, a i ∈ jacobiEqSet (p * q) p) →
        ∑ i ∈ Finset.Icc s t, a i * x i ≠ 0 := by
  classical
  have hq : q.Prime := Fact.out
  obtain ⟨u, v, _, _, hbad⟩ := exists_pair_units_avoiding_prime_squareWeights q hq.two_le
    (hq.odd_of_ne_two hq2)
  have hpair : ¬HasWeightedZeroSumSubseq (squareSet q) (![u, v] : Fin 2 → ZMod q) := by
    simpa only [ZMod.cast_id] using hbad q hq (dvd_refl q)
  let e := ZMod.chineseRemainder hcop
  let f := ZMod.castHom (dvd_mul_right p q) (ZMod p)
  let g := ZMod.castHom (dvd_mul_left q p) (ZMod q)
  have he : e.toRingHom = f.prod g := Subsingleton.elim _ _
  let x : Fin 5 → ZMod (p * q) :=
    ![e.symm (0, u), e.symm (0, v), e.symm (1, 0), e.symm (0, u), e.symm (0, v)]
  have hx : ∀ i, (f (x i), g (x i)) =
      (![0, 0, 1, 0, 0] i, ![u, v, 0, u, v] i) := by
    intro i
    change (f.prod g) (x i) = _
    rw [← he]
    fin_cases i <;> simp [x]
  have hfx (i : Fin 5) : f (x i) = ![0, 0, 1, 0, 0] i := congrArg Prod.fst (hx i)
  have hgx (i : Fin 5) : g (x i) = ![u, v, 0, u, v] i := congrArg Prod.snd (hx i)
  refine ⟨x, fun s t hst a ha hs => ?_⟩
  have hfs : ∑ i ∈ Finset.Icc s t, f (a i) * f (x i) = 0 := by
    simpa only [map_sum, map_mul, map_zero] using congrArg f hs
  have hgs : ∑ i ∈ Finset.Icc s t, g (a i) * g (x i) = 0 := by
    simpa only [map_sum, map_mul, map_zero] using congrArg g hs
  by_cases hm : (2 : Fin 5) ∈ Finset.Icc s t
  · have hsingle : ∑ i ∈ Finset.Icc s t, f (a i) * f (x i) = f (a 2) := by
      rw [Finset.sum_eq_single_of_mem 2 hm]
      · simp [hfx]
      · intro i _ hi
        fin_cases i <;> simp_all
    exact ((mem_jacobiEqSet_iff.mp (ha 2 hm)).1.map f).ne_zero (hsingle.symm.trans hfs)
  have hside : t.val < 2 ∨ 2 < s.val := by
    simp only [Finset.mem_Icc, not_and_or] at hm
    change ¬s.val ≤ 2 ∨ ¬2 ≤ t.val at hm
    omega
  rcases hside with hleft | hright
  · let d : Fin 2 ↪ Fin 5 := Fin.castLEEmb (by decide)
    have hst2 : s.val < 2 := by omega
    let s' : Fin 2 := ⟨s.val, hst2⟩
    let t' : Fin 2 := ⟨t.val, hleft⟩
    have hmap : (Finset.Icc s' t').map d = Finset.Icc s t := Fin.map_castLEEmb_Icc s' t' (by decide)
    apply hpair
    refine ⟨Finset.Icc s' t', ⟨s', Finset.mem_Icc.mpr ⟨le_rfl, hst⟩⟩,
      fun i => g (a (d i)), ?_, ?_⟩
    · intro i hi
      exact agreement_square_reduction (a (d i)) (ha (d i) (hmap ▸ Finset.mem_map.mpr ⟨i, hi, rfl⟩))
    · rw [← hmap, Finset.sum_map] at hgs
      have hcoord (i : Fin 2) : g (x (d i)) = ![u, v] i := by
        fin_cases i
        · exact hgx 0
        · exact hgx 1
      simpa only [hcoord] using hgs
  · let d : Fin 2 ↪ Fin 5 := Fin.natAddEmb 3
    have hs3 : s.val - 3 < 2 := by omega
    have ht3 : t.val - 3 < 2 := by omega
    let s' : Fin 2 := ⟨s.val - 3, hs3⟩
    let t' : Fin 2 := ⟨t.val - 3, ht3⟩
    have hds : d s' = s := by apply Fin.ext; change 3 + (s.val - 3) = s.val; omega
    have hdt : d t' = t := by apply Fin.ext; change 3 + (t.val - 3) = t.val; omega
    have hmap : (Finset.Icc s' t').map d = Finset.Icc s t := by
      rw [← hds, ← hdt]
      exact Fin.map_natAddEmb_Icc 3 s' t'
    apply hpair
    refine ⟨Finset.Icc s' t', ⟨s', Finset.mem_Icc.mpr ⟨le_rfl, ?_⟩⟩,
      fun i => g (a (d i)), ?_, ?_⟩
    · change s.val - 3 ≤ t.val - 3
      omega
    · intro i hi
      exact agreement_square_reduction (a (d i)) (ha (d i) (hmap ▸ Finset.mem_map.mpr ⟨i, hi, rfl⟩))
    · rw [← hmap, Finset.sum_map] at hgs
      have hcoord (i : Fin 2) : g (x (d i)) = ![u, v] i := by
        fin_cases i
        · exact hgx 3
        · exact hgx 4
      simpa only [hcoord] using hgs

set_option quotPrecheck false in
/-- The set of positive lengths forcing a consecutive weighted zero sum. -/
local notation "consecutiveSet" n:max A:max => {k : ℕ | 0 < k ∧ ∀ x : Fin k → ZMod n,
  ∃ s t : Fin k, s ≤ t ∧
    ∃ a : Fin k → ZMod n, (∀ i ∈ Finset.Icc s t, a i ∈ A) ∧
      ∑ i ∈ Finset.Icc s t, a i * x i = 0}

/-- **Consecutive constant of the Jacobi–Legendre weights modulo a product of two primes.** For a
natural number $n$ and $A \subseteq \mathbb{Z}/n\mathbb{Z}$, let $C_A(n)$ denote the least positive
integer $k$ such that every sequence $(x_1, \dots, x_k)$ in $\mathbb{Z}/n\mathbb{Z}$ has a block of
consecutive terms $x_s, \dots, x_t$ with $s \le t$ and weights $a_s, \dots, a_t \in A$ such that
$a_s x_s + \dots + a_t x_t = 0$. Let $p'$ and $q$ be distinct primes with $p' \ge 7$ and
$q \ge 7$, let $n = p'q$, and let $L(n;p')$ be the set of units $x$ of $\mathbb{Z}/n\mathbb{Z}$
whose Jacobi symbol $\left(\frac{x}{n}\right)$ equals the Legendre symbol
$\left(\frac{x}{p'}\right)$. Then $C_{L(n;p')}(n) = 6$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to
the Jacobi Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7, Theorem 36
(`jis-2024-24.1.7-thm-36`). -/
public theorem jacobi_eq_legendre_consecutive_constant_two_primes (p' q : ℕ)
    (hp' : p'.Prime) (hq : q.Prime) (hne : p' ≠ q) (h7p : 7 ≤ p') (h7q : 7 ≤ q) :
    IsLeast (consecutiveSet (p' * q) (jacobiEqSet (p' * q) p')) 6
    := by
  let : Fact p'.Prime := ⟨hp'⟩
  let : Fact q.Prime := ⟨hq⟩
  have hp2 : p' ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have hcop : p'.Coprime q := (Nat.coprime_primes hp' hq).mpr hne
  refine ⟨⟨by decide, six_forces_interval hp2 hq2 h7q hcop⟩, ?_⟩
  intro k hk
  by_contra! hlt
  obtain ⟨x, hx⟩ := exists_bad_five hq2 hcop
  have hk5 : k ≤ 5 := by omega
  let f := Fin.castLEEmb hk5
  obtain ⟨s, t, hst, a, ha, hs⟩ :=
    interval_of_embedding (jacobiEqSet (p' * q) p') x f
      (fun _ _ h => h) (fun s t => Fin.map_castLEEmb_Icc s t hk5)
      (hk.2 (fun i => x (f i)))
  exact hx s t hst a ha hs


end MetaMathlibExt

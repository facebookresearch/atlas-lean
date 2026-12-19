/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.SquareClasses
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic

/-!
# The local factor degrees of the sum of three square roots

## References

* J. S. Milne, *Algebraic Number Theory*, Chapter 7, Exercise 7-6.
-/

namespace Polynomial
open Module IntermediateField Algebra UniqueFactorizationMonoid
open scoped IntermediateField
private noncomputable abbrev oct (K : Type*) [CommRing K] : K[X] :=
  X ^ 8 - 40 * X ^ 6 + 352 * X ^ 4 - 960 * X ^ 2 + 576

private abbrev val8 {K : Type*} [CommRing K] (x : K) :=
  x ^ 8 - 40 * x ^ 6 + 352 * x ^ 4 - 960 * x ^ 2 + 576

private abbrev has (K : Type*) [Field K] (n : ℕ) :=
  ∃ x : K, x ^ 2 = n

private lemma square_in (K : Type*) [Field K] [CharZero K] {L : Type*} [Field L]
    [Algebra K L] (d : ℕ) (r : L) (hr : r ^ 2 = d) :
    has K d ↔ r ∈ (⊥ : IntermediateField K L) := by
  constructor
  · rintro ⟨y, hy⟩
    have eq : r ^ 2 = (algebraMap K L y) ^ 2 := by rw [hr, ← map_pow, hy, map_natCast]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ eq with h | h
    · exact h ▸ (⊥ : IntermediateField K L).algebraMap_mem _
    · exact h ▸ (⊥ : IntermediateField K L).neg_mem ((⊥ : IntermediateField K L).algebraMap_mem _)
  · rintro ⟨y, hy⟩; change algebraMap K L y = r at hy
    exact ⟨y, (algebraMap K L).injective (by rw [map_pow, hy, hr, map_natCast])⟩

open Classical in
private lemma step {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    [Algebra K L] (r : L) (d : ℕ) (dn : d ≠ 0) (hr : r ^ 2 = d) :
    let E := K⟮r⟯
    finrank K E = (if has K d then 1 else 2) ∧
      ∀ b : ℕ, has E b ↔ has K b ∨ has K (b * d) := by
  classical
  intro E
  have ii : IsIntegral K r :=
    ⟨X ^ 2 - C (d : K), monic_X_pow_sub_C _ (by decide), by simp [hr]⟩
  have extend (b : ℕ) : has K b ∨ has K (b * d) → has E b := by
    rintro (⟨a, e⟩ | ⟨a, e⟩)
    · exact ⟨algebraMap K E a, by rw [← map_pow, e, map_natCast]⟩
    · let v : E := AdjoinSimple.gen K r; have sq : v ^ 2 = (d : E) := Subtype.ext hr
      refine ⟨algebraMap K E a / v, ?_⟩
      rw [div_pow, ← map_pow, e, map_natCast, sq, Nat.cast_mul,
        mul_div_cancel_right₀ _ (by exact_mod_cast dn)]
  by_cases inside : has K d
  · have bot : E = ⊥ :=
      bot_unique (adjoin_simple_le_iff.mpr ((square_in K d r hr).mp inside))
    rw [ite_eq_left inside]
    refine ⟨bot ▸ IntermediateField.finrank_bot, fun b => ⟨?_, extend b⟩⟩; rintro ⟨x, hx⟩
    left; have m : (x : L) ∈ (⊥ : IntermediateField K L) := bot ▸ x.property
    obtain ⟨a, eq⟩ := m; change algebraMap K L a = (x : L) at eq
    exact
      ⟨a,
        (algebraMap K L).injective
          (by rw [map_pow, eq, map_natCast]; exact congrArg Subtype.val hx)⟩
  · have no := (square_in K d r hr).not.mp inside
    have irr : Irreducible (X ^ 2 - C (d : K)) :=
      irreducible_X_pow_sub_C_of_prime Nat.prime_two (fun a eq => inside ⟨a, eq⟩)
    have eval : aeval r (X ^ 2 - C (d : K)) = 0 := by simp [hr]
    have dim : finrank K E = 2 := by
      rw [adjoin.finrank ii, ←
        minpoly.eq_of_irreducible_of_monic irr eval (monic_X_pow_sub_C _ (by decide)),
        natDegree_X_pow_sub_C]
    rw [ite_eq_right inside]; refine ⟨dim, fun b => ⟨?_, extend b⟩⟩; rintro ⟨w, eq⟩
    let P := IntermediateField.adjoin.powerBasis ii
    obtain ⟨f, hdeg, hval⟩ := P.exists_eq_aeval w
    have dd : P.dim = 2 := P.finrank.symm.trans dim; rw [dd] at hdeg
    let a := f.coeff 0; let c := f.coeff 1; let A := algebraMap K L a
    let Cc := algebraMap K L c
    have repr : (w : L) = A + Cc * r := by
      rw [hval, aeval_def,
        eval₂_eq_sum_range' (n := 2) (f := algebraMap K E) (x := P.gen)
          (by omega : f.natDegree < 2)]
      simp [Finset.sum_range_succ, P, A, Cc, a, c]
    have h : (A + Cc * r) ^ 2 = (b : L) := by rw [← repr]; exact congrArg Subtype.val eq
    by_cases az : a = 0
    · right; refine ⟨c * d, (algebraMap K L).injective ?_⟩
      simp only [map_pow, map_mul, map_natCast, Nat.cast_mul]
      change (Cc * d) ^ 2 = (b : L) * d; have zero : A = 0 := by simp [A, az]
      rw [zero, zero_add, mul_pow, hr] at h; rw [← h]; ring
    · by_cases cz : c = 0
      · left; refine ⟨a, (algebraMap K L).injective ?_⟩
        have zero : Cc = 0 := by simp [Cc, cz]
        simpa only [map_pow, map_natCast, zero, zero_mul, add_zero] using h
      · exfalso; apply no
        have n : 2 * A * Cc ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) (by simpa [A] using az))
            (by simpa [Cc] using cz)
        refine ⟨((b : K) - a ^ 2 - c ^ 2 * d) / (2 * a * c), ?_⟩
        rw [_root_.map_div₀, map_sub, map_sub, map_pow, map_mul, map_pow, map_mul,
          map_mul, map_ofNat, map_natCast, map_natCast]
        apply (div_eq_iff n).mpr; change (b : L) - A ^ 2 - Cc ^ 2 * d = r * (2 * A * Cc)
        linear_combination -h + Cc ^ 2 * hr

private lemma unpack {L : Type*} [Field L] [CharZero L] (x : L) (rel : val8 x = 0) :
    ∃ a b c : L, a ^ 2 = 2 ∧ b ^ 2 = 3 ∧ c ^ 2 = 5 ∧ a + b + c = x := by
  let a : L := ((960) * x ^ 1 + (-56) * x ^ 3 + (-28) * x ^ 5 + (1) * x ^ 7) / 576
  let b : L := ((360) * x ^ 1 + (-244) * x ^ 3 + (37) * x ^ 5 + (-1) * x ^ 7) / 96
  let c : L := ((-2544) * x ^ 1 + (1520) * x ^ 3 + (-194) * x ^ 5 + (5) * x ^ 7) / 576
  refine ⟨a, b, c, ?_, ?_, ?_, ?_⟩
  · dsimp [a]; field_simp
    linear_combination
      ((-1152) * x ^ 0 + (-320) * x ^ 2 + (-16) * x ^ 4 + (1) * x ^ 6) * rel
  · dsimp [b]; field_simp
    linear_combination ((-48) * x ^ 0 + (145) * x ^ 2 + (-34) * x ^ 4 + (1) * x ^ 6) * rel
  · dsimp [c]; field_simp
    linear_combination
      ((-2880) * x ^ 0 + (6436) * x ^ 2 + (-940) * x ^ 4 + (25) * x ^ 6) * rel
  · dsimp [a, b, c]; ring

private lemma pack {L : Type*} [Field L] [CharZero L] (a b c : L) (ha : a ^ 2 = 2)
    (hb : b ^ 2 = 3) (hc : c ^ 2 = 5) : val8 (a + b + c) = 0 := by
  let x := a + b + c; let y := b + c
  have yrel : y ^ 4 - 16 * y ^ 2 + 4 = 0 := by
    have sq : y ^ 2 = 8 + 2 * b * c := by dsimp [y]; linear_combination hb + hc
    rw [show y ^ 4 = (y ^ 2) ^ 2 by
    ring, sq]
    linear_combination (4 * c ^ 2) * hb + 12 * hc
  have h : x ^ 4 - 4 * x ^ 2 - 24 = a * (4 * x ^ 3 - 24 * x) := by
    have eq : y = x - a := by dsimp [x, y]; ring
    rw [eq] at yrel; linear_combination yrel - (6 * x ^ 2 - 4 * x * a + a ^ 2 - 14) * ha
  have eq := congrArg (fun v : L => v ^ 2) h; change val8 x = 0
  linear_combination eq + (4 * x ^ 3 - 24 * x) ^ 2 * ha

open Classical in
private noncomputable def profile (K : Type*) [Field K] :=
  (if has K 2 then 1 else 2) * (if has K 3 ∨ has K 6 then 1 else 2) *
    (if has K 5 ∨ has K 10 ∨ has K 15 ∨ has K 30 then 1 else 2 : ℕ)

private lemma factorDegree {K : Type*} [Field K] [CharZero K] (f : K[X])
    (irr : Irreducible f) (dv : f ∣ oct K) : f.natDegree = profile K := by
  classical
  let _threeRadicalFactorIrred : Fact (Irreducible f) := ⟨irr⟩; let L := AdjoinRoot f
  let x := AdjoinRoot.root f; let pb := AdjoinRoot.powerBasis irr.ne_zero
  let _threeRadicalFactorChar : CharZero L :=
    charZero_of_injective_ringHom (algebraMap K L).injective
  have xx : val8 x = 0 := by
    have h : aeval x (oct K) = 0 := by
      obtain ⟨g, eq⟩ := dv
      rw [eq, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    simpa [oct, val8, map_ofNat] using h
  obtain ⟨a, b, c, aa, bb, cc, sum⟩ := unpack x xx
  let A := K⟮a⟯; let B := A⟮b⟯; let C := B⟮c⟯
  have aB : a ∈ B := B.algebraMap_mem (AdjoinSimple.gen K a)
  have bB : b ∈ B := mem_adjoin_simple_self A b
  have gen : C = ⊤ := by
    apply top_unique; intro y _
    have q : y ∈ Algebra.adjoin K { x } := by
      rw [show Algebra.adjoin K { x } = ⊤ from pb.adjoin_gen_eq_top]; trivial
    apply Algebra.adjoin_induction (p := fun z _ => z ∈ C) _ _ _ _ q
    · rintro z rfl; rw [← sum]
      exact
        C.add_mem
          (C.add_mem (C.algebraMap_mem (⟨a, aB⟩ : B)) (C.algebraMap_mem (⟨b, bB⟩ : B)))
          (mem_adjoin_simple_self B c)
    · intro r; exact C.algebraMap_mem (algebraMap A B (algebraMap K A r))
    · intro _ _ _ _ h j; exact C.add_mem h j
    · intro _ _ _ _ h j; exact C.mul_mem h j
  have s₂ := step (K := K) a 2 (by decide) (by simpa using aa)
  have s₃ := step (K := A) b 3 (by decide) (by simpa using bb)
  have s₅ := step (K := B) c 5 (by decide) (by simpa using cc)
  have i₁ := s₂.1; have i₂ := s₃.1; have i₃ := s₅.1; change finrank B C = _ at i₃
  rw [gen, finrank_top'] at i₃
  have comb : (has B 5) ↔ (has K 5 ∨ has K 10 ∨ has K 15 ∨ has K 30) := by
    rw [s₃.2 5, s₂.2 5, s₂.2 (5 * 3)]; norm_num; tauto
  have ab : has A 3 ↔ has K 3 ∨ has K 6 := s₂.2 3
  change finrank K A = _ at i₁; change finrank A B = _ at i₂; change finrank B L = _ at i₃
  have rank : finrank K L = f.natDegree := pb.finrank
  let _threeRadicalFreeMiddle : Module.Free A B := Module.Free.of_divisionRing _ _
  have r₁ := finrank_mul_finrank K A L; have r₂ := finrank_mul_finrank A B L
  rw [← rank, ← r₁, ← r₂, i₁, i₂, i₃,
    show (has A 3) = (has K 3 ∨ has K 6) from propext ab,
    show (has B 5) = (has K 5 ∨ has K 10 ∨ has K 15 ∨ has K 30) from propext comb]
  simp only [profile, mul_assoc]; split_ifs <;> rfl

open Classical in
private lemma factors {K : Type*} [Field K] [CharZero K] (d : ℕ) (degree : profile K = d)
    (dp : 0 < d) :
    ((normalizedFactors (oct K)).map Polynomial.natDegree) =
      Multiset.replicate (8 / d) d := by
  classical
  let s := normalizedFactors (oct K)
  have h (g : K[X]) (m : g ∈ s) : g.natDegree = d :=
    (factorDegree g (irreducible_of_normalized_factor g m)
          (dvd_of_mem_normalizedFactors m)).trans
      degree
  have eq : s.map natDegree = Multiset.replicate s.card d := by
    rw [← Multiset.card_map (f := natDegree) (s := s)]
    apply Multiset.eq_replicate_of_mem; intro y m
    obtain ⟨f, hf, rfl⟩ := Multiset.mem_map.mp m; exact h _ hf
  have count := sum_natDegree_normalizedFactors (oct K)
  change (s.map natDegree).sum = _ at count; rw [eq, Multiset.sum_replicate] at count
  have deg : (oct K).natDegree = 8 := by dsimp [oct]; compute_degree!
  rw [deg] at count; change s.card * d = 8 at count
  rw [← count, Nat.mul_div_cancel _ dp]; exact eq

private lemma hasSq {K : Type*} [Field K] (n : ℕ) : has K n ↔ IsSquare (n : K) := by
  simp only [has, isSquare_iff_exists_sq, eq_comm]

private lemma global {K : Type*} [Field K] [CharZero K] (a b c : K) (aa : a ^ 2 = 2)
    (bb : b ^ 2 = 3) (cc : c ^ 2 = 5) :
    minpoly ℚ (a + b + c) = oct ℚ ∧ ℚ⟮a + b + c⟯ = ℚ⟮a⟯ ⊔ ℚ⟮b⟯ ⊔ ℚ⟮c⟯ := by
  classical
  let x := a + b + c; have prof : profile ℚ = 8 := by norm_num [profile, hasSq]
  have mon : (oct ℚ).Monic := by dsimp [oct]; monicity!
  have root : aeval x (oct ℚ) = 0 := by
    simpa [oct, x, val8, map_ofNat] using pack a b c aa bb cc
  have ii : IsIntegral ℚ x := ⟨_, mon, root⟩; have dv := minpoly.dvd ℚ x root
  have deg := factorDegree _ (minpoly.irreducible ii) dv
  have eq : minpoly ℚ x = oct ℚ :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic ii) mon dv
        (by
          rw [deg, prof]
          exact (show (oct ℚ).natDegree = 8 by dsimp [oct]; compute_degree!).le)).symm
  let D := ℚ⟮a⟯ ⊔ ℚ⟮b⟯ ⊔ ℚ⟮c⟯
  have ha : ℚ⟮a⟯ ≤ D := le_sup_left.trans le_sup_left
  have hb : ℚ⟮b⟯ ≤ D := le_sup_right.trans le_sup_left; have hc : ℚ⟮c⟯ ≤ D := le_sup_right
  refine
    ⟨eq,
      le_antisymm
        (adjoin_simple_le_iff.mpr
          (D.add_mem
            (D.add_mem (ha (mem_adjoin_simple_self ℚ a))
              (hb (mem_adjoin_simple_self ℚ b)))
            (hc (mem_adjoin_simple_self ℚ c))))
        ?_⟩
  let H := ℚ⟮x⟯; let y := AdjoinSimple.gen ℚ x
  have yr : val8 y = 0 := Subtype.ext (pack a b c aa bb cc)
  obtain ⟨u, v, w, uu, vv, ww, _⟩ := unpack y yr
  have mem {z : K} {t : H} {n : ℕ} (h : z ^ 2 = n) (e : t ^ 2 = n) : z ∈ H := by
    have q : z ^ 2 = (t : K) ^ 2 := h.trans (congrArg Subtype.val e).symm
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ q with p | p
    · exact p ▸ t.property
    · exact p ▸ H.neg_mem t.property
  exact
    sup_le
      (sup_le (adjoin_simple_le_iff.mpr (mem (n := 2) aa uu))
        (adjoin_simple_le_iff.mpr (mem (n := 3) bb vv)))
      (adjoin_simple_le_iff.mpr (mem (n := 5) cc ww))

private lemma dyadic (n m k : ℕ) (fac : n = 2 ^ k * m) (odd : Nat.Coprime 2 m) :
    has ℚ_[2] n ↔ Even k ∧ (m : ZMod 8) = 1 := by
  have unit : IsUnit (m : ℤ_[2]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr odd)
  have h := Padic.isSquare_two_zpow_mul_iff (k : ℤ) unit.unit
  rw [hasSq, fac]
  simpa only [zpow_natCast, IsUnit.unit_spec, PadicInt.coe_natCast, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, map_natCast, Int.even_natCast] using h

private lemma oddLocal (p : ℕ) [Fact p.Prime] (po : p ≠ 2) (n m k : ℕ)
    (fac : n = p ^ k * m) (cop : Nat.Coprime p m) :
    has ℚ_[p] n ↔ Even k ∧ IsSquare (m : ZMod p) := by
  have unit : IsUnit (m : ℤ_[p]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr cop)
  have h := Padic.isSquare_zpow_mul_iff_of_ne_two po (k : ℤ) unit.unit
  rw [hasSq, fac]
  simpa only [zpow_natCast, IsUnit.unit_spec, PadicInt.coe_natCast, Nat.cast_mul,
    Nat.cast_pow, map_natCast, Int.even_natCast] using h

private lemma atTwo : profile ℚ_[2] = 8 := by
  have test (n : ℕ) (h : n ∈ ([2, 3, 5, 6, 10, 15, 30] : List ℕ)) : ¬has ℚ_[2] n := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | rw [dyadic _ 1 1 (by decide) (by decide)]; decide
      | rw [dyadic _ 3 0 (by decide) (by decide)]; decide
      | rw [dyadic _ 5 0 (by decide) (by decide)]; decide
      | rw [dyadic _ 3 1 (by decide) (by decide)]; decide
      | rw [dyadic _ 5 1 (by decide) (by decide)]; decide
      | rw [dyadic _ 15 0 (by decide) (by decide)]; decide
      | rw [dyadic _ 15 1 (by decide) (by decide)]; decide
  simp [profile, test 2 (by decide), test 3 (by decide), test 5 (by decide),
    test 6 (by decide), test 10 (by decide), test 15 (by decide), test 30 (by decide)]

private lemma atThree : profile ℚ_[3] = 4 := by
  have two : ¬has ℚ_[3] 2 := by
    rw [oddLocal 3 (by decide) _ 2 0 (by decide) (by decide)]
    decide +kernel
  have three : ¬has ℚ_[3] 3 := by
    rw [oddLocal 3 (by decide) _ 1 1 (by decide) (by decide)]; decide +kernel
  have six : ¬has ℚ_[3] 6 := by
    rw [oddLocal 3 (by decide) _ 2 1 (by decide) (by decide)]
    decide +kernel
  have ten : has ℚ_[3] 10 := by
    rw [oddLocal 3 (by decide) _ 10 0 (by decide) (by decide)]; decide +kernel
  simp [profile, two, three, six, ten]

private instance threeRadicalFivePrime : Fact (Nat.Prime 5) :=
  ⟨by decide⟩

private lemma atFive : profile ℚ_[5] = 4 := by
  have two : ¬has ℚ_[5] 2 := by
    rw [oddLocal 5 (by decide) _ 2 0 (by decide) (by decide)]
    decide +kernel
  have six : has ℚ_[5] 6 := by
    rw [oddLocal 5 (by decide) _ 6 0 (by decide) (by decide)]
    decide +kernel
  have off (m : ℕ) (h : Nat.Coprime 5 m) : ¬has ℚ_[5] (5 * m) := by
    rw [oddLocal 5 (by decide) _ m 1 (by simp) h]; simp
  simp [profile, two, six, show ¬has ℚ_[5] 5 from off 1 (by decide),
    show ¬has ℚ_[5] 10 from off 2 (by decide), show ¬has ℚ_[5] 15 from off 3 (by decide),
    show ¬has ℚ_[5] 30 from off 6 (by decide)]

open Classical in
private lemma other (p : ℕ) [Fact p.Prime] (h : 5 < p) :
    profile ℚ_[p] =
      if IsSquare (2 : ZMod p) ∧ IsSquare (3 : ZMod p) ∧ IsSquare (5 : ZMod p) then 1
      else 2 := by
  have prime := (Fact.out : p.Prime)
  have cop {n : ℕ} (primeN : n.Prime) (small : n ≤ 5) : p.Coprime n :=
    (Nat.coprime_primes prime primeN).mpr (by omega)
  have c₂ := cop Nat.prime_two (by decide); have c₃ := cop Nat.prime_three (by decide)
  have c₅ := cop (by decide : Nat.Prime 5) (by decide)
  have crit (n : ℕ) (hn : p.Coprime n) : has ℚ_[p] n ↔ legendreSym p (n : ℤ) = 1 := by
    rw [oddLocal p (by omega) n n 0 (by simp) hn]
    have nz : ((n : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_natCast]
      exact ((ZMod.isUnit_iff_coprime n p).mpr hn.symm).ne_zero
    simp [legendreSym.eq_one_iff p nz]
  have nz (n : ℕ) (hn : p.Coprime n) : ((n : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast]
    exact ((ZMod.isUnit_iff_coprime n p).mpr hn.symm).ne_zero
  have m (a b : ℕ) : legendreSym p (↑(a * b) : ℤ) = legendreSym p a * legendreSym p b :=
    by rw [Nat.cast_mul, legendreSym.mul]
  have eq (n : ℕ) (h : p.Coprime n) : IsSquare (n : ZMod p) ↔ legendreSym p (n : ℤ) = 1 :=
    by simpa only [Int.cast_natCast] using (legendreSym.eq_one_iff p (nz n h)).symm
  rw [profile, crit _ c₂, crit _ c₃, crit _ (show p.Coprime 6 from c₂.mul_right c₃),
    crit _ c₅, crit _ (show p.Coprime 10 from c₂.mul_right c₅),
    crit _ (show p.Coprime 15 from c₃.mul_right c₅),
    crit _ (show p.Coprime 30 from (c₂.mul_right c₃).mul_right c₅)]
  rw [show legendreSym p (↑(6 : ℕ) : ℤ) = _ from m 2 3,
    show legendreSym p (↑(10 : ℕ) : ℤ) = _ from m 2 5,
    show legendreSym p (↑(15 : ℕ) : ℤ) = _ from m 3 5,
    show legendreSym p (↑(30 : ℕ) : ℤ) = _ from m 6 5,
    show legendreSym p (↑(6 : ℕ) : ℤ) = _ from m 2 3]
  change
    _ =
      if
          IsSquare ((2 : ℕ) : ZMod p) ∧
            IsSquare ((3 : ℕ) : ZMod p) ∧ IsSquare ((5 : ℕ) : ZMod p) then
        1
      else 2
  simp only [eq _ c₂, eq _ c₃, eq _ c₅]
  rcases legendreSym.eq_one_or_neg_one p (nz 2 c₂) with a | a <;>
          rcases legendreSym.eq_one_or_neg_one p (nz 3 c₃) with b | b <;>
        rcases legendreSym.eq_one_or_neg_one p (nz 5 c₅) with c | c <;>
      norm_num at a b c ⊢ <;>
    simp [a, b, c]

private lemma octSep {F : Type*} [Field F] [CharZero F] : (oct F).Separable := by
  have h :=
    (global (Real.sqrt 2) (Real.sqrt 3) (Real.sqrt 5) (Real.sq_sqrt (by norm_num))
        (Real.sq_sqrt (by norm_num)) (Real.sq_sqrt (by norm_num))).1
  have root := minpoly.aeval ℚ (Real.sqrt 2 + Real.sqrt 3 + Real.sqrt 5); rw [h] at root
  have int : IsIntegral ℚ (Real.sqrt 2 + Real.sqrt 3 + Real.sqrt 5) :=
    ⟨oct ℚ, by dsimp [oct]; monicity!, root⟩
  have sep : (oct ℚ).Separable := h ▸ (minpoly.irreducible int).separable
  simpa [oct, map_ofNat] using (sep.map (f := algebraMap ℚ F))

open Classical in
/-- **Local factors of the octic generated by three square roots.**
The sum of square roots of two, three, and five generates their compositum over the
rationals and has minimal polynomial $X^8-40X^6+352X^4-960X^2+576$. Over the two-adics this
polynomial remains irreducible. Over the three-adics and five-adics it has two quartic
factors. At every larger prime it splits into eight linear factors when two, three, and
five are all squares in the residue field; otherwise it has four quadratic factors.
These are distinct irreducible factors over the local field, not necessarily the factors
of the reduced polynomial over its residue field.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
v3.08, Exercise 7-6, p. 134, solution p. 157, with the dyadic square classes in Exercise
7-5. The exercise asks for upper bounds on local degrees for sums of prime radicals.
The polynomial and its exact factor degrees at every prime are derived here. -/
public theorem three_radical_octic_exact_local_degrees :
    (∀ (K : Type*) [Field K] [CharZero K] (a b c : K),
        a ^ 2 = 2 →
          b ^ 2 = 3 →
            c ^ 2 = 5 →
              minpoly ℚ (a + b + c) =
                  X ^ 8 - 40 * X ^ 6 + 352 * X ^ 4 - 960 * X ^ 2 + 576 ∧
                ℚ⟮a + b + c⟯ = ℚ⟮a⟯ ⊔ ℚ⟮b⟯ ⊔ ℚ⟮c⟯) ∧
      ∀ (p : ℕ) [Fact p.Prime],
        let f : ℚ_[p][X] := X ^ 8 - 40 * X ^ 6 + 352 * X ^ 4 - 960 * X ^ 2 + 576
        let d :=
          if p = 2 then 8
          else
            if p = 3 ∨ p = 5 then 4
            else
              if
                  IsSquare (2 : ZMod p) ∧
                    IsSquare (3 : ZMod p) ∧ IsSquare (5 : ZMod p) then
                1
              else 2
        f.Separable ∧
          (normalizedFactors f).map Polynomial.natDegree = Multiset.replicate (8 / d) d := by
  classical
  refine ⟨fun K _ _ a b c => global a b c, ?_⟩; intro p prime f d; refine ⟨octSep, ?_⟩
  by_cases two : p = 2
  · subst p; exact factors 8 atTwo (by decide)
  by_cases three : p = 3
  · subst p; exact factors 4 atThree (by decide)
  by_cases five : p = 5
  · subst p; exact factors 4 atFive (by decide)
  have lp : 5 < p := by
    have hp0 := prime.out; by_contra h; have small : p ≤ 5 := by omega
    interval_cases p <;> norm_num at *
  have lr := other p lp
  apply
    factors d
      (lr.trans
        (by dsimp [d]; simp only [ite_eq_right two, three, five, or_false, ite_false]))
  dsimp [d]; split_ifs <;> decide


end Polynomial

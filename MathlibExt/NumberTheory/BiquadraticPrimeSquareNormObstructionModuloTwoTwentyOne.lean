/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.HilbertSymbol.ProductFormula
public import MathlibExt.NumberTheory.Padics.HilbertSymbol.NormCriterion
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic

/-!
# Prime squares and the norm obstruction in the biquadratic field of thirteen and seventeen
-/

namespace BiquadraticNorm
private instance normObsThirteen : Fact (Nat.Prime 13) :=
  ⟨by decide⟩

private instance normObsSeventeen : Fact (Nat.Prime 17) :=
  ⟨by decide⟩

private abbrev prime (n : ℕ) (h : n.Prime) : Nat.Primes :=
  ⟨n, h⟩

private noncomputable def rat (p : Nat.Primes) : ℚˣ :=
  Units.mk0 (p.val : ℚ) (by exact_mod_cast p.prop.ne_zero)

private instance obstructionPrime (p : Nat.Primes) : Fact p.val.Prime :=
  ⟨p.prop⟩

private abbrev a :=
  prime 13 (by decide)

private abbrev b :=
  prime 17 (by decide)

private noncomputable def symbol (x : ℚˣ) (d p : Nat.Primes) : ℤ := by
  letI _obstructionPlace : Fact p.val.Prime := ⟨p.prop⟩
  let φ := Units.map (Rat.castHom ℚ_[p.val]).toMonoidHom
  exact padicHilbertSymbol p.val (φ x) (φ (rat d))

private noncomputable def split (p : Nat.Primes) : Prop := by
  letI _squarePlace : Fact p.val.Prime := ⟨p.prop⟩; exact IsSquare (13 : ℚ_[p.val])

private noncomputable def masked (x : ℚˣ) (p : Nat.Primes) : ℤ := by
  classical exact if split p then symbol x b p else 1

private noncomputable abbrev obs (x : ℚˣ) : ℤ :=
  ∏ᶠ p, masked x p

private lemma oneOr (x : ℚˣ) (d p : Nat.Primes) : symbol x d p = 1 ∨ symbol x d p = -1 := by
  let _obstructionChoice : Fact p.val.Prime := ⟨p.prop⟩
  exact hilbertSymbol.eq_one_or_neg_one ..

private lemma global (x : ℚˣ) (d : Nat.Primes) :
    Function.HasFiniteMulSupport (symbol x d) ∧ (∏ᶠ p, symbol x d p) = 1 := by
  obtain ⟨fin, prod⟩ := Rat.hilbertSymbol_product_formula x (rat d)
  have inf :
    realHilbertSymbol (Units.map (Rat.castHom ℝ).toMonoidHom x)
        (Units.map (Rat.castHom ℝ).toMonoidHom (rat d)) =
      1 := by
    apply (realHilbertSymbol.eq_one_or_neg_one _ _).resolve_right; intro h
    have neg := (realHilbertSymbol.eq_neg_one_iff_both_neg.mp h).2
    change ((d.val : ℚ) : ℝ) < 0 at neg; exact (not_lt_of_ge (by positivity)) neg
  exact ⟨fin, by rw [inf, one_mul] at prod; exact prod⟩

private lemma finiteMask (x : ℚˣ) : Function.HasFiniteMulSupport (masked x) :=
  (global x b).1.subset
    (by
      intro p hp; by_contra z; have e : symbol x b p = 1 := not_not.mp z; apply hp
      classical simp [masked, e])

private lemma mult (x y : ℚˣ) : obs (x * y) = obs x * obs y := by
  classical
  rw [← finprod_mul_distrib (finiteMask x) (finiteMask y)]; apply finprod_congr; intro p
  by_cases s : split p
  · simp only [masked, ite_eq_left s]
    let _biquadraticProductPrime : Fact p.val.Prime := ⟨p.prop⟩
    let φ := Units.map (Rat.castHom ℚ_[p.val]).toMonoidHom
    change padicHilbertSymbol p.val (φ (x * y)) (φ (rat b)) = _; rw [φ.map_mul]
    exact padicHilbertSymbol.mul_left ..
  · simp [masked, s]

private lemma liftSq (p : ℕ) [Fact p.Prime] (n : ℕ) (h : p ≠ 2) (nz : (n : ZMod p) ≠ 0)
    (s : IsSquare (n : ZMod p)) : IsSquare (n : ℚ_[p]) := by
  have t : IsSquare (n : ℤ_[p]) :=
    PadicInt.isSquare_of_isSquare_toZMod h (by rwa [map_natCast]) (by rwa [map_natCast])
  simpa only [map_natCast] using t.map (algebraMap ℤ_[p] ℚ_[p])

private lemma r13 : IsSquare ((17 : ℕ) : ZMod 13) :=
  ⟨2, by decide⟩

private lemma r17 : IsSquare ((13 : ℕ) : ZMod 17) :=
  ⟨8, by decide⟩

private lemma dichotomy (p : ℕ) [hp : Fact p.Prime] :
    IsSquare (13 : ℚ_[p]) ∨ IsSquare (17 : ℚ_[p]) ∨ IsSquare (221 : ℚ_[p]) := by
  by_cases h : p = 2
  · subst p; right; left
    have s :=
      PadicInt.isSquare_of_toZModPow_three_eq_one (w := (17 : ℤ_[2]))
        (by rw [map_ofNat]; decide)
    simpa only [map_ofNat] using s.map (algebraMap ℤ_[2] ℚ_[2])
  by_cases a : p = 13
  · subst p
    exact
      Or.inr
        (Or.inl
          (liftSq 13 17 h ((ZMod.natCast_eq_zero_iff 17 13).not.mpr (by decide)) r13))
  by_cases b : p = 17
  · subst p
    exact
      Or.inl (liftSq 17 13 h ((ZMod.natCast_eq_zero_iff 13 17).not.mpr (by decide)) r17)
  have nz (q : ℕ) (pq : q.Prime) (ne : p ≠ q) : (q : ZMod p) ≠ 0 := fun z =>
    ne ((Nat.prime_dvd_prime_iff_eq hp.out pq).mp ((ZMod.natCast_eq_zero_iff ..).mp z))
  have u := nz 13 (by decide) a; have v := nz 17 (by decide) b
  rcases legendreSym.eq_one_or_neg_one (p := p) (a := (13 : ℕ)) (by exact_mod_cast u) with
    A | A
  · exact Or.inl (liftSq p 13 h u ((legendreSym.eq_one_iff' p u).mp A))
  rcases legendreSym.eq_one_or_neg_one (p := p) (a := (17 : ℕ)) (by exact_mod_cast v) with
    B | B
  · exact Or.inr (Or.inl (liftSq p 17 h v ((legendreSym.eq_one_iff' p v).mp B)))
  have z : (221 : ZMod p) ≠ 0 := by convert mul_ne_zero u v using 1; norm_num
  right; right; apply liftSq p 221 h z; apply (legendreSym.eq_one_iff' p z).mp
  change legendreSym p ((13 : ℤ) * 17) = 1; rw [legendreSym.mul]; norm_num at A B
  rw [A, B]; decide

private lemma unitAt (p q : ℕ) [hp : Fact p.Prime] (hq : q.Prime) (ne : p ≠ q) :
    IsUnit (q : ℤ_[p]) := by
  have test : IsUnit (q : ℤ_[p]) ↔ PadicInt.toZMod (q : ℤ_[p]) ≠ 0 := by
    change _ ↔ (q : ℤ_[p]) ∉ RingHom.ker PadicInt.toZMod
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]; exact not_not.symm
  exact
    test.mpr
      (by
        rw [map_natCast]
        exact fun e =>
          ne
            ((Nat.prime_dvd_prime_iff_eq hp.out hq).mp
              ((ZMod.natCast_eq_zero_iff q p).mp e)))

private lemma pair (l d p : Nat.Primes) (ld : l ≠ d) (odd : p.val ≠ 2) :
    symbol (rat l) d p =
      if p = l then legendreSym l.val d.val
      else if p = d then legendreSym d.val l.val else 1 := by
  classical
  let _normObsLocal : Fact p.val.Prime := ⟨p.prop⟩; by_cases e : p = l
  · subst p; rw [ite_eq_left rfl]
    let u : ℤ_[l.val]ˣ := (unitAt l.val d.val d.prop (fun h => ld (Subtype.ext h))).unit
    have eu : (u : ℤ_[l.val]) = d.val := IsUnit.unit_spec _; unfold symbol
    rw [padicHilbertSymbol.eq_formula_of_ne_two odd _ _ 1 0 1 u (by simp [rat])
        (by simp [rat, eu]),
      eu, map_natCast]
    simp [legendreSym]
  by_cases ed : p = d
  · subst p; rw [ite_eq_right e, ite_eq_left rfl]
    let u : ℤ_[d.val]ˣ := (unitAt d.val l.val l.prop (fun h => e (Subtype.ext h))).unit
    have eu : (u : ℤ_[d.val]) = l.val := IsUnit.unit_spec _; unfold symbol
    rw [padicHilbertSymbol.eq_formula_of_ne_two odd _ _ 0 1 u 1 (by simp [rat, eu])
        (by simp [rat]),
      eu, map_natCast]
    simp [legendreSym]
  · rw [ite_eq_right e, ite_eq_right ed]
    let u : ℤ_[p.val]ˣ := (unitAt p.val l.val l.prop (fun h => e (Subtype.ext h))).unit
    let v : ℤ_[p.val]ˣ := (unitAt p.val d.val d.prop (fun h => ed (Subtype.ext h))).unit
    have eu : (u : ℤ_[p.val]) = l.val := IsUnit.unit_spec _
    have ev : (v : ℤ_[p.val]) = d.val := IsUnit.unit_spec _; unfold symbol
    rw [padicHilbertSymbol.eq_formula_of_ne_two odd _ _ 0 0 u v (by simp [rat, eu])
        (by simp [rat, ev])]
    simp

private lemma dyadicPair (l d : Nat.Primes) (hl : l.val ≠ 2) (hd : d = a ∨ d = b) :
    symbol (rat l) d (prime 2 Nat.prime_two) = 1 := by
  let u : ℤ_[2]ˣ := (unitAt 2 l.val l.prop (Ne.symm hl)).unit
  have eu : (u : ℤ_[2]) = l.val := IsUnit.unit_spec _; rcases hd with rfl | rfl
  · let v : ℤ_[2]ˣ := (unitAt 2 13 (by decide) (by decide)).unit
    have ev : (v : ℤ_[2]) = (13 : ℕ) := IsUnit.unit_spec _
    change padicHilbertSymbol 2 _ _ = 1
    rw [padicHilbertSymbol.eq_formula_two _ _ 0 0 u v (by simp [rat, eu])
        (by simpa [rat, prime, ev] using (PadicInt.coe_natCast (p := 2) 13).symm),
      ev, map_natCast]
    simp only [Int.natAbs_zero, zero_mul, add_zero]; change (-1 : ℤ) ^ (_ * 2) = 1
    rw [mul_comm, pow_mul]; norm_num
  · let v : ℤ_[2]ˣ := (unitAt 2 17 (by decide) (by decide)).unit
    have ev : (v : ℤ_[2]) = (17 : ℕ) := IsUnit.unit_spec _
    change padicHilbertSymbol 2 _ _ = 1
    rw [padicHilbertSymbol.eq_formula_two _ _ 0 0 u v (by simp [rat, eu])
        (by simpa [rat, prime, ev] using (PadicInt.coe_natCast (p := 2) 17).symm),
      ev, map_natCast]
    simp only [Int.natAbs_zero, zero_mul, add_zero]; change (-1 : ℤ) ^ (_ * 0) = 1; simp

private lemma primeSymbol (l d p : Nat.Primes) (hl : l.val ≠ 2) (ne : l ≠ d)
    (hd : d = a ∨ d = b) :
    symbol (rat l) d p = if p = l ∨ p = d then legendreSym d.val l.val else 1 := by
  classical
  have qr : legendreSym l.val d.val = legendreSym d.val l.val :=
    legendreSym.quadratic_reciprocity_one_mod_four
      (by rcases hd with rfl | rfl <;> decide) hl
  by_cases p2 : p.val = 2
  · obtain rfl : p = prime 2 Nat.prime_two := Subtype.ext p2
    rw [dyadicPair l d hl hd, ite_eq_right]; rintro (h | h)
    · exact hl (congrArg Subtype.val h.symm)
    · rcases hd with rfl | rfl <;> have := congrArg Subtype.val h <;>
        norm_num [a, b, prime] at this
  rw [pair l d p ne p2, qr]; split_ifs <;> tauto

private lemma splitTest (l : Nat.Primes) (h : l.val ≠ 2) (ne : l ≠ a) :
    split l ↔ legendreSym 13 l.val = 1 := by
  have nz : ((13 : ℕ) : ZMod l.val) ≠ 0 := fun e =>
    ne
      (Subtype.ext
        ((Nat.prime_dvd_prime_iff_eq l.prop (by decide : Nat.Prime 13)).mp
          ((ZMod.natCast_eq_zero_iff ..).mp e)))
  rw [← legendreSym.quadratic_reciprocity_one_mod_four (by decide : 13 % 4 = 1) h,
    legendreSym.eq_one_iff' _ nz]
  constructor
  · rintro ⟨s, eq⟩; change (13 : ℚ_[l.val]) = s * s at eq
    have lim : ‖s‖ ≤ 1 := by
      have le := PadicInt.norm_le_one (13 : ℤ_[l.val])
      change ‖(13 : ℚ_[l.val])‖ ≤ 1 at le; rw [eq, norm_mul] at le; by_contra! big
      nlinarith [sq_pos_of_pos (sub_pos.mpr big)]
    let t : ℤ_[l.val] := ⟨s, lim⟩; have et : (13 : ℤ_[l.val]) = t * t := Subtype.ext eq
    exact
      (show IsSquare (PadicInt.toZMod (13 : ℤ_[l.val])) from
          (show IsSquare (13 : ℤ_[l.val]) from ⟨t, et⟩).map PadicInt.toZMod) |>
        fun e => by norm_num at e ⊢; simpa only [map_ofNat] using e
  · exact fun s => liftSq _ 13 h nz s

private lemma primeObs (l : Nat.Primes) (hl : l.val ≠ 2) (la : l ≠ a) (lb : l ≠ b) :
    obs (rat l) =
      (if legendreSym 13 l.val = 1 then legendreSym 17 l.val else 1) *
        legendreSym 17 l.val := by
  classical
  let S : Finset Nat.Primes := { l, b }
  have sup : Function.mulSupport (masked (rat l)) ⊆ S := by
    intro p m; by_contra z; have n : p ≠ l ∧ p ≠ b := by simpa [S] using z
    apply m; simp [masked, primeSymbol l b p hl lb (Or.inr rfl), n.1, n.2]
  have bS : split b := liftSq 17 13 (by decide) (by decide) r17
  change (∏ᶠ p, masked (rat l) p) = _; rw [finprod_eq_prod_of_mulSupport_subset _ sup]
  dsimp [S]; rw [Finset.prod_insert (by simpa using lb), Finset.prod_singleton]
  simp only [masked, ite_eq_left bS, splitTest l hl la,
    primeSymbol l b l hl lb (Or.inr rfl), primeSymbol l b b hl lb (Or.inr rfl), true_or,
    or_true, ite_true, eq_self]

private abbrev qN (d : ℕ) (x : ℚˣ) :=
  ∃ y z : ℚ, x.val = y ^ 2 - d * z ^ 2

private lemma kill (x : ℚˣ) (d : ℕ) (hd : d = 13 ∨ d = 17 ∨ d = 221) (rep : qN d x) :
    obs x = 1 := by
  classical
  let q (p : Nat.Primes) (m : ℚˣ) : ℚ_[p.val]ˣ :=
    Units.map (Rat.castHom ℚ_[p.val]).toMonoidHom m
  have loc (p : Nat.Primes) (e : ℚˣ) (eq : (e : ℚ) = d) :
    padicHilbertSymbol p.val (q p x) (q p e) = 1 := by
    obtain ⟨y, z, h⟩ := rep
    apply
      (hilbertSymbol.eq_one_iff_exists_eq_sq_sub_mul_sq
          (by norm_num : (2 : ℚ_[p.val]) ≠ 0) _ _).mpr
    refine ⟨(y : ℚ_[p.val]), (z : ℚ_[p.val]), ?_⟩
    change
      ((x : ℚ) : ℚ_[p.val]) =
        (y : ℚ_[p.val]) ^ 2 - ((e : ℚ) : ℚ_[p.val]) * (z : ℚ_[p.val]) ^ 2
    rw [eq, h]; push_cast; rfl
  have sq17 (p : Nat.Primes) (h : IsSquare (17 : ℚ_[p.val])) : symbol x b p = 1 :=
    hilbertSymbol.eq_one_of_isSquare_right h
  have sq13 (p : Nat.Primes) (h : split p) : symbol x a p = 1 :=
    hilbertSymbol.eq_one_of_isSquare_right h
  have times (p : Nat.Primes) :
    padicHilbertSymbol p.val (q p x) (q p (rat a * rat b)) =
      symbol x a p * symbol x b p := by
    rw [show q p (rat a * rat b) = q p (rat a) * q p (rat b) from map_mul _ _ _]
    exact padicHilbertSymbol.mul_right ..
  rcases hd with rfl | rfl | rfl
  · rw [← (global x b).2]; apply finprod_congr; intro p; by_cases h : split p
    · simp [masked, h]
    · rw [masked, ite_eq_right h]; rcases (dichotomy p.val).resolve_left h with s | s
      · exact (sq17 p s).symm
      · have e : padicHilbertSymbol p.val (q p x) (q p (rat a * rat b)) = 1 :=
          hilbertSymbol.eq_one_of_isSquare_right
            (by change IsSquare (((13 : ℚ) * 17 : ℚ) : ℚ_[p.val]); norm_num; exact s)
        rw [times, show symbol x a p = 1 from loc p (rat a) rfl, one_mul] at e
        exact e.symm
  · apply finprod_eq_one_of_forall_eq_one; intro p
    by_cases s : split p <;>
      simp [masked, s, show symbol x b p = 1 from loc p (rat b) rfl]
  · apply finprod_eq_one_of_forall_eq_one; intro p; by_cases s : split p
    · rw [masked, ite_eq_left s]
      have e := loc p (rat a * rat b) (by norm_num [rat, a, b, prime])
      rw [times, sq13 p s, one_mul] at e; exact e
    · simp [masked, s]

private def norm4 {F : Type*} [Field F] (a b c d : F) :=
  (a ^ 2 + 13 * b ^ 2 - 17 * (c ^ 2 + 13 * d ^ 2)) ^ 2 - 13 * (2 * a * b - 34 * c * d) ^ 2

private lemma local4 {F : Type*} [Field F] [CharZero F] (x : F)
    (split : IsSquare (13 : F) ∨ IsSquare (17 : F) ∨ IsSquare (221 : F)) :
    ∃ a b c d : F, norm4 a b c d = x ^ 2 := by
  have lift (n : F) (hn : n ≠ 0) (s : IsSquare n) : ∃ a b : F, a ^ 2 - n * b ^ 2 = x := by
    obtain ⟨s, hs⟩ := s
    have nz : s ≠ 0 := by intro z; rw [z, mul_zero] at hs; exact hn hs
    refine ⟨(x + 1) / 2, (x - 1) / (2 * s), ?_⟩; rw [hs]; field_simp; ring
  rcases split with s | s | s
  · obtain ⟨a, b, e⟩ := lift 13 (by norm_num) s
    exact ⟨a, b, 0, 0, by rw [← e]; dsimp [norm4]; ring⟩
  · obtain ⟨a, c, e⟩ := lift 17 (by norm_num) s
    exact ⟨a, 0, c, 0, by rw [← e]; dsimp [norm4]; ring⟩
  · obtain ⟨a, d, e⟩ := lift 221 (by norm_num) s
    exact ⟨a, 0, 0, d, by rw [← e]; dsimp [norm4]; ring⟩

private lemma crit (l : Nat.Primes) (hl : l.val ≠ 2) (la : l ≠ a) (lb : l ≠ b)
    (hasse :
      ∀ d : Nat.Primes, d = a ∨ d = b → (∀ p, symbol (rat l) d p = 1) → qN d.val (rat l))
    (tower :
      (∃ a b c d : ℚ, norm4 a b c d = (l.val : ℚ) ^ 2) ↔
        ∃ x y z : ℚˣ, rat l = x * y * z ∧ qN 13 x ∧ qN 17 y ∧ qN 221 z) :
    (∃ a b c d : ℚ, norm4 a b c d = (l.val : ℚ) ^ 2) ↔
      legendreSym 13 l.val = 1 ∨ legendreSym 17 l.val = 1 := by
  classical
  rw [tower]; constructor
  · rintro ⟨x, y, z, eq, hx, hy, hz⟩
    have one : obs (rat l) = 1 := by
      rw [eq, mult, mult, kill x 13 (by tauto) hx, kill y 17 (by tauto) hy,
        kill z 221 (by tauto) hz, one_mul, one_mul]
    rw [primeObs l hl la lb] at one; by_cases s : legendreSym 13 l.val = 1
    · exact Or.inl s
    · rw [ite_eq_right s, one_mul] at one; exact Or.inr one
  · have one (n : ℕ) : qN n 1 := ⟨1, 0, by norm_num⟩
    rintro (s | s)
    · refine ⟨rat l, 1, 1, by simp, hasse a (Or.inl rfl) (fun p => ?_), one _, one _⟩
      rw [primeSymbol l a p hl la (Or.inl rfl)]
      change (if _ then legendreSym 13 l.val else 1) = 1; simp [s]
    · refine ⟨1, rat l, 1, by simp, one _, hasse b (Or.inr rfl) (fun p => ?_), one _⟩
      rw [primeSymbol l b p hl lb (Or.inr rfl)]
      change (if _ then legendreSym 17 l.val else 1) = 1; simp [s]

private def blocked (u : (ZMod 221)ˣ) : Prop :=
  ¬IsSquare ((u.val.val : ℕ) : ZMod 13) ∧ ¬IsSquare ((u.val.val : ℕ) : ZMod 17)

private lemma census :
    Nat.card { u : (ZMod 221)ˣ // blocked u } = 48 ∧
      Nat.card { u : (ZMod 221)ˣ // ¬blocked u } = 144 :=
  by simp only [blocked, Nat.card_eq_fintype_card, Fintype.card_subtype]; decide +kernel

private lemma modCriterion (l : Nat.Primes) (hl : l.val.Coprime 221) :
    ¬blocked (ZMod.unitOfCoprime l.val hl) ↔
      legendreSym 13 l.val = 1 ∨ legendreSym 17 l.val = 1 := by
  have nz (p : ℕ) (dvd : p ∣ 221) (hp : p.Prime) : (l.val : ZMod p) ≠ 0 := by
    intro h
    have d : p ∣ l.val := (ZMod.natCast_eq_zero_iff ..).mp h; have := Nat.dvd_gcd d dvd
    rw [hl.gcd_eq_one] at this; exact hp.not_dvd_one this
  have cast (p : ℕ) (d : p ∣ 221) : ((l.val % 221 : ℕ) : ZMod p) = (l.val : ZMod p) := by
    rw [ZMod.natCast_eq_natCast_iff]; unfold Nat.ModEq; rw [Nat.mod_mod_of_dvd _ d]
  change
    ¬(¬IsSquare ((l.val % 221 : ℕ) : ZMod 13) ∧ ¬IsSquare ((l.val % 221 : ℕ) : ZMod 17)) ↔
      _
  rw [cast 13 (by decide), cast 17 (by decide),
    legendreSym.eq_one_iff' _ (nz 13 (by decide) (by decide)),
    legendreSym.eq_one_iff' _ (nz 17 (by decide) (by decide))]
  tauto

/--
**Prime-square norms from the field generated by square roots of thirteen and seventeen.**
For a prime $\ell$ not dividing $442$, its square is a norm at every completion.
It is a rational norm if and only if at least one of the quadratic symbols of
$\ell$ modulo thirteen and seventeen is positive. There are 48 obstructed and
144 unobstructed invertible residue classes modulo 221. In particular 25 is a
local norm everywhere but not a global norm.

Use the biquadratic norm form in the basis of the two radicals and their product.
For the global comparison assume the cyclic Hasse norm criterion for each of the
two quadratic fields, and the norm-product identity: a rational square is a norm
from the biquadratic field exactly when its square root is a product of rational
norms from the three quadratic subfields. The local symbols, their product over
places splitting thirteen, and the prime criterion are computed here. Off the
prime and seventeen the relevant local factors are trivial; when thirteen splits
at the prime, quadratic reciprocity cancels the two possible negative signs.

Source: Kiran S. Kedlaya, [*Notes on class field theory*](https://kskedlaya.org/cft/sec_ideles-cohom2.html#exer-Hasse_norm_theorem),
§7.2, Exercise 1 and Theorem 7.2.10. The exercise treats 25; the residue-class count and criterion
for all such prime squares are deductions. -/
public theorem biquadratic_prime_square_norm_obstruction_modulo_two_twenty_one :
    let _normPublic13 : Fact (Nat.Prime 13) := ⟨by decide⟩
    let _normPublic17 : Fact (Nat.Prime 17) := ⟨by decide⟩
    let N {F : Type} [Field F] (x : F) :=
      ∃ a b c d : F,
        (a ^ 2 + 13 * b ^ 2 - 17 * (c ^ 2 + 13 * d ^ 2)) ^ 2 -
            13 * (2 * a * b - 34 * c * d) ^ 2 =
          x
    let fail (u : (ZMod 221)ˣ) :=
      ¬IsSquare ((u.val.val : ℕ) : ZMod 13) ∧ ¬IsSquare ((u.val.val : ℕ) : ZMod 17)
    Nat.card { u // fail u } = 48 ∧
      Nat.card { u // ¬fail u } = 144 ∧
        (legendreSym 13 5 = -1 ∧ legendreSym 17 5 = -1) ∧
          (∀ p : ℕ, [Fact p.Prime] → ∀ x : ℚ_[p], N (x ^ 2)) ∧
            (∀ x : ℝ, N (x ^ 2)) ∧
              ∀ (l : Nat.Primes) (odd : l.val ≠ 2) (cp : l.val.Coprime 221),
                let n (d : ℕ) (x : ℚˣ) := ∃ y z : ℚ, x.val = y ^ 2 - d * z ^ 2
                let q : ℚˣ := Units.mk0 (l.val : ℚ) (by exact_mod_cast l.prop.ne_zero)
                (∀ d : Nat.Primes,
                    d.val = 13 ∨ d.val = 17 →
                      (∀ p : Nat.Primes,
                          let _normPublicPlace : Fact p.val.Prime := ⟨p.prop⟩
                          let m := Units.map (Rat.castHom ℚ_[p.val]).toMonoidHom
                          padicHilbertSymbol p.val (m q)
                              (m
                                (Units.mk0 (d.val : ℚ)
                                  (by exact_mod_cast d.prop.ne_zero))) =
                            1) →
                        n d.val q) →
                  (N ((l.val : ℚ) ^ 2) ↔
                      ∃ x y z : ℚˣ, q = x * y * z ∧ n 13 x ∧ n 17 y ∧ n 221 z) →
                    (N ((l.val : ℚ) ^ 2) ↔
                        legendreSym 13 l.val = 1 ∨ legendreSym 17 l.val = 1) ∧
                      (N ((l.val : ℚ) ^ 2) ↔ ¬fail (ZMod.unitOfCoprime l.val cp)) := by
  intro _ _ N fail
  refine
    ⟨census.1, census.2, ⟨by decide +kernel, by decide +kernel⟩, fun p _ x =>
      local4 x (dichotomy p), fun x =>
      local4 x (Or.inl (Real.isSquare_iff.mpr (by norm_num))), ?_⟩
  intro l odd cp n q hasse prod; have na : l ≠ a := by rintro rfl; revert cp; decide
  have nb : l ≠ b := by rintro rfl; revert cp; decide
  have eq :=
    crit l odd na nb
      (fun d h =>
        hasse d
          (h.imp (fun e => congrArg Subtype.val e) (fun e => congrArg Subtype.val e)))
      prod
  exact ⟨eq, eq.trans (modCriterion l cp).symm⟩


end BiquadraticNorm

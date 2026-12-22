/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

/-!
# Three-prime congruence families with full symmetric Galois action

## References

* J. S. Milne, *Algebraic Number Theory*, Lemma 8.26 and Example 8.27.
-/

open NumberField Module
namespace Polynomial

private noncomputable abbrev rat (F : ℤ[X]) := F.map (Int.castRingHom ℚ)
private noncomputable abbrev modp (F : ℤ[X]) (p : ℕ) := F.map (Int.castRingHom (ZMod p))
private noncomputable abbrev Rts (F : ℤ[X]) := (rat F).rootSet (rat F).SplittingField
private noncomputable def act (F : ℤ[X]) : (rat F).Gal →* Equiv.Perm (Rts F) :=
  letI : Fact (((rat F).map (algebraMap _ (rat F).SplittingField)).Splits) :=
    ⟨SplittingField.splits _⟩
  Gal.galActionHom _ _

private lemma specialize {F : ℤ[X]} (hm : F.Monic) (sep : (rat F).Separable)
    (p : ℕ) [Fact p.Prime] (good : (modp F p).Separable) {C : Prop}
    (useData : ∀ (T : Type) [Field T] [Fintype T] [Algebra (ZMod p) T],
      ((modp F p).map (algebraMap (ZMod p) T)).Splits →
      ∀ (σ : (rat F).Gal) (r : Rts F → T), Function.Injective r →
      (∀ y, y ∈ (modp F p).rootSet T → ∃ x, r x = y) →
      (∀ x, r x ∈ (modp F p).rootSet T) →
      (∀ x, r (act F σ x) = (r x) ^ p) → C) : C := by
  classical
  let f := rat F; let L := f.SplittingField; let G := L ≃ₐ[ℚ] L
  let fs : Fact ((f.map (algebraMap ℚ L)).Splits) := ⟨SplittingField.splits f⟩
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L := IsGalois.of_separable_splitting_field sep
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}; let := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨Q, mQ, lies⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  let := mQ; let := lies; let := mQ.isPrime; let := Ideal.Quotient.field Q
  let := Ideal.Quotient.field P
  let T := (𝓞 L) ⧸ Q; let B := ℤ ⧸ P
  let e := Int.quotientSpanNatEquivZMod p
  let := Fintype.ofEquiv (ZMod p) e.symm.toEquiv
  have cardB : Fintype.card B = p := by rw [Fintype.card_congr e.toEquiv, ZMod.card]
  have qnz : Q ≠ ⊥ := by
    have hp := Ideal.map_le_of_le_comap (Q.over_def P).le
    intro h; rw [h] at hp; simp [P, Ideal.map_span, NeZero.ne p] at hp
  let := Fintype.ofFinite T
  let := IsGaloisGroup.of_isFractionRing G ℤ (𝓞 L) ℚ L
  let τ := FiniteField.frobeniusAlgEquivOfAlgebraic B T
  -- Lift the residue Frobenius through the decomposition group.
  obtain ⟨a, ha⟩ := Ideal.Quotient.stabilizerHom_surjective G P Q τ
  let z : ZMod p →+* T := (algebraMap B T).comp e.symm.toRingHom
  let : Algebra (ZMod p) T := z.toAlgebra
  let fo := F.map (algebraMap ℤ (𝓞 L)); let m := Ideal.Quotient.mk Q
  have compat : fo.map m = (modp F p).map z := by
    simp only [fo, modp, map_map]; congr 1; exact Subsingleton.elim _ _
  have equivL : fo.map (algebraMap (𝓞 L) L) = f.map (algebraMap ℚ L) := by
    simp only [fo, f, rat, map_map]; congr 1
  have spL : (fo.map (algebraMap (𝓞 L) L)).Splits := equivL ▸ SplittingField.splits f
  have spO := spL.of_splits_algebraMap (by
    intro x hx; refine ⟨⟨x, F, hm, ?_⟩, rfl⟩; have H := aeval_eq_zero_of_mem_rootSet hx
    simp only [fo, aeval_def, eval₂_map] at H ⊢; convert H using 2; exact Subsingleton.elim _ _)
  have red : ((modp F p).map z).Splits := compat ▸ spO.map m
  have intg (x : Rts F) : IsIntegral ℤ x.val := by
    refine ⟨F, hm, ?_⟩; have H := aeval_eq_zero_of_mem_rootSet x.prop
    simp only [rat, aeval_def, eval₂_map] at H ⊢; convert H using 2; exact Subsingleton.elim _ _
  let u (x : Rts F) : 𝓞 L := ⟨x.val, intg x⟩
  have inroot (x : Rts F) : u x ∈ fo.roots := by
    apply (mem_roots (hm.map _).ne_zero).mpr
    apply (FaithfulSMul.algebraMap_injective (𝓞 L) L); rw [map_zero]
    rw [← Polynomial.eval₂_at_apply, ←Polynomial.eval_map]
    change (fo.map (algebraMap (𝓞 L) L)).eval x.val = 0
    rw [equivL, eval_map]; exact aeval_eq_zero_of_mem_rootSet x.2
  -- Good reduction makes the reductions of all the integral roots distinct.
  have mr := spO.roots_map_of_ne_zero (φ := m) ((hm.map _).map _).ne_zero
  have nod : (fo.roots.map m).Nodup := by rw [← mr, compat]; exact nodup_roots good.map
  have inj := (Multiset.nodup_map_iff_inj_on (nod.of_map m)).mp nod
  let r (x : Rts F) := m (u x)
  have ri : Function.Injective r := by
    intro x y eq
    exact Subtype.ext (congrArg (fun b : 𝓞 L => b.val) (inj _ (inroot x) _ (inroot y) eq))
  have memr (x : Rts F) : r x ∈ (modp F p).rootSet T := by
    rw [rootSet_def]; change r x ∈ (((modp F p).map z).roots.toFinset : Finset T)
    rw [Multiset.mem_toFinset, ←compat, mr]; exact Multiset.mem_map.mpr ⟨_, inroot x, rfl⟩
  let rr (x : Rts F) : (modp F p).rootSet T := ⟨r x, memr x⟩
  have onto : Function.Surjective rr := by
    refine ((Fintype.bijective_iff_injective_and_card rr).mpr ⟨?_, ?_⟩).2
    · exact fun _ _ eq => ri (congrArg Subtype.val eq)
    · change Fintype.card ((rat F).rootSet L) = Fintype.card ((modp F p).rootSet T)
      rw [card_rootSet_eq_natDegree good red,
        card_rootSet_eq_natDegree sep (SplittingField.splits _)]
      exact (hm.natDegree_map _).trans (hm.natDegree_map _).symm
  let σ := Gal.restrict f L a.val
  apply useData T red σ r ri (fun y hy => by
    obtain ⟨x, h⟩ := onto ⟨y, hy⟩; exact ⟨x, congrArg Subtype.val h⟩) memr
  intro x
  have cp : u (act F σ x) = a.val • u x := by
    apply Subtype.ext; exact Gal.galActionHom_restrict f L a.val x
  change m (u (act F σ x)) = _; rw [cp]; have he := Ideal.Quotient.stabilizerHom_apply Q P G a (u x)
  rw [ha] at he; exact he.symm.trans (by
    change (r x) ^ (Fintype.card B) = (r x) ^ p; rw [cardB])

private lemma pow_action {α T : Type*} [Monoid T] {π : Equiv.Perm α} {r : α → T} {p : ℕ}
    (h : ∀ x, r (π x) = r x ^ p) (k : ℕ) (x : α) : r ((π ^ k) x) = r x ^ (p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ' π, Equiv.Perm.mul_apply, h, ih, ←pow_mul, pow_succ]

private lemma root_period {p : ℕ} [Fact p.Prime] {T : Type*} [Field T] [Algebra (ZMod p) T]
    (g : (ZMod p)[X]) (hg : g.Monic) (irr : Irreducible g) {y : T} (hy : aeval y g = 0)
    (k : ℕ) : y ^ (p ^ k) = y ↔ g.natDegree ∣ k := by
  have mini : g = minpoly (ZMod p) y := by
    simpa [hg.leadingCoeff] using minpoly.eq_of_irreducible irr hy
  have crit := irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := k)
  rw [Nat.card_eq_fintype_card, ZMod.card] at crit; rw [crit]
  constructor
  · intro eq; rw [mini]; apply minpoly.dvd; simp [eq]
  · intro dvd; have eq := aeval_eq_zero_of_dvd_aeval_eq_zero dvd hy
    simpa [sub_eq_zero] using eq

private lemma conjugates_by_power {p : ℕ} [Fact p.Prime] {T : Type*} [Field T] [Finite T]
    [Algebra (ZMod p) T] {g : (ZMod p)[X]} (irr : Irreducible g) {x y : T}
    (hx : aeval x g = 0) (hy : aeval y g = 0) : ∃ k : ℕ, x ^ (p ^ k) = y := by
  let := Fintype.ofFinite T
  have eq := (minpoly.eq_of_irreducible irr hy).symm.trans (minpoly.eq_of_irreducible irr hx)
  obtain ⟨b, hb⟩ := (Normal.minpoly_eq_iff_mem_orbit T).mp eq
  obtain ⟨k, hk⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) T).2 b
  refine ⟨k.val, ?_⟩; subst b
  change ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) T ^ k.val) x) = y at hb
  simpa only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    ZMod.card] using hb

private lemma point_stabilizer {F : ℤ[X]} (hm : F.Monic) (sep : (rat F).Separable)
    (c : ZMod 3) {g : (ZMod 3)[X]} (irr : Irreducible g)
    (fac : modp F 3 = (X - C c) * g) (good : (modp F 3).Separable) :
    ∃ b : Rts F, ∀ x y : Rts F, x ≠ b → y ≠ b →
      ∃ t : (rat F).Gal, act F t b = b ∧ act F t x = y := by
  apply specialize hm sep 3 good; intro T fld ft alg split σ r inj onto mem fr
  let c' := algebraMap (ZMod 3) T c
  have isroot : c'∈(modp F 3).rootSet T := by
    apply mem_rootSet.mpr; refine ⟨(hm.map _).ne_zero, ?_⟩
    change aeval c' (modp F 3) = 0; rw [fac]; simp [c']
  obtain ⟨b, hb⟩ := onto c' isroot
  have fixed : act F σ b = b := by
    apply inj; rw [fr, hb]; exact (map_pow (algebraMap (ZMod 3) T) c 3).symm.trans
      (congrArg _ (ZMod.pow_card c))
  have other (x : Rts F) (ne : x ≠ b) : aeval (r x) g = 0 := by
    have eq := aeval_eq_zero_of_mem_rootSet (mem x); rw [fac, map_mul, mul_eq_zero] at eq
    refine eq.resolve_left (fun e => ne (inj ?_)); rw [hb]; simpa [c', sub_eq_zero] using e
  refine ⟨b, ?_⟩; intro x y xb yb
  obtain ⟨k, hk⟩ := conjugates_by_power irr (other x xb) (other y yb)
  refine ⟨σ ^ k, ?_, ?_⟩
  · rw [map_pow, Equiv.Perm.coe_pow]; exact Function.iterate_fixed fixed k
  · apply inj; rw [map_pow, pow_action fr, hk]

private lemma odd_product {p : ℕ} [Fact p.Prime] (L : List ((ZMod p)[X]))
    (h : ∀ g ∈ L, Odd g.natDegree) : Odd (L.map natDegree).prod := by
  induction L with
  | nil => simp
  | cons a l ih => exact (h a (by simp)).mul (ih (fun g hg => h g (by simp [hg])))

open scoped Classical in
private lemma at_five {F : ℤ[X]} [DecidableEq (Rts F)] (hm : F.Monic) (sep : (rat F).Separable)
    {g : (ZMod 5)[X]} (hg : g.Monic) (irr : Irreducible g) (deg : g.natDegree = 2)
    {L : List ((ZMod 5)[X])} (hl : ∀ h ∈ L, h.Monic ∧ Irreducible h ∧ Odd h.natDegree)
    (fac : modp F 5 = g * L.prod) (good : (modp F 5).Separable) :
    ∃ t : (rat F).Gal, (act F t).IsSwap := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply specialize hm sep 5 good; intro T fld ft alg split σ r inj onto mem fr
  -- This odd exponent fixes every odd-degree root and swaps the quadratic pair.
  let k := (L.map natDegree).prod
  have odd := odd_product L (fun h hh => (hl h hh).2.2)
  have div : g ∣ modp F 5 := ⟨_, fac⟩
  have sp := split.of_dvd (Polynomial.map_ne_zero (hm.map _).ne_zero) (map_dvd (algebraMap _ T) div)
  let S := g.rootSet T
  have cardS : S.ncard = 2 := (Nat.card_coe_set_eq _).symm.trans (by
    rw [Nat.card_eq_fintype_card]; exact (card_rootSet_eq_natDegree (good.of_dvd div) sp).trans deg)
  have sub : S ⊆ Set.range r := by
    intro y hy; apply onto; exact mem_rootSet.mpr ⟨(hm.map _).ne_zero,
      aeval_eq_zero_of_dvd_aeval_eq_zero div (aeval_eq_zero_of_mem_rootSet hy)⟩
  have moved (x : Rts F) : act F (σ ^ k) x ≠ x ↔ r x ∈ S := by
    rw [map_pow]; by_cases root : r x ∈ S
    · simp only [root, iff_true]; intro fix
      have eq := (pow_action fr k x).symm.trans (congrArg r fix)
      have dv := (root_period g hg irr (aeval_eq_zero_of_mem_rootSet root) k).mp eq
      rw [deg] at dv; exact odd.not_two_dvd_nat dv
    · simp only [root, iff_false, not_not]; apply inj; rw [pow_action fr]
      have a := aeval_eq_zero_of_mem_rootSet (mem x); rw [fac, map_mul, mul_eq_zero] at a
      have hL := a.resolve_left (fun h => root (mem_rootSet.mpr ⟨irr.ne_zero, h⟩))
      have z : (L.map (aeval (r x))).prod = 0 := by simpa only [map_list_prod] using hL
      obtain ⟨h, hmemb, hr⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp z)
      have hf := hl h hmemb
      apply (root_period h hf.1 hf.2.1 hr k).mpr
      exact List.dvd_prod (List.mem_map.mpr ⟨h, hmemb, rfl⟩)
  refine ⟨σ ^ k, Equiv.Perm.card_support_eq_two.mp ?_⟩
  have eq : ((act F (σ ^ k)).support : Set (Rts F)) = r ⁻¹' S := by
    ext x; exact (Equiv.Perm.mem_support).trans (moved x)
  rw [← Set.ncard_coe_finset, eq, Set.ncard_preimage_of_injective_subset_range inj sub, cardS]

open scoped Classical in
private lemma all_perms {A S : Type*} [Finite A] [DecidableEq A] [Group S] (a : S →* Equiv.Perm A)
    (trans : ∀ x y : A, ∃ t, a t x = y) (b : A)
    (stab : ∀ x y, x ≠ b → y ≠ b → ∃ t, a t b = b ∧ a t x = y)
    (sw : ∃ t, (a t).IsSwap) : Function.Surjective a := by
  classical
  let H := a.range
  have conj (u v : A) (s : S) (h : Equiv.swap u v ∈ H) : Equiv.swap (a s u) (a s v) ∈ H := by
    have has : a s ∈ H := ⟨s, rfl⟩
    have m := H.mul_mem (H.mul_mem has h) (H.inv_mem has)
    rwa [Equiv.mul_swap_eq_swap_mul, mul_inv_cancel_right] at m
  obtain ⟨t, i, j, ne, hij⟩ := sw
  obtain ⟨s, hs⟩ := trans i b
  have w := conj i j s ⟨t, hij⟩; rw [hs] at w
  have jb : a s j ≠ b := fun eq => ne ((a s).injective (hs.trans eq.symm))
  -- Move one end of a known transposition to b, then move its other end.
  have star (v : A) (hv : v ≠ b) : Equiv.swap b v ∈ H := by
    obtain ⟨s', e, d⟩ := stab _ _ jb hv; simpa [e, d] using conj b (a s j) s' w
  apply MonoidHom.range_eq_top.mp
  rw [← top_le_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
  rintro _ ⟨u, v, n, rfl⟩; obtain ⟨l, hl⟩ := trans b u
  have nv : (a l).symm v ≠ b := fun eq => n (hl.symm.trans ((a l).symm_apply_eq.mp eq).symm)
  change Equiv.swap u v ∈ H
  simpa only [hl, Equiv.apply_symm_apply] using conj b ((a l).symm v) l (star _ nv)

private noncomputable abbrev family (a b c h : ℤ[X]) : ℤ[X] :=
  C 15 * a + C 10 * b - C 24 * c + C 30 * h

private lemma family_shape {a b c h : ℤ[X]} {n : ℕ}
    (ma : a.Monic) (mb : b.Monic) (mc : c.Monic)
    (da : a.natDegree = n) (db : b.natDegree = n) (dc : c.natDegree = n) (dh : h.degree < n) :
    (family a b c h).Monic ∧ (family a b c h).natDegree = n := by
  let f := family a b c h
  have coeff (i : ℕ) :
      f.coeff i = 15 * a.coeff i + 10 * b.coeff i - 24 * c.coeff i + 30 * h.coeff i :=
    by simp only [f, family, coeff_add, coeff_sub, coeff_C_mul]
  have top : f.coeff n = 1 := by
    have ca : a.coeff n = 1 := by simpa only [da] using ma.coeff_natDegree
    have cb : b.coeff n = 1 := by simpa only [db] using mb.coeff_natDegree
    have cc : c.coeff n = 1 := by simpa only [dc] using mc.coeff_natDegree
    rw [coeff, ca, cb, cc, coeff_eq_zero_of_degree_lt dh]; norm_num
  have d : f.natDegree = n := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => by
      rw [coeff, coeff_eq_zero_of_natDegree_lt (da.trans_lt hi),
        coeff_eq_zero_of_natDegree_lt (db.trans_lt hi),
        coeff_eq_zero_of_natDegree_lt (dc.trans_lt hi),
        coeff_eq_zero_of_degree_lt (dh.trans (by exact_mod_cast hi))]; ring))
    (top.trans_ne one_ne_zero)
  exact ⟨show f.leadingCoeff = 1 by rw [←  coeff_natDegree, d, top], d⟩

private lemma reductions (a b c h : ℤ[X]) :
    modp (family a b c h) 2 = modp a 2 ∧ modp (family a b c h) 3 = modp b 3 ∧
    modp (family a b c h) 5 = modp c 5 := by
  have val (p i : ℕ) : (modp (family a b c h) p).coeff i =
      (15 : ZMod p) * (a.coeff i : ZMod p) + 10 * (b.coeff i : ZMod p) -
        24 * (c.coeff i : ZMod p) + 30 * (h.coeff i : ZMod p) := by
    simp only [modp, coeff_map, family, coeff_add, coeff_sub, coeff_ofNat_mul,
      map_add, map_sub, map_mul, _root_.map_ofNat]; rfl
  constructor
  · ext i; rw [val]; simp only [show (15 : ZMod 2) = 1 by decide, show (10 : ZMod 2) = 0 by decide,
      show (24 : ZMod 2) = 0 by decide, show (30 : ZMod 2) = 0 by decide]; simp [modp]
  constructor
  · ext i; rw [val]; simp only [show (15 : ZMod 3) = 0 by decide, show (10 : ZMod 3) = 1 by decide,
      show (24 : ZMod 3) = 0 by decide, show (30 : ZMod 3) = 0 by decide]; simp [modp]
  · ext i; rw [val]; simp only [show (15 : ZMod 5) = 0 by decide, show (10 : ZMod 5) = 0 by decide,
      show (24 : ZMod 5) = -1 by decide, show (30 : ZMod 5) = 0 by decide]; simp [modp]

/-- **Three prescribed prime reductions give a monic family with full symmetric Galois group.**
Let $f_2\in\mathbb F_2[X]$, $f_3\in\mathbb F_3[X]$ and $f_5\in\mathbb F_5[X]$ be monic of the same
degree $n$, with $f_2$ irreducible, $f_3$ squarefree and equal to a linear factor $X-r$ times an
irreducible polynomial, and $f_5$ squarefree and equal to a monic irreducible quadratic times a
(possibly empty) product of monic irreducible polynomials of odd degree. Then there exist monic
lifts $a,b,c\in\mathbb Z[X]$ reducing to $f_2$, $f_3$, $f_5$ respectively, such that for every
$h\in\mathbb Z[X]$ of degree below $n$, the polynomial $F=15a+10b-24c+30h$ is monic of degree $n$,
reduces to $f_p$ modulo $p$ for $p=2,3,5$, is irreducible over $\mathbb Q$, and every
permutation of its roots comes from an automorphism of its splitting field over $\mathbb Q$.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
v3.08, Lemma 8.26 and Example 8.27, p. 146. The monic weights 15, 10, −24 and the family of
perturbations are derived here. The same argument allows any list of odd-degree factors. -/
public theorem three_prime_crt_full_symmetric_galois_family
    {n : ℕ} (f₂ : (ZMod 2)[X]) (f₃ : (ZMod 3)[X]) (f₅ : (ZMod 5)[X])
    (m₂ : f₂.Monic) (m₃ : f₃.Monic) (m₅ : f₅.Monic)
    (d₂ : f₂.natDegree = n) (d₃ : f₃.natDegree = n) (d₅ : f₅.natDegree = n)
    (i₂ : Irreducible f₂) (s₃ : f₃.Separable) (s₅ : f₅.Separable)
    (h₃ : ∃ c g, Irreducible g ∧ f₃ = (X - C c) * g)
    (h₅ : ∃ (q : (ZMod 5)[X]) (l : List ((ZMod 5)[X])), q.Monic ∧ Irreducible q ∧
      q.natDegree = 2 ∧ (∀ g ∈ l, g.Monic ∧ Irreducible g ∧ Odd g.natDegree) ∧ f₅ = q * l.prod) :
    ∃ a b c : ℤ[X], a.Monic ∧ b.Monic ∧ c.Monic ∧
      a.map (Int.castRingHom (ZMod 2)) = f₂ ∧ b.map (Int.castRingHom (ZMod 3)) = f₃ ∧
      c.map (Int.castRingHom (ZMod 5)) = f₅ ∧ ∀ h : ℤ[X], h.degree < n →
      let F : ℤ[X] := C 15 * a + C 10 * b - C 24 * c + C 30 * h
      let f : ℚ[X] := F.map (Int.castRingHom ℚ)
      letI : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
      F.Monic ∧ F.natDegree = n ∧ F.map (Int.castRingHom (ZMod 2)) = f₂ ∧
        F.map (Int.castRingHom (ZMod 3)) = f₃ ∧ F.map (Int.castRingHom (ZMod 5)) = f₅ ∧
        Irreducible f ∧ Function.Surjective (Gal.galActionHom f f.SplittingField) := by
  classical
  have lift {p : ℕ} (g : (ZMod p)[X]) (hg : g.Monic) :
      ∃ u : ℤ[X], modp u p = g ∧ u.natDegree = g.natDegree ∧ u.Monic :=
    lifts_and_natDegree_eq_and_monic (mem_lifts_of_surjective
      (f := Int.castRingHom (ZMod p)) ZMod.intCast_surjective _) hg
  obtain ⟨a, ra, da, ma⟩ := lift f₂ m₂; obtain ⟨b, rb, db, mb⟩ := lift f₃ m₃
  obtain ⟨c, rc, dc, mc⟩ := lift f₅ m₅
  refine ⟨a, b, c, ma, mb, mc, ra, rb, rc, ?_⟩; intro h dh
  let F := family a b c h
  obtain ⟨hm, deg⟩ := family_shape ma mb mc (da.trans d₂) (db.trans d₃) (dc.trans d₅) dh
  obtain ⟨ea, eb, ec⟩ := reductions a b c h
  have r₂ : modp F 2 = f₂ := ea.trans ra; have r₃ : modp F 3 = f₃ := eb.trans rb
  have r₅ : modp F 5 = f₅ := ec.trans rc
  have ii : Irreducible F := hm.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) F
    (show Irreducible (modp F 2) by rw [r₂]; exact i₂)
  have ir : Irreducible (rat F) := hm.irreducible_iff_irreducible_map_fraction_map.mp ii
  refine ⟨hm, deg, r₂, r₃, r₅, ir, ?_⟩; change Function.Surjective (act F)
  obtain ⟨z, g, ig, fac⟩ := h₃; obtain ⟨b₀, stab⟩ := point_stabilizer hm ir.separable z ig
    (r₃.trans fac) (show (modp F 3).Separable by rw [r₃]; exact s₃)
  obtain ⟨q, l, mq, iq, dq, hl, fac₅⟩ := h₅
  apply all_perms (act F) _ b₀ stab (at_five (F := F) hm ir.separable mq iq dq hl
    (r₅.trans fac₅) (show (modp F 5).Separable by rw [r₅]; exact s₅))
  let f := rat F; let E := f.SplittingField
  let : Fact ((f.map (algebraMap ℚ E)).Splits) := ⟨SplittingField.splits f⟩
  let := Gal.galAction_isPretransitive f E ir
  intro x y; exact MulAction.exists_smul_eq f.Gal x y

end Polynomial

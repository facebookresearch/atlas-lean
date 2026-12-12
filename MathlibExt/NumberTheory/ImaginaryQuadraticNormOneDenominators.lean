/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticFieldPrimeDecomposition
public import MathlibExt.NumberTheory.NumberField.SmallImaginaryQuadraticClassNumbers
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.Tactic

/-!
# Least denominators on an imaginary quadratic norm-one torus

## References

* J. S. Milne, *Algebraic Number Theory*, Exercise 5-3.
-/

namespace NumberField
open Module Algebra Ideal Finset UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]
private abbrev R (K : Type*) [Field K] :=
  𝓞 K

private noncomputable abbrev pr (K : Type*) [Field K] (n : ℕ) :=
  Ideal.span {(n : R K)}

omit [NumberField K] in
private lemma pmul (a b : ℕ) : pr K (a * b) = pr K a * pr K b := by
  simp only [pr, span_singleton_mul_span_singleton, Nat.cast_mul]

omit [NumberField K] in
private lemma ppow (a k : ℕ) : pr K (a ^ k) = (pr K a) ^ k := by
  simp only [pr, Ideal.span_singleton_pow, Nat.cast_pow]

private abbrev prim (K : Type*) [Field K] [NumberField K] (N : ℕ) :=
  { I : Ideal (R K) // I.absNorm = N ^ 2 ∧ ∀ p : ℕ, p.Prime → ¬pr K p ∣ I }

private lemma normDvd {I J : Ideal (R K)} (h : I ∣ J) : I.absNorm ∣ J.absNorm :=
  map_dvd Ideal.absNorm h

private lemma idDvd {N : ℕ} (I : prim K N) : I.val ∣ pr K (N ^ 2) := by
  apply Ideal.dvd_iff_le.mpr; apply (Ideal.span_singleton_le_iff_mem _).mpr
  simpa only [I.property.1] using Ideal.absNorm_mem I.val

private lemma rel {I J : Ideal (R K)} (h : I.absNorm.Coprime J.absNorm) :
    IsRelPrime I J := by
  intro A a b
  have one : A.absNorm = 1 :=
    Nat.eq_one_of_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd (normDvd a) (normDvd b))
  rw [Ideal.isUnit_iff]; exact Ideal.absNorm_eq_one_iff.mp one

private lemma normRat (rk : finrank ℚ K = 2) (n : ℕ) : (pr K n).absNorm = n ^ 2 := by
  rw [absNorm_span_natCast, RingOfIntegers.rank, rk]

private lemma tensorPrim (rk : finrank ℚ K = 2) {a b : ℕ} (co : a.Coprime b) (ap : 0 < a)
    (_bp : 0 < b) :
    ∃ e : prim K a × prim K b ≃ prim K (a * b), ∀ t, (e t).val = t.1.val * t.2.val := by
  classical
  have dA (x : prim K a) : x.val.absNorm = a ^ 2 := x.property.1
  have dB (x : prim K b) : x.val.absNorm = b ^ 2 := x.property.1
  have cop : (a ^ 2).Coprime (b ^ 2) := (co.pow_left _).pow_right _
  have primProd (x : prim K a) (y : prim K b) (p : ℕ) (hp : p.Prime)
    (dv : pr K p ∣ x.val * y.val) : False := by
    by_cases hd : p ∣ b
    · have pc : p.Coprime a := (co.symm.of_dvd_left hd); apply y.property.2 p hp
      exact
        (rel
              (by
                rw [normRat rk, dA]
                exact (pc.pow_left _).pow_right _)).dvd_of_dvd_mul_left
          dv
    · have pc := hp.coprime_iff_not_dvd.mpr hd; apply x.property.2 p hp
      exact
        (rel
              (by
                rw [normRat rk, dB]
                exact (pc.pow_left _).pow_right _)).dvd_of_dvd_mul_right
          dv
  let f (t : prim K a × prim K b) : prim K (a * b) :=
    ⟨t.1.val * t.2.val, by rw [map_mul, dA, dB, mul_pow], primProd t.1 t.2⟩
  have inj : Function.Injective f := by
    rintro ⟨x, y⟩ ⟨u, v⟩ he; have h := congrArg Subtype.val he
    change x.val * y.val = u.val * v.val at h
    have le (x u : prim K a) (y v : prim K b) (e : x.val * y.val = u.val * v.val) :
      x.val ∣ u.val :=
      (rel (by rw [dA, dB]; exact cop)).dvd_of_dvd_mul_right (e ▸ dvd_mul_right ..)
    have xeq : x = u := Subtype.ext (dvd_antisymm (le x u y v h) (le u x v y h.symm))
    subst u
    have xn : x.val ≠ 0 := by
      intro z; have h := dA x; rw [z, map_zero] at h
      exact (pow_ne_zero 2 ap.ne') h.symm
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel₀ xn h))
  have sur : Function.Surjective f := by
    intro I; have dvd := idDvd I; simp only [mul_pow, pmul] at dvd
    obtain ⟨x, y, dx, dy, eq⟩ := exists_dvd_and_dvd_of_dvd_mul dvd
    have nx := normDvd dx; rw [normRat rk] at nx; have ny := normDvd dy
    rw [normRat rk] at ny
    have nxy := I.property.1; rw [eq, map_mul, mul_pow] at nxy
    have cop' : (a ^ 2).Coprime y.absNorm := (cop.pow_right 2).of_dvd_right ny
    have cop'' : x.absNorm.Coprime (b ^ 2) := (cop.pow_left 2).of_dvd_left nx
    have a₁ : a ^ 2 ∣ x.absNorm := cop'.dvd_of_dvd_mul_right (nxy ▸ dvd_mul_right ..)
    have a₂ : x.absNorm ∣ a ^ 2 := cop''.dvd_of_dvd_mul_right (nxy ▸ dvd_mul_right ..)
    have ex := Nat.dvd_antisymm a₂ a₁; rw [ex] at nxy
    have ey := Nat.eq_of_mul_eq_mul_left (pow_pos ap 2) nxy
    exact
      ⟨(⟨x, ex, fun p hp d => I.property.2 p hp (eq ▸ dvd_trans d (dvd_mul_right ..))⟩,
          ⟨y, ey, fun p hp d => I.property.2 p hp (eq ▸ dvd_trans d (dvd_mul_left ..))⟩),
        Subtype.ext eq.symm⟩
  exact ⟨Equiv.ofBijective f ⟨inj, sur⟩, fun _ => rfl⟩

private lemma localClass {p : ℕ} (hp : p.Prime) {k : ℕ} (kp : 0 < k)
    (rk : finrank ℚ K = 2) (I : prim K (p ^ k)) :
    MetaMathlibExt.kroneckerSym (discr K) p = 1 ∧
      ∃ P Q : Ideal (R K),
        P ≠ Q ∧
          P.IsPrime ∧
            Q.IsPrime ∧
              P.absNorm = p ∧ Q.absNorm = p ∧ pr K p = P * Q ∧ I.val = P ^ (2 * k) := by
  have dv := idDvd I; simp only [← pow_mul, ppow, Nat.mul_comm k 2] at dv
  have ni := I.property.1; simp only [← pow_mul, Nat.mul_comm k 2] at ni
  have cases := primeDecomposition_kroneckerSym_discr rk hp
  let χ := MetaMathlibExt.kroneckerSym (discr K) p
  have signs : χ = -1 ∨ χ = 0 ∨ χ = 1 := by
    rw [show χ = MetaMathlibExt.kroneckerAtPrime (discr K) p from
        MetaMathlibExt.kroneckerSym_prime _ _ hp]
    by_cases h : p = 2
    · subst p; rw [MetaMathlibExt.kroneckerAtPrime_two]
      unfold MetaMathlibExt.kroneckerAtTwo; split_ifs <;> decide
    · let _denominatorPrime : Fact p.Prime := ⟨hp⟩
      simp only [MetaMathlibExt.kroneckerAtPrime, dite_eq_left hp, ite_eq_right h]
      by_cases dz : ((discr K : ℤ) : ZMod p) = 0
      · exact Or.inr (Or.inl ((legendreSym.eq_zero_iff ..).mpr dz))
      · rcases legendreSym.eq_one_or_neg_one p dz with e | e
        · exact Or.inr (Or.inr e)
        · exact Or.inl e
  have factor {P : Ideal (R K)} (h : P.IsPrime) (nz : P ≠ 0) (a : ℕ) {J : Ideal (R K)}
    (d : J ∣ P ^ a) : ∃ s ≤ a, J = P ^ s := by
    simpa only [associated_iff_eq] using
      (dvd_prime_pow (Ideal.prime_of_isPrime nz h) a).mp d
  rcases signs with h | h | h
  · obtain ⟨prime, norm⟩ := cases.2.2 h; change (pr K p).absNorm = p ^ 2 at norm
    have nz : pr K p ≠ 0 := by
      intro z; rw [show pr K p = 0 from z, map_zero] at norm
      exact pow_ne_zero _ hp.ne_zero norm.symm
    obtain ⟨j, _, eq⟩ := factor prime nz _ dv
    simp only [eq, map_pow, norm, ← pow_mul] at ni
    have jk := Nat.pow_right_injective hp.one_lt ni; exfalso; apply I.property.2 p hp
    rw [eq]; exact dvd_pow_self _ (by omega)
  · obtain ⟨P, hP, eq, norm⟩ := cases.1 h
    have p0 : P ≠ 0 := by intro z; rw [z, map_zero] at norm; exact hp.ne_zero norm.symm
    change pr K p = P ^ 2 at eq; simp only [eq, ← pow_mul] at dv
    obtain ⟨j, _, he⟩ := factor hP p0 _ dv; simp only [he, map_pow, norm] at ni
    have jk := Nat.pow_right_injective hp.one_lt ni; exfalso; apply I.property.2 p hp
    rw [eq, he]; exact pow_dvd_pow P (by omega)
  · obtain ⟨P, Q, ne, hP, hQ, pq, np, nq, _⟩ := cases.2.1 h; change pr K p = P * Q at pq
    simp only [pq, mul_pow] at dv
    obtain ⟨x, y, hx, hy, eq⟩ := exists_dvd_and_dvd_of_dvd_mul dv
    have nz {V : Ideal (R K)} (h : V.absNorm = p) : V ≠ 0 := by
      rintro rfl
      exact hp.ne_zero (by simpa using h.symm)
    obtain ⟨i, _, ei⟩ := factor hP (nz np) _ hx
    obtain ⟨j, _, ej⟩ := factor hQ (nz nq) _ hy; rw [ei, ej] at eq
    simp only [eq, map_mul, map_pow, np, nq, ← pow_add] at ni
    have ij := Nat.pow_right_injective hp.one_lt ni
    by_cases iz : i = 0
    · exact
        ⟨h, Q, P, ne.symm, hQ, hP, nq, np, pq.trans (mul_comm ..), by
          simp [eq, iz, show j = 2 * k by omega]⟩
    · have jz : j = 0 := by
        by_contra jn; apply I.property.2 p hp; rw [eq, pq]
        exact mul_dvd_mul (dvd_pow_self _ iz) (dvd_pow_self _ jn)
      exact ⟨h, P, Q, ne, hP, hQ, np, nq, pq, by simp [eq, jz, show i = 2 * k by omega]⟩

private lemma idPrime {P : Ideal (R K)} {p : ℕ} (hp : p.Prime) (hP : P.absNorm = p) :
    Prime P :=
  (Ideal.prime_of_isPrime (by rintro rfl; exact hp.ne_zero (by simpa using hP.symm))
    (Ideal.isPrime_of_irreducible_absNorm (by rw [hP]; exact hp)))

private lemma apart {P Q : Ideal (R K)} (hP : Prime P) (hQ : Prime Q) (ne : P ≠ Q) :
    ¬P ∣ Q := fun d => ne (associated_iff_eq.mp (hP.associated_of_dvd hQ d))

private abbrev goodPair (K : Type*) [Field K] [NumberField K] (p : ℕ)
    (P Q : Ideal (R K)) :=
  P ≠ Q ∧ P.absNorm = p ∧ Q.absNorm = p ∧ pr K p = P * Q

private lemma localEquiv (rk : finrank ℚ K = 2) {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    {P Q : Ideal (R K)} (pq : goodPair K p P Q) :
    ∃ e : Bool ≃ prim K (p ^ k), ∀ j, (e j).val = (if j then P else Q) ^ (2 * k) := by
  classical
  obtain ⟨ne, np, nq, fac⟩ := pq
  have mk {A B : Ideal (R K)} (ne : A ≠ B) (na : A.absNorm = p) (nb : B.absNorm = p)
    (eq : pr K p = A * B) :
    A ^ (2 * k) ∈
      {I : Ideal (R K) | I.absNorm = (p ^ k) ^ 2 ∧ ∀ q : ℕ, q.Prime → ¬pr K q ∣ I} := by
    refine ⟨by rw [map_pow, na, ← pow_mul, Nat.mul_comm k 2], ?_⟩; intro q hq dv
    have dd := normDvd dv; rw [normRat rk, map_pow, na] at dd
    have same :=
      (Nat.prime_dvd_prime_iff_eq hq hp).mp
        (hq.dvd_of_dvd_pow ((dvd_pow_self q (by decide : 2 ≠ 0)).trans dd))
    subst q
    apply apart (idPrime hp nb) (idPrime hp na) ne.symm
    apply (idPrime hp nb).dvd_of_dvd_pow; exact (dvd_mul_left B A).trans (eq ▸ dv)
  let x : prim K (p ^ k) := ⟨P ^ (2 * k), mk ne np nq fac⟩
  let y : prim K (p ^ k) := ⟨Q ^ (2 * k), mk ne.symm nq np (fac.trans (mul_comm ..))⟩
  have xy : x ≠ y := by
    intro e; apply apart (idPrime hp np) (idPrime hp nq) ne
    have h := congrArg Subtype.val e
    change P ^ (2 * k) = Q ^ (2 * k) at h
    exact (idPrime hp np).dvd_of_dvd_pow (h ▸ dvd_pow_self P (by omega : 2*k≠0))
  let f (v : Bool) : prim K (p ^ k) := if v then x else y
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨⟩ ⟨⟩ <;> simp [f, xy, xy.symm]
  · intro I; obtain ⟨_, A, B, _, _, _, na, _, ab, eq⟩ := localClass hp hk rk I
    have d : A ∣ P * Q := fac ▸ ab ▸ dvd_mul_right ..
    rcases (idPrime hp na).dvd_mul.mp d with h | h
    · have e :=
        associated_iff_eq.mp ((idPrime hp na).associated_of_dvd (idPrime hp np) h)
      exact ⟨true, Subtype.ext (show P ^ (2 * k) = I.val by rw [← e, eq])⟩
    · have e :=
        associated_iff_eq.mp ((idPrime hp na).associated_of_dvd (idPrime hp nq) h)
      exact ⟨false, Subtype.ext (show Q ^ (2 * k) = I.val by rw [← e, eq])⟩
  · rintro ⟨⟩ <;> rfl

private lemma productDesc (rk : finrank ℚ K = 2) (S : Finset ℕ) (exp : ℕ → ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hpos : ∀ p ∈ S, 0 < exp p) :
    (∀ I : prim K (∏ p ∈ S, p ^ exp p),
        ∃ g : ℕ → Ideal (R K),
          (∀ p ∈ S,
              g p ∈
                {J : Ideal (R K) |
                  J.absNorm = (p ^ exp p) ^ 2 ∧ ∀ q : ℕ, q.Prime → ¬pr K q ∣ J}) ∧
            I.val = ∏ p ∈ S, g p) ∧
      ∀ g : ℕ → Ideal (R K),
        (∀ p ∈ S,
            g p ∈
              {J : Ideal (R K) |
                J.absNorm = (p ^ exp p) ^ 2 ∧ ∀ q : ℕ, q.Prime → ¬pr K q ∣ J}) →
          ∃ I : prim K (∏ p ∈ S, p ^ exp p), I.val = ∏ p ∈ S, g p := by
  classical
    induction S using Finset.induction_on with
  |
    empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, false_implies, implies_true]
    have one : ∀ I : prim K 1, I.val = 1 := fun I =>
      ((Ideal.absNorm_eq_one_iff (I := I.val)).mp
            (by simpa only [one_pow] using I.property.1)).trans
        Ideal.one_eq_top.symm
    refine ⟨fun I => ⟨fun _ => 1, trivial, one I⟩, fun g _ => ⟨⟨1, by simp, ?_⟩, rfl⟩⟩
    intro p hp dv; have d := normDvd dv; rw [normRat rk, map_one] at d
    have := Nat.dvd_one.mp ((dvd_pow_self p (by decide : 2 ≠ 0)).trans d)
    exact hp.ne_one this
  | insert p S notin ih =>
    have isp := hS p (mem_insert_self ..)
    have prime (q) (hq : q ∈ S) := hS q (mem_insert_of_mem hq)
    have pos (q) (hq : q ∈ S) := hpos q (mem_insert_of_mem hq)
    have cop : (p ^ exp p).Coprime (∏ q ∈ S, q ^ exp q) :=
      Nat.Coprime.prod_right
        (fun q hq =>
          (((Nat.coprime_primes isp (prime q hq)).mpr
                    (fun eq => notin (eq ▸ hq))).pow_left
                _).pow_right
            _)
    obtain ⟨iso, hiso⟩ :=
      tensorPrim (K := K) rk cop (pow_pos isp.pos _)
        (Finset.prod_pos (fun q hq => pow_pos (prime q hq).pos _))
    obtain ⟨down, up⟩ := ih prime pos
    rw [show (∏ q ∈ insert p S, q ^ exp q) = p ^ exp p * (∏ q ∈ S, q ^ exp q) from
        prod_insert notin]
    simp only [prod_insert notin]
    constructor
    · intro I; let t := iso.symm I; obtain ⟨g, hg, form⟩ := down t.2
      refine ⟨Function.update g p t.1.val, ?_, ?_⟩
      · intro q hq; rcases mem_insert.mp hq with rfl | h
        · rw [Function.update_self]; exact t.1.property
        · simpa [Function.update_of_ne (ne_of_mem_of_not_mem h notin)] using hg q h
      · rw [Function.update_self,
          show (∏ q ∈ S, Function.update g p t.1.val q) = ∏ q ∈ S, g q by
            apply prod_congr rfl; intro q h
            rw [Function.update_of_ne (ne_of_mem_of_not_mem h notin)],
          ← form]
        exact (congrArg Subtype.val (iso.apply_symm_apply I)).symm.trans (hiso t)
    · intro g hg; obtain ⟨J, j⟩ := up g (fun q h => hg q (mem_insert_of_mem h))
      refine ⟨iso (⟨g p, hg p (mem_insert_self ..)⟩, J), ?_⟩; rw [hiso, j]

private lemma normPositive [IsTotallyComplex K] (rk : finrank ℚ K = 2) (x : K) :
    0 ≤ norm ℚ x := by
  classical
  let g := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  let A := g.toRatAlgHom; let B := (ComplexEmbedding.conjugate g).toRatAlgHom
  have ne : A ≠ B := by
    intro eq
    exact
      IsTotallyComplex.complexEmbedding_not_isReal g
        (ComplexEmbedding.isReal_iff.mpr (congrArg AlgHom.toRingHom eq.symm))
  have size : Fintype.card (K →ₐ[ℚ] ℂ) = 2 := by rw [AlgHom.card]; exact rk
  have all : ({ A, B } : Finset (K →ₐ[ℚ] ℂ)) = univ :=
    Finset.eq_univ_of_card _ (by simp [ne, size])
  have h := norm_eq_prod_embeddings ℚ ℂ x
  rw [← all, prod_insert (by simpa using ne), prod_singleton] at h
  change ((norm ℚ x : ℚ) : ℂ) = g x * (starRingEnd ℂ) (g x) at h
  rw [Complex.mul_conj] at h
  have re := congrArg Complex.re h; change ((norm ℚ x : ℚ) : ℝ) = _ at re
  exact_mod_cast (show 0 ≤ ((norm ℚ x : ℚ) : ℝ) by rw [re]; exact Complex.normSq_nonneg _)

private abbrev least (K : Type*) [Field K] [NumberField K] (n : ℕ) :=
  { z : K // norm ℚ z = 1 ∧ IsLeast {m : ℕ | 0 < m ∧ IsIntegral ℤ ((m : K) * z)} n }

private abbrev nums (K : Type*) [Field K] [NumberField K] (n : ℕ) :=
  { x : R K // (Ideal.span { x }).absNorm = n ^ 2 ∧ ∀ p : ℕ, p.Prime → ¬(p : R K) ∣ x }

private lemma multiplier (x : R K) (n m : ℕ) (hn : 0 < n)
    (primit : ∀ p : ℕ, p.Prime → ¬(p : R K) ∣ x)
    (hm : IsIntegral ℤ ((m : K) * ((x : K) / n))) : n ∣ m := by
  let g := n.gcd m; obtain ⟨q, eq⟩ := Nat.gcd_dvd_left n m; change n = g * q at eq
  have ng : (n : K) ≠ 0 := by exact_mod_cast hn.ne'
  let y : R K := ⟨_, hm⟩; let w : R K := (n.gcdA m : ℤ) * x + (n.gcdB m : ℤ) * y
  have gval : (w : K) = g * ((x : K) / n) := by
    have bez :
      (g : K) = (n : K) * ((n.gcdA m : ℤ) : K) + (m : K) * ((n.gcdB m : ℤ) : K) := by
      exact_mod_cast Nat.gcd_eq_gcd_ab n m
    change (algebraMap (R K) K) _ = _; simp only [w, map_add, map_mul, map_intCast]
    change _ + _ * ((m : K) * ((x : K) / n)) = _; rw [bez]; field_simp
  have xw : x = (q : R K) * w := by
    apply RingOfIntegers.ext; change (x : K) = (algebraMap (R K) K) _
    rw [map_mul, map_natCast]; change (x : K) = q * (w : K); rw [gval]; field_simp
    have e : (n : K) = g * q := by exact_mod_cast eq
    rw [e]; ring
  by_contra no
  have nq : q ≠ 1 := by
    intro one; rw [one, mul_one] at eq
    exact no (eq ▸ Nat.gcd_dvd_right n m)
  obtain ⟨p, prime, dv⟩ := Nat.exists_prime_and_dvd nq; apply primit p prime; rw [xw]
  exact dvd_mul_of_dvd_left (map_dvd (Nat.castRingHom (R K)) dv) _

private noncomputable def elements [IsTotallyComplex K] (rk : finrank ℚ K = 2) (n : ℕ)
    (np : 0 < n) : least K n ≃ nums K n := by
  have nz : (n : K) ≠ 0 := by exact_mod_cast np.ne'
  have nr : (n : ℚ) ≠ 0 := by exact_mod_cast np.ne'
  have nm : norm ℚ (n : K) = (n : ℚ) ^ 2 := by
    simpa [rk] using (Algebra.norm_algebraMap (R := ℚ) (S := K) (n : ℚ))
  let f (z : least K n) : R K := ⟨(n : K) * z.val, z.property.2.1.2⟩
  have ck (x : R K) : (Ideal.span { x }).absNorm = n ^ 2 ↔ norm ℚ (x : K) = (n : ℚ) ^ 2 := by
    have pos := normPositive rk (x : K); rw [← Algebra.coe_norm_int] at pos ⊢
    have p : 0 ≤ norm ℤ x := by exact_mod_cast pos
    rw [absNorm_span_singleton]; constructor
    · intro e
      exact_mod_cast
        (show norm ℤ x = (n : ℤ) ^ 2 by
          rw [← abs_of_nonneg p, ← Int.natCast_natAbs, e]
          push_cast; rfl)
    · intro e; have v : norm ℤ x = (n : ℤ) ^ 2 := by exact_mod_cast e
      simp [v, Int.natAbs_pow]
  have normF (z : least K n) : (Ideal.span {f z}).absNorm = n ^ 2 :=
    (ck _).mpr
      (by change norm ℚ ((n : K) * z.val) = _; rw [map_mul, nm, z.property.1, mul_one])
  have clean (z : least K n) (p : ℕ) (hp : p.Prime) (dv : (p : R K) ∣ f z) : False := by
    have dn := normDvd (Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr dv)
    change (pr K p).absNorm ∣ _ at dn; rw [normRat rk, normF] at dn
    have pn : p ∣ n := hp.dvd_of_dvd_pow ((dvd_pow_self p (by decide : 2 ≠ 0)).trans dn)
    obtain ⟨j, eq⟩ := pn; obtain ⟨v, hv⟩ := dv
    have e := congrArg (algebraMap (R K) K) hv; rw [map_mul, map_natCast] at e
    change (n : K) * z.val = p * (v : K) at e
    have pnz : (p : K) ≠ 0 := by exact_mod_cast hp.ne_zero
    have jpos : 0 < j :=
      Nat.pos_of_ne_zero (fun zz => by rw [zz, mul_zero] at eq; exact np.ne' eq)
    have h : (j : K) * z.val = (v : K) := by
      apply mul_left_cancel₀ pnz
      rw [← mul_assoc, ← Nat.cast_mul, ← eq, e]
    have l :=
      z.property.2.2
        (show j ∈ {j : ℕ | 0 < j ∧ IsIntegral ℤ ((j : K) * z.val)} from
          ⟨jpos, h ▸ v.property⟩)
    have lt := Nat.mul_lt_mul_of_pos_right hp.one_lt jpos; omega
  refine
    { toFun := fun z => ⟨f z, normF z, clean z⟩,
      invFun := fun x => ⟨(x.val : K) / n, ?_, ?_, ?_⟩, left_inv := ?_, right_inv := ?_ }
  · have eq :=
      congrArg (Algebra.norm ℚ)
        (show ((x.val : K) / n) * (n : K) = (x.val : K) from div_mul_cancel₀ _ nz)
    rw [map_mul, nm, (ck _).mp x.property.1] at eq
    exact (mul_left_inj' (pow_ne_zero 2 nr)).mp (eq.trans (one_mul _).symm)
  · refine ⟨np, ?_⟩
    rw [show (n : K) * ((x.val : K) / n) = (x.val : K) by field_simp]
    exact x.val.property
  · intro m hm; exact Nat.le_of_dvd hm.1 (multiplier _ _ _ np x.property.2 hm.2)
  · intro z; apply Subtype.ext; change (n : K) * z.val / n = z.val; field_simp
  · intro x; apply Subtype.ext; apply RingOfIntegers.ext
    change (n : K) * ((x.val : K) / n) = (x.val : K); field_simp

private noncomputable def fibers (n : ℕ) (np : 0 < n) :
    nums K n ≃ { I : prim K n // I.val.IsPrincipal } × (R K)ˣ := by
  classical
  let G := { I : prim K n // I.val.IsPrincipal }
  have chooseGen (I : G) : ∃ a : R K, I.val.val = Ideal.span { a } := I.property.principal
  choose g hg using chooseGen
  have non (I : G) : g I ≠ 0 := by
    intro z; have h := I.val.property.1
    rw [hg, z, Ideal.span_singleton_zero, Ideal.absNorm_bot] at h
    exact (pow_ne_zero 2 np.ne') h.symm
  let J (x : nums K n) : G :=
    ⟨⟨Ideal.span { x.val }, x.property.1, fun p hp dv =>
        x.property.2 p hp (Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp dv)⟩,
      ⟨_, rfl⟩⟩
  have eq (x : nums K n) : ∃ u : (R K)ˣ, g (J x) * u = x.val :=
    (Ideal.span_singleton_eq_span_singleton.mp (hg (J x)).symm)
  choose u hu using eq
  let val (v : G × (R K)ˣ) := g v.1 * v.2.val
  have sp (v : G × (R K)ˣ) : Ideal.span {val v} = v.1.val.val :=
    (Ideal.span_singleton_eq_span_singleton.mpr ⟨v.2, rfl⟩).symm.trans (hg v.1).symm
  let f (v : G × (R K)ˣ) : nums K n :=
    ⟨val v, by rw [sp]; exact v.1.val.property.1, fun p hp dv =>
      v.1.val.property.2 p hp
        ((sp v) ▸ Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr dv)⟩
  refine
    Equiv.symm
      { toFun := f, invFun := fun x => (J x, u x), left_inv := ?_,
        right_inv := fun x => Subtype.ext (hu x) }
  rintro ⟨I, v⟩; have j : J (f (I, v)) = I := Subtype.ext (Subtype.ext (sp (I, v)))
  apply Prod.ext j; apply Units.ext; apply mul_left_cancel₀ (non I)
  have h := hu (f (I, v)); rw [j] at h; exact h

private lemma unitCount [IsTotallyComplex K] (rk : finrank ℚ K = 2) :
    Nat.card (R K)ˣ = Units.torsionOrder K := by
  have eq := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [IsTotallyComplex.nrRealPlaces_eq_zero, rk, zero_add] at eq
  have r : Units.rank K = 0 := by
    rw [Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyComplex.nrRealPlaces_eq_zero]
    omega
  let _denominatorEmptyUnits : IsEmpty (Fin (Units.rank K)) := by rw [r]; infer_instance
  apply
    Nat.card_congr
      (Equiv.ofBijective (fun x : Units.torsion K => x.val)
          ⟨Subtype.val_injective, ?_⟩).symm
  intro u; obtain ⟨⟨v, i⟩, e, _⟩ := Units.exist_unique_eq_mul_prod K u
  exact ⟨v, by simpa using e.symm⟩

open Classical in
private noncomputable abbrev cls (I : Ideal (R K)) : ClassGroup (R K) :=
  if h : I ∈ (Ideal (R K))⁰ then ClassGroup.mk0 ⟨I, h⟩ else 1

private lemma cMul {I J : Ideal (R K)} (i : I ≠ 0) (j : J ≠ 0) :
    cls (I * J) = cls I * cls J := by
  classical
  let A : (Ideal (R K))⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero i⟩
  let B : (Ideal (R K))⁰ := ⟨J, mem_nonZeroDivisors_of_ne_zero j⟩
  rw [cls, cls, cls, dite_eq_left (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero i j)),
    dite_eq_left (mem_nonZeroDivisors_of_ne_zero i),
    dite_eq_left (mem_nonZeroDivisors_of_ne_zero j)]
  exact map_mul ClassGroup.mk0 A B

private lemma cPow {I : Ideal (R K)} (hi : I ≠ 0) (a : ℕ) : cls (I ^ a) = cls I ^ a := by
  let A : (Ideal (R K))⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero hi⟩
  rw [cls, cls, dite_eq_left (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero a hi)),
    dite_eq_left (mem_nonZeroDivisors_of_ne_zero hi)]
  exact map_pow ClassGroup.mk0 A a

private lemma cOne {I : Ideal (R K)} (hi : I ≠ 0) : cls I = 1 ↔ I.IsPrincipal := by
  rw [cls, dite_eq_left (mem_nonZeroDivisors_of_ne_zero hi)]
  exact ClassGroup.mk0_eq_one_iff _

private lemma signData (rk : finrank ℚ K = 2) (n : ℕ) (np : 0 < n) :
    (Nonempty (prim K n) →
        ∀ p ∈ n.primeFactors, MetaMathlibExt.kroneckerSym (discr K) p = 1) ∧
      ∀ (P Q : ↥n.primeFactors → Ideal (R K)),
        (∀ p, goodPair K p.val (P p) (Q p)) →
          ∃ e : (↥n.primeFactors → Bool) ≃ prim K n,
            ∀ b,
              cls (e b).val =
                ∏ p,
                  cls (P p) ^
                    ((if b p then 1 else -1 : ℤ) * (2 * n.factorization p.val)) := by
  classical
  let S := n.primeFactors; have pf (p : ↥S) := Nat.prime_of_mem_primeFactors p.property
  have positive (p : ↥S) : 0 < n.factorization p.val :=
    Finsupp.mem_support_iff.mp p.property |> Nat.pos_of_ne_zero
  have desc :=
    productDesc (K := K) rk S n.factorization (fun _ => Nat.prime_of_mem_primeFactors)
      (fun p h => positive ⟨p, h⟩)
  rw [show (∏ p ∈ S, p ^ n.factorization p) = n from
      (Nat.prod_primeFactors_pow_factorization np.ne').symm] at desc
  refine ⟨?_, ?_⟩
  · rintro ⟨I⟩ p h; obtain ⟨g, hg, _⟩ := desc.1 I
    exact (localClass (pf ⟨p, h⟩) (positive ⟨p, h⟩) rk ⟨g p, hg p h⟩).1
  intro P Q pair
  choose iso form using fun p : ↥S => localEquiv rk (pf p) (positive p) (pair p)
  let pick (b : ↥S → Bool) (p : ↥S) := if b p then P p else Q p
  have normPick (b : ↥S → Bool) (p : ↥S) : (pick b p).absNorm = p.val := by
    unfold pick
    split
    · exact (pair p).2.1
    · exact (pair p).2.2.1
  let powI (b : ↥S → Bool) (p : ↥S) := (pick b p) ^ (2 * n.factorization p.val)
  have repr (b : ↥S → Bool) : ∃ I : prim K n, I.val = ∏ p, powI b p := by
    let g (q : ℕ) := if h : q ∈ S then (iso ⟨q, h⟩ (b ⟨q, h⟩)).val else 1
    obtain ⟨I, hI⟩ :=
      desc.2 g
        (by
          intro p hp; change (if h : p ∈ S then _ else _) ∈ _; rw [dite_eq_left hp]
          exact (iso ⟨p, hp⟩ (b ⟨p, hp⟩)).property)
    refine ⟨I, hI.trans ?_⟩; rw [← prod_coe_sort]; apply Fintype.prod_congr; intro p
    change (if h : p.val ∈ S then _ else _) = _; rw [dite_eq_left p.property]
    exact form p _
  choose f prod using repr
  have inj : Function.Injective f := by
    intro a b eq; funext p
    have prA := idPrime (pf p) (normPick a p)
    have d : pick a p ∣ ∏ q, powI b q := by
      rw [← prod, ← eq, prod]
      apply
        dvd_trans (dvd_pow_self _ (by have := positive p; omega) : pick a p ∣ powI a p)
      exact Finset.dvd_prod_of_mem _ (mem_univ p)
    obtain ⟨q, _, dv⟩ := (prA.dvd_finsetProd_iff _).mp d
    have d' := prA.dvd_of_dvd_pow dv
    have same :=
      associated_iff_eq.mp (prA.associated_of_dvd (idPrime (pf q) (normPick b q)) d')
    have pq : p = q := Subtype.ext (by rw [← normPick a p, ← normPick b q, same]); subst q
    change (if a p then P p else Q p) = (if b p then P p else Q p) at same
    cases ha : a p <;> cases hb : b p <;>
      simp_all only [Bool.false_eq_true, ite_false, ite_true, (pair p).1,
        Ne.symm (pair p).1]
  have sur : Function.Surjective f := by
    intro I; obtain ⟨g, hg, rep⟩ := desc.1 I
    let t (p : ↥S) : prim K (p.val ^ n.factorization p.val) := ⟨g p.val, hg _ p.property⟩
    let b (p : ↥S) := (iso p).symm (t p)
    refine ⟨b, Subtype.ext ?_⟩; rw [prod, rep, ← prod_coe_sort S g]
    apply Fintype.prod_congr; intro p
    exact (form p (b p)).symm.trans (congrArg Subtype.val ((iso p).apply_symm_apply _))
  refine ⟨Equiv.ofBijective f ⟨inj, sur⟩, ?_⟩; intro b; change cls (f b).val = _
  rw [prod]
  have pn (p : ↥S) : pick b p ≠ 0 := (idPrime (pf p) (normPick b p)).ne_zero
  have mapProd (s : Finset ↥S) : cls (∏ p ∈ s, powI b p) = ∏ p ∈ s, cls (powI b p) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [prod_empty]; rw [cls, dite_eq_left (one_mem _)]
      exact map_one ClassGroup.mk0
    | insert p s hs ih =>
      rw [prod_insert hs, prod_insert hs,
        cMul (pow_ne_zero _ (pn _))
          (Finset.prod_ne_zero_iff.mpr (fun q _ => pow_ne_zero _ (pn q))),
        ih]
  rw [mapProd]; apply Fintype.prod_congr; intro p
  rw [show powI b p = (pick b p) ^ (2 * n.factorization p.val) from rfl, cPow (pn p)]
  have hp := pair p; have nonP := (idPrime (pf p) hp.2.1).ne_zero
  have nonQ := (idPrime (pf p) hp.2.2.1).ne_zero
  have inv : cls (Q p) = (cls (P p))⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← cMul nonP nonQ, ← hp.2.2.2]
    apply (cOne (by rw [hp.2.2.2]; exact mul_ne_zero nonP nonQ)).mpr; exact ⟨_, rfl⟩
  unfold pick; split <;> simp_all [← zpow_natCast]

private lemma globalCount [IsTotallyComplex K] (rk : finrank ℚ K = 2) (n : ℕ)
    (np : 0 < n) :
    (Nat.card (least K n) =
        Units.torsionOrder K * Nat.card { I : prim K n // I.val.IsPrincipal }) ∧
      ((∃ p ∈ n.primeFactors, MetaMathlibExt.kroneckerSym (discr K) p ≠ 1) →
          IsEmpty (least K n)) ∧
        ∀ (P Q : ↥n.primeFactors → Ideal (R K)),
          (∀ p, goodPair K p.val (P p) (Q p)) →
            Nat.card (least K n) =
              Units.torsionOrder K *
                Nat.card
                  { b : ↥n.primeFactors → Bool //
                    (∏ p,
                        cls (P p) ^
                          ((if b p then 1 else -1 : ℤ) * (2 * n.factorization p.val))) =
                      1 } := by
  let e := (elements rk n np).trans (fibers n np)
  obtain ⟨spl, eq⟩ := signData (K := K) rk n np
  have card := (Nat.card_congr e).trans (Nat.card_prod _ _)
  rw [unitCount rk, mul_comm] at card
  refine ⟨card, ?_, ?_⟩
  · rintro ⟨p, hp, h⟩; exact ⟨fun z => h (spl ⟨(e z).1.val⟩ p hp)⟩
  · intro P Q pair; obtain ⟨iso, form⟩ := eq P Q pair; rw [card]; congr 1
    apply Nat.card_congr; apply Equiv.symm; apply Equiv.subtypeEquiv iso; intro b
    rw [← form, cOne]; intro z; have h := (iso b).property.1
    simp only [z, map_zero] at h; exact (pow_ne_zero 2 np.ne') h.symm

private lemma primaryCount [IsTotallyComplex K] (rk : finrank ℚ K = 2) {p k : ℕ}
    (hp : p.Prime) (hk : 0 < k) {P Q : Ideal (R K)} (pair : goodPair K p P Q)
    (ord : orderOf (cls P) = 5) :
    Nat.card (least K (p ^ k)) = if 5 ∣ k then 2 * Units.torsionOrder K else 0 := by
  classical
  have count := (globalCount rk (p ^ k) (pow_pos hp.pos _)).1; rw [count]
  obtain ⟨iso, form⟩ := localEquiv rk hp hk pair
  have pn := (idPrime hp pair.2.1).ne_zero; have qn := (idPrime hp pair.2.2.1).ne_zero
  have inv : cls Q = (cls P)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← cMul pn qn, ← pair.2.2.2]
    apply (cOne (by rw [pair.2.2.2]; exact mul_ne_zero pn qn)).mpr; exact ⟨_, rfl⟩
  have rule (b : Bool) : (iso b).val.IsPrincipal ↔ 5 ∣ k := by
    have zero : (iso b).val ≠ 0 := by
      rw [form]
      split <;> exact pow_ne_zero _ (by assumption)
    rw [← cOne zero, form]
    cases b <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, cPow pn, cPow qn, inv, inv_pow,
        inv_eq_one, ← orderOf_dvd_iff_pow_eq_one, ord]
    all_goals omega
  by_cases h : 5 ∣ k
  · have e :=
      Equiv.subtypeEquiv iso (p := fun _ => True) (q := fun I => I.val.IsPrincipal)
        (fun b => by simp [rule, h])
    rw [ite_eq_left h, ← Nat.card_congr e,
      show Nat.card { b : Bool // True } = 2 by
        rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial))]; simp,
      mul_comm]
  · let _denominatorEmptyPowers : IsEmpty { I : prim K (p ^ k) // I.val.IsPrincipal } :=
      ⟨fun I => h ((rule (iso.symm I.val)).mp (by simpa using I.property))⟩
    rw [ite_eq_right h, Nat.card_of_isEmpty, mul_zero]

private lemma basis47 (rk : finrank ℚ K = 2) (θ : K) (root : θ ^ 2 = -47) :
    ∃ w : R K,
      (w : K) = (1 + θ) / 2 ∧
        w ^ 2 = w - 12 ∧
          (∀ x : R K, ∃ a b : ℤ, x = a + b * w) ∧
            ∀ a b : ℤ, norm ℤ ((a : R K) + b * w) = a ^ 2 + a * b + 12 * b ^ 2 := by
  classical
  have sf : Squarefree (-47 : ℤ) := by
    rw [← Int.squarefree_natAbs]
    exact (show Nat.Prime 47 by decide).squarefree
  have form (x : K) :=
    mem_integralClosure_iff_of_sq_eq rk (m := -47) (by simpa using root) sf (by decide) x
  simp only [show (-47 : ℤ) % 4 = 1 by decide, ite_true] at form
  let w : R K := ⟨(1 + θ) / 2, (form _).mpr ⟨0, 1, by simp⟩⟩
  have sq : w ^ 2 = w - 12 := by
    apply RingOfIntegers.ext
    change ((1 + θ) / 2) ^ 2 = (1 + θ) / 2 - 12; linear_combination root / 4
  have all (x : R K) : ∃ a b : ℤ, x = a + b * w := by
    obtain ⟨a, b, eq⟩ := (form _).mp x.property
    exact
      ⟨a, b,
        RingOfIntegers.ext
          (by
            change (x : K) = (algebraMap (R K) K) ((a : R K) + b * w)
            rw [map_add, map_mul, map_intCast, map_intCast]; exact eq)⟩
  refine ⟨w, rfl, sq, all, ?_⟩
  let v : Fin 2 → R K := ![1, w]
  let B :=
    basisOfTopLeSpanOfCardEqFinrank v
      (by
        intro x _; obtain ⟨a, b, eq⟩ := all x; rw [eq]; apply add_mem
        · simpa [v, zsmul_eq_mul] using
            Submodule.smul_mem (Submodule.span ℤ (Set.range v)) a
              (Submodule.subset_span ⟨0, rfl⟩)
        · simpa [v, zsmul_eq_mul] using
            Submodule.smul_mem (Submodule.span ℤ (Set.range v)) b
              (Submodule.subset_span ⟨1, rfl⟩))
      (by simp [RingOfIntegers.rank, rk])
  have bv (i : Fin 2) : B i = v i := by simp [B]
  intro a b; let x : R K := a + b * w
  have col0 : x * B 0 = a • B 0 + b • B 1 := by simp [x, bv, v, zsmul_eq_mul]
  have col1 : x * B 1 = (-12 * b) • B 0 + (a + b) • B 1 := by
    simp only [bv, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zsmul_eq_mul, x]
    push_cast; linear_combination (b : R K) * sq
  change norm ℤ x = _; rw [Algebra.norm_eq_matrix_det B, Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, col0, col1, map_add, map_smul,
    Finsupp.add_apply, Finsupp.smul_apply, Module.Basis.repr_self_apply]
  norm_num; ring

private lemma spanDiv (T : Type*) [CommRing T] [IsDedekindDomain T] (u v : T)
    (rel : u * v = 2 ^ 5) : span { u } ∣ (Ideal.span ({ 2, u } : Set T)) ^ 5 := by
  let J := Ideal.span ({ u } : Set T); let f := Ideal.Quotient.mk J
  have hu : f u = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have h2 : (f 2) ^ 5 = 0 := by rw [← map_pow, ← rel, map_mul, hu, zero_mul]
  have eq : ((Ideal.span ({ 2, u } : Set T)) ^ 5).map f = ⊥ := by
    rw [Ideal.map_pow, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, hu,
      Ideal.span_insert, Ideal.span_singleton_zero, sup_bot_eq, Ideal.span_singleton_pow,
      h2, Ideal.span_singleton_zero]
  have le := (Ideal.map_eq_bot_iff_le_ker f).mp eq
  exact Ideal.dvd_iff_le.mpr (by simpa [f] using le)

private lemma smallNorm (a b : ℤ) (h : a ^ 2 + a * b + 12 * b ^ 2 ≤ 2) : b = 0 := by
  by_contra non; have bp := sq_pos_of_ne_zero non; have bb : 1 ≤ b ^ 2 := by omega
  nlinarith [sq_nonneg (2 * a + b)]

private lemma special [IsTotallyComplex K] (rk : finrank ℚ K = 2) (θ : K)
    (rt : θ ^ 2 = -47) :
    ∃ w : R K,
      (w : K) = (1 + θ) / 2 ∧
        let P := Ideal.span ({ 2, w } : Set (R K))
        P ^ 5 = Ideal.span {4 + w} ∧
          P.absNorm = 2 ∧
            orderOf (cls P) = 5 ∧
              ∀ k : ℕ, 0 < k → Nat.card (least K (2 ^ k)) = if 5 ∣ k then 4 else 0 := by
  classical
  obtain ⟨w, hw, sq, all, N⟩ := basis47 rk θ rt; refine ⟨w, hw, ?_⟩; intro P
  let u := 4 + w; let v := 5 - w; let Q := Ideal.span ({ 2, v } : Set (R K))
  let J := Ideal.span ({ u } : Set (R K)); let H := Ideal.span ({ v } : Set (R K))
  have uv : u * v = 2 ^ 5 := by dsimp [u, v]; linear_combination -sq
  have Pu : P = Ideal.span { 2, u } := by
    have m {a : R K} : (2 : R K) ∈ Ideal.span ({ 2, a } : Set (R K)) :=
      Ideal.subset_span (Set.mem_insert ..)
    have m' (a : R K) : a ∈ Ideal.span ({ 2, a } : Set (R K)) :=
      Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    apply le_antisymm <;> apply Ideal.span_le.mpr <;> intro x hx
    · rcases hx with h | h
      · simpa [h] using (m (a := u))
      · have hxw : x = w := Set.mem_singleton_iff.mp h; subst x
        have four := (Ideal.span ({ 2, u } : Set (R K))).mul_mem_left 2 m
        change w ∈ Ideal.span { 2, u }; rw [show w = u - 2 * 2 by
        dsimp [u]; ring]
        exact sub_mem (m' u) four
    · rcases hx with h | h
      · simpa [h, P] using (m (a := w))
      · obtain rfl := Set.mem_singleton_iff.mp h
        have four := P.mul_mem_left 2 (m (a := w)); change u ∈ P
        rw [show u = 2 * 2 + w by dsimp [u]; ring]; exact add_mem four (m' w)
  have d : P * Q = pr K 2 := by
    rw [Pu]; change Ideal.span { 2, u } * Ideal.span { 2, v } = Ideal.span {(2 : R K)}
    rw [Ideal.span_insert, Ideal.span_insert (2 : R K) { v }, Ideal.sup_mul,
      Ideal.mul_sup, Ideal.mul_sup]
    simp only [Ideal.span_singleton_mul_span_singleton]
    apply le_antisymm
    · simp only [sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact
        ⟨⟨dvd_mul_right .., dvd_mul_right ..⟩, dvd_mul_left ..,
          uv ▸ dvd_pow_self _ (by decide : 5 ≠ 0)⟩
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      let Z : Ideal (R K) :=
        (Ideal.span {2 * 2} ⊔ Ideal.span {2 * v}) ⊔
          (Ideal.span {u * 2} ⊔ Ideal.span {u * v})
      change (2 : R K) ∈ Z
      have m1 : (2 * 2 : R K) ∈ Z :=
        (le_sup_left.trans le_sup_left : Ideal.span {2 * 2} ≤ Z) (Ideal.subset_span rfl)
      have m2 : 2 * v ∈ Z :=
        (le_sup_right.trans le_sup_left : Ideal.span {2 * v} ≤ Z) (Ideal.subset_span rfl)
      have m3 : u * 2 ∈ Z :=
        (le_sup_left.trans le_sup_right : Ideal.span {u * 2} ≤ Z) (Ideal.subset_span rfl)
      convert sub_mem (add_mem m2 m3) (Z.mul_mem_left 4 m1) using 1; dsimp [u, v]; ring
  have tot : J * H = (pr K 2) ^ 5 := by
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_pow]
    exact congrArg (fun x : R K => Ideal.span { x }) uv
  obtain ⟨A, ha⟩ : J ∣ P ^ 5 := Pu ▸ spanDiv (R K) u v uv
  obtain ⟨B, hb⟩ : H ∣ Q ^ 5 := spanDiv (R K) v u ((mul_comm ..).trans uv)
  have jnz : J * H ≠ 0 := by rw [tot]; exact pow_ne_zero _ (by simp [pr])
  have ab : A * B = 1 := by
    apply mul_left_cancel₀ jnz
    calc
      J * H * (A * B) = J * A * (H * B) := by ring
      _ = P ^ 5 * Q ^ 5 := by rw [ha, hb]
      _ = J * H * 1 := by rw [← mul_pow, d, tot, mul_one]
  have eqA : A = 1 :=
    Ideal.isUnit_iff.mp (isUnit_of_dvd_one ⟨B, ab.symm⟩) |>.trans Ideal.one_eq_top.symm
  have fifth : P ^ 5 = J := by rw [ha, eqA, mul_one]
  have nu : J.absNorm = 32 := by
    rw [Ideal.absNorm_span_singleton]; have h := N 4 1
    norm_num at h; change (norm ℤ (4 + w)).natAbs = 32; rw [h]; decide
  have pn : P.absNorm = 2 := by
    have e := congrArg Ideal.absNorm fifth
    rw [map_pow, nu] at e; exact (Nat.pow_left_injective (by decide : 5 ≠ 0)) e
  have qn : Q.absNorm = 2 := by
    have h := congrArg Ideal.absNorm d
    rw [map_mul, pn, normRat rk] at h; omega
  have ne : P ≠ Q := by
    intro same; have vu : v ∈ P := same ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have uu : u ∈ P := Pu ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have two : (2 : R K) ∈ P := Ideal.subset_span (Set.mem_insert ..)
    have one : (1 : R K) ∈ P := by
      convert sub_mem (add_mem uu vu) (P.mul_mem_left 4 two) using 1; dsimp [u, v]; ring
    rw [Ideal.eq_top_of_isUnit_mem P one isUnit_one, Ideal.absNorm_top] at pn
    contradiction
  have no : cls P ≠ 1 := by
    intro h; obtain ⟨x, hx⟩ := ((cOne (idPrime Nat.prime_two pn).ne_zero).mp h).principal
    obtain ⟨a, b, e⟩ := all x; rw [hx, Ideal.absNorm_span_singleton, e, N] at pn
    have pos : 0 ≤ a ^ 2 + a * b + 12 * b ^ 2 := by
      nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
    have v := Int.natAbs_of_nonneg pos; rw [pn] at v; have z := smallNorm a b (by omega)
    subst b; simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at v
    change (2 : ℤ) = a ^ 2 at v
    have l : -1 ≤ a := by
      by_contra h
      nlinarith [mul_nonneg (show 0 ≤ -a - 2 by omega) (show 0 ≤ -a + 2 by omega)]
    have r : a ≤ 1 := by
      by_contra h
      nlinarith [mul_nonneg (show 0 ≤ a - 2 by omega) (show 0 ≤ a + 2 by omega)]
    interval_cases a <;> norm_num at v
  let _denominatorFivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩
  have five : orderOf (cls P) = 5 :=
    orderOf_eq_prime
      (by
        rw [← cPow (idPrime Nat.prime_two pn).ne_zero, fifth]
        apply (cOne (by intro z; rw [z, map_zero] at nu; contradiction)).mpr
        exact ⟨_, rfl⟩)
      no
  have tors : Units.torsionOrder K = 2 := by
    rw [← unitCount rk]; let f (b : Bool) : (R K)ˣ := if b then 1 else -1
    have inj : Function.Injective f := by
      rintro ⟨⟩ ⟨⟩ <;>
        simp [f,
          show (-1 : (R K)ˣ) ≠ 1 by
              intro e; have := congrArg _root_.Units.val e
              norm_num at this]
    have sur : Function.Surjective f := by
      intro t; obtain ⟨a, b, e⟩ := all t.val
      have uN := Int.isUnit_iff.mp (t.isUnit.map (norm ℤ)); rw [e, N] at uN
      have z := smallNorm a b (by omega); subst b
      simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at uN
      have aa : a = 1 ∨ a = -1 := by
        rcases uN with h | h
        · exact sq_eq_one_iff.mp h
        · nlinarith [sq_nonneg a]
      rcases aa with h | h
      · exact ⟨true, Units.ext (by simp [f, e, h])⟩
      · exact ⟨false, Units.ext (by simp [f, e, h])⟩
    rw [Nat.card_congr (Equiv.ofBijective f ⟨inj, sur⟩).symm]; simp
  refine ⟨fifth, pn, five, ?_⟩; intro k hk
  rw [primaryCount rk Nat.prime_two hk (show goodPair K 2 P Q from ⟨ne, pn, qn, d.symm⟩)
      five,
    tors]

private lemma splitCount (rk : finrank ℚ K = 2) (n : ℕ) (_np : 0 < n)
    (split : ∀ p ∈ n.primeFactors, MetaMathlibExt.kroneckerSym (discr K) p = 1) :
    ∃ P Q : ↥n.primeFactors → Ideal (R K), (∀ p, goodPair K p.val (P p) (Q p)) := by
  classical
  have pair (p : ↥n.primeFactors) : ∃ P Q : Ideal (R K), goodPair K p.val P Q := by
    obtain ⟨P, Q, ne, _, _, eq, a, b, _⟩ :=
      (primeDecomposition_kroneckerSym_discr rk
              (Nat.prime_of_mem_primeFactors p.property)).2.1
        (split _ p.property)
    exact ⟨P, Q, ne, a, b, eq⟩
  choose P Q h using pair; exact ⟨P, Q, h⟩

private lemma denomOne [IsTotallyComplex K] (rk : finrank ℚ K = 2) :
    Nat.card (least K 1) = Units.torsionOrder K := by
  classical
  obtain ⟨P, Q, h⟩ := splitCount (K := K) rk 1 (by decide) (by simp)
  have c := (globalCount rk 1 (by decide)).2.2 P Q h
  let _denominatorNoPrime : IsEmpty ↥(1 : ℕ).primeFactors := by
    simp only [Nat.primeFactors_one]; infer_instance
  simpa using c

open Classical in
/-- **Exact denominators of imaginary quadratic elements of norm one.**
Fix a positive integer. If one of its prime factors does not split, no element of norm one
has that least denominator. Otherwise choose either of the two primes above each factor.
Assign each a sign and raise its ideal class to twice its signed exponent in the denominator.
The number of elements is the number of sign choices with trivial class product, multiplied
by the number of roots of unity. The formula works for either choice of prime. Denominator
one gives precisely the root-of-unity count. In the field of the square root of minus 47,
the prime above two generated by two and half of one plus that square root has order five
in the class group. For a positive power of two the count is four if five divides the
exponent, and zero otherwise.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
v3.08, Exercise 5-3, p. 94, solution p. 156. The exercise asks whether norm one up to sign
implies integrality and gives a Gaussian counterexample in the solution. The exact counts
and the calculation at minus 47 are derived here. -/
public theorem imaginary_quadratic_norm_one_exact_denominator_count [IsTotallyComplex K]
    (rk : finrank ℚ K = 2) :
    let points (n : ℕ) :=
      { z : K //
        Algebra.norm ℚ z = 1 ∧ IsLeast {m : ℕ | 0 < m ∧ IsIntegral ℤ ((m : K) * z)} n }
    let C (I : Ideal (𝓞 K)) := if h : I ∈ (Ideal (𝓞 K))⁰ then ClassGroup.mk0 ⟨I, h⟩ else 1
    let pair (p : ℕ) (P Q : Ideal (𝓞 K)) :=
      P ≠ Q ∧ P.absNorm = p ∧ Q.absNorm = p ∧ Ideal.span {(p : 𝓞 K)} = P * Q
    Nat.card (points 1) = Units.torsionOrder K ∧
      (∀ n : ℕ,
          0 < n →
            ((∃ p ∈ n.primeFactors, MetaMathlibExt.kroneckerSym (discr K) p ≠ 1) →
                IsEmpty (points n)) ∧
              ((∀ p ∈ n.primeFactors, MetaMathlibExt.kroneckerSym (discr K) p = 1) →
                  ∃ P Q : ↥n.primeFactors → Ideal (𝓞 K), ∀ p, pair p.val (P p) (Q p)) ∧
                ∀ P Q : ↥n.primeFactors → Ideal (𝓞 K),
                  (∀ p, pair p.val (P p) (Q p)) →
                    Nat.card (points n) =
                      Units.torsionOrder K *
                        Nat.card
                          { b : ↥n.primeFactors → Bool //
                            (∏ p,
                                C (P p) ^
                                  ((if b p then 1 else -1 : ℤ) *
                                    (2 * n.factorization p.val))) =
                              1 }) ∧
        ∀ θ : K,
          θ ^ 2 = -47 →
            ∃ w : 𝓞 K,
              (w : K) = (1 + θ) / 2 ∧
                let P := Ideal.span ({ 2, w } : Set (𝓞 K))
                P ^ 5 = Ideal.span {4 + w} ∧
                  P.absNorm = 2 ∧
                    orderOf (C P) = 5 ∧
                      ∀ k : ℕ,
                        0 < k → Nat.card (points (2 ^ k)) = if 5 ∣ k then 4 else 0 := by
  intro points C pair
  exact
    ⟨denomOne rk, fun n hn =>
      ⟨(globalCount rk n hn).2.1, splitCount rk n hn, (globalCount rk n hn).2.2⟩,
      special rk⟩


end NumberField

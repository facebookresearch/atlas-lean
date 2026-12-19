/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.JacobiTwoSquareCount
public import MathlibExt.NumberTheory.GaussianResidueCardinality
import MathlibExt.RingTheory.DedekindDomain.CardUnitsQuotient
import Mathlib.Tactic

/-! # Gaussian totient values and their multiplicities at a fixed norm -/

namespace MetaMathlibExt
namespace GaussianTotientSpectrum
open Finset Ideal GaussianInt
private abbrev G :=
  GaussianInt

private abbrev N (a : G) :=
  a.norm.natAbs

private abbrev I (a : G) :=
  Ideal.span { a }

private noncomputable abbrev phi (a : G) : ℚ :=
  Nat.card (G ⧸ I a)ˣ

private noncomputable abbrev ratio (a : G) :=
  phi a / N a

private abbrev fac (p : ℕ) : ℚ :=
  1 - 1 / (p : ℚ)

private lemma nm (a b : G) : N (a * b) = N a * N b := by
  rw [N, Zsqrtd.norm_mul, Int.natAbs_mul]

private lemma np (a : G) (e : ℕ) : N (a ^ e) = N a ^ e := by
  rw [N, Zsqrtd.norm_pow, Int.natAbs_pow]

private lemma nc (p : ℕ) : N (p : G) = p ^ 2 := by
  simp [N, Zsqrtd.norm_def, pow_two, Int.natAbs_mul]

private lemma nu {a : G} (A : IsUnit a) : N a = 1 :=
  Zsqrtd.norm_eq_one_iff.mpr A

private lemma cpp {a b : G} (H : (N a).Coprime (N b)) : IsCoprime a b := by
  apply IsRelPrime.isCoprime; intro c A B; apply Zsqrtd.norm_eq_one_iff.mp;
  exact
    Nat.dvd_one.mp
      (H ▸ Nat.dvd_gcd (Zsqrtd.natAbs_norm_dvd_of_dvd A) (Zsqrtd.natAbs_norm_dvd_of_dvd B))

private lemma phiMul {a b : G} (H : IsCoprime a b) : phi (a * b) = phi a * phi b := by
  have P := (Ideal.isCoprime_span_singleton_iff ..).mpr H;
  have E : I (a * b) = I a ⊓ I b :=
    (Ideal.span_singleton_mul_span_singleton ..).symm.trans
      (Ideal.mul_eq_inf_of_isCoprime P)
  unfold phi;
  rw [E,
    Nat.card_congr
      (Units.mapEquiv (Ideal.quotientInfEquivQuotientProd _ _ P).toMulEquiv).toEquiv,
    Nat.card_congr MulEquiv.prodUnits.toEquiv, Nat.card_prod, Nat.cast_mul]

private lemma ratioMul {a b : G} (H : IsCoprime a b) : ratio (a * b) = ratio a * ratio b := by
  unfold ratio; rw [phiMul H, nm, Nat.cast_mul]; ring

private lemma ru {a : G} (A : IsUnit a) : ratio a = 1 := by
  rw [ratio, nu A, Nat.cast_one, div_one];
  have H : I a = ⊤ := Ideal.span_singleton_eq_top.mpr A; unfold phi; rw [H]; simp

private def coords : G ≃+ (Fin 2 → ℤ)
    where
  toFun a := ![a.re, a.im]
  invFun v := ⟨v 0, v 1⟩
  left_inv _ := rfl
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' a b := by ext i; fin_cases i <;> rfl

private lemma rp (a : G) (P : Prime a) (e : ℕ) :
    ratio (a ^ e) = (if e = 0 then 1 else fac (N a)) := by
  classical
  have basis := Module.Basis.ofEquivFun coords.toIntLinearEquiv;
  let _ := Module.Free.of_basis basis; let _ := Module.Finite.of_basis basis;
  let _ : Infinite G := Module.Free.infinite ℤ G
  let _ : (I a).IsPrime := (Ideal.span_singleton_prime P.ne_zero).mpr P;
  have NZ := Int.natAbs_pos.mpr (GaussianInt.norm_pos.mpr P.ne_zero).ne'
  have normI : (I a).absNorm = N a := by
    rw [Ideal.absNorm_eq_natCard, GaussianInt.card_quotient_span];
    simp [N, GaussianInt.natAbs_norm_eq, pow_two]
  cases e with
  | zero => simp [ru isUnit_one]
  | succ e =>
    simp only [Nat.succ_ne_zero, ite_false, ratio, phi, I, np];
    rw [← congrArg (fun J : Ideal G ↦ Nat.card (G ⧸ J)ˣ) (Ideal.span_singleton_pow a (e + 1)),
      Ideal.natCard_units_quotient_pow (Ideal.span_singleton_eq_bot.not.mpr P.ne_zero)
        (Nat.succ_ne_zero e),
      normI];
    simp only [Nat.add_one_sub_one];
    rw [Nat.cast_sub (Nat.pow_le_pow_right NZ (Nat.le_succ e)), Nat.cast_pow, Nat.cast_pow,
      pow_succ];
    unfold fac; field_simp [show (N a : ℚ) ≠ 0 from by exact_mod_cast NZ.ne']

private abbrev rho : G :=
  ⟨1, 1⟩

private noncomputable def pick (p : ℕ) : G :=
  if h : p.Prime ∧ p % 4 = 1 then by
    let _ : Fact p.Prime := ⟨h.1⟩;
    exact Classical.choose (gaussianInt_split_prime h.2)
  else 1

private lemma pickInfo {p : ℕ} (P : p.Prime) (H : p % 4 = 1) :
    (pick p).norm = p ∧
      Prime (pick p) ∧ Prime (star (pick p)) ∧ IsCoprime (pick p) (star (pick p)) := by
  let _ : Fact p.Prime := ⟨P⟩;
  have F : (pick p).norm = p ∧ Prime (pick p) := by
    simpa only [pick, dite_eq_left (And.intro P H)] using
      Classical.choose_spec (gaussianInt_split_prime H)
  have T := gaussianInt_split_conj F.1; refine ⟨F.1, F.2, T.2, ?_⟩;
  apply IsRelPrime.isCoprime; apply F.2.irreducible.isRelPrime_iff_not_dvd.mpr; intro D;
  exact
    gaussianInt_split_nonassociated F.1 H
      (F.2.irreducible.associated_of_dvd T.2.irreducible D).symm

private abbrev len (p e : ℕ) :=
  if p % 4 = 1 then e + 1 else 1

private abbrev both (p e i : ℕ) : Prop :=
  p % 4 = 1 ∧ 0 < i ∧ i < e

private noncomputable def atom (p e i : ℕ) : G :=
  if p = 2 then rho ^ e
  else if p % 4 = 1 then pick p ^ i * star (pick p) ^ (e - i) else (p : G) ^ (e / 2)

private abbrev localF (p : ℕ) :=
  fac (if p % 4 = 3 then p ^ 2 else p)

private lemma atomInfo {p e : ℕ} (P : p.Prime) (E : 0 < e) (H : p % 4 = 3 → Even e) :
    (∀ i : ℕ,
        i < len p e →
          N (atom p e i) = p ^ e ∧
            ratio (atom p e i) = localF p * (if both p e i then fac p else 1)) ∧
      (∀ a : G,
        N a = p ^ e → ∃ u : G, IsUnit u ∧ ∃ i : ℕ, i < len p e ∧ a = u * atom p e i) := by
  let _ : Fact p.Prime := ⟨P⟩
  rcases eq_or_ne p 2 with rfl | P2
  · have R := gaussianInt_prime_one_add_I; have R' : N rho = 2 := by decide
    have V : (2 : G) = (⟨0, -1⟩ : G) * rho ^ 2 := by decide
    have U : IsUnit (⟨0, -1⟩ : G) := Zsqrtd.norm_eq_one_iff.mp (by decide)
    constructor
    · intro i _; simp [atom, np, rp rho R, R', E.ne', localF, both]
    · intro a A;
      obtain ⟨u, W, B⟩ :=
        Zsqrtd.exists_unit_mul_pow_of_norm_two_pow (by decide) R R' U V e a A;
      exact ⟨u, W, 0, by simp [len], by simpa [atom] using B⟩
  · by_cases S : p % 4 = 1
    · obtain ⟨Nπ, Q, Q', C⟩ := pickInfo P S; have V := gaussianInt_split_conj Nπ;
      have M : N (pick p) = p := by rw [N, Nπ, Int.natAbs_natCast]
      have M' : N (star (pick p)) = p := by rw [N, Zsqrtd.norm_conj, Nπ, Int.natAbs_natCast]
      constructor
      · intro i I; have T : i ≤ e := by simpa [len, S, Nat.lt_succ_iff] using I
        rw [atom, ite_eq_right P2, ite_eq_left S, nm, np, np, M, M', ← pow_add,
          Nat.add_sub_of_le T, ratioMul C.pow, rp _ Q, rp _ Q', M, M'];
        by_cases X : i = 0 <;> by_cases Y : i = e <;>
            simp_all [localF, both,
              show (e - i = 0 ↔ i = e) by omega] <;>
          omega
      · intro a A;
        obtain ⟨u, U, j, k, J, A⟩ :=
          Zsqrtd.exists_unit_mul_split_pow (by decide) Nπ Q V.1 Q' e a A;
        exact
          ⟨u, U, j, by simp [len, S]; omega, by
            rw [atom, ite_eq_right P2, ite_eq_left S, show e - j = k by omega, ← mul_assoc,
              A]⟩
    · have S' : p % 4 = 3 := by have := Nat.odd_iff.mp (P.odd_of_ne_two P2); omega
      have F := (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p).mpr S';
      obtain ⟨k, K⟩ := H S'; have J : e = 2 * k := by omega
      constructor
      · intro i _;
        simp [atom, P2, np, nc, J, rp _ F, show k ≠ 0 by omega, localF, both, S', pow_mul]
      · intro a A; rw [J] at A; obtain ⟨u, U, A⟩ := Zsqrtd.inert_even (by decide) F k a A;
        exact ⟨u, U, 0, by simp [len, S], by simpa [atom, P2, S, J] using A⟩

private abbrev nProd (S : Finset ℕ) (e : ℕ → ℕ) :=
  ∏ p ∈ S, p ^ (e p)

private noncomputable abbrev parts (S : Finset ℕ) (e j : ℕ → ℕ) :=
  ∏ p ∈ S, atom p (e p) (j p)

private abbrev admiss (p k : ℕ) :=
  p % 4 = 3 → Even k

private abbrev wt (p e : ℕ) :=
  if p % 4 = 3 ∧ ¬Even e then 0 else len p e

private lemma jacprod (S : Finset ℕ) (e : ℕ → ℕ) (P : ∀ p ∈ S, p.Prime) :
    SumSquares.divChiSum (nProd S e) = ∏ p ∈ S, (wt p (e p) : ℤ) := by
  induction S using Finset.induction_on with
  | empty => simp [nProd, SumSquares.divChiSum_one]
  | @insert p S U ih =>
    have hp := P p (mem_insert_self ..);
    have ps := fun q (h : q ∈ S) ↦ P q (mem_insert_of_mem h)
    have C : (p ^ (e p)).Coprime (nProd S e) :=
      Nat.Coprime.prod_right
        (fun q h ↦
          Nat.Coprime.pow _ _ ((Nat.coprime_primes hp (ps q h)).mpr (fun E ↦ U (E.symm ▸ h))))
    simp only [nProd, prod_insert U, SumSquares.divChiSum_mul_of_coprime C, ih ps]; congr 1
    rcases eq_or_ne p 2 with rfl | H
    · simp [SumSquares.divChiSum_prime_pow_two, wt, len]
    · by_cases J : p % 4 = 1
      · simp [SumSquares.divChiSum_prime_pow_split hp J, wt, len, J]
      · have T : p % 4 = 3 := by have := Nat.odd_iff.mp (hp.odd_of_ne_two H); omega
        rw [SumSquares.divChiSum_prime_pow_inert hp T];
        by_cases h : Even (e p) <;> simp [wt, len, T, h]

private lemma cardRep (S : Finset ℕ) (e : ℕ → ℕ) (P : ∀ p ∈ S, p.Prime) :
    Fintype.card { z : G // N z = nProd S e } = 4 * ∏ p ∈ S, wt p (e p) := by
  have H : 0 < nProd S e := prod_pos (fun p h ↦ pow_pos (P p h).pos _)
  have T := SumSquares.representationNumber_two_jacobi_count _ H;
  rw [SumSquares.representationNumber_two_eq,
    Fintype.card_congr (SumSquares.pairEquivGaussianNormFiber _)] at T;
  change _ = 4 * SumSquares.divChiSum _ at T; rw [jacprod S e P] at T; exact_mod_cast T

private lemma blocks (S : Finset ℕ) (e : ℕ → ℕ)
    (P : ∀ p ∈ S, p.Prime ∧ 0 < e p ∧ admiss p (e p)) :
    (∀ j : ℕ → ℕ,
        (∀ p ∈ S, j p < len p (e p)) →
          N (parts S e j) = nProd S e ∧
            ratio (parts S e j) =
              (∏ p ∈ S, localF p) * ∏ p ∈ S, if both p (e p) (j p) then fac p else 1) ∧
      ∀ z : G,
        N z = nProd S e →
          ∃ u : G,
            IsUnit u ∧ ∃ j : ℕ → ℕ, (∀ p ∈ S, j p < len p (e p)) ∧ z = u * parts S e j := by
  induction S using Finset.induction_on with
  | empty =>
    constructor
    · simp [parts, nProd, ru isUnit_one]
    · intro z Z;
      refine ⟨z, Zsqrtd.norm_eq_one_iff.mp (by simpa [nProd] using Z), fun _ ↦ 0, ?_, ?_⟩ <;>
        simp [parts]
  | @insert p S U ih =>
    have ⟨hp, E, A⟩ := P p (mem_insert_self ..);
    have ps := fun q (h : q ∈ S) ↦ P q (mem_insert_of_mem h); obtain ⟨B, D⟩ := ih ps
    have C : (p ^ (e p)).Coprime (nProd S e) :=
      Nat.Coprime.prod_right
        (fun q h ↦
          Nat.Coprime.pow _ _
            ((Nat.coprime_primes hp (ps q h).1).mpr (fun E ↦ U (E.symm ▸ h))))
    obtain ⟨L, R⟩ := atomInfo hp E A; constructor
    · intro j J; have ⟨N1, V1⟩ := L (j p) (J p (mem_insert_self ..));
      have ⟨N2, V2⟩ := B j (fun q h ↦ J q (mem_insert_of_mem h));
      have CP : IsCoprime (atom p (e p) (j p)) (parts S e j) := cpp (by rwa [N1, N2]);
      simp only [parts, prod_insert U, nProd, nm, ratioMul CP, N1, N2, V1, V2, true_and]; ring
    · intro z Z; rw [nProd, prod_insert U] at Z;
      obtain ⟨a, b, eq, A1, B1⟩ :=
        Zsqrtd.exists_factor_of_coprime (by decide) C (pow_ne_zero _ hp.ne_zero)
          (Finset.prod_ne_zero_iff.mpr (fun q h ↦ pow_ne_zero _ (ps q h).1.ne_zero)) z Z
      obtain ⟨u, H, i, I, Au⟩ := R a A1; obtain ⟨v, G, j, J, Bv⟩ := D b B1;
      let f := Function.update j p i
      have F (q : ℕ) (h : q ∈ S) : f q = j q :=
        Function.update_of_ne (show q ≠ p from fun eq ↦ U (eq ▸ h)) ..
      refine ⟨u * v, H.mul G, f, ?_, ?_⟩
      · intro q h; rcases mem_insert.mp h with rfl | qS
        · simpa [f] using I
        · exact F q qS ▸ J q qS
      · have W : parts S e f = parts S e j := prod_congr rfl (fun q h ↦ by rw [F q h])
        rw [← eq, Au, Bv];
        simp only [parts, prod_insert U, show f p = i from Function.update_self ..];
        change _ = _ * (_ * parts S e f); rw [W]; ring

private abbrev choices (S : Finset ℕ) (e : ℕ → ℕ) :=
  Fin 4 × ((p : S) → Fin (len p (e p)))

private def extended {S : Finset ℕ} {e : ℕ → ℕ} (j : (p : S) → Fin (len p (e p))) (p : ℕ) :=
  if H : p ∈ S then (j ⟨p, H⟩).val else 0

private lemma models (S : Finset ℕ) (e : ℕ → ℕ)
    (P : ∀ p ∈ S, p.Prime ∧ 0 < e p ∧ admiss p (e p)) :
    ∃ f : choices S e ≃ { z : G // N z = nProd S e },
      ∀ u,
        phi (f u).val =
          (nProd S e : ℚ) * (∏ p ∈ S, localF p) *
            ∏ p ∈ S, if both p (e p) (extended u.2 p) then fac p else 1 := by
  classical
  obtain ⟨B, D⟩ := blocks S e P
  have U (i : Fin 4) : IsUnit (unitVal i) :=
    isUnit_iff_dvd_one.mpr ⟨unitValInv i, (unitVal_mul_unitValInv i).symm⟩
  have J (j : (p : S) → Fin (len p (e p))) (p : ℕ) (h : p ∈ S) : extended j p < len p (e p) :=
    by simp [extended, h]
  let f (u : choices S e) : { z : G // N z = nProd S e } :=
    ⟨unitVal u.1 * parts S e (extended u.2), by rw [nm, nu (U _), one_mul, (B _ (J _)).1]⟩
  have V : Function.Surjective f := by
    rintro ⟨z, Z⟩; obtain ⟨v, V, j, H, M⟩ := D z Z;
    obtain ⟨i, rfl⟩ := unitVal_complete v V;
    let j' (p : S) : Fin (len p (e p)) := ⟨j p, H p p.prop⟩; use (i, j'); apply Subtype.ext;
    change _ * parts S e _ = z; rw [M]; congr 1; apply prod_congr rfl; intro p h;
    simp [extended, h, j']
  have A := cardRep S e (fun p h ↦ (P p h).1);
  have C : Fintype.card (choices S e) = Fintype.card { z : G // N z = nProd S e } := by
    rw [A, Fintype.card_prod, Fintype.card_pi]; simp only [Fintype.card_fin]; congr 1;
    rw [Finset.prod_coe_sort S (fun p ↦ len p (e p))]; apply prod_congr rfl; intro p h;
    simp only [wt,
      ite_eq_right (show ¬(p % 4 = 3 ∧ ¬Even (e p)) from fun T ↦ T.2 ((P p h).2.2 T.1))]
  let E := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨V, C⟩);
  use E; intro u; have R := (B _ (J u.2)).2;
  have H :=
    ratioMul (a := unitVal u.1) (b := parts S e (extended u.2))
      (cpp (by rw [nu (U _)]; exact Nat.coprime_one_left _));
  rw [ru (U _), one_mul, R] at H; change ratio (f u).val = _ at H;
  have NZ : 0 < nProd S e := prod_pos (fun p h ↦ pow_pos (P p h).1.pos _);
  rw [ratio, (f u).prop, div_eq_iff (by exact_mod_cast NZ.ne')] at H;
  change phi (f u).val = _; rw [H]; ring

private lemma facPos {p : ℕ} (P : p.Prime) : 0 < fac p := by
  unfold fac; have H : (1 : ℚ) < p := by exact_mod_cast P.one_lt
  apply sub_pos.mpr; apply (div_lt_iff₀ (by linarith : 0 < (p : ℚ))).mpr; simpa using H

private abbrev bonus (S : Finset ℕ) :=
  ∏ p ∈ S, fac p

private lemma bonusPos {S : Finset ℕ} (P : ∀ p ∈ S, p.Prime) : 0 < bonus S :=
  prod_pos (fun q h ↦ facPos (P q h))

private lemma mismatch (A B : Finset ℕ) (r : ℕ) (P : ∀ p ∈ A ∪ B, p.Prime) (R : r ∈ A)
    (D : r ∉ B) (L : ∀ q ∈ A, q ≤ r) : bonus A ≠ bonus B := by
  intro X; let a (s : Finset ℕ) := ∏ q ∈ s, (q - 1); let b (s : Finset ℕ) := ∏ q ∈ s, q
  have V (s : Finset ℕ) (S : s ⊆ A ∪ B) : bonus s = (a s : ℚ) / b s := by
    push_cast [a, b, bonus]; rw [← prod_div_distrib]; apply prod_congr rfl; intro q H;
    have Q := P q (S H); rw [Nat.cast_sub (by have := Q.two_le; omega : 1 ≤ q), Nat.cast_one];
    unfold fac; field_simp [show (q : ℚ) ≠ 0 from by exact_mod_cast Q.ne_zero]
  have ZA (s : Finset ℕ) (S : s ⊆ A ∪ B) : (b s : ℚ) ≠ 0 := by
    exact_mod_cast prod_ne_zero_iff.mpr (fun q h ↦ (P q (S h)).ne_zero)
  rw [V A subset_union_left, V B subset_union_right,
    div_eq_div_iff (ZA A subset_union_left) (ZA B subset_union_right)] at X
  have Y : a A * b B = a B * b A := by exact_mod_cast X
  have Pr := P r (mem_union_left B R);
  have d : r ∣ a A * b B := Y ▸ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id R) _
  rcases Pr.dvd_mul.mp d with F | F
  · obtain ⟨q, H, G⟩ := (Pr.prime.dvd_finsetProd_iff _).mp F; have T := L q H;
    have Q := (P q (mem_union_left B H)).two_le;
    have := Nat.le_of_dvd (by omega : 0 < q - 1) G; omega
  · obtain ⟨q, H, G⟩ := (Pr.prime.dvd_finsetProd_iff _).mp F;
    exact D (((Nat.prime_dvd_prime_iff_eq Pr (P q (mem_union_right A H))).mp G).symm ▸ H)

private lemma distinct (S T : Finset ℕ) (PS : ∀ p ∈ S, p.Prime) (PT : ∀ p ∈ T, p.Prime)
    (E : bonus S = bonus T) : S = T := by
  classical
  let A := S \ T; let B := T \ S; let C := S ∩ T
  have V : bonus A * bonus C = bonus S := by
    have H := prod_sdiff (f := fac) (inter_subset_left (s₂ := T) (s₁ := S));
    simpa [A, C, bonus] using H
  have W : bonus B * bonus C = bonus T := by
    have H := prod_sdiff (f := fac) (inter_subset_right (s₂ := T) (s₁ := S));
    simpa [B, C, bonus] using H
  have EQ : bonus A = bonus B :=
    mul_right_cancel₀ (bonusPos (fun p h ↦ PS p (mem_inter.mp h).1)).ne'
      (V.trans (E.trans W.symm))
  by_contra N;
  have H : (A ∪ B).Nonempty := by
    by_contra! h; apply N; ext q; simp only [A, B, union_eq_empty, sdiff_eq_empty_iff_subset] at h;
    exact ⟨fun D ↦ h.1 D, fun D ↦ h.2 D⟩
  let r := (A ∪ B).max' H; have PA (q : ℕ) (h : q ∈ A) := PS q (mem_sdiff.mp h).1;
  have PB (q : ℕ) (h : q ∈ B) := PT q (mem_sdiff.mp h).1
  rcases mem_union.mp (max'_mem _ H) with L | L
  · exact
      mismatch A B r (fun q h ↦ (mem_union.mp h).elim (PA q) (PB q)) L
        (fun h ↦ (mem_sdiff.mp L).2 (mem_sdiff.mp h).1)
        (fun q h ↦ le_max' _ _ (mem_union_left B h)) EQ
  · exact
      mismatch B A r (fun q h ↦ (mem_union.mp h).elim (PB q) (PA q)) L
        (fun h ↦ (mem_sdiff.mp L).2 (mem_sdiff.mp h).1)
        (fun q h ↦ le_max' _ _ (mem_union_right A h)) EQ.symm

private abbrev eligible (S : Finset ℕ) (e : ℕ → ℕ) :=
  S.filter (fun p ↦ p % 4 = 1 ∧ 2 ≤ e p)

private abbrev tag {S : Finset ℕ} {e : ℕ → ℕ} (u : choices S e) :=
  S.filter (fun p ↦ both p (e p) (extended u.2 p))

private lemma validTag {S e} (u : choices S e) : tag u ⊆ eligible S e := by
  intro p h;
  obtain ⟨T, R, V, W⟩ := mem_filter.mp h; exact mem_filter.mpr ⟨T, R, by omega⟩

private lemma inCount (p e : ℕ) (H : p % 4 = 1) :
    Fintype.card { i : Fin (len p e) // both p e i.val } = e - 1 := by
  have E : { i : Fin (len p e) // both p e i.val } ≃ (Ioo 0 e : Finset ℕ) :=
    { toFun := fun i ↦ ⟨i.val.val, mem_Ioo.mpr i.prop.2⟩,
      invFun := fun i ↦
        ⟨⟨i.val, by have := (mem_Ioo.mp i.prop).2; simp [len, H]; omega⟩, H,
          (mem_Ioo.mp i.prop)⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl };
  rw [Fintype.card_congr E, Fintype.card_coe, Nat.card_Ioo, Nat.sub_zero]

private lemma countTag (S : Finset ℕ) (e : ℕ → ℕ) (T : Finset ℕ) (H : T ⊆ eligible S e)
    (E : ∀ p ∈ S, 0 < e p) :
    Nat.card { u : choices S e // tag u = T } =
      4 * 2 ^ ((S.filter (fun p ↦ p % 4 = 1)).card - T.card) * ∏ p ∈ T, (e p - 1) := by
  classical
  let F (q : S) := { i : Fin (len q (e q)) // both q (e q) i.val ↔ q.val ∈ T };
  let P := S.filter (fun p ↦ p % 4 = 1);
  have TP : T ⊆ P := fun p h ↦
    mem_filter.mpr ⟨(mem_filter.mp (H h)).1, (mem_filter.mp (H h)).2.1⟩
  have test (u : choices S e) : tag u = T ↔ ∀ q : S, both q (e q) (u.2 q).val ↔ q.val ∈ T := by
    constructor
    · intro Y q; rw [← Y]; simp [tag, extended, q.prop]
    · intro Y; ext p; by_cases Q : p ∈ S
      · simpa [tag, extended, Q] using Y ⟨p, Q⟩
      · have X : p ∉ T := fun h ↦ Q (mem_filter.mp (H h)).1; simp [tag, Q, X]
  let eqv : { u : choices S e // tag u = T } ≃ (Fin 4 × ((q : S) → F q)) :=
    { toFun := fun u ↦ (u.val.1, fun q ↦ ⟨u.val.2 q, (test u.val).mp u.prop q⟩),
      invFun := fun ⟨i, j⟩ ↦ ⟨(i, fun q ↦ (j q).val), (test _).mpr (fun q ↦ (j q).prop)⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr eqv, Nat.card_prod, Nat.card_pi, Nat.card_fin];
  have size (q : S) :
    Nat.card (F q) = (if q.val ∈ T then e q - 1 else 1) * (if q.val ∈ P \ T then 2 else 1) := by
    rw [Nat.card_eq_fintype_card]; by_cases t : q.val ∈ T
    · obtain ⟨_, Q, L⟩ := mem_filter.mp (H t); simp [F, t, Q, P, inCount _ _ Q]
    · by_cases s : q.val % 4 = 1
      · have U := Fintype.card_subtype_compl (fun i : Fin (len q (e q)) ↦ both q (e q) i.val);
        rw [inCount _ _ s, Fintype.card_fin] at U; have Z := E q q.prop;
        simpa [F, P, t, s, len, q.prop, show e q + 1 - (e q - 1) = 2 by omega] using U
      · simp [F, P, t, s, len, both, q.prop]
  rw [prod_congr rfl (fun q _ ↦ size q),
    Finset.prod_coe_sort S
      (fun p ↦ (if p ∈ T then e p - 1 else 1) * (if p ∈ P \ T then 2 else 1)),
    prod_mul_distrib];
  rw [prod_ite_mem, inter_eq_right.mpr (TP.trans (filter_subset ..)), prod_ite_mem,
    inter_eq_right.mpr ((sdiff_subset).trans (filter_subset ..)), prod_const,
    card_sdiff_of_subset TP];
  ring

private noncomputable abbrev fiber (n : ℕ) (v : ℚ) :=
  Nat.card { z : { z : G // N z = n } // phi z.val = v }

private abbrev base (n : ℕ) :=
  (n : ℚ) * ∏ p ∈ n.primeFactors, localF p

private abbrev countAt (n : ℕ) (T : Finset ℕ) :=
  4 * 2 ^ ((n.primeFactors.filter (fun p ↦ p % 4 = 1)).card - T.card) *
    ∏ p ∈ T, (n.factorization p - 1)

private abbrev options (n : ℕ) :=
  eligible n.primeFactors n.factorization

private lemma spectrum (n : ℕ) (N0 : 0 < n) :
    (¬(∀ p ∈ n.primeFactors, admiss p (n.factorization p)) → ¬∃ z : G, N z = n) ∧
      ((∀ p ∈ n.primeFactors, admiss p (n.factorization p)) →
        (∀ T ⊆ options n, fiber n (base n * bonus T) = countAt n T) ∧
          (∀ v : ℚ, (∃ z : G, N z = n ∧ phi z = v) ↔ ∃ T ⊆ options n, v = base n * bonus T) ∧
            ∀ S ⊆ options n, ∀ T ⊆ options n, base n * bonus S = base n * bonus T → S = T) := by
  classical
  let P := n.primeFactors; let e := n.factorization;
  have idn : nProd P e = n := (Nat.prod_primeFactors_pow_factorization N0.ne').symm
  have pr (q : ℕ) (h : q ∈ P) := Nat.prime_of_mem_primeFactors h;
  have exp (q : ℕ) (h : q ∈ P) :=
    (pr q h).factorization_pos_of_dvd N0.ne' (Nat.dvd_of_mem_primeFactors h)
  constructor
  · intro H; push Not at H; obtain ⟨p, h, bad⟩ := H;
    have bad' : p % 4 = 3 ∧ ¬Even (e p) := ⟨bad.1, Nat.not_even_iff_odd.mpr bad.2⟩
    have C := cardRep P e pr;
    rw [idn, prod_eq_zero h (show wt p (e p) = 0 from ite_eq_left bad'), mul_zero] at C;
    intro ⟨z, Z⟩; exact (Fintype.card_eq_zero_iff.mp C).false ⟨z, Z⟩
  · intro H; obtain ⟨f, F⟩ := models P e (fun p h ↦ ⟨pr p h, exp p h, H p h⟩);
    let eqv :=
      f.trans
        (Equiv.subtypeEquivRight
          (show ∀ z : G, N z = nProd P e ↔ N z = n by intro z; rw [idn]));
    have law (u : choices P e) : phi (eqv u).val = base n * bonus (tag u) := by
      change phi (f u).val = _; rw [F, idn]; simp only [tag, bonus, prod_filter, base, e, P]
    have B : 0 < base n := by
      apply mul_pos (by exact_mod_cast N0); apply prod_pos; intro q h; have T := pr q h
      have V : 1 < (if q % 4 = 3 then q ^ 2 else q) := by split_ifs <;> nlinarith [T.one_lt]
      apply sub_pos.mpr; apply (div_lt_iff₀ (Nat.cast_pos.mpr (by omega))).mpr; rw [one_mul];
      exact_mod_cast V
    have inject {A D : Finset ℕ} (S : A ⊆ P) (T : D ⊆ P)
      (E : base n * bonus A = base n * bonus D) :=
      distinct A D (fun q h ↦ pr q (S h)) (fun q h ↦ pr q (T h)) (mul_left_cancel₀ B.ne' E)
    have O : options n ⊆ P := filter_subset ..
    have result (T : Finset ℕ) (V : T ⊆ options n) :
      fiber n (base n * bonus T) = countAt n T := by
      have W (u : choices P e) : tag u = T ↔ phi (eqv u).val = base n * bonus T := by
        rw [law];
        exact
          ⟨fun E ↦ congrArg (fun a ↦ base n * bonus a) E,
            inject ((validTag _).trans O) (V.trans O)⟩
      exact (Nat.card_congr (eqv.subtypeEquiv W)).symm.trans (countTag P e T V exp)
    refine ⟨result, ?_, fun S s T t ↦ inject (s.trans O) (t.trans O)⟩; intro v; constructor
    · rintro ⟨z, N, V⟩; obtain ⟨u, Y⟩ := eqv.surjective ⟨z, N⟩;
      exact ⟨tag u, validTag _, V.symm.trans (by simpa only [Y] using law u)⟩
    · rintro ⟨T, V, rfl⟩;
      have pos : 0 < countAt n T :=
        Nat.mul_pos (Nat.mul_pos (by decide) (by positivity))
          (prod_pos (fun p h ↦ by have := (mem_filter.mp (V h)).2.2; omega));
      obtain ⟨⟨⟨z, Z⟩, W⟩⟩ := (Nat.card_pos_iff.mp ((result _ V).symm ▸ pos)).1;
      exact ⟨z, Z, W⟩

private lemma worked :
    fiber 21125 11520 = 8 ∧
      fiber 21125 12480 = 16 ∧ fiber 21125 14400 = 8 ∧ fiber 21125 15600 = 16 := by
  have H : ∀ p ∈ (21125 : ℕ).primeFactors, admiss p ((21125 : ℕ).factorization p) := by
    decide +kernel
  have V := ((spectrum 21125 (by decide)).2 H).1
  have bySet (S : Finset ℕ) (X : S ⊆ options 21125) (v : ℚ) (k : ℕ)
    (F : base 21125 * bonus S = v) (C : countAt 21125 S = k) : fiber 21125 v = k :=
    F ▸ C ▸ V _ X
  exact
    ⟨bySet { 5, 13 } (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel),
      bySet { 5 } (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel),
      bySet { 13 } (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel),
      bySet ∅ (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)⟩

end GaussianTotientSpectrum
open GaussianTotientSpectrum
/-- **Values and multiplicities of the Gaussian totient at fixed norm.**

For a Gaussian integer $z$ of norm $n>1$, its totient counts the units modulo $z$. There is no
such $z$ if a prime congruent to three modulo four occurs in $n$ to odd exponent. Otherwise,
let $P$ be the split primes dividing $n$. Form $B$ by multiplying $n$ by $1-1/p^2$ at the
inert primes and $1-1/p$ at the other prime divisors (the factor at two is one half).
For each set $S$ of split primes of exponent at least two, the totient value is
$B\prod_{p\in S}(1-1/p)$. Exactly $4\cdot2^{|P|-|S|}\prod_{p\in S}(v_p(n)-1)$ elements,
including unit multiples, attain it. These values are all distinct and exhaust the spectrum.

Source: Keith Conrad, [*The Gaussian Integers*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/Zinotes.pdf#page=23),
Definition 7.18 and Examples 7.21–7.22, p. 23; Theorems 9.7 and 9.9 and Example 9.8,
pp. 32–33. The fixed-norm spectrum and multiplicities are derived here. -/
public theorem gaussian_totient_fibers_at_fixed_norm (n : ℕ) (H : 1 < n) :
    let φ (z : GaussianInt) : ℚ := Nat.card (GaussianInt ⧸ Ideal.span { z })ˣ
    let A := ∀ p ∈ n.primeFactors, p % 4 = 3 → Even (n.factorization p)
    let P := n.primeFactors.filter (fun p ↦ p % 4 = 1)
    let choices := n.primeFactors.filter (fun p ↦ p % 4 = 1 ∧ 2 ≤ n.factorization p)
    let B :=
      (n : ℚ) * ∏ p ∈ n.primeFactors, (1 - 1 / ((if p % 4 = 3 then p ^ 2 else p : ℕ) : ℚ))
    let value (S : Finset ℕ) := B * ∏ p ∈ S, (1 - 1 / (p : ℚ))
    (¬A → ¬∃ z : GaussianInt, z.norm.natAbs = n) ∧
      (A →
        (∀ S ⊆ choices,
            Nat.card { z : { z : GaussianInt // z.norm.natAbs = n } // φ z.val = value S } =
              4 * 2 ^ (P.card - S.card) * ∏ p ∈ S, (n.factorization p - 1)) ∧
          (∀ v : ℚ,
              (∃ z : GaussianInt, z.norm.natAbs = n ∧ φ z = v) ↔ ∃ S ⊆ choices, v = value S) ∧
            ∀ S ⊆ choices, ∀ T ⊆ choices, value S = value T → S = T) :=
  spectrum n (by omega)

/-- **The four Gaussian totient fibers at norm 21125.**

For norm $5^3 13^2$, the values $11520,12480,14400,15600$ occur respectively on
$8,16,8,16$ Gaussian integers, counting associates separately.

Source: Keith Conrad, [*The Gaussian Integers*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/Zinotes.pdf#page=23),
Definition 7.18 and Examples 7.21–7.22, p. 23. This example is derived here. -/
public theorem gaussian_totient_histogram_at_21125 :
    let count (v : ℚ) :=
      Nat.card
        { z : { z : GaussianInt // z.norm.natAbs = 21125 } //
          (Nat.card (GaussianInt ⧸ Ideal.span { z.val })ˣ : ℚ) = v }
    count 11520 = 8 ∧ count 12480 = 16 ∧ count 14400 = 8 ∧ count 15600 = 16 :=
  worked

end MetaMathlibExt

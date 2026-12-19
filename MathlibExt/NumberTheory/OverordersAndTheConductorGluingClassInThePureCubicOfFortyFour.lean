/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.QuadraticAlgebra.Basic
import MathlibExt.RingTheory.MonogenicDiscriminant
public import Mathlib.RingTheory.PicardGroup
import MathlibExt.RingTheory.PicardGroupConductorSquare
import Mathlib

/-! # The four orders and the gluing obstruction in the pure cubic of forty-four -/
namespace MetaMathlibExt
namespace CubicGluing
noncomputable section
open Polynomial Matrix NumberField
open scoped NumberField Matrix
private abbrev f : ℚ[X] :=
  X ^ 3 + X ^ 2 - 7 * X - 13

private abbrev fi : ℤ[X] :=
  X ^ 3 + X ^ 2 - 7 * X - 13

private abbrev K :=
  AdjoinRoot f

private abbrev t : K :=
  AdjoinRoot.root f

private lemma mon : f.Monic := by dsimp [f]; monicity!

private lemma deg : f.natDegree = 3 := by dsimp [f]; compute_degree!

private lemma irr : Irreducible f := by
  let primeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
  let g : (ZMod 7)[X] := X ^ 3 + X ^ 2 - 7 * X - 13;
  have J : Irreducible g := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · have d : g.natDegree = 3 := by dsimp [g]; compute_degree!
      simp [d]
    · intro x; change g.eval x ≠ 0;
      simpa [g] using (by decide : ∀ x : ZMod 7, x ^ 3 + x ^ 2 - 7 * x - 13 ≠ 0) x
  have H : fi.Monic := by dsimp [fi]; monicity!
  have I : Irreducible fi :=
    Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 7)) fi H
      (by simpa [fi, g] using J)
  simpa [f, fi] using
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast H.isPrimitive).mp I

private instance ir : Fact (Irreducible f) :=
  ⟨irr⟩

private instance fd : FiniteDimensional ℚ K :=
  (AdjoinRoot.powerBasis mon.ne_zero).finite

private instance nf : NumberField K :=
  NumberField.of_module_finite ℚ K

private def e : Module.Basis (Fin 3) ℚ K :=
  (AdjoinRoot.powerBasis mon.ne_zero).basis.reindex (finCongr deg)

private lemma he (i : Fin 3) : e i = t ^ (i : ℕ) := by
  rw [e, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]; rfl

private lemma ht : t ^ 3 + t ^ 2 - 7 * t - 13 = 0 := by
  have E : aeval t f = 0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self;
  simpa [f, map_ofNat] using E

private lemma it : IsIntegral ℤ t := by
  refine ⟨fi, by dsimp [fi]; monicity!, ?_⟩;
  change aeval t fi = 0;
  simpa only [fi, map_sub, map_add, map_pow, map_mul, aeval_X, map_ofNat] using ht

private def u : 𝓞 K :=
  ⟨t, it⟩

private def comp : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0, 0, 13; 1, 0, 7; 0, 1, -1]

private lemma M : Algebra.leftMulMatrix e t = comp := by
  have hc (j : Fin 3) : t * e j = comp 0 j • e 0 + comp 1 j • e 1 + comp 2 j • e 2 := by
    simp only [he, Algebra.smul_def];
    fin_cases j <;> norm_num [comp] <;>
      first
      | linear_combination ht
      | ring
  ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul, hc];
  fin_cases i <;> simp [Module.Basis.repr_self]

private def ev {A : Type*} [CommRing A] (a b c : ℤ) (x : A) : A :=
  a + b * x + c * x ^ 2

private def mat {A : Type*} [CommRing A] (a b c : A) : Matrix (Fin 3) (Fin 3) A :=
  !![a, 13 * c, 13 * b - 13 * c; b, a + 7 * c, 7 * b + 6 * c; c, b - c, a - b + 8 * c]

private lemma mat_ev (a b c : ℤ) :
    Algebra.leftMulMatrix e (ev a b c t) = mat (a : ℚ) (b : ℚ) (c : ℚ) := by
  simp only [ev, map_add, map_mul, map_pow, map_intCast, M]; ext i j;
  fin_cases i <;> fin_cases j <;>
      norm_num [mat, comp, Matrix.mul_apply, Fin.sum_univ_three, pow_two, Matrix.one_apply,
        Matrix.intCast_apply] <;>
    ring

private def nm (a b c : ℤ) : ℤ :=
  let m := mat a b c;
  m 0 0 * (m 1 1 * m 2 2 - m 1 2 * m 2 1) - m 0 1 * (m 1 0 * m 2 2 - m 1 2 * m 2 0) +
    m 0 2 * (m 1 0 * m 2 1 - m 1 1 * m 2 0)

private lemma nmev (a b c : ℤ) : Algebra.norm ℚ (ev a b c t) = (nm a b c : ℚ) := by
  rw [Algebra.norm_eq_matrix_det e, mat_ev, Matrix.det_fin_three]; dsimp [nm, mat]; push_cast;
  ring

private abbrev O :=
  𝓞 K

private abbrev R :=
  Algebra.adjoin ℤ { u }

private lemma coordsR (z : O) : z ∈ R ↔ ∃ a b c : ℤ, z = ev a b c u := by
  constructor
  · intro Z; rw [R, Algebra.adjoin_singleton_eq_range_aeval] at Z; obtain ⟨q, Q⟩ := Z;
    let H := q %ₘ fi; have m : fi.Monic := by dsimp [fi]; monicity!
    have D : fi.natDegree = 3 := by dsimp [fi]; compute_degree!
    have J : H.natDegree < 3 := D ▸ natDegree_modByMonic_lt q m (fun e ↦ by simp [e] at D)
    have T : u ^ 3 + u ^ 2 - 7 * u - 13 = 0 := Subtype.ext ht
    have F : aeval u fi = 0 := by
      simpa only [fi, map_sub, map_add, map_pow, map_mul, aeval_X, map_ofNat] using T
    have V := congrArg (aeval u) (modByMonic_add_div q fi); change aeval u q = z at Q;
    rw [map_add, map_mul, F, zero_mul, add_zero, Q] at V
    use H.coeff 0, H.coeff 1, H.coeff 2; rw [← V]; change (aeval u) H = _;
    nth_rw 1 [H.as_sum_range_C_mul_X_pow' (n := 3) J]; simp [Finset.sum_range_succ, ev]
  · rintro ⟨a, b, c, rfl⟩;
    exact
      R.add_mem
        (R.add_mem (R.intCast_mem a)
          (R.mul_mem (R.intCast_mem b) (Algebra.self_mem_adjoin_singleton ℤ u)))
        (R.mul_mem (R.intCast_mem c) (R.pow_mem (Algebra.self_mem_adjoin_singleton ℤ u) 2))

private lemma finiteTest {p : ℕ} (P : p = 2 ∨ p = 11) (a b c : Fin p)
    (H : (p : ℤ) ^ 3 ∣ nm a.val b.val c.val) : a.val = 0 ∧ b.val = 0 ∧ c.val = 0 := by
  rcases P with rfl | rfl
  · exact
      (by decide +kernel :
          ∀ a b c : Fin 2,
            (2 : ℤ) ^ 3 ∣ nm a.val b.val c.val → a.val = 0 ∧ b.val = 0 ∧ c.val = 0)
        a b c H
  · exact
      (by decide +kernel :
          ∀ a b c : Fin 11,
            (11 : ℤ) ^ 3 ∣ nm a.val b.val c.val → a.val = 0 ∧ b.val = 0 ∧ c.val = 0)
        a b c H

private lemma saturated (p : ℕ) (P : p = 2 ∨ p = 11) (z : O) (H : (p : O) * z ∈ R) : z ∈ R := by
  obtain ⟨a, b, c, E⟩ := (coordsR _).mp H;
  have pos : 0 < (p : ℤ) := by rcases P with rfl | rfl <;> decide
  let d := ev (a / p) (b / p) (c / p) u; let y := z - d
  have rem : (p : O) * y = ev (a % p) (b % p) (c % p) u := by
    rw [show (p : O) * y = p * z - p * d by dsimp [y]; ring, E]; dsimp [d, ev];
    push_cast [Int.emod_def]; ring
  have Q := congrArg (fun x : O ↦ Algebra.norm ℚ (x.val : K)) rem;
  change Algebra.norm ℚ ((p : K) * y.val) = Algebra.norm ℚ (ev (a % p) (b % p) (c % p) t) at Q
  have D : Module.finrank ℚ K = 3 := (AdjoinRoot.powerBasis mon.ne_zero).finrank.trans deg
  rw [map_mul, Algebra.norm_natCast, D, nmev, ← Algebra.coe_norm_int] at Q;
  have dvd : (p : ℤ) ^ 3 ∣ nm (a % p) (b % p) (c % p) :=
    ⟨Algebra.norm ℤ y, by exact_mod_cast Q.symm⟩
  let ix (x : ℤ) : Fin p := ⟨(x % p).toNat, by have A := Int.emod_lt_of_pos x pos; omega⟩;
  have eq (x : ℤ) : ((ix x).val : ℤ) = x % p :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne')
  have T := finiteTest P (ix a) (ix b) (ix c) (by simpa only [eq] using dvd);
  have Z : a % p = 0 ∧ b % p = 0 ∧ c % p = 0 := by
    simp only [← eq, T.1, T.2.1, T.2.2, Nat.cast_zero, and_self]
  rw [Z.1, Z.2.1, Z.2.2] at rem;
  have xy : y = 0 := by
    apply (mul_eq_zero.mp (show (p : O) * y = 0 by simpa [ev] using rem)).resolve_left;
    exact_mod_cast pos.ne'
  exact (coordsR _).mpr ⟨a / p, b / p, c / p, sub_eq_zero.mp xy⟩

private def gram : Matrix (Fin 3) (Fin 3) ℤ :=
  !![3, -1, 15; -1, 15, 17; 15, 17, 75]

private lemma discrU : Algebra.discr ℤ (fun i : Fin 3 ↦ u ^ (i : ℕ)) = -1452 := by
  classical
  have htab (i j : Fin 3) : Algebra.trace ℚ K (t ^ (i : ℕ) * t ^ (j : ℕ)) = (gram i j : ℚ) :=
    by
    rw [← pow_add, Algebra.trace_eq_matrix_trace e, map_pow, M];
    fin_cases i <;> fin_cases j <;> decide +kernel
  have htr : Algebra.traceMatrix ℤ (fun i : Fin 3 ↦ u ^ (i : ℕ)) = gram := by
    ext i j;
    apply Int.cast_injective (α := ℚ);
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Algebra.coe_trace_int];
    change Algebra.trace ℚ K ((algebraMap O K) (u ^ (i : ℕ) * u ^ (j : ℕ))) = _;
    rw [map_mul, map_pow, map_pow]; exact htab i j
  rw [Algebra.discr_def, htr]; decide +kernel

private lemma topR : R = ⊤ := by
  classical
  have d := discrU
  have rank : Module.finrank ℤ O = 3 :=
    (RingOfIntegers.rank K).trans ((AdjoinRoot.powerBasis mon.ne_zero).finrank.trans deg)
  apply
    Algebra.adjoin_eq_top_of_squarefree_discr (Module.finBasisOfFinrankEq ℤ O rank) u 22 2 3
      (Int.prime_ofNat_iff.mpr (by decide : Nat.Prime 3)).squarefree (by rw [d]; decide)
  intro z H; apply saturated 11 (Or.inr rfl) z; apply saturated 2 (Or.inl rfl) (11 * z);
  change (2 : O) * (11 * z) ∈ R; rw [show (2 : O) * (11 * z) = 22 * z by ring]; exact H

private lemma coords (z : O) : ∃ a b c : ℤ, z = ev a b c u :=
  (coordsR _).mp (topR ▸ trivial)

private lemma coordInj {a b c A B C : ℤ} (h : ev a b c u = ev A B C u) :
    a = A ∧ b = B ∧ c = C := by
  have H := congrArg (fun z : O ↦ e.repr z.val) h
  have E (i j k : ℤ) : (ev i j k u).val = (i : ℚ) • e 0 + (j : ℚ) • e 1 + (k : ℚ) • e 2 := by
    rw [he, he, he]; change ev i j k t = _; simp [Algebra.smul_def, ev]
  change e.repr (ev a b c u).val = e.repr (ev A B C u).val at H; rw [E, E] at H;
  simp only [map_add, map_smul, Module.Basis.repr_self] at H
  have A := congrArg (fun f : Fin 3 →₀ ℚ ↦ f 0) H;
  have B := congrArg (fun f : Fin 3 →₀ ℚ ↦ f 1) H;
  have C := congrArg (fun f : Fin 3 →₀ ℚ ↦ f 2) H
  exact ⟨by simpa using A, by simpa using B, by simpa using C⟩

private abbrev Q (m : ℕ) :=
  QuadraticAlgebra (ZMod m) 7 0

private instance fq (m : ℕ) [NeZero m] : Fintype (Q m) :=
  Fintype.ofEquiv (ZMod m × ZMod m) (QuadraticAlgebra.equivProd 7 0).symm

private def w (m : ℕ) : Q m :=
  QuadraticAlgebra.omega

private lemma w2 (m : ℕ) : w m ^ 2 = 7 := by
  rw [w, pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul,
    add_zero, map_ofNat]

private lemma w3 {m : ℕ} (h : m ∣ 6) : w m ^ 3 + w m ^ 2 - 7 * w m - 13 = 0 := by
  have I : (6 : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h;
  have Z : (6 : Q m) = 0 := by simpa [map_ofNat] using congrArg (algebraMap (ZMod m) (Q m)) I
  rw [pow_succ, w2]; linear_combination -Z

private def addTriple (a b c d e f : ℤ) :=
  (a + d, b + e, c + f)

private def mulTriple (a b c d e f : ℤ) :=
  (a * d + 13 * c * e + 13 * b * f - 13 * c * f,
    b * d + (a + 7 * c) * e + (7 * b + 6 * c) * f, c * d + (b - c) * e + (a - b + 8 * c) * f)

private lemma evmul {A : Type*} [CommRing A] (x : A) (H : x ^ 3 + x ^ 2 - 7 * x - 13 = 0)
    (a b c d e f : ℤ) :
    let q := mulTriple a b c d e f;
    ev a b c x * ev d e f x = ev q.1 q.2.1 q.2.2 x :=
  by
  dsimp [mulTriple, ev]; push_cast;
  linear_combination ((b : A) * f + c * e - c * f + c * f * x) * H

private def evalQ (m : ℕ) (x : O) : Q m :=
  let a := (coords x).choose;
  let b := (coords x).choose_spec.choose;
  let c := (coords x).choose_spec.choose_spec.choose;
  ev a b c (w m)

private lemma evalQ_ev (m : ℕ) (a b c : ℤ) : evalQ m (ev a b c u) = ev a b c (w m) := by
  let x := ev a b c u; let h := coords x;
  have E :=
    coordInj
      (show ev a b c u = ev h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose u
        from h.choose_spec.choose_spec.choose_spec);
  change
    ev h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose (w m) = ev a b c (w m);
  exact
    congrArg₂ (fun a b ↦ ev a b h.choose_spec.choose_spec.choose (w m)) E.1.symm
        E.2.1.symm |>.trans
      (congrArg (fun c ↦ ev a b c (w m)) E.2.2.symm)

private lemma eu : u ^ 3 + u ^ 2 - 7 * u - 13 = 0 :=
  Subtype.ext ht

private def res (m : ℕ) (h : m ∣ 6) : O →+* Q m
    where
  toFun := evalQ m
  map_zero' := by rw [show (0 : O) = ev 0 0 0 u by simp [ev], evalQ_ev]; simp [ev]
  map_one' := by rw [show (1 : O) = ev 1 0 0 u by simp [ev], evalQ_ev]; simp [ev]
  map_add' x
    y := by
    obtain ⟨a, b, c, rfl⟩ := coords x; obtain ⟨d, e, f, rfl⟩ := coords y;
    rw [show ev a b c u + ev d e f u = ev (a + d) (b + e) (c + f) u by
        dsimp [ev]; push_cast;
        ring,
      evalQ_ev, evalQ_ev, evalQ_ev];
    dsimp [ev]; push_cast; ring
  map_mul' x
    y := by
    obtain ⟨a, b, c, rfl⟩ := coords x; obtain ⟨d, e, f, rfl⟩ := coords y;
    rw [evmul u eu, evalQ_ev, evalQ_ev, evalQ_ev, evmul _ (w3 h)]

private lemma res_ev {m : ℕ} (h : m ∣ 6) (a b c : ℤ) :
    res m h (ev a b c u) = ⟨(a + 7 * c : ℤ), (b : ZMod m)⟩ := by
  change evalQ m _ = _;
  rw [evalQ_ev]; dsimp [ev]; rw [w2]; have S : (7 : Q m) = ⟨7, 0⟩ := rfl;
  have Z : (7 : Q m).re = 7 := rfl; have I : (7 : Q m).im = 0 := rfl;
  apply QuadraticAlgebra.ext <;>
        simp [w, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Z, I]
  ring

private lemma res_sur {m : ℕ} (h : m ∣ 6) : Function.Surjective (res m h) := by
  intro x;
  obtain ⟨a, A⟩ := ZMod.intCast_surjective x.re;
  obtain ⟨b, B⟩ := ZMod.intCast_surjective x.im; use ev a b 0 u; rw [res_ev];
  ext <;> simp [A, B]

private def scal (m : ℕ) : Subring (Q m) :=
  (algebraMap (ZMod m) (Q m)).range

private lemma memscalar {m : ℕ} (x : Q m) : x ∈ scal m ↔ x.im = 0 := by
  constructor; · rintro ⟨y, rfl⟩; rfl
  intro H; exact ⟨x.re, QuadraticAlgebra.ext rfl H.symm⟩

private def order (m : ℕ) (h : m ∣ 6) : Subalgebra ℤ O :=
  { (scal m).comap (res m h) with
    algebraMap_mem' := fun z ↦ by
      change res m h (z : O) ∈ scal m; rw [map_intCast];
      exact ⟨(z : ZMod m), map_intCast ..⟩ }

private lemma member {m : ℕ} (h : m ∣ 6) (a b c : ℤ) : ev a b c u ∈ order m h ↔ (m : ℤ) ∣ b :=
  by
  change res m h _ ∈ scal m ↔ _; rw [memscalar, res_ev];
  exact ZMod.intCast_zmod_eq_zero_iff_dvd ..

private def alpha : O :=
  5 - u ^ 2

private lemma alpha3 : alpha ^ 3 = -44 := by
  dsimp [alpha];
  linear_combination (-u ^ 3 + u ^ 2 + 7 * u - 13) * eu

private lemma delta : 6 * u = alpha ^ 2 - 2 * alpha - 2 := by
  dsimp [alpha];
  linear_combination (1 - u) * eu

private lemma overorders {S : Subalgebra ℤ O} (H : alpha ∈ S) :
    ∃! m : ℕ, ∃ h : m ∣ 6, S = order m h := by
  have U : u ^ 2 ∈ S := by
    rw [show u ^ 2 = 5 - alpha by dsimp [alpha]; ring];
    exact S.sub_mem (S.natCast_mem 5) H
  let I : Ideal ℤ :=
    { carrier := {b | (b : O) * u ∈ S}, zero_mem' := by simp,
      add_mem' := fun {a b} A B ↦ by simpa [Int.cast_add, add_mul] using S.add_mem A B,
      smul_mem' := fun a b B ↦ by
        simpa [smul_eq_mul, mul_assoc] using S.mul_mem (S.intCast_mem a) B }
  have I6 : (6 : ℤ) ∈ I := by
    change (6 : O) * u ∈ S; rw [delta];
    exact
      S.sub_mem (S.sub_mem (S.pow_mem H _) (S.mul_mem (S.natCast_mem 2) H)) (S.natCast_mem 2)
  let g := Submodule.IsPrincipal.generator I; let m := g.natAbs;
  have crit (x : ℤ) : x ∈ I ↔ (m : ℤ) ∣ x := by
    rw [← Ideal.span_singleton_generator I, Ideal.mem_span_singleton];
    change g ∣ x ↔ (g.natAbs : ℤ) ∣ x; rw [Int.natCast_natAbs];
    rcases le_or_gt 0 g with z | z; · rw [abs_of_nonneg z]
    rw [abs_of_neg z, neg_dvd]
  have hm : m ∣ 6 := by exact_mod_cast (crit 6).mp I6
  have mem (a b c : ℤ) : ev a b c u ∈ S ↔ b ∈ I := by
    change _ ↔ (b : O) * u ∈ S; have A := S.intCast_mem a;
    have B := S.mul_mem (S.intCast_mem c) U; constructor
    · intro E; convert S.sub_mem (S.sub_mem E B) A using 1; dsimp [ev]; ring
    · intro E; exact S.add_mem (S.add_mem A E) B
  have E : S = order m hm := by
    ext x; obtain ⟨a, b, c, rfl⟩ := coords x;
    rw [mem, crit, member]
  refine ⟨m, ⟨hm, E⟩, ?_⟩; rintro n ⟨hn, N⟩;
  have eq (x : ℤ) : (m : ℤ) ∣ x ↔ (n : ℤ) ∣ x := by
    rw [← member hm 0 x 0, ← member hn 0 x 0, ← E, ← N]
  exact
    Nat.dvd_antisymm (by exact_mod_cast (eq m).mp dvd_rfl)
      (by exact_mod_cast (eq n).mpr dvd_rfl)

private lemma six : Algebra.adjoin ℤ { alpha } = order 6 dvd_rfl := by
  let S := Algebra.adjoin ℤ { alpha };
  have H : alpha ∈ S := Algebra.self_mem_adjoin_singleton ℤ alpha;
  obtain ⟨m, ⟨M, T⟩, _⟩ := overorders H;
  have A : alpha ∈ order 6 dvd_rfl := by
    rw [show alpha = ev 5 0 (-1) u by simp [alpha, ev, sub_eq_add_neg], member]; decide
  have le : S ≤ order 6 dvd_rfl := Algebra.adjoin_le (Set.singleton_subset_iff.mpr A);
  have E : ev 0 m 0 u ∈ S := by rw [T, member]
  have J : 6 ∣ m := by exact_mod_cast (member dvd_rfl 0 m 0).mp (le E)
  have Q := Nat.dvd_antisymm M J; subst m; exact T

private def cond (m : ℕ) (h : m ∣ 6) : Ideal O :=
  RingHom.ker (res m h)

private lemma conductor {m : ℕ} (h : m ∣ 6) (x : O) :
    x ∈ cond m h ↔ ∀ y : O, x * y ∈ order m h := by
  constructor
  · intro H y; change res m h (x * y) ∈ scal m;
    rw [map_mul, show res m h x = 0 from H, zero_mul]; exact (scal _).zero_mem
  · intro H; have X := H 1; rw [mul_one] at X; change res m h x ∈ scal m at X;
    rw [memscalar] at X; have U := H u; change res m h (x * u) ∈ scal m at U;
    rw [memscalar, map_mul,
      show res m h u = w m by rw [show u = ev 0 1 0 u by simp [ev], res_ev]; ext <;> simp [w],
      QuadraticAlgebra.im_mul] at U
    change res m h x = 0; apply QuadraticAlgebra.ext
    · simpa [w, X] using U
    · exact X

private lemma addCond {m : ℕ} (h : m ∣ 6) (x : O) :
    x ∈ cond m h ↔ ∃ a b c : ℤ, x = (a : O) * m + b * (m * u) + c * (u ^ 2 - 7) := by
  obtain ⟨A, B, C, rfl⟩ := coords x; change res m h _ = 0 ↔ _; rw [res_ev]; constructor
  · intro J; have R := congrArg QuadraticAlgebra.re J;
    have I := congrArg QuadraticAlgebra.im J; change ((A + 7 * C : ℤ) : ZMod m) = 0 at R;
    change (B : ZMod m) = 0 at I; rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at R I;
    obtain ⟨a, D⟩ := R; obtain ⟨b, E⟩ := I; use a, b, C;
    rw [E, show A = (m : ℤ) * a - 7 * C by omega]; dsimp [ev]; push_cast; ring
  · rintro ⟨a, b, c, E⟩;
    have J : ev A B C u = ev ((m : ℤ) * a - 7 * c) ((m : ℤ) * b) c u := by
      rw [E]; dsimp [ev];
      push_cast; ring
    obtain ⟨H, I, rfl⟩ := coordInj J; rw [H, I]; apply QuadraticAlgebra.ext <;> simp

open NumberField.InfinitePlace
private abbrev rk :=
  NumberField.Units.rank K

private lemma degreeK : Module.finrank ℚ K = 3 :=
  (AdjoinRoot.powerBasis mon.ne_zero).finrank.trans deg

private lemma rank1 : rk = 1 := by
  have T := card_add_two_mul_card_eq_rank K; rw [degreeK] at T
  have D : NumberField.discr K < 0 := by
    let b := Module.finBasisOfFinrankEq ℤ O ((RingOfIntegers.rank K).trans degreeK);
    let V (i : Fin 3) : O := u ^ (i : ℕ);
    have X := Algebra.discr_of_matrix_vecMul b (b.toMatrix V);
    rw [b.toMatrix_map_vecMul V] at X
    have hD : Algebra.discr ℤ b = NumberField.discr K := NumberField.discr_eq_discr K b
    rw [hD, show Algebra.discr ℤ V = -1452 from discrU] at X; by_contra! H;
    nlinarith [mul_nonneg (sq_nonneg (b.toMatrix V).det) H]
  have neg : (NumberField.discr K).sign = -1 := Int.sign_eq_neg_one_of_neg D
  have C := NumberField.sign_discr K; rw [neg] at C;
  have P : NumberField.InfinitePlace.nrComplexPlaces K ≠ 0 := by
    intro h;
    rw [h, pow_zero] at C; norm_num at C
  change Fintype.card (InfinitePlace K) - 1 = 1;
  rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]; omega

private lemma cyclicSigns : ∃ g : Oˣ, ∀ x : Oˣ, ∃ k : ℤ, x = g ^ k ∨ x = -(g ^ k) := by
  classical
  let j : Fin rk := ⟨0, by rw [rank1]; decide⟩; use NumberField.Units.fundSystem K j; intro x;
  obtain ⟨⟨ζ, e⟩, H, _⟩ := NumberField.Units.exist_unique_eq_mul_prod K x
  have h : Finset.univ = ({ j } : Finset (Fin rk)) := by
    ext i;
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; apply Fin.ext;
    have I := i.isLt; have H := rank1; change i.val = 0; omega
  have HH := H; change x = ζ.val * ∏ i, (NumberField.Units.fundSystem K i) ^ e i at HH;
  rw [h, Finset.prod_singleton] at HH; use e j;
  rcases
    NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank (K := K)
      (by rw [degreeK]; decide) ζ with
    A | A
  · left; simpa [A] using HH
  · right; simpa [A] using HH

private def globalUnit : Oˣ where
  val := ev (-7) 17 (-5) u
  inv := ev (-730) (-643) (-164) u
  val_inv := by rw [evmul u eu]; norm_num [mulTriple, ev]
  inv_val := by rw [evmul u eu]; norm_num [mulTriple, ev]

private lemma unorm : Algebra.norm ℤ (globalUnit : O) = -1 := by
  apply Int.cast_injective (α := ℚ); rw [Algebra.coe_norm_int];
  change Algebra.norm ℚ (ev _ _ _ t) = _; rw [nmev]; decide +kernel

private abbrev qr (m : ℕ) (h : m ∣ 6) : O ⧸ cond m h ≃+* Q m :=
  RingHom.quotientKerEquivOfSurjective (res_sur h)

private abbrev A (m : ℕ) (h : m ∣ 6) :=
  ↥(order m h)

private def scalarRes (m : ℕ) (h : m ∣ 6) : A m h →+* ZMod m
    where
  toFun x := (res m h x.val).re
  map_zero' := by simp
  map_one' := by change (res m h 1).re = 1; rw [map_one]; rfl
  map_mul' x
    y := by
    change (res m h (x.val * y.val)).re = _;
    rw [map_mul, QuadraticAlgebra.re_mul, (memscalar _).mp x.prop]; ring
  map_add' x
    y := by change (res m h (x.val + y.val)).re = _; rw [map_add, QuadraticAlgebra.re_add]

private lemma scalar_sur (m : ℕ) (h : m ∣ 6) : Function.Surjective (scalarRes m h) := by
  intro x; obtain ⟨n, H⟩ := ZMod.intCast_surjective x;
  exact ⟨n, by simpa only [map_intCast] using H⟩

private lemma scval {m : ℕ} (h : m ∣ 6) (x : A m h) :
    res m h x.val = algebraMap (ZMod m) (Q m) (scalarRes m h x) :=
  QuadraticAlgebra.ext rfl ((memscalar _).mp x.prop)

private abbrev ca (m : ℕ) (h : m ∣ 6) :=
  (cond m h).comap (algebraMap (A m h) O)

private lemma scKer {m : ℕ} (h : m ∣ 6) : RingHom.ker (scalarRes m h) = ca m h := by
  ext x;
  change scalarRes m h x = 0 ↔ res m h x.val = 0; rw [scval];
  exact (map_eq_zero_iff _ (fun x y H ↦ congrArg QuadraticAlgebra.re H)).symm

private def ar (m : ℕ) (h : m ∣ 6) : A m h ⧸ ca m h ≃+* ZMod m :=
  (Ideal.quotEquivOfEq (scKer h).symm).trans
    (RingHom.quotientKerEquivOfSurjective (scalar_sur m h))

private lemma arval {m : ℕ} (h : m ∣ 6) (x : A m h) :
    ar m h (Ideal.Quotient.mk (ca m h) x) = scalarRes m h x :=
  rfl

private def scalarGroup (m : ℕ) : Subgroup (Q m)ˣ :=
  (Units.map (algebraMap (ZMod m) (Q m)).toMonoidHom).range

private abbrev defect (m : ℕ) :=
  (Q m)ˣ ⧸ scalarGroup m

private def defectHom (m : ℕ) (h : m ∣ 6) : Oˣ →* defect m :=
  (QuotientGroup.mk' (scalarGroup m)).comp (Units.map (res m h))

private lemma signTrivial (m : ℕ) (h : m ∣ 6) : defectHom m h (-1) = 1 := by
  change QuotientGroup.mk _ = 1; rw [QuotientGroup.eq_one_iff]; use -1; apply Units.ext;
  simp

private def qg (m : ℕ) : Q m :=
  ⟨-42, 17⟩

private lemma global_red (m : ℕ) (h : m ∣ 6) : res m h (globalUnit : O) = qg m := by
  change res m h (ev _ _ _ _) = _; rw [res_ev]; norm_num [qg]

private def contrast : Q 6 :=
  ⟨4, 3⟩

private def CU : (Q 6)ˣ :=
  ⟨contrast, contrast, by decide, by decide⟩

private lemma allExp (m : ℕ) (h : m ∣ 6) (a : (Q m)ˣ) : a ^ 2 = 1 := by
  have D : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 6 := by
    have H := Nat.le_of_dvd (by decide : 0 < 6) h;
    interval_cases m <;>
      first
      | decide
      | contradiction
  rcases D with rfl | rfl | rfl | rfl
  · apply Units.ext;
    exact (by decide +kernel : ∀ x y : Q 1, x * y = 1 → x ^ 2 = 1) _ _ a.val_inv
  · apply Units.ext;
    exact (by decide +kernel : ∀ x y : Q 2, x * y = 1 → x ^ 2 = 1) _ _ a.val_inv
  · apply Units.ext;
    exact (by decide +kernel : ∀ x y : Q 3, x * y = 1 → x ^ 2 = 1) _ _ a.val_inv
  · apply Units.ext;
    exact (by decide +kernel : ∀ x y : Q 6, x * y = 1 → x ^ 2 = 1) _ _ a.val_inv

private lemma defectExp {m : ℕ} (h : m ∣ 6) (d : defect m) : d ^ 2 = 1 := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (scalarGroup m) d;
  rw [← map_pow, allExp _ h, map_one]

private lemma dgen {m : ℕ} (h : m ∣ 6) :
    ∀ a : Oˣ, defectHom m h a = 1 ∨ defectHom m h a = defectHom m h globalUnit := by
  obtain ⟨g, G⟩ := cyclicSigns;
  have small (x : Oˣ) : defectHom m h x = 1 ∨ defectHom m h x = defectHom m h g := by
    obtain ⟨k, hk⟩ := G x; let a := defectHom m h g; have q : a ^ 2 = 1 := defectExp h a
    have ev (l : ℤ) : a ^ (l + l) = 1 := by
      have H : a ^ (2 : ℤ) = 1 := by simpa using q
      rw [← two_mul, _root_.zpow_mul a 2 l, H, _root_.one_zpow]
    have P : a ^ k = 1 ∨ a ^ k = a := by
      rcases Int.even_or_odd k with ⟨l, L⟩ | ⟨l, L⟩; · left; rw [L, ev]
      right; rw [L, _root_.zpow_add, show 2 * l = l + l by ring, ev]; rw [_root_.zpow_one];
      exact _root_.one_mul a
    rcases hk with rfl | rfl; · simpa only [map_zpow] using P
    rw [show -(g ^ k) = (-1 : Oˣ) * g ^ k by simp, map_mul, signTrivial, map_zpow];
    change (1 : defect m) * a ^ k = 1 ∨ (1 : defect m) * a ^ k = a;
    rw [_root_.one_mul (a ^ k)]; exact P
  have ne : m ≠ 1 → defectHom m h globalUnit ≠ 1 := by
    intro M E; change QuotientGroup.mk _ = 1 at E; rw [QuotientGroup.eq_one_iff] at E;
    change ∃ y : (ZMod m)ˣ, Units.map _ y = _ at E; obtain ⟨y, Y⟩ := E
    have Z := congrArg (fun x : (Q m)ˣ ↦ x.val.im) Y;
    change 0 = (res m h globalUnit.val).im at Z; rw [global_red] at Z;
    change 0 = (17 : ZMod m) at Z
    have W : m ∣ 17 := (ZMod.natCast_eq_zero_iff 17 m).mp (by norm_num; exact Z.symm)
    have L := Nat.le_of_dvd (by decide : 0 < 6) h; interval_cases m <;> contradiction
  intro x; by_cases m1 : m = 1;
  · subst m; left; apply congrArg (QuotientGroup.mk (s := scalarGroup 1)); apply Units.ext;
    apply QuadraticAlgebra.ext <;> exact Subsingleton.elim ..
  have R : defectHom m h globalUnit = defectHom m h g := (small _).resolve_left (ne m1);
  rw [R]; exact small x

private abbrev G (m : ℕ) (h : m ∣ 6) :=
  (CommRing.Pic.mapAlgebra (A m h) O).ker

private abbrev redU {m : ℕ} (h : m ∣ 6) : Oˣ →* (Q m)ˣ :=
  Units.map (res m h)

private abbrev scalarU (m : ℕ) : (ZMod m)ˣ →* (Q m)ˣ :=
  Units.map (algebraMap (ZMod m) (Q m)).toMonoidHom

private lemma sequence {m : ℕ} (h : m ∣ 6) :
    ∃ d : (Q m)ˣ →* CommRing.Pic (A m h),
      d.range = G m h ∧
        (∀ v, d v = 1 ↔ ∃ (a : (ZMod m)ˣ) (b : Oˣ), v = scalarU m a * redU h b) ∧
          ∀ v,
            ∃ I : Submodule (A m h) O,
              (∀ x, x ∈ I ↔ (v.val * res m h x) ∈ scal m) ∧
                Nonempty ((d v : CommRing.Pic (A m h)) ≃ₗ[A m h] I) := by
  classical
  let C := cond m h; let S := A m h; let π := Ideal.Quotient.mk C;
  let j := Ideal.quotientMap C (algebraMap S O) le_rfl
  have hc (x : O) (H : x ∈ C) : x ∈ Set.range (algebraMap S O) :=
    ⟨⟨x, by
        change res m h x ∈ scal m; rw [show res m h x = 0 from H];
        exact (scal _).zero_mem⟩,
      rfl⟩
  obtain ⟨d, model, kernel, image, _⟩ :=
    CommRing.Pic.exists_boundaryHom_conductorSquare_exact C hc
  let e := Units.mapEquiv (qr m h).toMulEquiv; let f := Units.mapEquiv (ar m h).toMulEquiv
  let nz : NeZero m := ⟨by intro E; subst m; contradiction⟩
  let finiteQ : Finite (S ⧸ ca m h) := Finite.of_equiv _ (ar m h).symm.toEquiv
  let finiteM : Finite (MaximalSpectrum (S ⧸ ca m h)) :=
    Finite.of_injective (fun x ↦ x.asIdeal) (fun _ _ h ↦ MaximalSpectrum.ext h)
  let D := d.comp e.symm.toMonoidHom
  have Hcomp (x : O) : qr m h (π x) = res m h x :=
    RingHom.quotientKerEquivOfSurjective_apply_mk _ _
  have J (x : S ⧸ ca m h) : qr m h (j x) = algebraMap (ZMod m) (Q m) (ar m h x) := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x; rw [arval]; exact scval h y
  refine ⟨D, ?_, ?_, ?_⟩
  · ext x; change (∃ v, D v = x) ↔ CommRing.Pic.mapAlgebra S O x = 1; constructor
    · rintro ⟨v, rfl⟩; exact ((image _).mp ⟨e.symm v, rfl⟩).1
    · intro H; obtain ⟨u, U⟩ := (image x).mpr ⟨H, Subsingleton.elim ..⟩;
      exact ⟨e u, by change d (e.symm (e u)) = x; rw [e.symm_apply_apply, U]⟩
  · intro u;
    have val : (qr m h) (e.symm u).val = u.val := congrArg Units.val (e.apply_symm_apply u)
    rw [show D u = d (e.symm u) from rfl, kernel]; constructor
    · rintro ⟨b, a, H⟩; use f a, b; apply Units.ext; have Z := congrArg (qr m h) H;
      rw [map_mul, J, Hcomp, val] at Z; exact Z
    · rintro ⟨a, b, H⟩; use b, f.symm a; apply (qr m h).injective;
      rw [val, map_mul, J, Hcomp];
      change u.val = algebraMap (ZMod m) (Q m) (f (f.symm a)).val * _;
      rw [f.apply_symm_apply, H]; rfl
  · intro v; obtain ⟨I, H, E⟩ := model (e.symm v); use I; refine ⟨?_, E⟩; intro x; rw [H];
    have val : (qr m h) (e.symm v).val = v.val := congrArg Units.val (e.apply_symm_apply v);
    constructor
    · rintro ⟨a, hx⟩; have Z := congrArg (qr m h) hx; rw [map_mul, Hcomp, Hcomp, val] at Z;
      use scalarRes m h a; exact (scval h a).symm.trans Z.symm
    · rintro ⟨z, Z⟩; obtain ⟨a, A⟩ := scalar_sur m h z; use a; apply (qr m h).injective;
      rw [map_mul, Hcomp, Hcomp, val, ← Z, ← A]; exact (scval h a).symm

private lemma smallUnits {m : ℕ} (h : m ∣ 6) (u : (Q m)ˣ) (M : m ≠ 6) :
    ∃ (s : (ZMod m)ˣ) (b : Oˣ), u = scalarU m s * redU h b := by
  have C : m = 1 ∨ m = 2 ∨ m = 3 := by
    have L := Nat.le_of_dvd (by decide : 0 < 6) h;
    interval_cases m <;>
      first
      | decide
      | contradiction
  have gen (m : ℕ) (a b : Q m) (A : a * b = 1) (B : m = 1 ∨ m = 2 ∨ m = 3) :
    a = 1 ∨ a = -1 ∨ a = qg m ∨ a = -(qg m) := by
    rcases B with rfl | rfl | rfl
    · exact
        (by decide +kernel : ∀ a b : Q 1, a * b = 1 → a = 1 ∨ a = -1 ∨ a = qg 1 ∨ a = -(qg 1))
          _ _ A
    · exact
        (by decide +kernel : ∀ a b : Q 2, a * b = 1 → a = 1 ∨ a = -1 ∨ a = qg 2 ∨ a = -(qg 2))
          _ _ A
    · exact
        (by decide +kernel : ∀ a b : Q 3, a * b = 1 → a = 1 ∨ a = -1 ∨ a = qg 3 ∨ a = -(qg 3))
          _ _ A
  rcases gen m u.val u.inv u.val_inv C with H | H | H | H
  · use 1, 1; apply Units.ext; simpa using H
  · use -1, 1; apply Units.ext; simpa [scalarU, redU, Units.coe_map] using H
  · use 1, globalUnit; apply Units.ext; simpa [redU, Units.coe_map, global_red] using H
  · use -1, globalUnit; apply Units.ext;
    simpa [scalarU, redU, Units.coe_map, global_red] using H

private lemma sixUnits (u : (Q 6)ˣ) :
    ∃ (s : (ZMod 6)ˣ) (b : Oˣ),
      u = scalarU 6 s * redU dvd_rfl b ∨ u = CU * (scalarU 6 s * redU dvd_rfl b) := by
  have T :
    ∀ a b : Q 6,
      a * b = 1 →
        ∃ i : Fin 2,
          ∃ j : Fin 2,
            ∃ k : Fin 2, a = contrast ^ i.val * ((-1 : Q 6) ^ j.val * (qg 6) ^ k.val) :=
    by decide +kernel
  obtain ⟨i, j, k, H⟩ := T _ _ u.val_inv; use ((-1) ^ j.val), globalUnit ^ k.val;
  fin_cases i <;> [left; right] <;> apply Units.ext <;>
    simpa [scalarU, redU, Units.coe_map, global_red, CU] using H

private lemma exclude : ¬∃ (s : (ZMod 6)ˣ) (b : Oˣ), CU = scalarU 6 s * redU dvd_rfl b := by
  rintro ⟨s, b, E⟩; let z := QuotientGroup.mk' (scalarGroup 6); have H := congrArg z E;
  rw [map_mul, show z (scalarU 6 s) = 1 from (QuotientGroup.eq_one_iff _).mpr ⟨s, rfl⟩] at H;
  change z CU = (1 : defect 6) * (z (redU dvd_rfl b)) at H;
  rw [_root_.one_mul (z (redU dvd_rfl b))] at H
  change z CU = defectHom 6 dvd_rfl b at H; rcases dgen dvd_rfl b with Z | Z
  · rw [Z] at H; obtain ⟨v, V⟩ := (QuotientGroup.eq_one_iff CU).mp H;
    have J := congrArg (fun a : (Q 6)ˣ ↦ a.val.im) V; exact (by decide : (0 : ZMod 6) ≠ 3) J
  · rw [Z] at H; change QuotientGroup.mk CU = QuotientGroup.mk (redU dvd_rfl globalUnit) at H;
    have T := QuotientGroup.eq.mp H; obtain ⟨v, V⟩ := T;
    have J := congrArg (fun a : (Q 6)ˣ ↦ a.val.im) V;
    change 0 = (CU.inv * (res 6 dvd_rfl globalUnit)).im at J; rw [global_red] at J;
    exact (by decide : (0 : ZMod 6) ≠ (CU.inv * qg 6).im) J

private lemma kernelSmall {m : ℕ} (h : m ∣ 6) (M : m ≠ 6) : Subsingleton (G m h) := by
  obtain ⟨d, D, K, _⟩ := sequence h; apply subsingleton_of_forall_eq 1; rintro ⟨x, X⟩;
  change x ∈ G m h at X; rw [← D] at X; obtain ⟨v, rfl⟩ := X; apply Subtype.ext;
  exact (K v).mpr (smallUnits h v M)

private lemma kernelSix :
    ∃ I : Submodule (A 6 dvd_rfl) O,
      (∀ x : O,
          x ∈ I ↔ ∃ a : ZMod 6, res 6 dvd_rfl x = contrast * (algebraMap (ZMod 6) (Q 6) a)) ∧
        I * I = 1 ∧
          ¬Submodule.IsPrincipal I ∧
            ∃ c : G 6 dvd_rfl,
              c ≠ 1 ∧
                c ^ 2 = 1 ∧
                  (∀ y : G 6 dvd_rfl, y = 1 ∨ y = c) ∧
                    Nonempty ((c.val : CommRing.Pic (A 6 dvd_rfl)) ≃ₗ[A 6 dvd_rfl] I) := by
  classical
  obtain ⟨d, D, K, M⟩ := sequence (m := 6) dvd_rfl; obtain ⟨I, H, E⟩ := M CU;
  have ne : d CU ≠ 1 := fun e ↦ exclude ((K CU).mp e)
  let c : G 6 dvd_rfl := ⟨d CU, D ▸ ⟨CU, rfl⟩⟩; have q : contrast * contrast = 1 := by decide
  have unit1 : CU ^ 2 = 1 := allExp _ dvd_rfl _
  have desc (x : O) :
    x ∈ I ↔ ∃ a : ZMod 6, res 6 dvd_rfl x = contrast * (algebraMap (ZMod 6) (Q 6) a) := by
    rw [H];
    change (∃ a : ZMod 6, algebraMap (ZMod 6) (Q 6) a = contrast * res 6 dvd_rfl x) ↔ _;
    apply exists_congr; intro a; constructor
    · intro e; rw [e, ← mul_assoc, q, _root_.one_mul]
    · intro e; rw [e, ← mul_assoc, q, _root_.one_mul]
  have ker (x : O) (X : res 6 dvd_rfl x = 0) : x ∈ I := by rw [desc]; use 0; simp [X]
  let x := 4 + 3 * u;
  have X : res 6 dvd_rfl x = contrast := by
    rw [show x = ev 4 3 0 u by dsimp [ev, x]; ring, res_ev]; decide
  have xi : x ∈ I := (desc x).mpr ⟨1, by simp [X]⟩;
  have R : ∀ z : O, res 6 dvd_rfl z = 0 → z ∈ I * I := by
    intro z Z;
    have A : z * x * x ∈ I * I :=
      Submodule.mul_mem_mul (ker _ (by rw [map_mul, Z, zero_mul])) xi
    have B : z * (x * x - 1) ∈ I * I :=
      Submodule.mul_mem_mul (ker _ Z)
        (ker _ (by rw [map_sub, map_mul, X, q, map_one, sub_self]));
    convert sub_mem A B using 1; ring
  have sq : I * I = 1 := by
    apply le_antisymm;
    · rw [Submodule.mul_le]; rintro a A b B; obtain ⟨v, V⟩ := (desc _).mp A;
      obtain ⟨w, W⟩ := (desc _).mp B; rw [Submodule.mem_one];
      use
        ⟨a * b, by
          change res 6 dvd_rfl (a * b) ∈ scal 6;
          rw [map_mul, V, W, mul_mul_mul_comm, q, _root_.one_mul, ← map_mul]; exact ⟨_, rfl⟩⟩;
      rfl
    rw [Submodule.one_le];
    have B := R (x * x - 1) (by rw [map_sub, map_mul, X, q, map_one, sub_self]);
    convert sub_mem (Submodule.mul_mem_mul xi xi) B using 1; ring
  have npi : ¬Submodule.IsPrincipal I := by
    intro P; let S := A 6 dvd_rfl; let v := Submodule.IsPrincipal.generator I;
    have J : Submodule.span S { v } = I := Submodule.IsPrincipal.span_singleton_generator _
    have vne : v ≠ 0 := by
      intro Z; rw [Z, Submodule.span_singleton_eq_bot.mpr rfl] at J; have Y : I = ⊥ := J.symm;
      have h : x = 0 := by have V := xi; rw [Y] at V; exact V
      have v0 := congrArg (res 6 dvd_rfl) h; rw [X, map_zero] at v0;
      exact (by decide : contrast ≠ 0) v0
    let f : S →ₗ[S] I :=
      LinearMap.codRestrict _ (LinearMap.toSpanSingleton S O v)
        (fun x ↦ J ▸ Submodule.smul_mem _ x (Submodule.subset_span (Set.mem_singleton v)))
    have F : Function.Bijective f := by
      constructor;
      · intro a b A; apply Subtype.ext; apply mul_right_cancel₀ (b := v) vne;
        exact congrArg Subtype.val A
      rintro ⟨z, Z⟩; rw [← J, Submodule.mem_span_singleton] at Z; obtain ⟨a, V⟩ := Z;
      exact ⟨a, Subtype.ext V⟩
    apply ne; rw [← CommRing.Pic.mk_eq_self (M := d CU), CommRing.Pic.mk_eq_one_iff];
    exact ⟨E.some.trans (LinearEquiv.ofBijective f F).symm⟩
  use I, desc, sq, npi, c;
  refine
    ⟨fun h ↦ ne (congrArg Subtype.val h),
      Subtype.ext (by change d CU ^ 2 = 1; rw [← map_pow, unit1, map_one]), ?_, E⟩
  rintro ⟨y, Y⟩; rw [← D] at Y; obtain ⟨v, rfl⟩ := Y;
  obtain ⟨a, b, V | V⟩ := sixUnits v <;>
    have H := (K (scalarU 6 a * redU dvd_rfl b)).mpr ⟨a, b, rfl⟩
  · left; apply Subtype.ext; change d v = 1; rw [V, H]
  · right; apply Subtype.ext; change d v = d CU; rw [V, map_mul, H, _root_.mul_one]

end
end CubicGluing
open CubicGluing Polynomial NumberField

/-- **The four orders and a conductor gluing class in the pure cubic of forty-four.**

Let $\alpha^3=-44$ and $\delta=(\alpha^2-2\alpha-2)/6$. The full ring of integers is
$O=\mathbb Z[\delta]$. Between $\mathbb Z[\alpha]$ and $O$ there is exactly one order
$R_m=\mathbb Z+m\mathbb Z\delta+\mathbb Z\delta^2$ for each positive divisor $m$ of six.
Its conductor has additive generators $m,m\delta,\delta^2-7$. The quotient of $O$ is
$(\mathbb Z/m)[T]/(T^2-7)$, and the image of $R_m$ consists of the scalars.
The kernel of the Picard group map to $O$ is trivial for $m=1,2,3$ and has order two for
$m=6$. The inverse image of $(4+3\delta)(\mathbb Z/6)$ represents its nontrivial class:
it is nonprincipal and its square is the unit ideal. The unit $-5\delta^2+17\delta-7$
has norm minus one and obstructs treating the two local unit quotients independently.

Source: P. Stevenhagen, [The arithmetic of number rings](https://library.slmath.org/books/Book44/files/08psh.pdf#page=22),
MSRI Publications 44 (2008), Theorem 6.7, p. 223, Examples 8.3 and 12.1, pp. 230–232 and
245–246. The normalization and unit are from the examples; the intermediate orders and
the exact gluing obstruction are derived here. -/
public theorem overorders_and_conductor_gluing_for_the_pure_cubic_of_forty_four :
    let f : ℚ[X] := X ^ 3 + X ^ 2 - 7 * X - 13
    ∃ h : Irreducible f,
      letI _ir : Fact (Irreducible f) := ⟨h⟩;
      let K := AdjoinRoot f;
      let O := 𝓞 K
      ∃ α δ : O,
        δ.val = AdjoinRoot.root f ∧
          α ^ 3 = -44 ∧
            6 * δ = α ^ 2 - 2 * α - 2 ∧
              Algebra.adjoin ℤ { δ } = ⊤ ∧
                ∃ U : Oˣ,
                  U.val = -5 * δ ^ 2 + 17 * δ - 7 ∧
                    Algebra.norm ℤ U.val = -1 ∧
                      ∃ (R : (m : ℕ) → m ∣ 6 → Subalgebra ℤ O) (res :
                        (m : ℕ) → m ∣ 6 → O →+* QuadraticAlgebra (ZMod m) 7 0),
                        Algebra.adjoin ℤ { α } = R 6 dvd_rfl ∧
                          (∀ S : Subalgebra ℤ O, α ∈ S → ∃! m : ℕ, ∃ h : m ∣ 6, S = R m h) ∧
                            (∀ (m : ℕ) (h : m ∣ 6),
                                let C := RingHom.ker (res m h);
                                (α ∈ R m h) ∧
                                  (∀ x,
                                      x ∈ R m h ↔
                                        ∃ a b c : ℤ, x = (a : O) + b * (m * δ) + c * δ ^ 2) ∧
                                    Function.Surjective (res m h) ∧
                                      res m h δ = QuadraticAlgebra.omega ∧
                                        (∀ x, x ∈ R m h ↔ (res m h x).im = 0) ∧
                                          (∀ x, x ∈ C ↔ ∀ y, x * y ∈ R m h) ∧
                                            (∀ x,
                                                x ∈ C ↔
                                                  ∃ a b c : ℤ,
                                                    x =
                                                      (a : O) * m + b * (m * δ) +
                                                        c * (δ ^ 2 - 7)) ∧
                                              (m ≠ 6 →
                                                Subsingleton
                                                  (CommRing.Pic.mapAlgebra ↥(R m h) O).ker)) ∧
                              (let S := ↥(R 6 dvd_rfl);
                              let G := (CommRing.Pic.mapAlgebra S O).ker;
                              ∃ I : Submodule S O,
                                (∀ x,
                                    x ∈ I ↔
                                      ∃ a : ZMod 6,
                                        res 6 dvd_rfl x =
                                          (4 + 3 * QuadraticAlgebra.omega) *
                                            algebraMap (ZMod 6) _ a) ∧
                                  I * I = 1 ∧
                                    ¬Submodule.IsPrincipal I ∧
                                      ∃ c : G,
                                        c ≠ 1 ∧
                                          c ^ 2 = 1 ∧
                                            (∀ y : G, y = 1 ∨ y = c) ∧
                                              Nonempty ((c.val : CommRing.Pic S) ≃ₗ[S] I)) := by
  refine
    ⟨irr, alpha, u, rfl, alpha3, delta, topR, globalUnit, ?_, unorm, order, res, six,
      fun S H ↦ overorders H, ?_, ?_⟩
  · change ev _ _ _ u = _; dsimp [ev]; push_cast; ring
  · intro m h;
    refine ⟨?_, ?_, res_sur h, ?_, fun x ↦ memscalar _, conductor h, addCond h, kernelSmall h⟩
    · rw [show alpha = ev 5 0 (-1) u by simp [alpha, ev, sub_eq_add_neg], member];
      exact dvd_zero _
    · intro x; constructor
      · obtain ⟨a, b, c, rfl⟩ := coords x; rw [member]; rintro ⟨b, rfl⟩; use a, b, c;
        dsimp [ev]; push_cast; ring
      · rintro ⟨a, b, c, rfl⟩;
        rw [show (a : O) + b * (m * u) + c * u ^ 2 = ev a ((m : ℤ) * b) c u by
            dsimp [ev];
            push_cast; ring,
          member];
        exact dvd_mul_right _ _
    · rw [show u = ev 0 1 0 u by simp [ev], res_ev]; ext <;> simp
  · have E : (4 + 3 * QuadraticAlgebra.omega : Q 6) = contrast := by decide
    have H := kernelSix; rw [← E] at H; exact H

end MetaMathlibExt

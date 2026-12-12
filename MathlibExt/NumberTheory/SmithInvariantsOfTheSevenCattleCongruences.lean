/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib

/-! # The linear congruences of the cattle problem -/
namespace MetaMathlibExt
namespace CattleCongruences
open Matrix
private def mat : Matrix (Fin 7) (Fin 8) ℤ :=
  Matrix.of
    ![![6, -5, 0, -6, 0, 0, 0, 0], ![0, 20, -9, -20, 0, 0, 0, 0],
      ![-13, 0, 42, -42, 0, 0, 0, 0], ![0, -7, 0, 0, 12, -7, 0, 0],
      ![0, 0, -9, 0, 0, 20, -9, 0], ![0, 0, 0, -11, 0, 0, 30, -11],
      ![-13, 0, 0, 0, -13, 0, 0, 42]]

private def left : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of
    ![![-1, 0, 0, 0, 0, 0, 0], ![-21, 0, 0, -3, -1, 0, 0], ![242, -5, -1, 0, 0, 0, 0],
      ![53284, -1100, -220, 0, 0, -4, -1],
      ![1734971266, -35815770, -7163353, -2840, -994, -136320, -34080],
      ![7837762464, -161798579, -32360617, -12820, -4487, -614830, -153708],
      ![1070050872055109, -22089558256836, -4418034687732, -1750251100, -612587885,
        -83939695875, -20984992230]]

private def leftInv : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of
    ![![-1, 0, 0, 0, 0, 0, 0], ![-40, 0, -3713, 0, -3265, -38772390, 284],
      ![-42, 0, 18564, 0, 16325, 193861950, -1420],
      ![7, -7, 28371, -240, 22878, 271679775, -1990],
      ![0, 20, -85113, 720, -68634, -815039325, 5970],
      ![-11, 0, 55, 66, 23646, 280826783, -2057], ![0, 0, 0, -265, -94584, -1123307132, 8228]]

private def right : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of
    ![![0, 0, 0, 0, 1, 12966, 1240008, 10366482], ![-1, 0, 6, 0, 6, 72036, 892260, 7460514],
      ![0, 0, 437, 0, 385, 4572710, 869620, 7358060],
      ![1, 0, -5, 0, -4, -47064, 496458, 4149387], ![0, 0, 0, 1, -1, -11128, 862050, 7206360],
      ![0, 1, -4059, 36, -3276, -38902509, 675090, 4893246],
      ![0, 0, 0, 0, -39, -462805, 421630, 3515820],
      ![0, 0, 0, -6, -2252, -26744839, 712347, 5439213]]

private def rightInv : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of
    ![![-6, 5, 0, 6, 0, 0, 0, 0], ![-126, 126, 9, 126, -36, 1, 9, 0],
      ![1465, -1310, 3, -1310, 0, 0, 0, 0], ![322577, -288420, 660, -288420, 13, 0, -120, 2],
      ![10503394225, -9391151850, 21490050, -9391151850, 408960, 0, -4080654, 68160],
      ![47449261009, -42424694160, 97081680, -42424694160, 1844364, 0, -18404517, 307394],
      ![20565119010064, -18387407217951, 42076446723, -18387407217951, 799371066, 0,
        -7976754239, 133228511],
      ![-2459998226115, 2199500480249, -5033181877, 2199500480249, -95620716, 0, 954178834,
        -15936786]]

private def castM {a b : ℕ} (K : Type*) [CommRing K] (M : Matrix (Fin a) (Fin b) ℤ) :
    Matrix (Fin a) (Fin b) K :=
  M.map (Int.castRingHom K)

private def normal : Matrix (Fin 7) (Fin 8) ℤ := fun i j ↦
  if j = i.castSucc then (if i = 6 then 315 else 1) else 0

private lemma certificates :
    left * mat * right = normal ∧
      leftInv * left = 1 ∧ left * leftInv = 1 ∧ right * rightInv = 1 ∧ rightInv * right = 1 :=
  by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private def basisVec : Fin 8 → ℤ :=
  ![10366482, 7460514, 7358060, 4149387, 7206360, 4893246, 3515820, 5439213]

private lemma lastCol : (fun i ↦ right i 7) = basisVec := by decide +kernel

private lemma zeroNormal {K : Type*} [CommRing K] (v : Fin 8 → K) :
    (castM K normal).mulVec v = 0 ↔
      (∀ i : Fin 6, v i.castSucc.castSucc = 0) ∧ (315 : K) * v 6 = 0 := by
  have D (i : Fin 7) :
    (castM K normal).mulVec v i = (if i = 6 then (315 : K) else 1) * v i.castSucc := by
    classical dsimp [Matrix.mulVec, dotProduct, castM, normal];
    by_cases Q : i = 6 <;> simp [ite_mul, apply_ite, Finset.sum_ite_eq', Q]
  constructor
  · intro h; refine ⟨fun i ↦ ?_, ?_⟩;
    · have q := congrFun h i.castSucc;
      rw [D, ite_eq_right (show i.castSucc ≠ 6 from Fin.castSucc_ne_last i), one_mul] at q;
      exact q
    have q := congrFun h 6; rw [D, ite_eq_left rfl] at q; exact q
  · rintro ⟨h, z⟩; funext i; rw [D]; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa using z
    · simp [h]

private def form {K : Type*} [CommRing K] (s t : K) : Fin 8 → K :=
  ![0, 0, 0, 0, 0, 0, t, s]

private def sol (K : Type*) [CommRing K] :=
  { v : Fin 8 → K // (castM K mat).mulVec v = 0 }

private abbrev tor (K : Type*) [CommRing K] :=
  { t : K // (315 : K) * t = 0 }

private def model (K : Type*) [CommRing K] : K × tor K ≃ sol K := by
  obtain ⟨A, B, _, C, D⟩ := certificates;
  have ac : (castM K left) * (castM K mat) * (castM K right) = castM K normal := by
    simpa only [castM, Matrix.map_mul] using congrArg (castM K) A
  have bc : (castM K leftInv) * (castM K left) = 1 := by
    simpa only [castM, Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] using
      congrArg (castM K) B
  have cc : (castM K right) * (castM K rightInv) = 1 := by
    simpa only [castM, Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] using
      congrArg (castM K) C
  have dc : (castM K rightInv) * (castM K right) = 1 := by
    simpa only [castM, Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] using
      congrArg (castM K) D
  let a := castM K mat; let v := castM K right; let w := castM K rightInv
  have H (x : Fin 8 → K) : a.mulVec (v.mulVec x) = 0 ↔ (castM K normal).mulVec x = 0 := by
    rw [← ac, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; constructor;
    · intro h; rw [h, Matrix.mulVec_zero]
    intro h; change (castM K left).mulVec (a.mulVec (v.mulVec x)) = 0 at h;
    have E := congrArg (fun z ↦ (castM K leftInv).mulVec z) h;
    change (castM K leftInv).mulVec ((castM K left).mulVec (a.mulVec (v.mulVec x))) = _ at E;
    rw [Matrix.mulVec_mulVec, bc, Matrix.one_mulVec, Matrix.mulVec_zero] at E; exact E
  let f (s : K × tor K) : sol K :=
    ⟨v.mulVec (form s.1 s.2.val),
      (H _).mpr ((zeroNormal _).mpr ⟨by intro i; fin_cases i <;> rfl, s.2.prop⟩)⟩
  have back (x : sol K) : v.mulVec (w.mulVec x.val) = x.val := by
    rw [Matrix.mulVec_mulVec, cc, Matrix.one_mulVec]
  have good (x : sol K) :
    (∀ i : Fin 6, w.mulVec x.val i.castSucc.castSucc = 0) ∧
      (315 : K) * w.mulVec x.val 6 = 0 :=
    (zeroNormal _).mp ((H _).mp (by rw [back]; exact x.prop))
  let g (x : sol K) : K × tor K := (w.mulVec x.val 7, ⟨w.mulVec x.val 6, (good x).2⟩)
  refine ⟨f, g, ?_, ?_⟩
  · intro s;
    have E : w.mulVec (v.mulVec (form s.1 s.2.val)) = form s.1 s.2.val := by
      rw [Matrix.mulVec_mulVec, dc, Matrix.one_mulVec]
    apply Prod.ext; · exact congrFun E 7
    exact Subtype.ext (congrFun E 6)
  · intro x; apply Subtype.ext;
    change v.mulVec (form (w.mulVec x.val 7) (w.mulVec x.val 6)) = x.val;
    apply Eq.trans _ (back x); apply congrArg (Matrix.mulVec v); funext i;
    fin_cases i <;>
      first
      | rfl
      | exact ((good x).1 0).symm
      | exact ((good x).1 1).symm
      | exact ((good x).1 2).symm
      | exact ((good x).1 3).symm
      | exact ((good x).1 4).symm
      | exact ((good x).1 5).symm

private lemma modelZero {K : Type*} [CommRing K] (s : K) :
    ((model K (s, ⟨0, mul_zero _⟩)).val) = (fun i ↦ (basisVec i : K) * s) := by
  change (castM K right).mulVec (form s 0) = _; funext i; dsimp [Matrix.mulVec, dotProduct];
  rw [Finset.sum_eq_single (7 : Fin 8)];
  · change ((right i 7 : ℤ) : K) * s = _; rw [congrFun lastCol i]
  · intro j _ h; change _ * form s 0 j = 0;
    have Q : form s 0 j = 0 := by
      fin_cases j <;>
        first
        | rfl
        | contradiction
    rw [Q, mul_zero]
  · simp

private lemma intSol (v : Fin 8 → ℤ) :
    (mat.mulVec v = 0) ↔ ∃ s : ℤ, v = fun i ↦ basisVec i * s := by
  constructor
  · intro h; let x : sol ℤ := ⟨v, by simpa [castM] using h⟩;
    obtain ⟨⟨s, t⟩, E⟩ := (model ℤ).surjective x;
    have z : t.val = 0 := by have := t.prop; omega
    have T : t = ⟨0, mul_zero _⟩ := Subtype.ext z; rw [T] at E; use s;
    exact (congrArg Subtype.val E).symm.trans (modelZero s)
  · rintro ⟨s, rfl⟩; have Q := (model ℤ (s, ⟨0, mul_zero _⟩)).prop; rw [modelZero] at Q;
    simpa [castM] using Q

private lemma sizes (m : ℕ) (M : 0 < m) :
    let K := ZMod m;
    let L (v : Fin 8 → K) := ∃ z : Fin 8 → ℤ, mat.mulVec z = 0 ∧ v = fun i ↦ (z i : K);
    Nat.card (sol K) = m * Nat.gcd m 315 ∧
      Nat.card { v : Fin 8 → K // L v } = m ∧ ((∀ v : sol K, L v.val) ↔ m.Coprime 315) := by
  classical
  intro K L; let nz : NeZero m := ⟨M.ne'⟩;
  have t : Nat.card (tor K) = m.gcd 315 := by
    let ψ := nsmulAddMonoidHom (α := K) 315;
    have E : tor K ≃ ψ.ker :=
      (Equiv.refl K).subtypeEquiv
        (fun a ↦ by change (315 : K) * a = 0 ↔ 315 • a = 0; rw [nsmul_eq_mul]; norm_num);
    rw [Nat.card_congr E, IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_eq_fintype_card,
      ZMod.card]
  have zcard : Nat.card K = m := by rw [Nat.card_eq_fintype_card, ZMod.card]
  let γ (s : K) : Fin 8 → K := fun i ↦ (basisVec i : K) * s;
  have f (s : K) : (model K (s, ⟨0, mul_zero _⟩)).val = γ s := modelZero s
  have inj : Function.Injective γ := by
    intro s s' h;
    have eq : (model K) (s, ⟨0, mul_zero _⟩) = (model K) (s', ⟨0, mul_zero _⟩) :=
      Subtype.ext (by simpa only [f] using h);
    exact congrArg Prod.fst ((model K).injective eq)
  have iffL (v : Fin 8 → K) : L v ↔ ∃ s : K, γ s = v := by
    constructor;
    · rintro ⟨z, H, rfl⟩; obtain ⟨s, rfl⟩ := (intSol _).mp H; use (s : K); funext i;
      dsimp [γ]; push_cast; rfl
    rintro ⟨s, rfl⟩; obtain ⟨s, rfl⟩ := ZMod.intCast_surjective s;
    use (fun i ↦ basisVec i * s);
    exact ⟨(intSol _).mpr ⟨s, rfl⟩, by funext i; dsimp [γ]; push_cast; rfl⟩
  let el : K ≃ { v : Fin 8 → K // L v } :=
    Equiv.ofBijective (fun s ↦ ⟨γ s, (iffL _).mpr ⟨s, rfl⟩⟩)
      ⟨fun _ _ H ↦ inj (congrArg Subtype.val H), by
        rintro ⟨v, h⟩;
        obtain ⟨s, rfl⟩ := (iffL _).mp h; exact ⟨s, rfl⟩⟩
  have C : Nat.card (sol K) = m * m.gcd 315 := by
    rw [← Nat.card_congr (model K), Nat.card_prod, zcard, t]
  refine ⟨C, (Nat.card_congr el).symm.trans zcard, ?_⟩; constructor
  · intro H;
    have S : Function.Surjective (fun s : K ↦ (model K (s, ⟨0, mul_zero _⟩))) := by
      intro v;
      obtain ⟨s, E⟩ := (iffL _).mp (H v); use s; exact Subtype.ext ((f s).trans E)
    have q := Nat.card_le_card_of_surjective _ S; rw [C, zcard] at q; change m.gcd 315 = 1;
    have J := Nat.gcd_pos_of_pos_left 315 M; nlinarith
  · intro H v; have S : Nat.card (tor K) = 1 := t.trans H;
    obtain ⟨sub, _⟩ := Nat.card_eq_one_iff_unique.mp S;
    obtain ⟨⟨s, z⟩, rfl⟩ := (model K).surjective v;
    have Z : z = ⟨0, mul_zero _⟩ := sub.elim ..; rw [Z]; exact (iffL _).mpr ⟨s, (f s).symm⟩

end CattleCongruences
open Matrix CattleCongruences

/-- **Smith invariants of the seven cattle congruences.**

Take the seven linear cattle equations in eight integers, clearing each denominator by
its least positive multiple. The coordinates are the white, black, dappled and brown
bulls followed by the cows in the same order. The nonzero Smith invariants are six ones
and 315. The integer solutions are precisely the multiples of the primitive herd vector.
For any modulus $m\ge1$, the congruences have $m\gcd(m,315)$ solutions, exactly $m$ of
which lift to integer solutions. Thus every solution lifts precisely when $m$ is coprime
to 315. No square or triangular-number constraint is imposed.

Source: H. W. Lenstra, Jr., [Solving the Pell equation](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/2008a/art.pdf#page=5),
MSRI Publications 44 (2008), §2, p. 5, gives the equations and the positive integer
parametrization. The Smith invariants and the modular lifting count are derived here. -/
public theorem smith_invariants_of_the_seven_cattle_congruences (m : ℕ) (M : 0 < m) :
    let A : Matrix (Fin 7) (Fin 8) ℤ :=
      Matrix.of
        ![![6, -5, 0, -6, 0, 0, 0, 0], ![0, 20, -9, -20, 0, 0, 0, 0],
          ![-13, 0, 42, -42, 0, 0, 0, 0], ![0, -7, 0, 0, 12, -7, 0, 0],
          ![0, 0, -9, 0, 0, 20, -9, 0], ![0, 0, 0, -11, 0, 0, 30, -11],
          ![-13, 0, 0, 0, -13, 0, 0, 42]]
    let g : Fin 8 → ℤ :=
      ![10366482, 7460514, 7358060, 4149387, 7206360, 4893246, 3515820, 5439213]
    let S := { v : Fin 8 → ZMod m // (A.map (Int.castRingHom (ZMod m))).mulVec v = 0 }
    let L (v : Fin 8 → ZMod m) := ∃ z : Fin 8 → ℤ, A.mulVec z = 0 ∧ v = fun i ↦ (z i : ZMod m)
    (∃ U U' : Matrix (Fin 7) (Fin 7) ℤ,
        ∃ V V' : Matrix (Fin 8) (Fin 8) ℤ,
          U' * U = 1 ∧
            U * U' = 1 ∧
              V' * V = 1 ∧
                V * V' = 1 ∧
                  U * A * V = fun i j ↦
                    if j = i.castSucc then (if i = 6 then 315 else 1) else 0) ∧
      (∀ z : Fin 8 → ℤ, A.mulVec z = 0 ↔ ∃ s : ℤ, z = fun i ↦ g i * s) ∧
        Nat.card S = m * m.gcd 315 ∧
          Nat.card { v : Fin 8 → ZMod m // L v } = m ∧ ((∀ v : S, L v.val) ↔ m.Coprime 315) :=
  by
  obtain ⟨a, b, c, d, e⟩ := certificates;
  exact ⟨⟨left, leftInv, right, rightInv, b, c, e, d, a⟩, intSol, sizes m M⟩

end MetaMathlibExt

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Tactic

/-! # The finite trace pairing of a cubic field -/

namespace MetaMathlibExt
namespace CubicTrace104
open Module Matrix
variable {K : Type*} [Field K] [Algebra ℚ K]
private abbrev V :=
  Fin 3 → ℚ

private def value (a : K) (v : V) : K :=
  algebraMap ℚ K (v 0) + algebraMap ℚ K (v 1) * a + algebraMap ℚ K (v 2) * a ^ 2

private abbrev iv (q : ℚ) : Prop :=
  ∃ z : ℤ, q = z

private def lattice (v : V) : Prop :=
  ∀ i, iv (v i)

private def form (x y : V) : ℚ :=
  (3 * x 0 + 2 * x 2) * y 0 + (2 * x 1 + 6 * x 2) * y 1 + (2 * x 0 + 6 * x 1 + 2 * x 2) * y 2

private def dual (x : V) : Prop :=
  ∀ y, lattice y → iv (form x y)

private def c (i j k : ℤ) : V :=
  ![(i : ℚ) / 2 + 2 * k / 13, i / 4 + (j : ℚ) / 2 + 9 * k / 13, i / 4 + 10 * (k : ℚ) / 13]

private def t : V :=
  ![0, 1 / 2, 1 / 2]

private lemma linZ {a b : ℚ} (A : iv a) (B : iv b) : iv (a + b) := by
  obtain ⟨x, rfl⟩ := A;
  obtain ⟨y, rfl⟩ := B; exact ⟨x + y, by push_cast; rfl⟩

private lemma negZ {a : ℚ} (A : iv a) : iv (-a) := by
  obtain ⟨x, rfl⟩ := A;
  exact ⟨-x, by push_cast; rfl⟩

private lemma subZ {a b : ℚ} (A : iv a) (B : iv b) : iv (a - b) := by
  rw [sub_eq_add_neg];
  exact linZ A (negZ B)

private lemma mulZ {a b : ℚ} (A : iv a) (B : iv b) : iv (a * b) := by
  obtain ⟨x, rfl⟩ := A;
  obtain ⟨y, rfl⟩ := B; exact ⟨x * y, by push_cast; rfl⟩

private lemma zeroZ : iv 0 :=
  ⟨0, by simp⟩

private lemma lat_add {x y : V} (hx : lattice x) (hy : lattice y) : lattice (x + y) := fun i ↦
  linZ (hx i) (hy i)

private lemma lat_sub {x y : V} (hx : lattice x) (hy : lattice y) : lattice (x - y) := fun i ↦
  subZ (hx i) (hy i)

private lemma symmF (x y : V) : form x y = form y x := by simp only [form]; ring

private lemma addF (x y z : V) : form (x + y) z = form x z + form y z := by
  simp only [form, Pi.add_apply]; ring

private lemma subF (x y z : V) : form (x - y) z = form x z - form y z := by
  simp only [form, Pi.sub_apply]; ring

private lemma coordDual (x : V) :
    dual x ↔
      iv (3 * x 0 + 2 * x 2) ∧ iv (2 * x 1 + 6 * x 2) ∧ iv (2 * x 0 + 6 * x 1 + 2 * x 2) := by
  constructor
  · intro h
    have e (i : Fin 3) : lattice (Pi.single i (1 : ℚ)) := by
      intro j;
      by_cases H : i = j <;> simp [H, eq_comm, iv]
    have u := h _ (e 0); have v := h _ (e 1); have w := h _ (e 2);
    simpa [form, Pi.single_apply] using And.intro u (And.intro v w)
  · rintro ⟨a, b, c'⟩ y Y; exact linZ (linZ (mulZ a (Y 0)) (mulZ b (Y 1))) (mulZ c' (Y 2))

private lemma integralDual {x : V} (h : lattice x) : dual x := by
  obtain ⟨a, A⟩ := h 0;
  obtain ⟨b, B⟩ := h 1; obtain ⟨c', C⟩ := h 2; apply (coordDual _).mpr; rw [A, B, C];
  exact
    ⟨⟨3 * a + 2 * c', by push_cast; rfl⟩, ⟨2 * b + 6 * c', by push_cast; rfl⟩,
      ⟨2 * a + 6 * b + 2 * c', by push_cast; rfl⟩⟩

private lemma cDual (i j k : ℤ) : dual (c i j k) := by
  apply (coordDual _).mpr; dsimp [c];
  exact
    ⟨⟨2 * i + 2 * k, by push_cast; ring⟩, ⟨2 * i + j + 6 * k, by push_cast; ring⟩,
      ⟨3 * i + 3 * j + 6 * k, by push_cast; ring⟩⟩

private lemma decomposes (x : V) (h : dual x) : ∃ i j k : ℤ, lattice (x - c i j k) := by
  obtain ⟨⟨u, U⟩, ⟨v, V'⟩, ⟨w, W⟩⟩ := (coordDual _).mp h
  refine ⟨2 * u + v + w, v, 2 * u + 9 * v + 10 * w, ?_⟩; intro l; fin_cases l
  · refine ⟨-u - 2 * v - 2 * w, ?_⟩; dsimp [c]; push_cast;
    linear_combination (4 / 13 : ℚ) * U - (3 / 26 : ℚ) * V' + (1 / 26 : ℚ) * W
  · refine ⟨-2 * u - 7 * v - 7 * w, ?_⟩; dsimp [c]; push_cast;
    linear_combination (-3 / 26 : ℚ) * U - (1 / 52 : ℚ) * V' + (9 / 52 : ℚ) * W
  · refine ⟨-2 * u - 7 * v - 8 * w, ?_⟩; dsimp [c]; push_cast;
    linear_combination (1 / 26 : ℚ) * U + (9 / 52 : ℚ) * V' - (3 / 52 : ℚ) * W

private lemma pair (i j k u v w : ℤ) :
    iv
      (form (c i j k) (c u v w) - ((i * u : ℤ) : ℚ) / 4 - ((j * v : ℤ) : ℚ) / 2 -
        ((k * w : ℤ) : ℚ) / 13) := by
  refine
    ⟨2 * i * u + i * v + j * u + 4 * (i * w + k * u) + 3 * (j * w + k * v) + 9 * k * w, ?_⟩;
  dsimp [form, c]; push_cast; ring

private lemma cSub (i j k u v w : ℤ) : c i j k - c u v w = c (i - u) (j - v) (k - w) := by
  ext l; fin_cases l <;> dsimp [c] <;> push_cast <;> ring

private lemma cLat (i j k : ℤ) : lattice (c i j k) ↔ 4 ∣ i ∧ 2 ∣ j ∧ 13 ∣ k := by
  constructor
  · intro h; obtain ⟨a, A⟩ := h 0; obtain ⟨b, B⟩ := h 1; obtain ⟨d, D⟩ := h 2
    dsimp [c] at A B D
    have Ea : 26 * a = 13 * i + 4 * k := by
      exact_mod_cast (show 26 * (a : ℚ) = 13 * i + 4 * k by linarith)
    have Eb : 52 * b = 13 * i + 26 * j + 36 * k := by
      exact_mod_cast (show 52 * (b : ℚ) = 13 * i + 26 * j + 36 * k by linarith)
    have Ed : 52 * d = 13 * i + 40 * k := by
      exact_mod_cast (show 52 * (d : ℚ) = 13 * i + 40 * k by linarith)
    omega
  · rintro ⟨⟨u, rfl⟩, ⟨v, rfl⟩, ⟨w, rfl⟩⟩ l; fin_cases l
    · exact ⟨2 * u + 2 * w, by dsimp [c]; push_cast; ring⟩
    · exact ⟨u + v + 9 * w, by dsimp [c]; push_cast; ring⟩
    · exact ⟨u + 10 * w, by dsimp [c]; push_cast; ring⟩

private lemma iso_res (i j k : ℤ) (h : iv (form (c i j k) (c i j k))) :
    2 ∣ i ∧ 2 ∣ j ∧ 13 ∣ k := by
  obtain ⟨d, D⟩ := h; obtain ⟨e, E⟩ := pair i j k i j k; rw [D] at E; push_cast at E
  have Z : 13 * i * i + 26 * j * j + 4 * k * k = 52 * (d - e) := by
    exact_mod_cast (show 13 * (i : ℚ) * i + 26 * j * j + 4 * k * k = 52 * (d - e) by linarith)
  have modZ : (13 * (i : ZMod 52) * i + 26 * j * j + 4 * k * k) = 0 := by
    simpa [show (52 : ZMod 52) = 0 by decide] using congrArg (Int.castRingHom (ZMod 52)) Z
  have check :
    ∀ a b d : ZMod 52,
      13 * a * a + 26 * b * b + 4 * d * d = 0 →
        a.val % 2 = 0 ∧ b.val % 2 = 0 ∧ d.val % 13 = 0 :=
    by decide +kernel
  obtain ⟨A, B, C⟩ := check _ _ _ modZ
  have ai := ZMod.val_intCast (n := 52) i; have bj := ZMod.val_intCast (n := 52) j;
  have ck := ZMod.val_intCast (n := 52) k; omega

private lemma fcong {x u y v : V} (X : lattice (x - u)) (Y : lattice (y - v)) (H : dual y)
    (I : dual u) : iv (form x y - form u v) := by
  have d := H _ X; rw [symmF y, subF] at d;
  have e := I _ Y; rw [symmF u, subF, symmF y, symmF v] at e;
  convert linZ d e using 1; ring

private lemma iso_coset {x : V} (H : dual x) (I : iv (form x x)) :
    lattice x ∨ lattice (x - t) := by
  obtain ⟨i, j, k, h⟩ := decomposes _ H
  have D := fcong h h H (cDual i j k); have E := subZ I D
  have hc : iv (form (c i j k) (c i j k)) := by convert E using 1; ring
  obtain ⟨A, B, C⟩ := iso_res _ _ _ hc
  by_cases Q : 4 ∣ i
  · left; convert lat_add h ((cLat i j k).mpr ⟨Q, B, C⟩) using 1; abel
  · right
    have T : lattice (c 2 0 0 - t) := by
      intro l
      fin_cases l
      · exact ⟨1, by norm_num [c, t]⟩
      · exact ⟨0, by norm_num [c, t]⟩
      · exact ⟨0, by norm_num [c, t]⟩
    have L : lattice (c i j k - c 2 0 0) := by
      rw [cSub, cLat];
      exact ⟨by omega, by simpa using B, by simpa using C⟩
    convert lat_add (lat_add h L) T using 1; abel

private lemma tDual : dual t := by
  apply (coordDual _).mpr;
  exact ⟨⟨1, by norm_num [t]⟩, ⟨4, by norm_num [t]⟩, ⟨4, by norm_num [t]⟩⟩

private lemma selfT : iv (form t t) := by refine ⟨4, ?_⟩; norm_num [t, form]

private lemma outsideT : ¬lattice t := by
  intro h; obtain ⟨a, A⟩ := h 1; change 1 / 2 = (a : ℚ) at A
  have B : (1 : ℤ) = 2 * a := by exact_mod_cast (show (1 : ℚ) = 2 * a by linarith)
  omega

private lemma twiceT : lattice (t + t) := by
  intro i
  fin_cases i
  · exact ⟨0, by norm_num [t]⟩
  · exact ⟨1, by norm_num [t]⟩
  · exact ⟨1, by norm_num [t]⟩

private def large : AddSubgroup V
    where
  carrier := {x | lattice x ∨ lattice (x - t)}
  zero_mem' := Or.inl fun _ ↦ zeroZ
  add_mem' := by
    rintro x y (h | h) (j | j)
    · exact Or.inl (lat_add h j)
    · right; convert lat_add h j using 1; abel
    · right; convert lat_add h j using 1; abel
    · left; convert lat_add (lat_add h j) twiceT using 1; abel
  neg_mem' := by
    rintro x (h | h)
    · exact Or.inl fun i ↦ negZ (h i)
    · right; have g : lattice (-(x - t)) := fun i ↦ negZ (h i);
      convert lat_sub g twiceT using 1; abel

private lemma largePair {x y : V} (X : x ∈ large) (Y : y ∈ large) : iv (form x y) := by
  have sd {v : V} (hv : v ∈ large) : dual v := by
    rcases hv with hv | hv
    · exact integralDual hv
    · intro z Z; have D : iv (form (v - t) z) := integralDual hv _ Z; rw [subF] at D;
      convert linZ D (tDual _ Z) using 1; ring
  rcases X with X | X
  · rw [symmF]; exact sd Y _ X
  · rcases Y with Y | Y
    · exact sd (show x ∈ large from Or.inr X) _ Y
    · have C := fcong X Y (sd (show y ∈ large from Or.inr Y)) tDual;
      convert linZ C selfT using 1; ring

private lemma classifies (S : AddSubgroup V) (H : ∀ x, lattice x → x ∈ S)
    (I : ∀ x ∈ S, ∀ y ∈ S, iv (form x y)) (P : ∃ x ∈ S, ¬lattice x) : S = large := by
  have inc : S ≤ large := by
    intro x hx;
    exact iso_coset (fun y hy ↦ I _ hx _ (H _ hy)) (I _ hx _ hx)
  obtain ⟨x, X, N⟩ := P;
  have T := (show lattice x ∨ lattice (x - t) from inc X).resolve_left N
  have mem : t ∈ S := by convert S.sub_mem X (H _ T) using 1; abel
  apply le_antisymm inc; intro y h; rcases h with h | h
  · exact H _ h
  · convert S.add_mem (H _ h) mem using 1; abel

private def times (x y : V) : V :=
  ![x 0 * y 0 + 2 * (x 1 * y 2 + x 2 * y 1),
    x 0 * y 1 + x 1 * y 0 + x 1 * y 2 + x 2 * y 1 + 2 * x 2 * y 2,
    x 0 * y 2 + x 1 * y 1 + x 2 * y 0 + x 2 * y 2]

private lemma value_mul (a : K) (E : a ^ 3 = a + 2) (x y : V) :
    value a (times x y) = value a x * value a y := by
  dsimp [value, times]; push_cast
  linear_combination (norm := (norm_num; ring))
    -(algebraMap ℚ K (x 1) * algebraMap ℚ K (y 2) +
            algebraMap ℚ K (x 2) * algebraMap ℚ K (y 1) +
          a * algebraMap ℚ K (x 2) * algebraMap ℚ K (y 2)) *
      E

private lemma basis_val (a : K) (b : Basis (Fin 3) ℚ K) (B : ∀ i, b i = ![1, a, a ^ 2] i)
    (x : V) : b.equivFun.symm x = value a x := by
  rw [Basis.equivFun_symm_apply, Fin.sum_univ_three, B, B, B]; simp [value, Algebra.smul_def]

private lemma left_trace (a : K) (b : Basis (Fin 3) ℚ K) (B : ∀ i, b i = ![1, a, a ^ 2] i)
    (H : a ^ 3 = a + 2) (x : V) : Algebra.trace ℚ K (value a x) = 3 * x 0 + 2 * x 2 := by
  have rep (y : V) (i : Fin 3) : b.repr (value a y) i = y i := by
    change b.equivFun (value a y) i = _; rw [← basis_val a b B, b.equivFun.apply_symm_apply]
  have col (i : Fin 3) : b i = value a (Pi.single i (1 : ℚ)) := by
    fin_cases i <;> rw [B] <;> simp [value]
  rw [Algebra.trace_eq_matrix_trace b, Matrix.trace, Fin.sum_univ_three];
  simp only [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul];
  rw [col 0, col 1, col 2, ← value_mul a H, ← value_mul a H, ← value_mul a H, rep, rep, rep];
  simp [times]; ring

private lemma trace_form (a : K) (b : Basis (Fin 3) ℚ K) (B : ∀ i, b i = ![1, a, a ^ 2] i)
    (H : a ^ 3 = a + 2) (x y : V) : Algebra.trace ℚ K (value a x * value a y) = form x y := by
  rw [← value_mul a H, left_trace a b B H]; dsimp [times, form]; ring

private lemma not_closed : times t t ∉ large := by
  have half (b : ℤ) (eq : (1 / 2 : ℚ) = b) : False := by
    have A : (1 : ℤ) = 2 * b := by exact_mod_cast (show (1 : ℚ) = 2 * b by linarith)
    omega
  rintro (h | h)
  · obtain ⟨b, B⟩ := h 2; apply half b; convert B using 1; norm_num [times, t]
  · obtain ⟨b, B⟩ := h 1; apply half b; convert B using 1; norm_num [times, t]

private lemma latInt (a : K) (ha : IsIntegral ℤ a) {x : V} (hx : lattice x) :
    IsIntegral ℤ (value a x) := by
  obtain ⟨u, U⟩ := hx 0; obtain ⟨v, V'⟩ := hx 1; obtain ⟨w, W⟩ := hx 2
  dsimp only [value]; rw [U, V', W]; simp only [map_intCast];
  exact
    ((isIntegral_intCast u).add ((isIntegral_intCast v).mul ha)).add
      ((isIntegral_intCast w).mul (ha.pow 2))

private lemma actualO (a : K) (b : Basis (Fin 3) ℚ K) (B : ∀ i, b i = ![1, a, a ^ 2] i)
    (H : a ^ 3 = a + 2) : ∀ x, IsIntegral ℤ (value a x) ↔ lattice x := by
  have : FiniteDimensional ℚ K := Module.Finite.of_basis b
  have ha : IsIntegral ℤ a := by
    refine ⟨Polynomial.X ^ 3 - Polynomial.X - 2, ?_, ?_⟩
    · monicity!
    · simpa [map_ofNat, sub_eq_zero] using (show a ^ 3 - a - 2 = 0 by rw [H]; ring)
  let S : AddSubgroup V :=
    (integralClosure ℤ K).toSubring.toAddSubgroup.comap b.equivFun.symm.toAddMonoidHom
  have mem (x : V) : x ∈ S ↔ IsIntegral ℤ (value a x) := by
    change IsIntegral ℤ (b.equivFun.symm x) ↔ _; rw [basis_val a b B]
  have inc (x : V) (hx : lattice x) : x ∈ S := (mem _).mpr (latInt a ha hx)
  have F (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) : iv (form x y) := by
    rw [← trace_form a b B H];
    obtain ⟨z, Z⟩ :=
      IsIntegrallyClosed.isIntegral_iff.mp
        (Algebra.isIntegral_trace (L := ℚ) (((mem _).mp hx).mul ((mem _).mp hy)));
    exact ⟨z, Z.symm⟩
  intro x; refine ⟨fun h ↦ ?_, latInt a ha⟩; by_contra N;
  have eq := classifies S inc F ⟨x, (mem _).mpr h, N⟩
  have T : t ∈ S := by rw [eq]; right; rw [sub_self]; exact fun _ ↦ zeroZ
  have TT := ((mem _).mp T).mul ((mem _).mp T); rw [← value_mul a H] at TT;
  exact not_closed (eq ▸ (mem _).mpr TT)

end CubicTrace104
open CubicTrace104 Module

/-- **The finite trace pairing of the cubic field of discriminant minus 104.**

For a root of $X^3-X-2$, the power basis is integral. Modulo the integer ring, the trace dual
has generators $(2+a+a^2)/4$, $a/2$ and $(2+9a+10a^2)/13$. Their orders are 4, 2 and 13;
the trace pairing modulo the integers is diagonal with entries $1/4$, $1/2$ and $1/13$.

Source: Keith Conrad, [The Different Ideal](https://kconrad.math.uconn.edu/blurbs/gradnumthy/different.pdf#page=11),
Examples 4.11, 4.14 and 4.25, gives the cubic and its integral basis. The quotient pairing
and its generators follow from the trace matrix in the power basis. -/
public theorem cubic_minus104_trace_discriminant_pairing {K : Type*} [Field K] [Algebra ℚ K]
    (a : K) (h : a ^ 3 = a + 2) (b : Basis (Fin 3) ℚ K) (hb : ∀ i, b i = ![1, a, a ^ 2] i) :
    let coeff := fun q : ℚ ↦ ∃ z : ℤ, q = z
    let v := fun x : Fin 3 → ℚ ↦ b.equivFun.symm x
    let dual := fun x : Fin 3 → ℚ ↦
      ∀ y, IsIntegral ℤ (v y) → coeff (Algebra.trace ℚ K (v x * v y))
    let g := fun i j k : ℤ ↦
      (![(i : ℚ) / 2 + 2 * k / 13, i / 4 + (j : ℚ) / 2 + 9 * k / 13,
          i / 4 + 10 * (k : ℚ) / 13] :
        Fin 3 → ℚ)
    (∀ x, IsIntegral ℤ (v x) ↔ ∀ l, coeff (x l)) ∧
      (∀ i j k, dual (g i j k)) ∧
        (∀ x, dual x → ∃ i j k : ℤ, IsIntegral ℤ (v (x - g i j k))) ∧
          (∀ i j k u w z,
              IsIntegral ℤ (v (g i j k - g u w z)) ↔ 4 ∣ i - u ∧ 2 ∣ j - w ∧ 13 ∣ k - z) ∧
            ∀ i j k u w z,
              coeff
                (Algebra.trace ℚ K (v (g i j k) * v (g u w z)) - ((i * u : ℤ) : ℚ) / 4 -
                    ((j * w : ℤ) : ℚ) / 2 -
                  ((k * z : ℤ) : ℚ) / 13) := by
  intro coeff v D g
  have O (x : V) : IsIntegral ℤ (v x) ↔ lattice x := by
    rw [show v x = value a x from basis_val a b hb x]; exact actualO a b hb h x
  have pairEq (x y : V) : Algebra.trace ℚ K (v x * v y) = form x y := by
    dsimp only [v];
    rw [basis_val a b hb, basis_val a b hb, trace_form a b hb h]
  have DE (x : V) : D x ↔ dual x := by simp only [D, O, pairEq]; rfl
  refine ⟨O, fun i j k ↦ (DE _).mpr (cDual i j k), ?_, ?_, ?_⟩
  · intro x hx; obtain ⟨i, j, k, H⟩ := decomposes x ((DE x).mp hx);
    exact ⟨i, j, k, (O _).mpr H⟩
  · intro i j k u w z; rw [O]; change lattice (c i j k - c u w z) ↔ _; rw [cSub, cLat]
  · intro i j k u w z; rw [pairEq]; exact pair i j k u w z

/-- **The unique larger integral trace lattice in the cubic of discriminant minus 104.**

There is just one additive group strictly containing the integers on which the trace pairing
is integral. It consists of the integers and their translates by $t=(a+a^2)/2$.
It is not an order: $t^2$ lies outside it.

Source: Keith Conrad, [The Different Ideal](https://kconrad.math.uconn.edu/blurbs/gradnumthy/different.pdf#page=18),
Example 4.25, computes the trace on the integers. The classification of integral lattices
uses the unique nonzero isotropic class in the finite trace pairing. -/
public theorem cubic_minus104_unique_trace_overlattice {K : Type*} [Field K] [Algebra ℚ K]
    (a : K) (h : a ^ 3 = a + 2) (b : Basis (Fin 3) ℚ K) (hb : ∀ i, b i = ![1, a, a ^ 2] i) :
    let u : K := (a + a ^ 2) / 2
    ∃ S : AddSubgroup K,
      (∀ x, x ∈ S ↔ IsIntegral ℤ x ∨ IsIntegral ℤ (x - u)) ∧
        u ∈ S ∧
          ¬IsIntegral ℤ u ∧
            u * u ∉ S ∧
              (∀ x ∈ S, ∀ y ∈ S, ∃ z : ℤ, Algebra.trace ℚ K (x * y) = z) ∧
                ∀ T : AddSubgroup K,
                  (∀ x, IsIntegral ℤ x → x ∈ T) →
                    (∃ x ∈ T, ¬IsIntegral ℤ x) →
                      (∀ x ∈ T, ∀ y ∈ T, ∃ z : ℤ, Algebra.trace ℚ K (x * y) = z) → T = S := by
  intro u; let e := b.equivFun.symm
  have O (x : V) : IsIntegral ℤ (e x) ↔ lattice x := by
    rw [show e x = value a x from basis_val a b hb x]; exact actualO a b hb h x
  have P (x y : V) : Algebra.trace ℚ K (e x * e y) = form x y := by
    dsimp only [e];
    rw [basis_val a b hb, basis_val a b hb, trace_form a b hb h]
  have U : e t = u := by
    dsimp only [e]; rw [basis_val a b hb]; dsimp [value, t, u];
    simp only [map_div₀, map_one, map_ofNat, map_zero, zero_add]; ring
  let S := large.map e.toAddMonoidHom
  have eq (x : V) : e x ∈ S ↔ x ∈ large := by
    change (∃ y ∈ large, e y = e x) ↔ _;
    simp only [e.injective.eq_iff, exists_eq_right]
  have T : t ∈ large := by right; rw [sub_self]; exact fun _ ↦ zeroZ
  refine ⟨S, ?_, U ▸ (eq _).mpr T, ?_, ?_, ?_, ?_⟩
  · intro x; obtain ⟨y, rfl⟩ := e.surjective x; rw [eq, ← U, ← map_sub, O, O]; rfl
  · rw [← U, O]; exact outsideT
  · rw [← U]
    have M : e t * e t = e (times t t) := by simp only [e, basis_val a b hb, value_mul a h]
    rw [M, eq]; exact not_closed
  · intro x X y Y; obtain ⟨v, rfl⟩ := e.surjective x; obtain ⟨w, rfl⟩ := e.surjective y;
    rw [P]; exact largePair ((eq _).mp X) ((eq _).mp Y)
  · intro L H D F; let M := L.comap e.toAddMonoidHom
    obtain ⟨x, hx, nx⟩ := D; obtain ⟨z, rfl⟩ := e.surjective x
    have C : M = large :=
      classifies M (fun y hy ↦ H _ ((O _).mpr hy)) (fun v hv w hw ↦ P v w ▸ F _ hv _ hw)
        ⟨z, hx, fun hz ↦ nx ((O _).mpr hz)⟩
    ext x; obtain ⟨y, rfl⟩ := e.surjective x; rw [eq, ← C]; rfl

end MetaMathlibExt

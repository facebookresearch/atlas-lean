/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# An antipodal Gaussian sextic with no real descent datum
-/

open Complex
open scoped ComplexConjugate
namespace HyperellipticCurve
private instance antipodalPrime101 : Fact (Nat.Prime 101) :=
  ⟨by decide⟩

private abbrev k :=
  ZMod 101

private def num : Fin 6 → GaussianInt :=
  ![1, -1, ⟨2, 1⟩, -1, ⟨1, 3⟩, -1]

private def den : Fin 6 → GaussianInt :=
  ![1, 1, 1, ⟨2, -1⟩, 1, ⟨1, -3⟩]

private def red : GaussianInt →+* k :=
  Zsqrtd.lift ⟨10, by decide⟩

private def residues : Fin 6 → k :=
  ![1, 100, 12, 38, 31, 7]

private def br {R : Type*} [CommRing R] (n d : Fin 6 → R) (i j : Fin 6) :=
  n i * d j - n j * d i

private def topR {R : Type*} [CommRing R] (n d : Fin 6 → R) (a b c x : Fin 6) :=
  br n d x a * br n d c b

private def botR {R : Type*} [CommRing R] (n d : Fin 6 → R) (a b c x : Fin 6) :=
  br n d x b * br n d c a

private abbrev N :=
  red ∘ num

private abbrev D :=
  red ∘ den

private lemma reduced : ∀ i, D i ≠ 0 ∧ N i = residues i * D i := by decide +kernel

private lemma separated : ∀ i j : Fin 6, i ≠ j → br N D i j ≠ 0 := by decide +kernel

private lemma ratioValues :
    ∀ j : Fin 3,
      topR N D 0 1 2 ⟨j.val + 3, by omega⟩ =
        (![96, 43, 95] : Fin 3 → k) j * botR N D 0 1 2 ⟨j.val + 3, by omega⟩ :=
  by decide +kernel

private abbrev colored (a b c x : Fin 6) (t : k) : Prop :=
  botR N D a b c x ≠ 0 ∧ topR N D a b c x = t * botR N D a b c x

private lemma onlyTriple :
    ∀ a b c : Fin 6,
      a ≠ b →
        b ≠ c →
          a ≠ c →
            (∃ x, colored a b c x 96) →
              (∃ x, colored a b c x 43) →
                (∃ x, colored a b c x 95) → a = 0 ∧ b = 1 ∧ c = 2 :=
  by decide +kernel

private lemma remaining :
    ∀ x : Fin 6,
      (colored 0 1 2 x 96 → x = 3) ∧
        (colored 0 1 2 x 43 → x = 4) ∧ (colored 0 1 2 x 95 → x = 5) :=
  by decide +kernel

private lemma rigid (σ : Equiv.Perm (Fin 6))
    (cross :
      ∀ x,
        topR N D 0 1 2 x * botR N D (σ 0) (σ 1) (σ 2) (σ x) =
          botR N D 0 1 2 x * topR N D (σ 0) (σ 1) (σ 2) (σ x)) :
    σ = 1 := by
  let t : Fin 3 → k := ![96, 43, 95]; let i (j : Fin 3) : Fin 6 := ⟨j.val + 3, by omega⟩
  have colors (j : Fin 3) : colored (σ 0) (σ 1) (σ 2) (σ (i j)) (t j) := by
    have n : i j ≠ 1 := fun h => by
      have e := congrArg Fin.val h
      change j.val + 3 = 1 at e; omega
    have q : botR N D 0 1 2 (i j) ≠ 0 :=
      mul_ne_zero (separated _ _ n) (separated _ _ (by decide))
    have z := cross (i j); rw [ratioValues j] at z
    refine
      ⟨mul_ne_zero (separated _ _ (σ.injective.ne n))
          (separated _ _ (σ.injective.ne (by decide))),
        ?_⟩
    apply mul_left_cancel₀ q; linear_combination -z
  obtain ⟨h0, h1, h2⟩ :=
    onlyTriple _ _ _ (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide)) ⟨_, colors 0⟩ ⟨_, colors 1⟩ ⟨_, colors 2⟩
  have h3 := colors 0; have h4 := colors 1; have h5 := colors 2
  rw [h0, h1, h2] at h3 h4 h5; have a : σ 3 = 3 := (remaining _).1 h3
  have b : σ 4 = 4 := (remaining _).2.1 h4; have c : σ 5 = 5 := (remaining _).2.2 h5
  apply Equiv.ext; intro j; change σ j = j; fin_cases j <;> assumption

private lemma mapCross {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n d : Fin 6 → R) (a b c x : Fin 6) :
    f (topR n d a b c x) = topR (f ∘ n) (f ∘ d) a b c x ∧
      f (botR n d a b c x) = botR (f ∘ n) (f ∘ d) a b c x :=
  by simp [topR, botR, br]

private lemma projective {K : Type*} [Field K] (n d : Fin 6 → K) (a b c t : K)
    (nz : a * t - b * c ≠ 0) (σ : Equiv.Perm (Fin 6)) (lamb : Fin 6 → K)
    (h : ∀ j, a * n j + b * d j = lamb j * n (σ j) ∧ c * n j + t * d j = lamb j * d (σ j))
    (j : Fin 6) :
    topR n d 0 1 2 j * botR n d (σ 0) (σ 1) (σ 2) (σ j) =
      botR n d 0 1 2 j * topR n d (σ 0) (σ 1) (σ 2) (σ j) := by
  have det (u v : Fin 6) :
    (a * t - b * c) * br n d u v = (lamb u * lamb v) * br n d (σ u) (σ v) := by
    dsimp [br]
    calc
      _ =
          (a * n u + b * d u) * (c * n v + t * d v) -
            (a * n v + b * d v) * (c * n u + t * d u) :=
        by ring
      _ = _ := by rw [(h u).1, (h v).2, (h v).1, (h u).2]; ring
  apply mul_left_cancel₀ (pow_ne_zero 2 nz); dsimp [topR, botR]; rw [sq]
  calc
    _ =
        ((a * t - b * c) * br n d j 0) * ((a * t - b * c) * br n d 2 1) *
          (br n d (σ j) (σ 1) * br n d (σ 2) (σ 0)) :=
      by ring
    _ =
        ((a * t - b * c) * br n d j 1) * ((a * t - b * c) * br n d 2 0) *
          (br n d (σ j) (σ 0) * br n d (σ 2) (σ 1)) :=
      by simp only [det]; ring
    _ = _ := by ring

private abbrev Cn :=
  GaussianInt.toComplex ∘ num

private abbrev Cd :=
  GaussianInt.toComplex ∘ den

private lemma stab (a b c t : ℂ) (nz : a * t - b * c ≠ 0) (σ : Equiv.Perm (Fin 6))
    (lam : Fin 6 → ℂ)
    (h :
      ∀ j,
        a * Cn j + b * Cd j = lam j * Cn (σ j) ∧ c * Cn j + t * Cd j = lam j * Cd (σ j)) :
    σ = 1 ∧ b = 0 ∧ c = 0 ∧ a = t := by
  have cross (j : Fin 6) :
    topR num den 0 1 2 j * botR num den (σ 0) (σ 1) (σ 2) (σ j) =
      botR num den 0 1 2 j * topR num den (σ 0) (σ 1) (σ 2) (σ j) := by
    apply GaussianInt.toComplex_injective
    simp only [map_mul, (mapCross ..).1, (mapCross ..).2]
    exact projective Cn Cd a b c t nz σ lam h j
  have sig :=
    rigid σ
      (fun j => by
        simpa only [map_mul, (mapCross ..).1, (mapCross ..).2] using
          congrArg red (cross j))
  subst σ; refine ⟨rfl, ?_⟩
  have fix (j : Fin 6) : c * Cn j ^ 2 + (t - a) * Cn j * Cd j - b * Cd j ^ 2 = 0 := by
    have z := h j
    change a * Cn j + b * Cd j = lam j * Cn j ∧ c * Cn j + t * Cd j = lam j * Cd j at z
    linear_combination Cn j * z.2 - Cd j * z.1
  have f0 := fix 0; have f1 := fix 1; have f2 := fix 2
  simp only [Cn, Cd, Function.comp_apply, num, den, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_one, map_neg] at f0 f1
  have cn : Cn 2 = 2 + I := by simp [Cn, num, GaussianInt.toComplex_def']
  have cd : Cd 2 = 1 := by simp [Cd, den]
  rw [cn, cd] at f2
  have e : a = t := by linear_combination (f1 - f0) / 2
  have d : b = c := by linear_combination -(f0 + f1) / 2
  rw [e, sub_self, zero_mul, zero_mul, add_zero, d] at f2
  have nc : (2 + I) ^ 2 - 1 ≠ 0 := by
    intro z; have zz := congrArg Complex.im z
    norm_num [pow_two, Complex.mul_im] at zz
  have cz : c = 0 :=
    (mul_eq_zero.mp
          (show c * ((2 + I) ^ 2 - 1) = 0 by linear_combination f2)).resolve_right
      nc
  exact ⟨d.trans cz, cz, e⟩

private abbrev factor (a x z : ℂ) :=
  (x - a * z) * (conj a * x + z)

private abbrev sext (x z : ℂ) :=
  factor 1 x z * factor (2 + I) x z * factor (1 + 3 * I) x z

private abbrev P :=
  ℂ × ℂ × ℂ

private abbrev onC (p : P) :=
  (p.1 ≠ 0 ∨ p.2.1 ≠ 0) ∧ p.2.2 ^ 2 = sext p.1 p.2.1

private def scale (r : ℂ) (p : P) : P :=
  (r * p.1, r * p.2.1, r ^ 3 * p.2.2)

private abbrev same (p q : P) :=
  ∃ r : ℂ, r ≠ 0 ∧ q = scale r p

private def jj (p : P) : P :=
  (-conj p.2.1, conj p.1, I * conj p.2.2)

private def dd (p : P) : P :=
  (p.1, p.2.1, -p.2.2)

private lemma flip (a x z : ℂ) : factor a (-conj z) (conj x) = -conj (factor a x z) := by
  dsimp [factor]; simp only [map_mul, map_sub, map_add, Complex.conj_conj]; ring

private lemma transform (x z : ℂ) : sext (-conj z) (conj x) = -conj (sext x z) := by
  simp only [sext, flip, map_mul]; ring

private lemma jGood {p : P} (hp : onC p) : onC (jj p) := by
  refine
    ⟨hp.1.elim (fun n => Or.inr (by simpa [jj] using n))
        (fun n => Or.inl (by simpa [jj] using n)),
      ?_⟩
  change (I * conj p.2.2) ^ 2 = sext (-conj p.2.1) (conj p.1)
  rw [transform, mul_pow, I_sq, ← map_pow, hp.2, neg_one_mul]

private lemma dGood {p : P} (hp : onC p) : onC (dd p) :=
  ⟨hp.1, by change (-p.2.2) ^ 2 = sext p.1 p.2.1; rw [even_two.neg_pow, hp.2]⟩

private lemma scaleJ {p q : P} (h : same p q) : same (jj p) (jj q) := by
  obtain ⟨r, ne, rfl⟩ := h; refine ⟨conj r, by simpa using ne, ?_⟩
  simp [jj, scale, mul_left_comm]

private lemma scaleD {p q : P} (h : same p q) : same (dd p) (dd q) := by
  obtain ⟨r, ne, rfl⟩ := h; exact ⟨r, ne, by simp [dd, scale]⟩

private lemma jSquare (p : P) : same (dd p) (jj (jj p)) := by
  refine ⟨-1, by norm_num, ?_⟩; simp [scale, dd, jj, Complex.conj_I, ← mul_assoc]; ring

private lemma jDeck (p : P) : jj (dd p) = dd (jj p) := by simp [jj, dd]

private lemma dSquare (p : P) : dd (dd p) = p := by simp [dd]

private lemma distinguish : ∃ p : P, onC p ∧ ¬same p (dd p) := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (sext 0 1) (by decide : 0 < 2)
  have ne : sext 0 1 ≠ 0 := by
    intro eq; have r := congrArg Complex.re eq
    norm_num [sext, factor, Complex.mul_re, Complex.mul_im] at r
  refine ⟨(0, 1, y), ⟨Or.inr one_ne_zero, hy⟩, ?_⟩; rintro ⟨r, _, eq⟩
  have rz := congrArg (fun t : P => t.2.1) eq; change 1 = r * 1 at rz; rw [mul_one] at rz
  subst r; have yy := congrArg (fun t : P => t.2.2) eq; change -y = 1 ^ 3 * y at yy
  norm_num at yy; apply ne; rw [← hy]
  rw [show y = 0 by linear_combination -yy / 2, zero_pow (by decide : 2 ≠ 0)]

private lemma branches (x z : ℂ) : sext x z = 0 ↔ ∃ j : Fin 6, x * Cd j = z * Cn j := by
  have coords :
    ∀ j,
      Cn j = (![1, -1, 2 + I, -1, 1 + 3 * I, -1] : Fin 6 → ℂ) j ∧
        Cd j = (![1, 1, 1, 2 - I, 1, 1 - 3 * I] : Fin 6 → ℂ) j := by
    intro j
    fin_cases j <;>
      norm_num [Cn, Cd, num, den, GaussianInt.toComplex_def', sub_eq_add_neg]
  have eq : sext x z = ∏ j : Fin 6, (x * Cd j - z * Cn j) := by
    simp only [sext, factor, Fin.prod_univ_succ, (coords _).1, (coords _).2,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one, map_add,
      map_mul, map_one, map_ofNat, Complex.conj_I]
    ring
  rw [eq, Finset.prod_eq_zero_iff]; simp [sub_eq_zero]

private lemma splitCoords (i j : Fin 6) (ne : i ≠ j) : br Cn Cd i j ≠ 0 := by
  intro h
  have z : br num den i j = 0 := GaussianInt.toComplex_injective (by simpa [br] using h)
  exact separated i j ne (by simpa [br, N, D] using congrArg red z)

private lemma operation {X : Type} (π : P → X) (onto : ∀ x, ∃ p, onC p ∧ π p = x)
    (test : ∀ p q, onC p → onC q → (π p = π q ↔ same p q)) (f : P → P)
    (good : ∀ p, onC p → onC (f p)) (desc : ∀ p q, same p q → same (f p) (f q)) :
    ∃ F : X → X, ∀ p, onC p → F (π p) = π (f p) := by
  classical choose r hr er using onto; refine ⟨fun x => π (f (r x)), ?_⟩; intro p hp
  exact
    (test _ _ (good _ (hr _)) (good _ hp)).mpr (desc _ _ ((test _ _ (hr _) hp).mp (er _)))

private lemma obstruction {X : Type} (π : P → X) (onto : ∀ x, ∃ p, onC p ∧ π p = x)
    (test : ∀ p q, onC p → onC q → (π p = π q ↔ same p q)) :
    ∃ J D : Equiv.Perm X,
      (∀ p, onC p → J (π p) = π (jj p) ∧ D (π p) = π (dd p)) ∧
        J ^ 2 = D ∧
          D ≠ 1 ∧
            ∀ H : Subgroup (Equiv.Perm X),
              (∀ g ∈ H,
                  ∃ a b c d : ℂ,
                    a * d - b * c ≠ 0 ∧
                      ∃ σ : Equiv.Perm (Fin 6),
                        ∃ lam : Fin 6 → ℂ,
                          (∀ j,
                              a * Cn j + b * Cd j = lam j * Cn (σ j) ∧
                                c * Cn j + d * Cd j = lam j * Cd (σ j)) ∧
                            (b = 0 ∧ c = 0 ∧ a = d → g = 1 ∨ g = D)) →
                ¬∃ S : Equiv.Perm X, S * J⁻¹ ∈ H ∧ S ^ 2 = 1 := by
  obtain ⟨j, hj⟩ := operation π onto test jj (fun _ => jGood) (fun _ _ => scaleJ)
  obtain ⟨d, hd⟩ := operation π onto test dd (fun _ => dGood) (fun _ _ => scaleD)
  have sq (x : X) : j (j x) = d x := by
    obtain ⟨p, h, rfl⟩ := onto x
    rw [hj _ h, hj _ (jGood h), hd _ h]
    exact ((test _ _ (dGood h) (jGood (jGood h))).mpr (jSquare p)).symm
  have ds (x : X) : d (d x) = x := by
    obtain ⟨p, h, rfl⟩ := onto x
    rw [hd _ h, hd _ (dGood h), dSquare]
  have fourth (x : X) : j (j (j (j x))) = x := by rw [sq, sq, ds]
  let J : Equiv.Perm X :=
    { toFun := j, invFun := fun x => j (j (j x)), left_inv := fourth,
      right_inv := fourth }
  let D : Equiv.Perm X := { toFun := d, invFun := d, left_inv := ds, right_inv := ds }
  have pow : J ^ 2 = D := Equiv.ext sq
  have notid : D ≠ 1 := by
    obtain ⟨p, h, ne⟩ := distinguish; intro eq; apply ne
    apply (test _ _ h (dGood h)).mp; rw [← hd _ h]
    exact (congrArg (fun g : Equiv.Perm X => g (π p)) eq).symm
  refine ⟨J, D, fun p hp => ⟨hj _ hp, hd _ hp⟩, pow, notid, ?_⟩; intro H inputs
  rintro ⟨S, hs, inv⟩; obtain ⟨a, b, c, t, n, σ, l, eq, ker⟩ := inputs _ hs
  rcases ker (stab _ _ _ _ n _ _ eq).2 with id | dk
  · apply notid
    have eq : S = J := by simpa using congrArg (fun f : Equiv.Perm X => f * J) id
    rwa [← pow, ← eq]
  · have eq : S = D * J := by
      simpa [mul_assoc] using congrArg (fun f : Equiv.Perm X => f * J) dk
    have d2 : D ^ 2 = 1 := Equiv.ext ds; apply notid; rw [eq, ← pow] at inv
    rw [← pow] at d2 ⊢; rw [← pow_succ, ← pow_mul] at inv; change J ^ 6 = 1 at inv
    change J ^ 4 = 1 at d2
    calc
      J ^ 2 = J ^ 4 * J ^ 2 := by rw [d2, one_mul]
      _ = J ^ 6 := (pow_add ..).symm
      _ = 1 := inv

/-- **A Gaussian sextic with real field of moduli but no real model.** Take the product
of $(X-aZ)(\bar aX+Z)$ for $a=1,2+i,1+3i$. Its six distinct branch points have no
nonidentity projective symmetry. Reduction at $i=10$ modulo $101$ gives the ordered
points $1,100,12,38,31,7$. Their last three cross-ratios relative to the first triple
are $96,43,95$. Checking these three values determines the triple and the remaining
points; no assumption about the branch stabilizer is needed.

Use the smooth projective double cover in weighted coordinates $(X,Z,Y)$, with weights
one, one and three. Conjugating the coefficients gives an isomorphic curve: the
semilinear lift sends a point to $(-\bar Z,\bar X,i\bar Y)$. Its square is the
nontrivial hyperelliptic involution. For the geometric conclusion take as inputs that
a complex automorphism descends to a projective transformation preserving the branch
points, and that the kernel on the projective line consists of the identity and the
deck involution. A real model would supply an involution differing from this semilinear lift by a
complex automorphism. Neither possible lift squares to the identity, so no such descent datum
exists.

Source: Bjorn Poonen, [*Rational Points on Varieties*](https://math.mit.edu/~poonen/papers/Qpoints.pdf),
Exercise 4.1(a–c), p. 112. The branch parameters and finite stabilizer certificate
provide an explicit example for part (c). -/
public theorem antipodal_sextic_with_real_moduli_and_no_real_model :
    let n : Fin 6 → GaussianInt := ![1, -1, ⟨2, 1⟩, -1, ⟨1, 3⟩, -1]
    let d : Fin 6 → GaussianInt := ![1, 1, 1, ⟨2, -1⟩, 1, ⟨1, -3⟩]
    let reduce : GaussianInt →+* ZMod 101 := Zsqrtd.lift ⟨10, by decide⟩
    let u := GaussianInt.toComplex ∘ n
    let v := GaussianInt.toComplex ∘ d
    let h (a x z : ℂ) := (x - a * z) * (conj a * x + z)
    let f (x z : ℂ) := h 1 x z * h (2 + I) x z * h (1 + 3 * I) x z
    let T := ℂ × ℂ × ℂ
    let good (p : T) := (p.1 ≠ 0 ∨ p.2.1 ≠ 0) ∧ p.2.2 ^ 2 = f p.1 p.2.1
    let same (p q : T) := ∃ r : ℂ, r ≠ 0 ∧ q = (r * p.1, r * p.2.1, r ^ 3 * p.2.2)
    let lift (p : T) : T := (-conj p.2.1, conj p.1, I * conj p.2.2)
    let deck (p : T) : T := (p.1, p.2.1, -p.2.2)
    let permutes (a b c t : ℂ) (σ : Equiv.Perm (Fin 6)) (lam : Fin 6 → ℂ) :=
      ∀ j, a * u j + b * v j = lam j * u (σ j) ∧ c * u j + t * v j = lam j * v (σ j)
    (∀ i,
        reduce (d i) ≠ 0 ∧
          reduce (n i) = (![1, 100, 12, 38, 31, 7] : Fin 6 → ZMod 101) i * reduce (d i)) ∧
      (∀ i j, i ≠ j → u i * v j - u j * v i ≠ 0) ∧
        (∀ x z, f x z = 0 ↔ ∃ j, x * v j = z * u j) ∧
          (∀ a b c t : ℂ,
              a * t - b * c ≠ 0 →
                ∀ σ lam, permutes a b c t σ lam → σ = 1 ∧ b = 0 ∧ c = 0 ∧ a = t) ∧
            (∀ x z, f (-conj z) (conj x) = -conj (f x z)) ∧
              ∀ (X : Type) (π : T → X),
                (∀ x, ∃ p, good p ∧ π p = x) →
                  (∀ p q, good p → good q → (π p = π q ↔ same p q)) →
                    ∃ J D : Equiv.Perm X,
                      (∀ p, good p → J (π p) = π (lift p) ∧ D (π p) = π (deck p)) ∧
                        J ^ 2 = D ∧
                          D ≠ 1 ∧
                            ∀ H : Subgroup (Equiv.Perm X),
                              (∀ g ∈ H,
                                  ∃ a b c t : ℂ,
                                    a * t - b * c ≠ 0 ∧
                                      ∃ σ lam,
                                        permutes a b c t σ lam ∧
                                          (b = 0 ∧ c = 0 ∧ a = t → g = 1 ∨ g = D)) →
                                ¬∃ S : Equiv.Perm X, S * J⁻¹ ∈ H ∧ S ^ 2 = 1 := by
  intro n d reduce u v h f T good same lift deck permutes
  exact ⟨reduced, splitCoords, branches, stab, transform, fun _ => obstruction⟩


end HyperellipticCurve

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The permutation representation on three rational cusp classes
-/

namespace FermatCusps
open Finset
private abbrev I :=
  Fin 3

private abbrev Z :=
  ZMod 13

private abbrev V :=
  Z × Z

private def perm : Fin 6 → I → I :=
  ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]

private def point : I → I → ℚ :=
  ![![0, 1, -1], ![1, 0, -1], ![1, -1, 0]]

private lemma nz (i : I) : point i ≠ 0 := by revert i; decide +kernel

private noncomputable def cusp (i : I) : Projectivization ℚ (I → ℚ) :=
  Projectivization.mk ℚ (point i) (nz i)

private lemma diff (i j : I) (ne : i ≠ j) : cusp i ≠ cusp j := by
  intro eq
  obtain ⟨a, h⟩ := (Projectivization.mk_eq_mk_iff' ℚ _ _ _ _).mp eq
  have c := congrFun h j
  have z : point j j = 0 := (by decide +kernel : ∀ i : I, point i i = 0) j
  have n : point i j ≠ 0 := (by decide +kernel : ∀ i j : I, i ≠ j → point i j ≠ 0) i j ne
  change a * point j j = point i j at c; rw [z, mul_zero] at c; exact n c.symm

private def parameter (i : I) (s t : ℚ) : I → ℚ :=
  if i = 0 then ![s, t, -t] else if i = 1 then ![t, s, -t] else ![t, -t, s]

private def form (v : I → ℚ) : ℚ :=
  v 0 ^ 13 + v 1 ^ 13 + v 2 ^ 13

private lemma restrict (i : I) (s t : ℚ) : form (parameter i s t) = s ^ 13 := by
  fin_cases i <;> simp [parameter, form] <;> ring

private lemma onCurve (i : I) : form (point i) = 0 := by revert i; decide +kernel

private def vec (v : V) : I → Z :=
  ![v.1, v.2, -v.1 - v.2]

private def act (k : Fin 6) (v : V) : V :=
  ((vec v) (perm k 0), (vec v) (perm k 1))

private lemma actInt (k : Fin 6) (a b : ℤ) :
    let t : I → ℤ := ![a, b, -a - b]
    act k ((a : Z), (b : Z)) = ((t (perm k 0) : Z), (t (perm k 1) : Z)) :=
  by intro t; fin_cases k <;> ext <;> simp [act, vec, perm, t]

private def orbit (v : V) : Finset V :=
  univ.image (fun k : Fin 6 => act k v)

private lemma sizes :
    ∀ v : V, (orbit v).card = 1 ∨ (orbit v).card = 3 ∨ (orbit v).card = 6 := by
  decide +kernel

private lemma census :
    let O := univ.image orbit
    (O.filter (fun S => S.card = 1)).card = 1 ∧
      (O.filter (fun S => S.card = 3)).card = 12 ∧
        (O.filter (fun S => S.card = 6)).card = 22 :=
  by decide +kernel

private def linear {G : Type*} [AddCommGroup G] (x : G) (h : 13 • x = 0) : Z →+ G :=
  ZMod.lift 13 ⟨(zmultiplesHom G x), by change (13 : ℤ) • x = 0; exact_mod_cast h⟩

private lemma linearCast {G : Type*} [AddCommGroup G] (x : G) (h : 13 • x = 0) (a : ℤ) :
    linear x h (a : Z) = a • x :=
  ZMod.lift_coe ..

private def Φ {G : Type*} [AddCommGroup G] (x y : G) (h : 13 • x = 0) (j : 13 • y = 0) :
    V →+ G :=
  (linear x h).comp (AddMonoidHom.fst ..) + (linear y j).comp (AddMonoidHom.snd ..)

private lemma Φcast {G : Type*} [AddCommGroup G] (x y : G) (h : 13 • x = 0)
    (j : 13 • y = 0) (a b : ℤ) : Φ x y h j ((a : Z), (b : Z)) = a • x + b • y := by
  change linear x h (a : Z) + linear y j (b : Z) = _; rw [linearCast, linearCast]

private lemma irreducible {G : Type*} [AddCommGroup G] (f : V →+ G) (hn : f (1, 0) ≠ 0)
    (stable : ∀ v : V, f v = 0 → ∀ k : Fin 6, f (act k v) = 0) : Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr; intro v h; by_contra ne
  have spanning :
    ∀ v : V, v ≠ 0 → ∃ a b : Fin 6, ∃ c : Fin 13, c.val • (act a v - act b v) = (1, 0) :=
    by decide +kernel
  obtain ⟨a, b, c, e⟩ := spanning v ne; apply hn
  rw [← e, map_nsmul, map_sub, stable v h, stable v h, sub_self, nsmul_zero]

private abbrev P :=
  Projectivization ℚ (I → ℚ)

private abbrev Div :=
  P →₀ ℤ

private noncomputable def pt (u : P) : Div :=
  Finsupp.single u 1

open Classical in
private lemma pole (u v : P) (h : u ≠ v) :
    ∀ w : P, min ((pt u - pt v) w) 0 = if w = v then -1 else 0 := by
  classical
  intro w; by_cases a : w = v
  · subst w; simp [pt, Ne.symm h]
  · by_cases b : w = u
    · subst w; simp [pt, h]
    · simp [pt, a, b]

private lemma tangents (i : I) (s t : ℚ) :
    ((∑ j : I, 13 * (point i j) ^ 12 * (parameter i s t j)) : ℚ) = 0 := by
  fin_cases i <;> simp [Fin.sum_univ_three, point, parameter] <;> ring

private lemma filterCard {U T : Type*} (S : Finset (Finset U)) (f : Finset U ↪ Finset T)
    (hf : ∀ s, (f s).card = s.card) (k : ℕ) :
    ((S.map f).filter (fun t => t.card = k)).card =
      (S.filter (fun t => t.card = k)).card := by
  rw [Finset.filter_map, Finset.card_map]; apply congrArg Finset.card
  apply filter_congr; intro s _; change (f s).card = k ↔ s.card = k; rw [hf]

open Classical in
private lemma orbitTransport {G : Type*} [AddCommGroup G] (f : V →+ G)
    (inj : Function.Injective f) (A : Fin 6 → G ≃+ G)
    (equiv : ∀ k v, f (act k v) = A k (f v)) :
    let o (x : G) : Finset G := Finset.univ.image (fun k : Fin 6 => A k x)
    let O := univ.image (fun v : V => o (f v))
    (O.filter (fun t => t.card = 1)).card = 1 ∧
      (O.filter (fun t => t.card = 3)).card = 12 ∧
        (O.filter (fun t => t.card = 6)).card = 22 := by
  classical
  intro o O; let e : V ↪ G := ⟨f, inj⟩
  let mapS : Finset V ↪ Finset G := ⟨fun s => s.map e, Finset.map_injective e⟩
  have eq (v : V) : o (f v) = (orbit v).map e := by
    ext x; simp only [o, orbit, mem_image, mem_univ, true_and, mem_map]; constructor
    · rintro ⟨k, rfl⟩; exact ⟨_, ⟨k, rfl⟩, equiv k v⟩
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, (equiv k v).symm⟩
  have image : O = (univ.image orbit).map mapS := by
    ext x; simp only [O, mem_image, mem_univ, true_and, mem_map]; constructor
    · rintro ⟨v, rfl⟩; exact ⟨_, ⟨v, rfl⟩, (eq v).symm⟩
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨v, eq v⟩
  have n (k : ℕ) :
    (O.filter (fun S => S.card = k)).card =
      ((univ.image orbit).filter (fun S => S.card = k)).card :=
    by rw [image]; exact filterCard _ mapS (fun _ => card_map e) k
  rw [n, n, n]; exact census

private lemma realize {G : Type*} [AddCommGroup G] (c : I → G) (nz : c 0 ≠ c 2)
    (kill : ∀ i, 13 • (c i - c 2) = 0) (H : Fin 6 → G ≃+ G)
    (action : ∀ k i, H k (c (perm k i)) = c i) :
    ∃ f : V →+ G,
      Function.Injective f ∧
        (∀ a b : ℤ, f ((a : Z), (b : Z)) = a • (c 0 - c 2) + b • (c 1 - c 2)) ∧
          f.range = AddSubgroup.closure (Set.range fun w : I × I => c w.1 - c w.2) ∧
            (∀ k v, f (act k v) = H k (f v)) := by
  let x := c 0 - c 2; let y := c 1 - c 2; let f := Φ x y (kill 0) (kill 1)
  have ev (a b : ℤ) : f ((a : Z), (b : Z)) = a • x + b • y := Φcast ..
  have permute (k : Fin 6) (v : V) : f (act k v) = H k (f v) := by
    obtain ⟨u, w⟩ := v; obtain ⟨a, rfl⟩ := ZMod.intCast_surjective u
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective w
    rw [actInt, ev, ev, map_add, map_zsmul, map_zsmul]; dsimp only [x, y]
    rw [map_sub, map_sub]; have t0 := action k 0; have t1 := action k 1
    have t2 := action k 2
    fin_cases k <;> simp [perm] at t0 t1 t2 ⊢ <;>
        simp only [t0, t1, t2, sub_zsmul, neg_zsmul, zsmul_sub] <;>
      abel
  have f10 : f (1, 0) = x := by simpa using ev 1 0
  have inj : Function.Injective f :=
    irreducible f (by rw [f10]; exact sub_ne_zero.mpr nz)
      (fun v h k => (permute k v).trans (by rw [h, map_zero]))
  let J := AddSubgroup.closure (Set.range fun w : I × I => c w.1 - c w.2)
  have incl (i j : I) : c i - c j ∈ J := AddSubgroup.subset_closure ⟨(i, j), rfl⟩
  have sp : f.range = J := by
    apply le_antisymm
    · rintro z ⟨⟨u, w⟩, rfl⟩; obtain ⟨a, rfl⟩ := ZMod.intCast_surjective u
      obtain ⟨b, rfl⟩ := ZMod.intCast_surjective w; rw [ev]
      exact J.add_mem (J.zsmul_mem (incl 0 2) _) (J.zsmul_mem (incl 1 2) _)
    · apply (AddSubgroup.closure_le f.range).mpr; rintro _ ⟨⟨i, j⟩, rfl⟩
      have all (k : I) : c k - c 2 ∈ f.range := by
        fin_cases k
        · exact ⟨((1 : ℤ), (0 : ℤ)), by rw [ev]; simp [x]⟩
        · exact ⟨((0 : ℤ), (1 : ℤ)), by rw [ev]; simp [y]⟩
        · simp
      change c i - c j ∈ f.range; rw [show c i - c j = (c i - c 2) - (c j - c 2) by
      abel]
      exact f.range.sub_mem (all i) (all j)
  exact ⟨f, inj, ev, sp, permute⟩

open Classical in
/-- **The three coordinate cusps of the degree-thirteen Fermat curve.**
Use the symmetric projective equation $X^{13}+Y^{13}+Z^{13}=0$ over the
rationals. For each zero coordinate take the point with the other two
coordinates equal to $1,-1$. Its tangent equates those other coordinates
up to sign. Restricting the equation to that line gives the thirteenth
power of the remaining coordinate, so the section has one zero with
multiplicity thirteen.

Use the following divisor comparisons. The divisor of a ratio of line
sections is their difference, principal divisors have class zero and
are exactly the kernel of the class map, and a principal divisor cannot
have just one simple pole on this smooth positive-genus curve. Coordinate
permutations act on classes by permuting the underlying points. Under
these inputs the three cusp differences generate a group of order 169,
isomorphic to the plane of triples modulo thirteen with sum zero. Its
permutation orbits consist of one singleton, twelve triples and
twenty-two sets of six. This describes the cusp subgroup only.

Source: Bjorn Poonen, [Elliptic curves](https://library.slmath.org/books/Book44/files/07poonen.pdf#page=22),
§8.5, p. 204. The chapter gives the order of one cusp difference; the
group generated by all three differences and its orbits are derived here. -/
public theorem permutation_orbits_of_three_cusps_on_the_fermat_thirteenth_curve :
    let I := Fin 3
    let v : I → I → ℚ := ![![0, 1, -1], ![1, 0, -1], ![1, -1, 0]]
    let P := Projectivization ℚ (I → ℚ)
    let D := P →₀ ℤ
    let h : ∀ i, v i ≠ 0 := by decide +kernel
    let C (i : I) : P := Projectivization.mk ℚ (v i) (h i)
    let d (i : I) : D := Finsupp.single (C i) 1
    let F (x : I → ℚ) := x 0 ^ 13 + x 1 ^ 13 + x 2 ^ 13
    let line (i : I) (s t : ℚ) : I → ℚ :=
      if i = 0 then ![s, t, -t] else if i = 1 then ![t, s, -t] else ![t, -t, s]
    let π : Fin 6 → I → I :=
      ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]
    (∀ i,
        F (v i) = 0 ∧
          line i 0 1 = v i ∧
            ∀ s t : ℚ,
              (∑ j : I, 13 * (v i j) ^ 12 * (line i s t j)) = 0 ∧
                F (line i s t) = s ^ 13) ∧
      (∀ φ : I ≃ I, ∃ k : Fin 6, π k = φ) ∧
        (∀ k i, ∃ s : ℚˣ, s • (fun j => v (π k i) (π k j)) = v i) ∧
          ∀ (G : Type*) [AddCommGroup G] (cl : D →+ G) (principal : AddSubgroup D),
            cl.ker = principal →
              (∀ i j : I,
                  (∀ s t : ℚ, F (line i s t) = s ^ 13 ∧ F (line j s t) = s ^ 13) →
                    (13 : ℕ) • (d i - d j) ∈ principal) →
                (∀ u ∈ principal,
                    ∀ i : I, ¬∀ w : P, min (u w) 0 = if w = C i then -1 else 0) →
                  ∀ H : Fin 6 → G ≃+ G,
                    (∀ k i, H k (cl (d (π k i))) = cl (d i)) →
                      let J :=
                        AddSubgroup.closure
                          (Set.range fun w : I × I => cl (d w.1) - cl (d w.2))
                      ∃ f : (ZMod 13 × ZMod 13) →+ G,
                        Function.Injective f ∧
                          f.range = J ∧
                            Nat.card J = 169 ∧
                              (∀ a b : ℤ,
                                  f ((a : ZMod 13), (b : ZMod 13)) =
                                    a • (cl (d 0) - cl (d 2)) +
                                      b • (cl (d 1) - cl (d 2))) ∧
                                (∀ k v,
                                    let z : Fin 3 → ZMod 13 := ![v.1, v.2, -v.1 - v.2]
                                    H k (f v) = f (z (π k 0), z (π k 1))) ∧
                                  let o (x : G) : Finset G :=
                                    Finset.univ.image (fun k : Fin 6 => H k x)
                                  let O := univ.image (fun v => o (f v))
                                  (O.filter (fun s => s.card = 1)).card = 1 ∧
                                    (O.filter (fun s => s.card = 3)).card = 12 ∧
                                      (O.filter (fun s => s.card = 6)).card = 22 := by
  classical
  intro _ _ _ _ _ _ _ _ _ _; refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact
      ⟨onCurve i, (by decide +kernel : ∀ i : I, parameter i 0 1 = point i) i, fun s t =>
        ⟨tangents i s t, restrict i s t⟩⟩
  · change ∀ φ : I ≃ I, ∃ k : Fin 6, perm k = φ; decide +kernel
  · intro k i; change ∃ s : ℚˣ, s • (fun j => point (perm k i) (perm k j)) = point i
    have sign :
      ∀ k : Fin 6,
        ∀ i : I,
          (fun j => point (perm k i) (perm k j)) = point i ∨
            (fun j => -(point (perm k i) (perm k j))) = point i :=
      by decide +kernel
    rcases sign k i with e | e
    · exact ⟨1, by simpa only [one_smul] using e⟩
    · exact
        ⟨-1, by
          funext j
          exact
            (show
                  ((-1 : ℚˣ) • (fun j => point (perm k i) (perm k j))) j =
                    -point (perm k i) (perm k j)
                  by change (-1 : ℚ) * _ = -_; ring).trans
              (congrFun e j)⟩
  · intro G _ cl principal ker lines simple H action J; let c (i : I) := cl (pt (cusp i))
    have hn : c 0 ≠ c 2 := by
      intro eq
      have mem : pt (cusp 0) - pt (cusp 2) ∈ principal := by
        rw [← ker, cl.mem_ker, map_sub]; exact sub_eq_zero.mpr eq
      exact simple _ mem 2 (pole _ _ (diff 0 2 (by decide)))
    have kill (i : I) : 13 • (c i - c 2) = 0 := by
      have m := lines i 2 (fun s t => ⟨restrict i s t, restrict 2 s t⟩)
      rw [← ker, cl.mem_ker, map_nsmul, map_sub] at m; exact m
    obtain ⟨f, inj, eval, rg, act⟩ := realize c hn kill H action
    have card : Nat.card J = 169 := by
      have j_eq : f.range = J := rg; rw [← j_eq]
      exact
        (Nat.card_congr (Equiv.ofInjective f inj : V ≃ f.range)).symm.trans
          (by rw [Nat.card_prod, Nat.card_zmod])
    exact ⟨f, inj, rg, card, eval, fun k v => (act k v).symm, orbitTransport f inj H act⟩


end FermatCusps

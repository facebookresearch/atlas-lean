/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic

/-! # Four compatible square roots of sixty-one -/

namespace MetaMathlibExt
private abbrev m (k : ℕ) := 3*5^(k+1)
private abbrev roots (n : ℕ) := {z : ZMod n // z^2=61}
private lemma dvdLevel (k : ℕ) : m k∣m (k+1) := ⟨5,by dsimp [m]; ring⟩
private def red (k : ℕ) (z : roots (m (k + 1))) : roots (m k) :=
  let f := ZMod.castHom (dvdLevel k) (ZMod (m k))
  ⟨f z.val,by rw [←map_pow,z.property,map_ofNat]⟩
private lemma criterion (r : ℕ) (n : ℕ) : (r:ZMod n)^2=61 ↔ (n:ℤ)∣(r:ℤ)^2-61 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.symm
private lemma liftDvd (n r h t : ℤ) (N : n ≠ 0) (five : 5 ∣ n) (H : r ^ 2 - 61 = n * h) :
    5*n∣(r+n*t)^2-61 ↔ 5∣h+2*r*t := by
  have e : (r+n*t)^2-61=n*(h+2*r*t+n*t^2) := by linear_combination H
  rw [e,mul_comm 5 n,mul_dvd_mul_iff_left N]; exact dvd_add_left (dvd_mul_of_dvd_left five _)
private lemma step (k : ℕ) (z : roots (m k)) :
    let r := z.val.val; let n := m k; let h := ((r:ℤ)^2-61)/n
    ∃! t : Fin 5, (5:ℤ)∣h+2*r*(t:ℕ) := by
  let n := m k; let r := z.val.val; let h := ((r:ℤ)^2-61)/n
  have Z : (n:ℤ)∣(r:ℤ)^2-61 := (criterion ..).mp (by simpa [r,n] using z.property)
  have five : (5:ℤ)∣n := by dsimp [n,m]; exact ⟨3*5^k,by ring⟩
  have R : (r:ZMod 5)^2=61 := (criterion ..).mpr (five.trans Z)
  change ∃! t : Fin 5, (5:ℤ)∣h+2*r*(t:ℕ)
  have digit : ∀ (a b : ZMod 5), a^2=61 → ∃ t : Fin 5, b+2*a*(t.val:ZMod 5)=0 ∧
      ∀ s : Fin 5, b+2*a*(s.val:ZMod 5)=0 → s=t := by decide +kernel
  obtain ⟨t,T,U⟩ := digit r h R
  have iff (t : Fin 5) : (5:ℤ)∣h+2*r*(t:ℕ) ↔ (h:ZMod 5)+2*r*t.val=0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (h+2*r*t.val) 5).symm
  exact ⟨t,(iff t).mpr T,fun j H ↦ U j ((iff j).mp H)⟩
private lemma lifts (k : ℕ) (z : roots (m k)) (t : Fin 5) :
    let n := m k; let r := z.val.val; let h := ((r:ℤ)^2-61)/n
    ((r+n*t.val : ℕ):ZMod (m (k+1)))^2=61 ↔ (5:ℤ)∣h+2*r*t.val := by
  let n := m k; let r := z.val.val
  have root : (n:ℤ)∣(r:ℤ)^2-61 := (criterion ..).mp (by simpa [r,n] using z.property)
  have five : (5:ℤ)∣n := by dsimp [n,m]; exact ⟨3*5^k,by ring⟩
  have N : (n:ℤ)≠0 := by dsimp [n,m]; positivity
  have E : (r:ℤ)^2-61=(n:ℤ)*(((r:ℤ)^2-61)/n) := (Int.mul_ediv_cancel' root).symm
  change ((r+n*t.val:ℕ):ZMod (m (k+1)))^2=61 ↔ _; rw [criterion]
  rw [show m (k+1)=5*n by dsimp [m,n]; ring]; push_cast; exact liftDvd _ _ _ _ N five E
private lemma bij (k : ℕ) : Function.Bijective (red k) := by
  let n := m k; have N : 0<n := by dsimp [n,m]; positivity
  have eq : m (k+1)=n*5 := by dsimp [m,n]; ring
  have proj (v : roots (m (k+1))) : (red k v).val.val=v.val.val%n := by
    change ((ZMod.castHom _ (ZMod (m k))) v.val).val=_
    rw [← ZMod.natCast_zmod_val v.val,map_natCast,ZMod.val_natCast]; simp [n]
  have dig (v : roots (m (k+1))) : ∃ t : Fin 5, v.val.val=(red k v).val.val+n*t.val := by
    refine ⟨⟨v.val.val/n,(Nat.div_lt_iff_lt_mul N).mpr (by
      rw [mul_comm,← eq]; exact ZMod.val_lt _)⟩,?_⟩
    rw [proj]; exact (Nat.mod_add_div ..).symm
  constructor
  · intro x y H; obtain ⟨i,I⟩ := dig x; obtain ⟨j,J⟩ := dig y
    rw [← H] at J; let z := red k x
    obtain ⟨t,_,U⟩ := step k z
    have D (v : roots (m (k+1))) (a : Fin 5) (E : v.val.val=z.val.val+n*a.val) : a=t := by
      apply U; apply (lifts k z a).mp; change ((z.val.val+n*a.val:ℕ):ZMod (m (k+1)))^2=61
      rw [← E,ZMod.natCast_zmod_val]; exact v.property
    apply Subtype.ext; apply ZMod.val_injective; rw [I,J,D x i I,D y j J]
  · intro z; obtain ⟨t,T,_⟩ := step k z
    let v : roots (m (k+1)) := ⟨(z.val.val+n*t.val:ℕ),(lifts k z t).mpr T⟩
    refine ⟨v,?_⟩; apply Subtype.ext
    change ZMod.castHom _ (ZMod (m k)) ((z.val.val+n*t.val:ℕ):ZMod (m (k+1)))=z.val
    rw [map_natCast,Nat.cast_add,Nat.cast_mul,
      show (n:ZMod (m k))=0 from ZMod.natCast_self _,zero_mul,
      add_zero,ZMod.natCast_zmod_val]

/-- **Four square roots of sixty-one lift uniquely along three times powers of five.**
For $n=3\cdot5^k$ with $k\ge1$, the square roots of $61$ modulo $n$ form a four-element set, and
reduction from $5n$ to $n$ is a bijection between the two root sets. For a root modulo $n$ with
standard representative $0\le r<n$, the integer $r+nt$ with $0\le t<5$ is a root modulo $5n$
exactly when $(r^2-61)/n+2rt\equiv0\pmod5$, and exactly one such $t$ exists. The square roots of
$61$ are $1,4,11,14$ modulo $15$; $19,31,44,56$ modulo $75$; $44,169,206,331$ modulo $375$; and
$44,581,1294,1831$ modulo $1875$.

Source: K. Conrad, [*The Chinese remainder theorem*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/crt.pdf),
Example 4.10 and Remark 4.11, p. 7. The branch bijections, lift rule and complete lists are
derived here beyond the root constructed in the source. -/
public theorem four_compatible_square_roots_of_sixty_one_modulo_three_times_powers_of_five :
    let m (k : ℕ) := 3*5^(k+1); let R (n : ℕ) := {z : ZMod n // z^2=61}
    let red (k : ℕ) (v : R (m (k+1))) : R (m k) :=
      ⟨ZMod.castHom (show m k∣m (k+1) from ⟨5,by dsimp [m]; ring⟩) (ZMod (m k)) v.val,
        by rw [← map_pow,v.property,map_ofNat]⟩
    (∀ k, Function.Bijective (red k) ∧ Nat.card (R (m k))=4 ∧ ∀ z : R (m k),
      let r := z.val.val; let n := m k; let h := ((r:ℤ)^2-61)/n
      (∃! t : Fin 5, (5:ℤ)∣h+2*r*t.val) ∧ ∀ t : Fin 5,
        ((r+n*t.val:ℕ):ZMod (m (k+1)))^2=61 ↔ (5:ℤ)∣h+2*r*t.val) ∧
    (∀ z : ZMod 15, z^2=61 ↔ z=1 ∨ z=4 ∨ z=11 ∨ z=14) ∧
    (∀ z : ZMod 75, z^2=61 ↔ z=19 ∨ z=31 ∨ z=44 ∨ z=56) ∧
    (∀ z : ZMod 375, z^2=61 ↔ z=44 ∨ z=169 ∨ z=206 ∨ z=331) ∧
    ∀ z : ZMod 1875, z^2=61 ↔ z=44 ∨ z=581 ∨ z=1294 ∨ z=1831 := by
  have card (k : ℕ) : Nat.card (roots (m k))=4 := by
    induction k with
    | zero => rw [Nat.card_eq_fintype_card,Fintype.card_subtype]; decide +kernel
    | succ n ih => exact (Nat.card_congr (Equiv.ofBijective _ (bij n))).trans ih
  exact ⟨fun k ↦ ⟨bij k,card k,fun z ↦ ⟨step k z,lifts k z⟩⟩,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

end MetaMathlibExt

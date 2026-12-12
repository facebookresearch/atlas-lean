/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Coverage of modular-stride probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. Vadhan uses a
collision-free static table and affine field hashes. This deterministic cyclic probe schedule
concerns a possibly composite bucket modulus and is derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.ModularStrideProbeOrbits
open Finset

/-- **Bucket reached after a number of attempts.** Begin at an address modulo the table
size and repeatedly add the same natural stride. The stride can vanish modulo the size;
no primality or independent-probe assumption is made.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. The source maps
keys into a finite table. This deterministic probe sequence for resolving a collision is local.
-/
def slot {m : ℕ} (a : ZMod m) (d t : ℕ) := a+t • (d : ZMod m)

/-- **Exact period, coverage and free-slot failure.** For a positive table size $m$,
stride $d$ and initial address $a$, set $L=m/\gcd(m,d)$. Attempt indices hit the same
address exactly when congruent modulo $L$. The first $L$ probes are distinct and contain
every address that will ever be visited, so an arbitrary set of free buckets is missed
forever exactly when missed on that finite window. The schedule covers the whole table iff
the stride and size are coprime. Even a table with free space may fail to place a new key
from a given initial address if this condition fails.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. Vadhan analyzes
static collision avoidance. This orbit criterion for modular probing over arbitrary finite table
sizes is derived here. -/
theorem coverage (m d : ℕ) [NeZero m] (a : ZMod m) :
    let L := m / m.gcd d; let U := (range L).image (slot a d)
    (∀ s t, slot a d s=slot a d t ↔ s ≡ t [MOD L]) ∧ U.card=L ∧
      (∀ F : Finset (ZMod m), (∃ n,slot a d n ∈ F) ↔ ∃ n ∈ range L,slot a d n ∈ F) ∧
      (U=univ ↔ m.Coprime d) := by
  intro L U
  have ord : addOrderOf (d : ZMod m)=L := ZMod.addOrderOf_coe d (NeZero.ne m)
  have pos : 0 < L := ord ▸ addOrderOf_pos _
  have eq (s t : ℕ) : slot a d s=slot a d t ↔ s ≡ t [MOD L] := by
    simp only [slot,add_right_inj,nsmul_eq_nsmul_iff_modEq,ord]
  have card : U.card=L := by
    apply (card_image_of_injOn _).trans (card_range L); intro i hi j hj h
    have e := (eq i j).mp h
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp hi),Nat.mod_eq_of_lt (mem_range.mp hj)]
      using e
  refine ⟨eq,card,?_,?_⟩
  · intro F; constructor
    · rintro ⟨n,hn⟩; refine ⟨n%L,mem_range.mpr (Nat.mod_lt _ pos),?_⟩
      have same := (eq (n%L) n).mpr (by simp [Nat.ModEq]); exact same.symm ▸ hn
    · rintro ⟨n,_,hn⟩; exact ⟨n,hn⟩
  · have full : U=univ ↔ L=m := by
      constructor
      · intro h; rw [← card,h,card_univ,ZMod.card]
      · intro h; apply eq_univ_of_card; rw [card,h,ZMod.card]
    rw [full]; change m/m.gcd d=m ↔ m.gcd d=1
    have mp : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have gp : 0 < m.gcd d := Nat.gcd_pos_of_pos_left _ mp
    constructor
    · intro h; by_contra! ne; have gt : 1 < m.gcd d := by omega
      have z := Nat.div_lt_self mp gt; omega
    · intro h; rw [h,Nat.div_one]

end MathlibExt.Combinatorics.ModularStrideProbeOrbits

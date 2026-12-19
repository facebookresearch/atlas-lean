/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Decidability.WangTiles
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Binary certificates for filling a colored square frame

A certificate lists tile identifiers in row-major order. Identifiers may repeat, but an
identifier never changes a tile's orientation. The verifier rejects malformed and extra bits,
checks both interior seams and all four boundary strings, and charges for color inspections.
-/

@[expose] public section
namespace Cslib.Complexity.FramedDomino
open Cslib.Decidability

/-- **A square frame with an explicit catalog of oriented tiles.**
There are $k$ reusable tile types with four $m$-bit colors each. The frame gives four separate
strings of $t$ colors: north and south in left-to-right order, west and east in top-to-bottom
order. Rows increase southwards. The source takes all three parameters positive.

Source: Maheshwari and Smid, *Introduction to Theory of Computation*, 29 August 2024,
§6.5.3, Theorem 6.5.12, pp. 222–223,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The source describes the square boundary and oriented tiles; the vector encoding is defined
here. -/
structure Frame (m k t : ℕ) where
  tiles : Vector (WangTile (Vector Bool m)) k
  north : Vector (Vector Bool m) t
  south : Vector (Vector Bool m) t
  west : Vector (Vector Bool m) t
  east : Vector (Vector Bool m) t

/-- **Validity of a tile-index placement in the prescribed frame.**
Each internal south edge must match the north edge immediately below, and each east edge the
west edge to its right. At each boundary the exposed color must equal the corresponding frame
color. The same catalog index may occur in any number of cells.

Source: Maheshwari and Smid, *Introduction to Theory of Computation*, 29 August 2024,
§6.5.3, Theorem 6.5.12, pp. 222–223,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The four boundary tests and internal seam tests express the placement condition in the
source. -/
def Fits {m k t} (F : Frame m k t) (p : Fin t → Fin t → Fin k) : Prop :=
  let tile i j := F.tiles[p i j]
  (∀ i j, i.val = 0 → (tile i j).north = F.north[j]) ∧
  (∀ i j, i.val+1 = t → (tile i j).south = F.south[j]) ∧
  (∀ i j, j.val = 0 → (tile i j).west = F.west[i]) ∧
  (∀ i j, j.val+1 = t → (tile i j).east = F.east[i]) ∧
  (∀ i i' j, i'.val = i.val+1 → (tile i j).south = (tile i' j).north) ∧
  (∀ i j j', j'.val = j.val+1 → (tile i j).east = (tile i j').west)
private def digits (w v : ℕ) : List Bool := match w with
  | 0 => [] | w+1 => (v%2 == 1) :: digits w (v/2)
private theorem digit_size (w v : ℕ) : (digits w v).length = w := by
  induction w generalizing v with | zero => rfl | succ w ih => simp [digits,ih]
private def word : ℕ → List Bool → Option (ℕ × List Bool) × ℕ
  | 0,s => (some (0,s),1)
  | _+1,[] => (none,1)
  | w+1,b::s => let (p,c) := word w s; (p.map (fun (v,r) => (2*v+b.toNat,r)),c+1)
private theorem word_cost (w : ℕ) (s : List Bool) : (word w s).2 ≤ w+1 := by
  induction w generalizing s with
  | zero => rfl
  | succ w ih => cases s with
    | nil => simp [word]
    | cons b s => exact Nat.succ_le_succ (ih s)
private theorem word_size {w v : ℕ} {s r : List Bool} (h : (word w s).1 = some (v, r)) :
    s.length = w+r.length := by
  induction w generalizing v s r with
  | zero => simp_all [word]
  | succ w ih => cases s with
    | nil => simp [word] at h
    | cons b s => cases eq : (word w s).1 with
      | none => simp [word,eq] at h
      | some p => rcases p with ⟨z,l⟩
                  simp only [word,eq,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
                  obtain ⟨rfl,rfl⟩ := h; have := ih eq; simp; omega
private theorem word_digits (w v : ℕ) (lt : v < 2 ^ w) (r : List Bool) :
    (word w (digits w v ++ r)).1 = some (v,r) := by
  induction w generalizing v with
  | zero => simp [digits,word]; omega
  | succ w ih => rw [Nat.pow_succ] at lt
                 simp only [digits,List.cons_append,word,ih (v/2) (by omega),Option.map_some]
                 rcases (show v%2 = 0 ∨ v%2 = 1 by omega) with e | e <;> simp [e] <;> omega
private def parse (k w : ℕ) : ℕ → List Bool → Option (List (Fin k)) × ℕ
  | 0,s => (if s.isEmpty then some [] else none,1)
  | n+1,s =>
    let (p,c) := word w s
    match p with
    | none => (none,c+1)
    | some (v,r) => if h : v < k then
        let (xs,d) := parse k w n r
        (xs.map (⟨v,h⟩::·),c+d+1)
      else (none,c+1)
private theorem parse_cost (k w n : ℕ) (s : List Bool) : (parse k w n s).2 ≤ n*(w+2)+1 := by
  induction n generalizing s with
  | zero => simp [parse]
  | succ n ih =>
    have c := word_cost w s; rw [Nat.succ_mul]; cases e : (word w s).1 with
    | none => simp [parse,e]; omega
    | some p => obtain ⟨v,r⟩ := p; have := ih r; by_cases h : v < k <;> simp [parse,e,h] <;> omega
private def serial {k} (w : ℕ) (a : List (Fin k)) := a.flatMap fun i => digits w i.val
private theorem parsed {k} (w : ℕ) (hk : k ≤ 2 ^ w) (a : List (Fin k)) :
    (parse k w a.length (serial w a)).1 = some a := by
  induction a with
  | nil => rfl
  | cons v a ih =>
    change (parse k w (a.length+1) (digits w v.val ++ serial w a)).1 = _
    simp [parse,word_digits _ _ (v.isLt.trans_le hk),v.isLt,ih]
private theorem parse_lengths {k w n} (s : List Bool) {a : List (Fin k)}
    (ok : (parse k w n s).1 = some a) :
    a.length = n ∧ s.length = n*w := by
  induction n generalizing s a with
  | zero => cases s <;> simp_all [parse]
  | succ n ih => cases eq : (word w s).1 with
    | none => simp [parse,eq] at ok
    | some p => obtain ⟨v,r⟩ := p; by_cases hv : v < k
                · cases ep : (parse k w n r).1 with
                  | none => simp [parse,eq,hv,ep] at ok
                  | some as =>
                    simp only [parse,eq,hv,↓reduceDIte,ep,Option.map_some,Option.some.injEq] at ok
                    subst a; obtain ⟨l,h⟩ := ih r ep
                    have eqs := word_size eq; rw [h] at eqs
                    exact ⟨by simp [l],by rw [Nat.succ_mul]; omega⟩
                · simp [parse,eq,hv] at ok
private def atCell {k t} (v : Vector (Fin k) (t * t)) (i j : Fin t) : Fin k :=
  v[i.val*t+j.val]'(by have := Nat.mul_le_mul_right t i.isLt; rw [Nat.succ_mul] at this; omega)
private def layout {k t} (p : Fin t → Fin t → Fin k) : Vector (Fin k) (t * t) :=
  Vector.ofFn fun i => p ⟨i.val/t,Nat.div_lt_of_lt_mul i.isLt⟩
    ⟨i.val%t,Nat.mod_lt _ (by cases t with | zero => exact Fin.elim0 i | succ n => omega)⟩
private theorem layout_cell {k t} (p : Fin t → Fin t → Fin k) (i j : Fin t) :
    atCell (layout p) i j = p i j := by
  have pos : 0 < t := by have := i.isLt; omega
  have div : (i.val*t+j.val)/t = i.val := by
    rw [Nat.add_comm,Nat.mul_comm i.val,Nat.add_mul_div_left _ _ pos,
      Nat.div_eq_of_lt j.isLt,Nat.zero_add]
  simp [atCell,layout,div,Nat.mod_eq_of_lt j.isLt]
private def cell {m k t} (F : Frame m k t) (p : Fin t → Fin t → Fin k) (i j : Fin t) :=
  let tile a b := F.tiles[p a b]
  let cur := tile i j
  let north := if i.val = 0 then F.north[j] else (tile ⟨i.val-1,by omega⟩ j).south
  let west := if j.val = 0 then F.west[i] else (tile i ⟨j.val-1,by omega⟩).east
  cur.north == north && cur.west == west &&
    (i.val+1 != t || cur.south == F.south[j]) && (j.val+1 != t || cur.east == F.east[i])
private theorem cells_iff {m k t} (F : Frame m k t) (p : Fin t → Fin t → Fin k) :
    (∀ i j, cell F p i j = true) ↔ Fits F p := by
  have loc (i j : Fin t) : cell F p i j = true ↔
      (F.tiles[p i j]).north = (if i.val = 0 then F.north[j]
        else (F.tiles[p ⟨i.val-1,by omega⟩ j]).south) ∧
      (F.tiles[p i j]).west = (if j.val = 0 then F.west[i]
        else (F.tiles[p i ⟨j.val-1,by omega⟩]).east) ∧
      (i.val+1 = t → (F.tiles[p i j]).south = F.south[j]) ∧
      (j.val+1 = t → (F.tiles[p i j]).east = F.east[i]) := by
    simp [cell,Bool.and_eq_true,Bool.or_eq_true,or_iff_not_imp_left,and_assoc]
  constructor
  · intro h; have all (i j) := (loc i j).mp (h i j)
    refine ⟨fun i j e => by simpa [e] using (all i j).1,fun i j => (all i j).2.2.1,
      fun i j e => by simpa [e] using (all i j).2.1,fun i j => (all i j).2.2.2,?_,?_⟩
    · intro i i' j e; have nz : i'.val ≠ 0 := by omega
      have prev : (⟨i'.val-1,by omega⟩ : Fin t) = i := Fin.ext (by dsimp; omega)
      simpa [nz,prev] using (all i' j).1.symm
    · intro i j j' e; have nz : j'.val ≠ 0 := by omega
      have prev : (⟨j'.val-1,by omega⟩ : Fin t) = j := Fin.ext (by dsimp; omega)
      simpa [nz,prev] using (all i j').2.1.symm
  · rintro ⟨hn,hs,hw,he,hv,hh⟩ i j; apply (loc i j).mpr
    refine ⟨?_,?_,hs i j,he i j⟩
    · split_ifs with h
      · exact hn i j h
      · exact (hv ⟨i.val-1,by omega⟩ i j (by dsimp; omega)).symm
    · split_ifs with h
      · exact hw i j h
      · exact (hh i ⟨j.val-1,by omega⟩ j (by dsimp; omega)).symm

/-- **Serialize a matrix of tile choices as fixed-width binary identifiers.**
Use $w=\lceil\log_2 k\rceil$ little-endian bits per cell. For a singleton catalog, zero bits
suffice for each identifier; the boundary and seam tests are still necessary. The decoder
rejects unused codes if the number of tile types is not a power of two.

Source: Maheshwari and Smid, *Introduction to Theory of Computation*, 29 August 2024,
§6.5.3, Theorem 6.5.12, pp. 222–223,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The source proposes a matrix of tile indices; its fixed-width binary layout is defined here. -/
@[no_expose] def encode {k t} (p : Fin t → Fin t → Fin k) : List Bool :=
  serial (Nat.clog 2 k) (layout p).toList

/-- **Check a binary certificate against the catalog and the four sides of the frame.**
Read exactly one bounded identifier for each cell in row-major order, reject surplus bits,
and compare facing colors at the north and west of each cell, including external boundaries.
Additionally test all exposed south and east edges. The declared cost charges a bit-reader
step per digit, range and storage operations per identifier, then four whole color comparisons
and fixed indexed lookup work per cell, even when comparisons can short-circuit.

Source: Maheshwari and Smid, *Introduction to Theory of Computation*, 29 August 2024,
§6.5.3, Theorem 6.5.12, pp. 222–223,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The source proposes checking the tile choices; the binary verifier is implemented here. -/
@[no_expose] def verify {m k t} (F : Frame m k t) (s : List Bool) : Bool × ℕ :=
  let z := parse k (Nat.clog 2 k) (t * t) s
  match z.1 with
  | none => (false,z.2)
  | some a => if h : a.length = t*t then
      let v : Vector (Fin k) (t * t) := ⟨a.toArray,by simpa using h⟩
      (((List.finRange t).all fun i => (List.finRange t).all fun j => cell F (atCell v) i j),
        z.2+t*t*(4*m+12)+1)
    else (false,z.2)
private theorem grid_ok {m k t} (F : Frame m k t) (s : List Bool) {v : Vector (Fin k) (t * t)}
    (h : (parse k (Nat.clog 2 k) (t * t) s).1 = some v.toList) :
    (verify F s).1 = true ↔ Fits F (atCell v) := by
  cases v with | mk av len => simp [verify,h,len,List.all_eq_true,cells_iff]

/-- **Checking the code of a placement tests that very placement.**
For any proposed matrix of catalog indices, the serialized word has exactly the designated
width. The verifier passes on that word precisely when those particular tiles match, including
all boundary edges. No choice of another placement appears in this equivalence.

Source: Maheshwari and Smid, *Introduction to Theory of Computation*, 29 August 2024,
§6.5.3, Theorem 6.5.12, pp. 222–223,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The equivalence for the code of a given placement is proved here. -/
theorem verify_encode {m k t} (F : Frame m k t) (p : Fin t → Fin t → Fin k) :
    (encode p).length = t*t*Nat.clog 2 k ∧ ((verify F (encode p)).1 = true ↔ Fits F p) := by
  have read := parsed (Nat.clog 2 k) (Nat.le_pow_clog (by decide) k) (layout p).toList
  have eq : atCell (layout p) = p := by funext i j; exact layout_cell ..
  exact ⟨(parse_lengths _ (by simpa [encode] using read)).2,by
    rw [grid_ok F (encode p) (v := layout p) (by simpa [encode] using read),eq]⟩

/-- **Framed tiling is equivalent to a polynomially bounded binary certificate.**
Let $m,k,t\ge1$; the proof does not use $k\ge1$. A $t$-square frame is solvable iff a word passes
the checker. Every passing word has exactly $t^2\lceil\log_2 k\rceil$ bits, and even malformed
witnesses obey the indicated cost bound. Both bounds are polynomial in the actual input payload
$4m(k+t)$, since all tile colors and all boundary strings are present, not supplied as succinct
oracles. The verifier uses indexed vector lookups and word-size counter operations rather than a
canonical TM clock.

Source: Maheshwari–Smid, *Introduction to Theory of Computation*, 29 August 2024, §6.5.3,
Theorem 6.5.12, pp. 222–223, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
This proves only the certificate/membership construction, not a hardness reduction. -/
theorem certificate {m k t} (F : Frame m k t) (hm : 0 < m) (_hk : 0 < k) (ht : 0 < t) :
    let w := Nat.clog 2 k
    let N := 4*m*(k+t)
    ((∃ p, Fits F p) ↔ ∃ s : List Bool, (verify F s).1 = true) ∧
    (∀ s, (verify F s).1 = true → s.length = t*t*w ∧ s.length ≤ N^3) ∧
    ∀ s, (verify F s).2 ≤ t*t*(w+4*m+14)+2 := by
  constructor
  · constructor
    · rintro ⟨p,good⟩; exact ⟨encode p,(verify_encode F p).2.mpr good⟩
    · rintro ⟨s,yes⟩; cases e : (parse k (Nat.clog 2 k) (t * t) s).1 with
      | none => simp [verify,e] at yes
      | some a => obtain ⟨len,_⟩ := parse_lengths s e
                  let v : Vector (Fin k) (t * t) := ⟨a.toArray,by simpa using len⟩
                  exact ⟨_,(grid_ok F s (v := v) (by simpa [v] using e)).mp yes⟩
  constructor
  · intro s yes; cases e : (parse k (Nat.clog 2 k) (t * t) s).1 with
    | none => simp [verify,e] at yes
    | some a => have h := (parse_lengths s e).2; refine ⟨h,?_⟩; rw [h]
                have cap : Nat.clog 2 k ≤ k :=
                  (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_two_pow_self (n := k)).le
                have m1 : 1 ≤ 4*m := by omega
                have total := Nat.mul_le_mul_right (k+t) m1
                simp only [Nat.one_mul] at total
                calc t*t*Nat.clog 2 k ≤ (4*m*(k+t))*(4*m*(k+t))*(4*m*(k+t)) :=
                       Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
                     _ = _ := by ring
  · intro s; have cost := parse_cost k (Nat.clog 2 k) (t * t) s
    unfold verify; dsimp only; split <;> rename_i h
    · change _ ≤ _; nlinarith
    · split_ifs <;> dsimp only <;> nlinarith

/-- **The checking charge is cubic in the explicit color payload.**
Let $m,k,t\ge1$ and let $N=4m(k+t)$ count all catalog and boundary color bits, excluding the three
integer headers. Any candidate, even a much longer malformed one, is checked within $20(N+1)^3$
charged units. Only the required prefix plus a test for leftover data is read; indexes are word
operations.

Source: Maheshwari and Smid, *Introduction to Theory of Computation*, 29 August 2024,
§6.5.3, Theorem 6.5.12, pp. 222–223,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The source gives a polynomial verification bound. The cubic charge is for this
implementation. -/
theorem payload_bound {m k t} (F : Frame m k t) (hm : 0 < m) (hk : 0 < k) (ht : 0 < t)
    (s : List Bool) : (verify F s).2 ≤ 20*(4*m*(k+t)+1)^3 := by
  let N := 4*m*(k+t)
  have hkt : k+t ≤ N := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (k+t) (show 1 ≤ 4*m by omega)
  have hM : m ≤ N := by
    have := Nat.mul_le_mul_left (4*m) (show 1 ≤ k+t by omega)
    dsimp [N]; omega
  have width := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.lt_two_pow_self (n := k)).le
  have c := (certificate F hm hk ht).2.2 s
  calc (verify F s).2 ≤ t*t*(Nat.clog 2 k+4*m+14)+2 := c
       _ ≤ N*N*(N+4*N+14)+2 := by gcongr <;> omega
       _ ≤ 20*(N+1)^3 := by nlinarith [Nat.zero_le (N^3),Nat.zero_le (N^2)]

end Cslib.Complexity.FramedDomino

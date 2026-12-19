/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace GrossDyadicCrossed
open Matrix
public abbrev I := Fin 4
public abbrev V := I → ℤ
public abbrev Pair := ℤ × ℤ
public def traceT : Fin 3 → ℤ := ![1,0,1]
public def normN : Fin 3 → ℤ := ![-1,1,0]
public def u (k : Fin 3) (e : Fin 13) := (2:ℤ) ^ e.val * traceT k
public def v (k : Fin 3) (e : Fin 13) := (4:ℤ) ^ e.val * normN k
public def times (t n : ℤ) (x y : Pair) : Pair :=
  (x.1*y.1-n*x.2*y.2,x.1*y.2+x.2*y.1+t*x.2*y.2)
public def conj (t : ℤ) (x : Pair) : Pair := (x.1 + t * x.2, -x.2)
public def crossed (t n : ℤ) (i : I) (w : Pair) : Pair :=
  (![w,times t n (0,1) w,conj t w,times t n (0,1) (conj t w)]:I → Pair) i
public def entries (f : Pair
    → Pair) : V := ![(f (1, 0)).1, (f (0, 1)).1, (f (1, 0)).2, (f (0, 1)).2]
public def A (k : Fin 3) (e : Fin 13) : Matrix I I ℤ := fun i j => entries (crossed (u k e)
    (v k e) j) i
public def factors (k : Fin 3) (e : Fin 13) : I
    → ℕ := let t:=u k e; let n:=v k e; let g:=Int.gcd 2 t
  ![1,1,g,(t^2-4*n).natAbs/g]
private def leftCAt0 : Array ℤ := #[1,0,0,0,0,1,0,0,0,1,-1,0,1,-2,3,-1]
private def leftCAt1 : Array ℤ := #[1,0,0,0,0,0,1,0,0,1,-4,0,1,-1,6,-1]
private def leftCAt2 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,4,-1,2,-1,24,-2]
private def leftCAt3 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,8,-1,4,-1,96,-4]
private def leftCAt4 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,16,-1,8,-1,384,-8]
private def leftCAt5 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,32,-1,16,-1,1536,-16]
private def leftCAt6 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,64,-1,32,-1,6144,-32]
private def leftCAt7 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,128,-1,64,-1,24576,-64]
private def leftCAt8 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,256,-1,128,-1,98304,-128]
private def leftCAt9 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,512,-1,256,-1,393216,-256]
private def leftCAt10 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,1024,-1,512,-1,1572864,-512]
private def leftCAt11 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,2048,-1,1024,-1,6291456,-1024]
private def leftCAt12 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,4096,-1,2048,-1,25165824,-2048]
private def leftCAt13 : Array ℤ := #[1,0,0,0,0,-1,0,0,0,1,1,0,1,0,0,-1]
private def leftCAt14 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,0,-1,0,1,4,0]
private def leftCAt15 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,0,-1,0,1,16,0]
private def leftCAt16 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,0,-1,0,1,64,0]
private def leftCAt17 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,0,-1,0,1,256,0]
private def leftCAt18 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,0,-1,0,1,1024,0]
private def leftCAt19 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,0,-1,0,1,4096,0]
private def leftCAt20 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,0,-1,0,1,16384,0]
private def leftCAt21 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,0,-1,0,1,65536,0]
private def leftCAt22 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,0,-1,0,1,262144,0]
private def leftCAt23 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,0,-1,0,1,1048576,0]
private def leftCAt24 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,0,-1,0,1,4194304,0]
private def leftCAt25 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,0,-1,0,1,16777216,0]
private def leftCAt26 : Array ℤ := #[1,0,0,0,0,1,0,0,0,0,1,0,1,-2,1,-1]
private def leftCAt27 : Array ℤ := #[1,0,0,0,0,0,1,0,0,1,0,0,1,-1,2,-1]
private def leftCAt28 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,4,-1,2,-1,8,-2]
private def leftCAt29 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,8,-1,4,-1,32,-4]
private def leftCAt30 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,16,-1,8,-1,128,-8]
private def leftCAt31 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,32,-1,16,-1,512,-16]
private def leftCAt32 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,64,-1,32,-1,2048,-32]
private def leftCAt33 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,128,-1,64,-1,8192,-64]
private def leftCAt34 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,256,-1,128,-1,32768,-128]
private def leftCAt35 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,512,-1,256,-1,131072,-256]
private def leftCAt36 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,1024,-1,512,-1,524288,-512]
private def leftCAt37 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,2048,-1,1024,-1,2097152,-1024]
private def leftCAt38 : Array ℤ := #[1,0,0,0,0,0,1,0,1,0,4096,-1,2048,-1,8388608,-2048]
public def leftC (k : Fin 3) (e : Fin 13) : Matrix I I ℤ := fun i j =>
  ((#[leftCAt0,leftCAt1,leftCAt2,leftCAt3,leftCAt4,leftCAt5,leftCAt6,leftCAt7,leftCAt8,
    leftCAt9,leftCAt10,leftCAt11,leftCAt12,leftCAt13,leftCAt14,leftCAt15,leftCAt16,
    leftCAt17,leftCAt18,leftCAt19,leftCAt20,leftCAt21,leftCAt22,leftCAt23,leftCAt24,
    leftCAt25,leftCAt26,leftCAt27,leftCAt28,leftCAt29,leftCAt30,leftCAt31,leftCAt32,
    leftCAt33,leftCAt34,leftCAt35,leftCAt36,leftCAt37,leftCAt38] : Array
      (Array ℤ))[13*k.val+e.val]!).getD (4*i.val+j.val) 0
private def leftInvAt0 : Array ℤ := #[1,0,0,0,0,1,0,0,0,1,-1,0,1,1,-3,-1]
private def leftInvAt1 : Array ℤ := #[1,0,0,0,0,4,1,0,0,1,0,0,1,2,-1,-1]
private def leftInvAt2 : Array ℤ := #[1,0,0,0,0,16,2,-1,0,1,0,0,1,4,-1,0]
private def leftInvAt3 : Array ℤ := #[1,0,0,0,0,64,4,-1,0,1,0,0,1,8,-1,0]
private def leftInvAt4 : Array ℤ := #[1,0,0,0,0,256,8,-1,0,1,0,0,1,16,-1,0]
private def leftInvAt5 : Array ℤ := #[1,0,0,0,0,1024,16,-1,0,1,0,0,1,32,-1,0]
private def leftInvAt6 : Array ℤ := #[1,0,0,0,0,4096,32,-1,0,1,0,0,1,64,-1,0]
private def leftInvAt7 : Array ℤ := #[1,0,0,0,0,16384,64,-1,0,1,0,0,1,128,-1,0]
private def leftInvAt8 : Array ℤ := #[1,0,0,0,0,65536,128,-1,0,1,0,0,1,256,-1,0]
private def leftInvAt9 : Array ℤ := #[1,0,0,0,0,262144,256,-1,0,1,0,0,1,512,-1,0]
private def leftInvAt10 : Array ℤ := #[1,0,0,0,0,1048576,512,-1,0,1,0,0,1,1024,-1,0]
private def leftInvAt11 : Array ℤ := #[1,0,0,0,0,4194304,1024,-1,0,1,0,0,1,2048,-1,0]
private def leftInvAt12 : Array ℤ := #[1,0,0,0,0,16777216,2048,-1,0,1,0,0,1,4096,-1,0]
private def leftInvAt13 : Array ℤ := #[1,0,0,0,0,-1,0,0,0,1,1,0,1,0,0,-1]
private def leftInvAt14 : Array ℤ := #[1,0,0,0,0,-4,0,1,0,1,0,0,1,0,-1,0]
private def leftInvAt15 : Array ℤ := #[1,0,0,0,0,-16,0,1,0,1,0,0,1,0,-1,0]
private def leftInvAt16 : Array ℤ := #[1,0,0,0,0,-64,0,1,0,1,0,0,1,0,-1,0]
private def leftInvAt17 : Array ℤ := #[1,0,0,0,0,-256,0,1,0,1,0,0,1,0,-1,0]
private def leftInvAt18 : Array ℤ := #[1,0,0,0,0,-1024,0,1,0,1,0,0,1,0,-1,0]
private def leftInvAt19 : Array ℤ := #[1,0,0,0,0,-4096,0,1,0,1,0,0,1,0,-1,0]
private def leftInvAt20 : Array ℤ := #[1,0,0,0,0,-16384,0,1,0,1,0,0,1,0,-1,0]
private def leftInvAt21 : Array ℤ := #[1,0,0,0,0,-65536,0,1,0,1,0,0,1,0,-1,0]
private def leftInvAt22 : Array ℤ := #[1,0,0,0,0,-262144,0,1,0,1,0,0,1,0,-1,0]
private def leftInvAt23 : Array ℤ := #[1,0,0,0,0,-1048576,0,1,0,1,0,0,1,0,-1,0]
private def leftInvAt24 : Array ℤ := #[1,0,0,0,0,-4194304,0,1,0,1,0,0,1,0,-1,0]
private def leftInvAt25 : Array ℤ := #[1,0,0,0,0,-16777216,0,1,0,1,0,0,1,0,-1,0]
private def leftInvAt26 : Array ℤ := #[1,0,0,0,0,1,0,0,0,0,1,0,1,-2,1,-1]
private def leftInvAt27 : Array ℤ := #[1,0,0,0,0,0,1,0,0,1,0,0,1,2,-1,-1]
private def leftInvAt28 : Array ℤ := #[1,0,0,0,0,0,2,-1,0,1,0,0,1,4,-1,0]
private def leftInvAt29 : Array ℤ := #[1,0,0,0,0,0,4,-1,0,1,0,0,1,8,-1,0]
private def leftInvAt30 : Array ℤ := #[1,0,0,0,0,0,8,-1,0,1,0,0,1,16,-1,0]
private def leftInvAt31 : Array ℤ := #[1,0,0,0,0,0,16,-1,0,1,0,0,1,32,-1,0]
private def leftInvAt32 : Array ℤ := #[1,0,0,0,0,0,32,-1,0,1,0,0,1,64,-1,0]
private def leftInvAt33 : Array ℤ := #[1,0,0,0,0,0,64,-1,0,1,0,0,1,128,-1,0]
private def leftInvAt34 : Array ℤ := #[1,0,0,0,0,0,128,-1,0,1,0,0,1,256,-1,0]
private def leftInvAt35 : Array ℤ := #[1,0,0,0,0,0,256,-1,0,1,0,0,1,512,-1,0]
private def leftInvAt36 : Array ℤ := #[1,0,0,0,0,0,512,-1,0,1,0,0,1,1024,-1,0]
private def leftInvAt37 : Array ℤ := #[1,0,0,0,0,0,1024,-1,0,1,0,0,1,2048,-1,0]
private def leftInvAt38 : Array ℤ := #[1,0,0,0,0,0,2048,-1,0,1,0,0,1,4096,-1,0]
public def leftInv (k : Fin 3) (e : Fin 13) : Matrix I I ℤ := fun i j =>
  ((#[leftInvAt0,leftInvAt1,leftInvAt2,leftInvAt3,leftInvAt4,leftInvAt5,leftInvAt6,
    leftInvAt7,leftInvAt8,leftInvAt9,leftInvAt10,leftInvAt11,leftInvAt12,leftInvAt13,
    leftInvAt14,leftInvAt15,leftInvAt16,leftInvAt17,leftInvAt18,leftInvAt19,leftInvAt20,
    leftInvAt21,leftInvAt22,leftInvAt23,leftInvAt24,leftInvAt25,leftInvAt26,leftInvAt27,
    leftInvAt28,leftInvAt29,leftInvAt30,leftInvAt31,leftInvAt32,leftInvAt33,leftInvAt34,
    leftInvAt35,leftInvAt36,leftInvAt37,leftInvAt38] : Array
      (Array ℤ))[13*k.val+e.val]!).getD (4*i.val+j.val) 0
private def rightCAt0 : Array ℤ := #[1,0,-1,-2,0,1,-1,-1,0,0,1,2,0,0,0,1]
private def rightCAt1 : Array ℤ := #[1,0,-1,-4,0,1,0,-1,0,0,1,4,0,0,0,1]
private def rightCAt2 : Array ℤ := #[1,0,-1,2,0,1,0,-1,0,0,1,-2,0,0,0,1]
private def rightCAt3 : Array ℤ := #[1,0,-1,4,0,1,0,-1,0,0,1,-4,0,0,0,1]
private def rightCAt4 : Array ℤ := #[1,0,-1,8,0,1,0,-1,0,0,1,-8,0,0,0,1]
private def rightCAt5 : Array ℤ := #[1,0,-1,16,0,1,0,-1,0,0,1,-16,0,0,0,1]
private def rightCAt6 : Array ℤ := #[1,0,-1,32,0,1,0,-1,0,0,1,-32,0,0,0,1]
private def rightCAt7 : Array ℤ := #[1,0,-1,64,0,1,0,-1,0,0,1,-64,0,0,0,1]
private def rightCAt8 : Array ℤ := #[1,0,-1,128,0,1,0,-1,0,0,1,-128,0,0,0,1]
private def rightCAt9 : Array ℤ := #[1,0,-1,256,0,1,0,-1,0,0,1,-256,0,0,0,1]
private def rightCAt10 : Array ℤ := #[1,0,-1,512,0,1,0,-1,0,0,1,-512,0,0,0,1]
private def rightCAt11 : Array ℤ := #[1,0,-1,1024,0,1,0,-1,0,0,1,-1024,0,0,0,1]
private def rightCAt12 : Array ℤ := #[1,0,-1,2048,0,1,0,-1,0,0,1,-2048,0,0,0,1]
private def rightCAt13 : Array ℤ := #[1,0,0,-1,0,1,1,0,0,0,0,1,0,0,1,0]
private def rightCAt14 : Array ℤ := #[1,0,-1,0,0,1,0,-1,0,0,1,0,0,0,0,1]
private def rightCAt15 : Array ℤ := #[1,0,-1,0,0,1,0,-1,0,0,1,0,0,0,0,1]
private def rightCAt16 : Array ℤ := #[1,0,-1,0,0,1,0,-1,0,0,1,0,0,0,0,1]
private def rightCAt17 : Array ℤ := #[1,0,-1,0,0,1,0,-1,0,0,1,0,0,0,0,1]
private def rightCAt18 : Array ℤ := #[1,0,-1,0,0,1,0,-1,0,0,1,0,0,0,0,1]
private def rightCAt19 : Array ℤ := #[1,0,-1,0,0,1,0,-1,0,0,1,0,0,0,0,1]
private def rightCAt20 : Array ℤ := #[1,0,-1,0,0,1,0,-1,0,0,1,0,0,0,0,1]
private def rightCAt21 : Array ℤ := #[1,0,-1,0,0,1,0,-1,0,0,1,0,0,0,0,1]
private def rightCAt22 : Array ℤ := #[1,0,-1,0,0,1,0,-1,0,0,1,0,0,0,0,1]
private def rightCAt23 : Array ℤ := #[1,0,-1,0,0,1,0,-1,0,0,1,0,0,0,0,1]
private def rightCAt24 : Array ℤ := #[1,0,-1,0,0,1,0,-1,0,0,1,0,0,0,0,1]
private def rightCAt25 : Array ℤ := #[1,0,-1,0,0,1,0,-1,0,0,1,0,0,0,0,1]
private def rightCAt26 : Array ℤ := #[1,-1,0,0,0,0,1,-1,0,1,0,0,0,0,0,1]
private def rightCAt27 : Array ℤ := #[1,0,-1,0,0,1,0,-1,0,0,1,0,0,0,0,1]
private def rightCAt28 : Array ℤ := #[1,0,-1,2,0,1,0,-1,0,0,1,-2,0,0,0,1]
private def rightCAt29 : Array ℤ := #[1,0,-1,4,0,1,0,-1,0,0,1,-4,0,0,0,1]
private def rightCAt30 : Array ℤ := #[1,0,-1,8,0,1,0,-1,0,0,1,-8,0,0,0,1]
private def rightCAt31 : Array ℤ := #[1,0,-1,16,0,1,0,-1,0,0,1,-16,0,0,0,1]
private def rightCAt32 : Array ℤ := #[1,0,-1,32,0,1,0,-1,0,0,1,-32,0,0,0,1]
private def rightCAt33 : Array ℤ := #[1,0,-1,64,0,1,0,-1,0,0,1,-64,0,0,0,1]
private def rightCAt34 : Array ℤ := #[1,0,-1,128,0,1,0,-1,0,0,1,-128,0,0,0,1]
private def rightCAt35 : Array ℤ := #[1,0,-1,256,0,1,0,-1,0,0,1,-256,0,0,0,1]
private def rightCAt36 : Array ℤ := #[1,0,-1,512,0,1,0,-1,0,0,1,-512,0,0,0,1]
private def rightCAt37 : Array ℤ := #[1,0,-1,1024,0,1,0,-1,0,0,1,-1024,0,0,0,1]
private def rightCAt38 : Array ℤ := #[1,0,-1,2048,0,1,0,-1,0,0,1,-2048,0,0,0,1]
public def rightC (k : Fin 3) (e : Fin 13) : Matrix I I ℤ := fun i j =>
  ((#[rightCAt0,rightCAt1,rightCAt2,rightCAt3,rightCAt4,rightCAt5,rightCAt6,rightCAt7,
    rightCAt8,rightCAt9,rightCAt10,rightCAt11,rightCAt12,rightCAt13,rightCAt14,rightCAt15,
    rightCAt16,rightCAt17,rightCAt18,rightCAt19,rightCAt20,rightCAt21,rightCAt22,
    rightCAt23,rightCAt24,rightCAt25,rightCAt26,rightCAt27,rightCAt28,rightCAt29,
    rightCAt30,rightCAt31,rightCAt32,rightCAt33,rightCAt34,rightCAt35,rightCAt36,
    rightCAt37,rightCAt38] : Array (Array ℤ))[13*k.val+e.val]!).getD (4*i.val+j.val) 0
private def rightInvAt0 : Array ℤ := #[1,0,1,0,0,1,1,-1,0,0,1,-2,0,0,0,1]
private def rightInvAt1 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,-4,0,0,0,1]
private def rightInvAt2 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,2,0,0,0,1]
private def rightInvAt3 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,4,0,0,0,1]
private def rightInvAt4 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,8,0,0,0,1]
private def rightInvAt5 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,16,0,0,0,1]
private def rightInvAt6 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,32,0,0,0,1]
private def rightInvAt7 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,64,0,0,0,1]
private def rightInvAt8 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,128,0,0,0,1]
private def rightInvAt9 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,256,0,0,0,1]
private def rightInvAt10 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,512,0,0,0,1]
private def rightInvAt11 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,1024,0,0,0,1]
private def rightInvAt12 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,2048,0,0,0,1]
private def rightInvAt13 : Array ℤ := #[1,0,1,0,0,1,0,-1,0,0,0,1,0,0,1,0]
private def rightInvAt14 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,0,0,0,0,1]
private def rightInvAt15 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,0,0,0,0,1]
private def rightInvAt16 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,0,0,0,0,1]
private def rightInvAt17 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,0,0,0,0,1]
private def rightInvAt18 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,0,0,0,0,1]
private def rightInvAt19 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,0,0,0,0,1]
private def rightInvAt20 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,0,0,0,0,1]
private def rightInvAt21 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,0,0,0,0,1]
private def rightInvAt22 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,0,0,0,0,1]
private def rightInvAt23 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,0,0,0,0,1]
private def rightInvAt24 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,0,0,0,0,1]
private def rightInvAt25 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,0,0,0,0,1]
private def rightInvAt26 : Array ℤ := #[1,0,1,0,0,0,1,0,0,1,0,1,0,0,0,1]
private def rightInvAt27 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,0,0,0,0,1]
private def rightInvAt28 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,2,0,0,0,1]
private def rightInvAt29 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,4,0,0,0,1]
private def rightInvAt30 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,8,0,0,0,1]
private def rightInvAt31 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,16,0,0,0,1]
private def rightInvAt32 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,32,0,0,0,1]
private def rightInvAt33 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,64,0,0,0,1]
private def rightInvAt34 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,128,0,0,0,1]
private def rightInvAt35 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,256,0,0,0,1]
private def rightInvAt36 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,512,0,0,0,1]
private def rightInvAt37 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,1024,0,0,0,1]
private def rightInvAt38 : Array ℤ := #[1,0,1,0,0,1,0,1,0,0,1,2048,0,0,0,1]
public def rightInv (k : Fin 3) (e : Fin 13) : Matrix I I ℤ := fun i j =>
  ((#[rightInvAt0,rightInvAt1,rightInvAt2,rightInvAt3,rightInvAt4,rightInvAt5,rightInvAt6,
    rightInvAt7,rightInvAt8,rightInvAt9,rightInvAt10,rightInvAt11,rightInvAt12,
    rightInvAt13,rightInvAt14,rightInvAt15,rightInvAt16,rightInvAt17,rightInvAt18,
    rightInvAt19,rightInvAt20,rightInvAt21,rightInvAt22,rightInvAt23,rightInvAt24,
    rightInvAt25,rightInvAt26,rightInvAt27,rightInvAt28,rightInvAt29,rightInvAt30,
    rightInvAt31,rightInvAt32,rightInvAt33,rightInvAt34,rightInvAt35,rightInvAt36,
    rightInvAt37,rightInvAt38] : Array (Array ℤ))[13*k.val+e.val]!).getD (4*i.val+j.val) 0
private def same (a b : Matrix I I ℤ) := (List.finRange 4).all fun i =>
  (List.finRange 4).all fun j => decide (a i j=b i j)
private lemma meq {a b : Matrix I I ℤ} (h : same a b = true) : a = b := by
  ext i j; simp only [same,List.all_eq_true,decide_eq_true_eq] at h
  exact h i (List.mem_finRange _) j (List.mem_finRange _)
public def diag (k : Fin 3) (e : Fin 13) : Matrix I I ℤ := diagonal fun j => (factors k e j:ℤ)
private lemma eqs (k : Fin 3) (e : Fin 13) :
    leftC k e*leftInv k e=1 ∧ leftInv k e*leftC k e=1 ∧ rightC k e*rightInv k e=1 ∧
    rightInv k e*rightC k e=1 ∧ leftC k e*A k e*rightC k e=diag k e := by
  refine ⟨meq ?_,meq ?_,meq ?_,meq ?_,meq ?_⟩
  · exact (by decide +kernel : ∀ k e,same (leftC k e*leftInv k e) (1)=true) k e
  · exact (by decide +kernel : ∀ k e,same (leftInv k e*leftC k e) (1)=true) k e
  · exact (by decide +kernel : ∀ k e,same (rightC k e*rightInv k e) (1)=true) k e
  · exact (by decide +kernel : ∀ k e,same (rightInv k e*rightC k e) (1)=true) k e
  · exact (by decide +kernel : ∀ k e,same (leftC k e*A k e*rightC k e) (diag k e)=true) k e
public def classOf (k : Fin 3) (e : Fin 13) (x : V) (i : I) : ZMod (factors k e i) :=
  (((leftC k e).mulVec x i:ℤ):ZMod (factors k e i))
private lemma quotient (k : Fin 3) (e : Fin 13) : Function.Surjective (classOf k e) ∧
    ∀ x:V,classOf k e x=0 ↔ ∃ a:V,(A k e).mulVec a=x := by
  obtain ⟨l,li,r,_,g⟩:=eqs k e
  constructor
  · intro z; refine ⟨(leftInv k e).mulVec (fun i => (z i).cast),?_⟩
    ext i; simp only [classOf,Matrix.mulVec_mulVec,l,Matrix.one_mulVec]
    exact ZMod.intCast_zmod_cast ..
  · intro x; have cond : classOf k e x=0 ↔ ∀ i:I,(factors k e i:ℤ)∣(leftC k e).mulVec x i := by
      simp only [funext_iff,classOf,Pi.zero_apply,ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [cond]; constructor
    · intro h; choose y hy using h; refine ⟨(rightC k e).mulVec y,?_⟩
      have eq : (leftC k e).mulVec x=(diag k e).mulVec y := by
        ext i; simpa [diag,Matrix.mulVec_diagonal] using hy i
      rw [←g,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec] at eq
      have inj : Function.Injective (leftC k e).mulVec := by
        intro a b h; have q:=congrArg (leftInv k e).mulVec h
        simpa only [Matrix.mulVec_mulVec,li,Matrix.one_mulVec] using q
      apply inj; simpa only [Matrix.mulVec_mulVec,Matrix.mul_assoc] using eq.symm
    · rintro ⟨a,rfl⟩ i; refine ⟨(rightInv k e).mulVec a i,?_⟩
      have h:=congrFun (congrArg (fun M:Matrix I I ℤ => M.mulVec ((rightInv k e).mulVec a)) g) i
      simpa only [Matrix.mulVec_mulVec,Matrix.mul_assoc,r,Matrix.mul_one,diag,
        Matrix.mulVec_diagonal] using h
end GrossDyadicCrossed
open GrossDyadicCrossed

/-- **Three crossed endomorphism lattices at dyadic conductors.**
Let $w^2-Tw+N=0$ with $(T,N)=(1,-1),(0,1),(1,0)$. For $0\le e\le12$ consider
$O=\mathbb Z[2^ew]$, conjugation $\tau$ and the sublattice $O+O\tau$ of the integral
endomorphisms of $O$. Put $u=2^eT$, $v=4^eN$ and $g=\gcd(2,u)$. Integral changes of basis
give the invariant factors $1,1,g,|u^2-4v|/g$. Thus the quotient is the product of the
cyclic groups of these orders. Its cardinality is $4^e|T^2-4N|$ in all 39 cases.

Source: Benedict H. Gross, *Heegner Points and Representation Theory*,
[§11, “Local test vectors”, pp. 15–16](https://people.math.harvard.edu/~gross/preprints/heegner.pdf#page=16). -/
public theorem three_crossed_endomorphism_lattices_at_dyadic_conductors :
    (∀ (k:Fin 3) (e:Fin 13),leftC k e*leftInv k e=1 ∧ leftInv k e*leftC k e=1 ∧
      rightC k e*rightInv k e=1 ∧ rightInv k e*rightC k e=1 ∧ leftC k e*A k e*rightC k e=diag k e) ∧
    (∀ (k:Fin 3) (e:Fin 13),Function.Surjective (classOf k e) ∧
      ∀ x:V,classOf k e x=0 ↔ ∃ a:V,(A k e).mulVec a=x) ∧
    (∀ (k:Fin 3) (e:Fin 13),(∏ i:I,factors k e i)=4^e.val*((traceT k)^2-4*normN k).natAbs ∧
      factors k e 2∣factors k e 3) := ⟨eqs,quotient,by decide +kernel⟩
end MetaMathlibExt

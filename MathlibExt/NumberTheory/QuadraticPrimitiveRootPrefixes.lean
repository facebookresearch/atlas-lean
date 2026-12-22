/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Primality
import Mathlib.Tactic

namespace MetaMathlibExt
namespace QuadraticRootRuns
open Finset Mathlib.Tactic.Primality
private lemma powerOne (a m n : ℕ) (hm : 1 < m) :
    powMod a n m=1 ↔ (a:ZMod m)^n=1 := by
  have e := ZMod.natCast_eq_natCast_iff' (a^n) 1 m
  simpa only [powMod_def,Nat.cast_pow,Nat.cast_one,Nat.mod_eq_of_lt hm] using e.symm
private lemma cert {a p d : ℕ} (hp : 1 < p) (s : List ℕ)
    (fac : s.prod = d) (all : ∀ q ∈ s, q.Prime)
    (ok : powMod a d p = 1 ∧ s.all (fun q => powMod a (d / q) p != 1) = true) :
    orderOf (a:ZMod p)=d := by
  apply orderOf_eq_of_pow_and_pow_div_prime ((powerOne _ _ _ hp).mp ok.1)
  intro q h hd
  obtain ⟨r,hr,dv⟩ := h.prime.dvd_prod_iff.mp (fac.symm ▸ hd)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq h (all r hr)).mp dv
  exact fun e => (bne_iff_ne.mp (List.all_eq_true.mp ok.2 _ hr)) ((powerOne _ _ _ hp).mpr e)
/-- The two quadratic prime-value sequences. -/
public def value (large : Bool) (n : ℕ) := if large then 326*n^2+3 else 10*n^2+7
private def g (large : Bool) := if large then 326 else 10
private def stop (large : Bool) := if large then 2375 else 27
private def cval (k : ℕ) : ℕ := if k≤27 then value false k else value true (k-28)
private def base (k : ℕ) := if k≤27 then 10 else 326
private lemma p1049 : Nat.Prime 1049 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 131] }])
private lemma p1063 : Nat.Prime 1063 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 59] }])
private lemma p1091 : Nat.Prime 1091 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 109] }])
private lemma p1093 : Nat.Prime 1093 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 13] }])
private lemma p1123 : Nat.Prime 1123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 17] }])
private lemma p1163 : Nat.Prime 1163 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 83] }])
private lemma p1229 : Nat.Prime 1229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 307] }])
private lemma p1259 : Nat.Prime 1259 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 37] }])
private lemma p1399 : Nat.Prime 1399 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 233] }])
private lemma p1423 : Nat.Prime 1423 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 79] }])
private lemma p1481 : Nat.Prime 1481 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 37] }])
private lemma p1489 : Nat.Prime 1489 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 31] }])
private lemma p1669 : Nat.Prime 1669 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 139] }])
private lemma p1889 : Nat.Prime 1889 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 59] }])
private lemma p2003 : Nat.Prime 2003 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 11, 13] }])
private lemma p2179 : Nat.Prime 2179 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 11] }])
private lemma p2437 : Nat.Prime 2437 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 29] }])
private lemma p2467 : Nat.Prime 2467 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 137] }])
private lemma p2633 : Nat.Prime 2633 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 47] }])
private lemma p2677 : Nat.Prime 2677 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 223] }])
private lemma p2689 : Nat.Prime 2689 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 7] }])
private lemma p2719 : Nat.Prime 2719 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 151] }])
private lemma p2777 : Nat.Prime 2777 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 347] }])
private lemma p2897 : Nat.Prime 2897 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 181] }])
private lemma p2917 : Nat.Prime 2917 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3] }])
private lemma p3049 : Nat.Prime 3049 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 127] }])
private lemma p3121 : Nat.Prime 3121 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 13] }])
private lemma p3181 : Nat.Prime 3181 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 53] }])
private lemma p3343 : Nat.Prime 3343 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 557] }])
private lemma p3373 : Nat.Prime 3373 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 281] }])
private lemma p3449 : Nat.Prime 3449 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 431] }])
private lemma p3511 : Nat.Prime 3511 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 13] }])
private lemma p3527 : Nat.Prime 3527 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 41, 43] }])
private lemma p3673 : Nat.Prime 3673 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17] }])
private lemma p4007 : Nat.Prime 4007 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 2003] }]) [p2003]
private lemma p4111 : Nat.Prime 4111 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 3, 5, 137] }])
private lemma p4219 : Nat.Prime 4219 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 37] }])
private lemma p2393 : Nat.Prime 2393 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 23] }])
private lemma p4787 : Nat.Prime 4787 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2393] }]) [p2393]
private lemma p5209 : Nat.Prime 5209 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 7, 31] }])
private lemma p5479 : Nat.Prime 5479 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 83] }])
private lemma p5563 : Nat.Prime 5563 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 103] }])
private lemma p5591 : Nat.Prime 5591 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 13, 43] }])
private lemma p5953 : Nat.Prime 5953 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 31] }])
private lemma p6037 : Nat.Prime 6037 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 503] }])
private lemma p6337 : Nat.Prime 6337 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 11] }])
private lemma p6361 : Nat.Prime 6361 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 5, 53] }])
private lemma p6397 : Nat.Prime 6397 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 41] }])
private lemma p7127 : Nat.Prime 7127 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 509] }])
private lemma p7211 : Nat.Prime 7211 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 103] }])
private lemma p7591 : Nat.Prime 7591 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 11, 23] }])
private lemma p7877 : Nat.Prime 7877 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 179] }])
private lemma p8087 : Nat.Prime 8087 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 311] }])
private lemma p8171 : Nat.Prime 8171 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19, 43] }])
private lemma p8537 : Nat.Prime 8537 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 97] }])
private lemma p1087 : Nat.Prime 1087 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 181] }])
private lemma p4349 : Nat.Prime 4349 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1087] }]) [p1087]
private lemma p8699 : Nat.Prime 8699 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 4349] }]) [p4349]
private lemma p9431 : Nat.Prime 9431 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 23, 41] }])
private lemma p9767 : Nat.Prime 9767 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 257] }])
private lemma p10891 : Nat.Prime 10891 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 11] }])
private lemma p11117 : Nat.Prime 11117 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 397] }])
private lemma p1409 : Nat.Prime 1409 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11] }])
private lemma p11273 : Nat.Prime 11273 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1409] }]) [p1409]
private lemma p11933 : Nat.Prime 11933 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 157] }])
private lemma p12281 : Nat.Prime 12281 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 307] }])
private lemma p13159 : Nat.Prime 13159 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 43] }])
private lemma p13217 : Nat.Prime 13217 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 59] }])
private lemma p2333 : Nat.Prime 2333 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 53] }])
private lemma p13999 : Nat.Prime 13999 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 2333] }]) [p2333]
private lemma p14221 : Nat.Prime 14221 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 79] }])
private lemma p15541 : Nat.Prime 15541 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 7, 37] }])
private lemma p7883 : Nat.Prime 7883 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 563] }])
private lemma p15767 : Nat.Prime 15767 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7883] }]) [p7883]
private lemma p16007 : Nat.Prime 16007 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 53, 151] }])
private lemma p16301 : Nat.Prime 16301 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 163] }])
private lemma p17737 : Nat.Prime 17737 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 739] }])
private lemma p17981 : Nat.Prime 17981 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 29, 31] }])
private lemma p18253 : Nat.Prime 18253 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13] }])
private lemma p18289 : Nat.Prime 18289 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 127] }])
private lemma p2411 : Nat.Prime 2411 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 241] }])
private lemma p19289 : Nat.Prime 19289 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 2411] }]) [p2411]
private lemma p22093 : Nat.Prime 22093 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 263] }])
private lemma p22303 : Nat.Prime 22303 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 59] }])
private lemma p24889 : Nat.Prime 24889 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 17, 61] }])
private lemma p1559 : Nat.Prime 1559 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 19, 41] }])
private lemma p3119 : Nat.Prime 3119 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 1559] }]) [p1559]
private lemma p24953 : Nat.Prime 24953 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3119] }]) [p3119]
private lemma p31543 : Nat.Prime 31543 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 751] }])
private lemma p32797 : Nat.Prime 32797 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 911] }])
private lemma p34127 : Nat.Prime 34127 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 113, 151] }])
private lemma p34361 : Nat.Prime 34361 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 859] }])
private lemma p8647 : Nat.Prime 8647 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 131] }])
private lemma p34589 : Nat.Prime 34589 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 8647] }]) [p8647]
private lemma p34897 : Nat.Prime 34897 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 727] }])
private lemma p35993 : Nat.Prime 35993 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 409] }])
private lemma p18233 : Nat.Prime 18233 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 43, 53] }])
private lemma p36467 : Nat.Prime 36467 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 18233] }]) [p18233]
private lemma p1723 : Nat.Prime 1723 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 41] }])
private lemma p37907 : Nat.Prime 37907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 1723] }]) [p1723]
private lemma p39161 : Nat.Prime 39161 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11, 89] }])
private lemma p39233 : Nat.Prime 39233 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 613] }])
private lemma p41729 : Nat.Prime 41729 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 163] }])
private lemma p1523 : Nat.Prime 1523 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 761] }])
private lemma p45691 : Nat.Prime 45691 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 1523] }]) [p1523]
private lemma p1553 : Nat.Prime 1553 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 97] }])
private lemma p49697 : Nat.Prime 49697 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1553] }]) [p1553]
private lemma p2269 : Nat.Prime 2269 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7] }])
private lemma p49919 : Nat.Prime 49919 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 11, 2269] }]) [p2269]
private lemma p1499 : Nat.Prime 1499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 107] }])
private lemma p2999 : Nat.Prime 2999 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 1499] }]) [p1499]
private lemma p59981 : Nat.Prime 59981 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 2999] }]) [p2999]
private lemma p2687 : Nat.Prime 2687 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 17, 79] }])
private lemma p64489 : Nat.Prime 64489 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 2687] }]) [p2687]
private lemma p67307 : Nat.Prime 67307 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 73, 461] }])
private lemma p75041 : Nat.Prime 75041 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 67] }])
private lemma p75553 : Nat.Prime 75553 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 787] }])
private lemma p76913 : Nat.Prime 76913 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 19, 23] }])
private lemma p78059 : Nat.Prime 78059 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 1259] }]) [p1259]
private lemma p1327 : Nat.Prime 1327 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 17] }])
private lemma p7963 : Nat.Prime 7963 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1327] }]) [p1327]
private lemma p79631 : Nat.Prime 79631 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 7963] }]) [p7963]
private lemma p83471 : Nat.Prime 83471 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 17, 491] }])
private lemma p91121 : Nat.Prime 91121 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 17, 67] }])
private lemma p114073 : Nat.Prime 114073 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 97] }])
private lemma p114467 : Nat.Prime 114467 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 43] }])
private lemma p119429 : Nat.Prime 119429 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 73, 409] }])
private lemma p2593 : Nat.Prime 2593 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3] }])
private lemma p134837 : Nat.Prime 134837 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 2593] }]) [p2593]
private lemma p1993 : Nat.Prime 1993 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 83] }])
private lemma p139511 : Nat.Prime 139511 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 1993] }]) [p1993]
private lemma p144289 : Nat.Prime 144289 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 167] }])
private lemma p24691 : Nat.Prime 24691 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 823] }])
private lemma p148147 : Nat.Prime 148147 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 24691] }]) [p24691]
private lemma p37181 : Nat.Prime 37181 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 13] }])
private lemma p74363 : Nat.Prime 74363 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 37181] }]) [p37181]
private lemma p148727 : Nat.Prime 148727 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 74363] }]) [p74363]
private lemma p151631 : Nat.Prime 151631 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 59, 257] }])
private lemma p152029 : Nat.Prime 152029 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 41, 103] }])
private lemma p21521 : Nat.Prime 21521 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 269] }])
private lemma p172169 : Nat.Prime 172169 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 21521] }]) [p21521]
private lemma p186793 : Nat.Prime 186793 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 43, 181] }])
private lemma p206083 : Nat.Prime 206083 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 107] }])
private lemma p6521 : Nat.Prime 6521 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 163] }])
private lemma p208673 : Nat.Prime 208673 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 6521] }]) [p6521]
private lemma p217157 : Nat.Prime 217157 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 233] }])
private lemma p219433 : Nat.Prime 219433 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 41, 223] }])
private lemma p111029 : Nat.Prime 111029 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 41, 677] }])
private lemma p222059 : Nat.Prime 222059 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 111029] }]) [p111029]
private lemma p230081 : Nat.Prime 230081 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 719] }])
private lemma p16763 : Nat.Prime 16763 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 29] }])
private lemma p234683 : Nat.Prime 234683 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 16763] }]) [p16763]
private lemma p245591 : Nat.Prime 245591 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 41, 599] }])
private lemma p7541 : Nat.Prime 7541 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13, 29] }])
private lemma p45247 : Nat.Prime 45247 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7541] }]) [p7541]
private lemma p271483 : Nat.Prime 271483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 45247] }]) [p45247]
private lemma p310829 : Nat.Prime 310829 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 17, 653] }])
private lemma p315569 : Nat.Prime 315569 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 163] }])
private lemma p1117 : Nat.Prime 1117 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31] }])
private lemma p6703 : Nat.Prime 6703 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1117] }]) [p1117]
private lemma p26813 : Nat.Prime 26813 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 6703] }]) [p6703]
private lemma p321757 : Nat.Prime 321757 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 26813] }]) [p26813]
private lemma p331841 : Nat.Prime 331841 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 17, 61] }])
private lemma p171263 : Nat.Prime 171263 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 13, 941] }])
private lemma p342527 : Nat.Prime 342527 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 171263] }]) [p171263]
private lemma p10781 : Nat.Prime 10781 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 5, 7, 11] }])
private lemma p388117 : Nat.Prime 388117 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 10781] }]) [p10781]
private lemma p18013 : Nat.Prime 18013 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 79] }])
private lemma p108079 : Nat.Prime 108079 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 18013] }]) [p18013]
private lemma p432317 : Nat.Prime 432317 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 108079] }]) [p108079]
private lemma p484151 : Nat.Prime 484151 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 23, 421] }])
private lemma p9343 : Nat.Prime 9343 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 173] }])
private lemma p504523 : Nat.Prime 504523 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 9343] }]) [p9343]
private lemma p1487 : Nat.Prime 1487 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 743] }])
private lemma p624541 : Nat.Prime 624541 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 7, 1487] }]) [p1487]
private lemma p752251 : Nat.Prime 752251 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 17, 59] }])
private lemma p66089 : Nat.Prime 66089 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 751] }])
private lemma p793069 : Nat.Prime 793069 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 66089] }]) [p66089]
private lemma p1913 : Nat.Prime 1913 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 239] }])
private lemma p883807 : Nat.Prime 883807 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 11, 1913] }]) [p1913]
private lemma p99289 : Nat.Prime 99289 := by
  primality (cert := .witnesses [.lucas { root := 26, primeFactors := [2, 3, 7, 197] }])
private lemma p992891 : Nat.Prime 992891 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 99289] }]) [p99289]
private lemma p2837 : Nat.Prime 2837 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 709] }])
private lemma p1072387 : Nat.Prime 1072387 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 2837] }]) [p2837]
private lemma p1227983 : Nat.Prime 1227983 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 239, 367] }])
private lemma p1394669 : Nat.Prime 1394669 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 29, 1093] }]) [p1093]
private lemma p1432957 : Nat.Prime 1432957 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 2437] }]) [p2437]
private lemma p839633 : Nat.Prime 839633 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 97, 541] }])
private lemma p1679267 : Nat.Prime 1679267 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 839633] }]) [p839633]
private lemma p1069 : Nat.Prime 1069 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 89] }])
private lemma p12829 : Nat.Prime 12829 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1069] }]) [p1069]
private lemma p1693429 : Nat.Prime 1693429 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 11, 12829] }]) [p12829]
private lemma p19913 : Nat.Prime 19913 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19, 131] }])
private lemma p1712519 : Nat.Prime 1712519 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 43, 19913] }]) [p19913]
private lemma p1738067 : Nat.Prime 1738067 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 199, 397] }])
private lemma p2044673 : Nat.Prime 2044673 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 163] }])
private lemma p2273 : Nat.Prime 2273 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 71] }])
private lemma p2186627 : Nat.Prime 2186627 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 37, 2273] }]) [p2273]
private lemma p2212277 : Nat.Prime 2212277 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 137, 367] }])
private lemma p133097 : Nat.Prime 133097 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 127, 131] }])
private lemma p2395747 : Nat.Prime 2395747 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 133097] }]) [p133097]
private lemma p3517 : Nat.Prime 3517 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 293] }])
private lemma p2426731 : Nat.Prime 2426731 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 23,
    3517] }]) [p3517]
private lemma p423457 : Nat.Prime 423457 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 401] }])
private lemma p2540743 : Nat.Prime 2540743 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 423457] }]) [p423457]
private lemma p3911 : Nat.Prime 3911 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 17, 23] }])
private lemma p7823 : Nat.Prime 7823 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3911] }]) [p3911]
private lemma p2769343 : Nat.Prime 2769343 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 59, 7823] }]) [p7823]
private lemma p1979 : Nat.Prime 1979 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 43] }])
private lemma p2948711 : Nat.Prime 2948711 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 5, 149, 1979] }]) [p1979]
private lemma p2239 : Nat.Prime 2239 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 373] }])
private lemma p3358501 : Nat.Prime 3358501 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 2239] }]) [p2239]
private lemma p3406873 : Nat.Prime 3406873 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 2897] }]) [p2897]
private lemma p3531559 : Nat.Prime 3531559 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 23, 157, 163] }])
private lemma p3845497 : Nat.Prime 3845497 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 163, 983] }])
private lemma p10949 : Nat.Prime 10949 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 17, 23] }])
private lemma p4094927 : Nat.Prime 4094927 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 17, 10949] }]) [p10949]
private lemma p1697 : Nat.Prime 1697 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 53] }])
private lemma p33941 : Nat.Prime 33941 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 1697] }]) [p1697]
private lemma p2307989 : Nat.Prime 2307989 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 33941] }]) [p33941]
private lemma p4615979 : Nat.Prime 4615979 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2307989] }]) [p2307989]
private lemma p4710701 : Nat.Prime 4710701 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 17, 163] }])
private lemma p4738451 : Nat.Prime 4738451 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 97, 977] }])
private lemma p108959 : Nat.Prime 108959 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 157, 347] }])
private lemma p4794197 : Nat.Prime 4794197 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 108959] }]) [p108959]
private lemma p4822193 : Nat.Prime 4822193 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 43, 163] }])
private lemma p1483 : Nat.Prime 1483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 19] }])
private lemma p5418883 : Nat.Prime 5418883 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 29, 1483] }]) [p1483]
private lemma p29221 : Nat.Prime 29221 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 487] }])
private lemma p2279239 : Nat.Prime 2279239 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 29221] }]) [p29221]
private lemma p9116957 : Nat.Prime 9116957 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2279239] }]) [p2279239]
private lemma p11188973 : Nat.Prime 11188973 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 131, 163] }])
private lemma p6151 : Nat.Prime 6151 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 41] }])
private lemma p1328617 : Nat.Prime 1328617 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 6151] }]) [p6151]
private lemma p13286171 : Nat.Prime 13286171 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 1328617] }]) [p1328617]
private lemma p1931 : Nat.Prime 1931 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 193] }])
private lemma p3863 : Nat.Prime 3863 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1931] }]) [p1931]
private lemma p13566857 : Nat.Prime 13566857 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 439, 3863] }]) [p3863]
private lemma p13708301 : Nat.Prime 13708301 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 29, 163] }])
private lemma p2399 : Nat.Prime 2399 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 11, 109] }])
private lemma p4799 : Nat.Prime 4799 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 2399] }]) [p2399]
private lemma p15212831 : Nat.Prime 15212831 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 317, 4799] }]) [p4799]
private lemma p6571 : Nat.Prime 6571 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 73] }])
private lemma p17058317 : Nat.Prime 17058317 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 59, 6571] }]) [p6571]
private lemma p17804531 : Nat.Prime 17804531 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 23, 199, 389] }])
private lemma p18183629 : Nat.Prime 18183629 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 163, 167] }])
private lemma p2081 : Nat.Prime 2081 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 13] }])
private lemma p19457351 : Nat.Prime 19457351 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 11, 17,
    2081] }]) [p2081]
private lemma p21360173 : Nat.Prime 21360173 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 163, 181] }])
private lemma p22799789 : Nat.Prime 22799789 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 17, 163] }])
private lemma p23537201 : Nat.Prime 23537201 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 19, 163] }])
private lemma p1451 : Nat.Prime 1451 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 29] }])
private lemma p4217 : Nat.Prime 4217 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 31] }])
private lemma p24475469 : Nat.Prime 24475469 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1451,
    4217] }]) [p1451, p4217]
private lemma p18143 : Nat.Prime 18143 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 47, 193] }])
private lemma p24855911 : Nat.Prime 24855911 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 137,
    18143] }]) [p18143]
private lemma p15599609 : Nat.Prime 15599609 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 19, 6037] }]) [p6037]
private lemma p31199219 : Nat.Prime 31199219 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 15599609] }]) [p15599609]
private lemma p985969 : Nat.Prime 985969 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 41, 167] }])
private lemma p33522947 : Nat.Prime 33522947 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 985969] }]) [p985969]
private lemma p39136301 : Nat.Prime 39136301 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 163] }])
private lemma p2027 : Nat.Prime 2027 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1013] }])
private lemma p16217 : Nat.Prime 16217 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 2027] }]) [p2027]
private lemma p486511 : Nat.Prime 486511 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 16217] }]) [p16217]
private lemma p42812969 : Nat.Prime 42812969 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 486511] }]) [p486511]
private lemma p1427 : Nat.Prime 1427 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 31] }])
private lemma p45355769 : Nat.Prime 45355769 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 29, 137, 1427] }]) [p1427]
private lemma p5231 : Nat.Prime 5231 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 523] }])
private lemma p2050553 : Nat.Prime 2050553 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 5231] }]) [p5231]
private lemma p28707743 : Nat.Prime 28707743 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 2050553] }]) [p2050553]
private lemma p57415487 : Nat.Prime 57415487 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 28707743] }]) [p28707743]
private lemma p1129 : Nat.Prime 1129 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 47] }])
private lemma p9630371 : Nat.Prime 9630371 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 853, 1129] }]) [p1129]
private lemma p77042969 : Nat.Prime 77042969 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 9630371] }]) [p9630371]
private lemma p79870001 : Nat.Prime 79870001 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 163] }])
private lemma p86862701 : Nat.Prime 86862701 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 73, 163] }])
private lemma p95267 : Nat.Prime 95267 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 23, 109] }])
private lemma p4763351 : Nat.Prime 4763351 := by
  primality (cert := .witnesses [.lucas { root := 26, primeFactors := [2, 5, 95267] }]) [p95267]
private lemma p95267021 : Nat.Prime 95267021 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 4763351] }]) [p4763351]
private lemma p92177 : Nat.Prime 92177 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 7, 823] }])
private lemma p97523267 : Nat.Prime 97523267 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 92177] }]) [p92177]
private lemma p10273 : Nat.Prime 10273 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 107] }])
private lemma p100572671 : Nat.Prime 100572671 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 11, 89,
    10273] }]) [p10273]
private lemma p8741 : Nat.Prime 8741 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19, 23] }])
private lemma p17483 : Nat.Prime 17483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 8741] }]) [p8741]
private lemma p103149701 : Nat.Prime 103149701 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 59, 17483] }]) [p17483]
private lemma p96553 : Nat.Prime 96553 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 149] }])
private lemma p111615269 : Nat.Prime 111615269 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 96553] }]) [p96553]
private lemma p119435969 : Nat.Prime 119435969 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 107, 163] }])
private lemma p24971 : Nat.Prime 24971 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 227] }])
private lemma p131297519 : Nat.Prime 131297519 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 11, 239,
    24971] }]) [p24971]
private lemma p142194029 : Nat.Prime 142194029 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 163, 467] }])
private lemma p1901 : Nat.Prime 1901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19] }])
private lemma p1783139 : Nat.Prime 1783139 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 67, 1901] }]) [p1901]
private lemma p142651121 : Nat.Prime 142651121 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 1783139] }]) [p1783139]
private lemma p147107501 : Nat.Prime 147107501 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19, 163] }])
private lemma p153366701 : Nat.Prime 153366701 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 97, 163] }])
private lemma p38461 : Nat.Prime 38461 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 641] }])
private lemma p1615363 : Nat.Prime 1615363 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 38461] }]) [p38461]
private lemma p161536301 : Nat.Prime 161536301 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 1615363] }]) [p1615363]
private lemma p176300801 : Nat.Prime 176300801 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 13, 163] }])
private lemma p4539877 : Nat.Prime 4539877 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 163, 211] }])
private lemma p181595081 : Nat.Prime 181595081 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 4539877] }]) [p4539877]
private lemma p2347 : Nat.Prime 2347 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 23] }])
private lemma p4391 : Nat.Prime 4391 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 439] }])
private lemma p206113541 : Nat.Prime 206113541 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 2347,
    4391] }]) [p2347, p4391]
private lemma p2017 : Nat.Prime 2017 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7] }])
private lemma p206480291 : Nat.Prime 206480291 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 29, 353,
    2017] }]) [p2017]
private lemma p20831893 : Nat.Prime 20831893 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 919, 1889] }]) [p1889]
private lemma p208318931 : Nat.Prime 208318931 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5,
    20831893] }]) [p20831893]
private lemma p27063221 : Nat.Prime 27063221 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19, 229, 311] }])
private lemma p216505769 : Nat.Prime 216505769 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 27063221] }]) [p27063221]
private lemma p6143 : Nat.Prime 6143 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 37, 83] }])
private lemma p122861 : Nat.Prime 122861 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 6143] }]) [p6143]
private lemma p220658357 : Nat.Prime 220658357 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 449, 122861] }]) [p122861]
private lemma p221607629 : Nat.Prime 221607629 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 53, 163] }])
private lemma p231600833 : Nat.Prime 231600833 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 149, 163] }])
private lemma p257957933 : Nat.Prime 257957933 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 37, 163] }])
private lemma p272090033 : Nat.Prime 272090033 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 19, 163] }])
private lemma p293557133 : Nat.Prime 293557133 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 61, 163] }])
private lemma p364796609 : Nat.Prime 364796609 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 17, 163] }])
private lemma p395660333 : Nat.Prime 395660333 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 41, 163] }])
private lemma p398713649 : Nat.Prime 398713649 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 23, 163] }])
private lemma p407944013 : Nat.Prime 407944013 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 113, 163] }])
private lemma p422512301 : Nat.Prime 422512301 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 23, 163] }])
private lemma p428834093 : Nat.Prime 428834093 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 163, 811] }])
private lemma p429892289 : Nat.Prime 429892289 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 29, 163] }])
private lemma p499187501 : Nat.Prime 499187501 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 163] }])
private lemma p532824833 : Nat.Prime 532824833 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 113, 163] }])
private lemma p537550529 : Nat.Prime 537550529 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 163, 227] }])
private lemma p584719469 : Nat.Prime 584719469 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 163, 947] }])
private lemma p637734893 : Nat.Prime 637734893 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 43, 163] }])
private lemma p655917869 : Nat.Prime 655917869 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 59, 163] }])
private lemma p689023169 : Nat.Prime 689023169 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 163, 257] }])
private lemma p766136513 : Nat.Prime 766136513 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 163, 271] }])
private lemma p787486253 : Nat.Prime 787486253 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 157, 163] }])
private lemma p788920001 : Nat.Prime 788920001 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 11, 163] }])
private def big0 : List ℕ := [1049, 1063, 1091, 1093, 1123, 1163, 1229, 1259]
private lemma certified0 : ∀ q ∈ big0, q.Prime := by
  unfold big0
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨p1049, p1063, p1091, p1093, p1123, p1163, p1229, p1259⟩
private def big1 : List ℕ := [1399, 1423, 1481, 1489, 1669, 1889, 2003, 2179]
private lemma certified1 : ∀ q ∈ big1, q.Prime := by
  unfold big1
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨p1399, p1423, p1481, p1489, p1669, p1889, p2003, p2179⟩
private def big2 : List ℕ := [2437, 2467, 2633, 2677, 2689, 2719, 2777, 2897]
private lemma certified2 : ∀ q ∈ big2, q.Prime := by
  unfold big2
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨p2437, p2467, p2633, p2677, p2689, p2719, p2777, p2897⟩
private def big3 : List ℕ := [2917, 3049, 3121, 3181, 3343, 3373, 3449, 3511]
private lemma certified3 : ∀ q ∈ big3, q.Prime := by
  unfold big3
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨p2917, p3049, p3121, p3181, p3343, p3373, p3449, p3511⟩
private def big4 : List ℕ := [3527, 3673, 4007, 4111, 4219, 4787, 5209, 5479]
private lemma certified4 : ∀ q ∈ big4, q.Prime := by
  unfold big4
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨p3527, p3673, p4007, p4111, p4219, p4787, p5209, p5479⟩
private def big5 : List ℕ := [5563, 5591, 5953, 6037, 6337, 6361, 6397, 7127]
private lemma certified5 : ∀ q ∈ big5, q.Prime := by
  unfold big5
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨p5563, p5591, p5953, p6037, p6337, p6361, p6397, p7127⟩
private def big6 : List ℕ := [7211, 7591, 7877, 8087, 8171, 8537, 8699, 9431]
private lemma certified6 : ∀ q ∈ big6, q.Prime := by
  unfold big6
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨p7211, p7591, p7877, p8087, p8171, p8537, p8699, p9431⟩
private def big7 : List ℕ := [9767, 10891, 11117, 11273, 11933, 12281, 13159, 13217]
private lemma certified7 : ∀ q ∈ big7, q.Prime := by
  unfold big7
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨p9767, p10891, p11117, p11273, p11933, p12281, p13159, p13217⟩
private def big8 : List ℕ := [13999, 14221, 15541, 15767, 16007, 16301, 17737, 17981]
private lemma certified8 : ∀ q ∈ big8, q.Prime := by
  unfold big8
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨p13999, p14221, p15541, p15767, p16007, p16301, p17737, p17981⟩
private def big9 : List ℕ := [18253, 18289, 19289, 22093, 22303, 24889, 24953, 31543]
private lemma certified9 : ∀ q ∈ big9, q.Prime := by
  unfold big9
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨p18253, p18289, p19289, p22093, p22303, p24889, p24953, p31543⟩
private def big10 : List ℕ := [32797, 34127, 34361, 34589, 34897, 35993, 36467, 37907]
private lemma certified10 : ∀ q ∈ big10, q.Prime := by
  unfold big10
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨p32797, p34127, p34361, p34589, p34897, p35993, p36467, p37907⟩
private def big11 : List ℕ := [39161, 39233, 41729, 45691, 49697, 49919, 59981, 64489]
private lemma certified11 : ∀ q ∈ big11, q.Prime := by
  unfold big11
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨p39161, p39233, p41729, p45691, p49697, p49919, p59981, p64489⟩
private def big12 : List ℕ := [67307, 75041, 75553, 76913, 78059, 79631, 83471, 91121]
private lemma certified12 : ∀ q ∈ big12, q.Prime := by
  unfold big12
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨p67307, p75041, p75553, p76913, p78059, p79631, p83471, p91121⟩
private def big13 : List ℕ := [114073, 114467, 119429, 134837, 139511, 144289, 148147, 148727]
private lemma certified13 : ∀ q ∈ big13, q.Prime := by
  unfold big13
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨p114073, p114467, p119429, p134837, p139511, p144289, p148147, p148727⟩
private def big14 : List ℕ := [151631, 152029, 172169, 186793, 206083, 208673, 217157, 219433]
private lemma certified14 : ∀ q ∈ big14, q.Prime := by
  unfold big14
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨p151631, p152029, p172169, p186793, p206083, p208673, p217157, p219433⟩
private def big15 : List ℕ := [222059, 230081, 234683, 245591, 271483, 310829, 315569, 321757]
private lemma certified15 : ∀ q ∈ big15, q.Prime := by
  unfold big15
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨p222059, p230081, p234683, p245591, p271483, p310829, p315569, p321757⟩
private def big16 : List ℕ := [331841, 342527, 388117, 432317, 484151, 504523, 624541, 752251]
private lemma certified16 : ∀ q ∈ big16, q.Prime := by
  unfold big16
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨p331841, p342527, p388117, p432317, p484151, p504523, p624541, p752251⟩
private def big17 : List ℕ := [793069, 883807, 992891, 1072387, 1227983, 1394669, 1432957, 1679267]
private lemma certified17 : ∀ q ∈ big17, q.Prime := by
  unfold big17
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨p793069, p883807, p992891, p1072387, p1227983, p1394669, p1432957, p1679267⟩
private def big18 : List ℕ := [1693429, 1712519, 1738067, 2044673, 2186627, 2212277, 2395747,
    2426731]
private lemma certified18 : ∀ q ∈ big18, q.Prime := by
  unfold big18
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨p1693429, p1712519, p1738067, p2044673, p2186627, p2212277, p2395747, p2426731⟩
private def big19 : List ℕ := [2540743, 2769343, 2948711, 3358501, 3406873, 3531559, 3845497,
    4094927]
private lemma certified19 : ∀ q ∈ big19, q.Prime := by
  unfold big19
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨p2540743, p2769343, p2948711, p3358501, p3406873, p3531559, p3845497, p4094927⟩
private def big20 : List ℕ := [4615979, 4710701, 4738451, 4794197, 4822193, 5418883, 9116957,
    11188973]
private lemma certified20 : ∀ q ∈ big20, q.Prime := by
  unfold big20
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨p4615979, p4710701, p4738451, p4794197, p4822193, p5418883, p9116957, p11188973⟩
private def big21 : List ℕ := [13286171, 13566857, 13708301, 15212831, 17058317, 17804531,
    18183629, 19457351]
private lemma certified21 : ∀ q ∈ big21, q.Prime := by
  unfold big21
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨p13286171, p13566857, p13708301, p15212831, p17058317, p17804531, p18183629, p19457351⟩
private def big22 : List ℕ := [21360173, 22799789, 23537201, 24475469, 24855911, 31199219,
    33522947, 39136301]
private lemma certified22 : ∀ q ∈ big22, q.Prime := by
  unfold big22
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨p21360173, p22799789, p23537201, p24475469, p24855911, p31199219, p33522947, p39136301⟩
private def big23 : List ℕ := [42812969, 45355769, 57415487, 77042969, 79870001, 86862701,
    95267021, 97523267]
private lemma certified23 : ∀ q ∈ big23, q.Prime := by
  unfold big23
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨p42812969, p45355769, p57415487, p77042969, p79870001, p86862701, p95267021, p97523267⟩
private def big24 : List ℕ := [100572671, 103149701, 111615269, 119435969, 131297519,
    142194029, 142651121, 147107501]
private lemma certified24 : ∀ q ∈ big24, q.Prime := by
  unfold big24
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨p100572671, p103149701, p111615269, p119435969, p131297519, p142194029, p142651121,
    p147107501⟩
private def big25 : List ℕ := [153366701, 161536301, 176300801, 181595081, 206113541,
    206480291, 208318931, 216505769]
private lemma certified25 : ∀ q ∈ big25, q.Prime := by
  unfold big25
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨p153366701, p161536301, p176300801, p181595081, p206113541, p206480291, p208318931,
    p216505769⟩
private def big26 : List ℕ := [220658357, 221607629, 231600833, 257957933, 272090033,
    293557133, 364796609, 395660333]
private lemma certified26 : ∀ q ∈ big26, q.Prime := by
  unfold big26
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨p220658357, p221607629, p231600833, p257957933, p272090033, p293557133, p364796609,
    p395660333⟩
private def big27 : List ℕ := [398713649, 407944013, 422512301, 428834093, 429892289,
    499187501, 532824833, 537550529]
private lemma certified27 : ∀ q ∈ big27, q.Prime := by
  unfold big27
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨p398713649, p407944013, p422512301, p428834093, p429892289, p499187501, p532824833,
    p537550529⟩
private def big28 : List ℕ := [584719469, 637734893, 655917869, 689023169, 766136513,
    787486253, 788920001]
private lemma certified28 : ∀ q ∈ big28, q.Prime := by
  unfold big28
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨p584719469, p637734893, p655917869, p689023169, p766136513, p787486253, p788920001⟩
private def big : List ℕ := [big0, big1, big2, big3, big4, big5, big6, big7, big8, big9,
    big10, big11, big12, big13, big14, big15, big16, big17, big18, big19, big20, big21, big22,
      big23, big24, big25, big26, big27, big28].flatten
private def checkedPrime (q : ℕ) := if q<1024 then decide q.Prime else big.contains q
private lemma checkedPrime_sound {q : ℕ} (v : checkedPrime q = true) : q.Prime := by
  unfold checkedPrime at v; split at v
  · exact of_decide_eq_true v
  · have h : q ∈ big := List.contains_iff_mem.mp v
    obtain ⟨l,hl,hq⟩ := List.mem_flatten.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      |rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact certified0 q hq
    · exact certified1 q hq
    · exact certified2 q hq
    · exact certified3 q hq
    · exact certified4 q hq
    · exact certified5 q hq
    · exact certified6 q hq
    · exact certified7 q hq
    · exact certified8 q hq
    · exact certified9 q hq
    · exact certified10 q hq
    · exact certified11 q hq
    · exact certified12 q hq
    · exact certified13 q hq
    · exact certified14 q hq
    · exact certified15 q hq
    · exact certified16 q hq
    · exact certified17 q hq
    · exact certified18 q hq
    · exact certified19 q hq
    · exact certified20 q hq
    · exact certified21 q hq
    · exact certified22 q hq
    · exact certified23 q hq
    · exact certified24 q hq
    · exact certified25 q hq
    · exact certified26 q hq
    · exact certified27 q hq
    · exact certified28 q hq
private def proofRow0 : Array (ℕ × List ℕ) :=
  #[(0,[2, 3]), (0,[2, 2, 2, 2]), (0,[2, 23]), (0,[2, 2, 2, 2, 2, 3]), (0,[2, 83]),
    (0,[2, 2, 2, 2, 2, 2, 2, 2]), (0,[2, 3, 61]), (7,[]), (0,[2, 17, 19]), (19,[]), (19,[]),
    (0,[2, 2, 2, 2, 2, 2, 19]), (0,[2, 3, 241]), (0,[2, 2, 2, 2, 2, 53]), (7,[]), (37,[]),
    (17,[]), (0,[2, 2, 2, 2, 181]), (17,[]), (0,[2, 2, 2, 2, 2, 113]), (0,[2, 2003]), (7,[]),
    (37,[]), (0,[2, 2, 2, 2, 331])]
private def proofRow1 : Array (ℕ × List ℕ) :=
  #[(73,[]), (0,[2, 2, 2, 2, 17, 23]), (67,[]), (0,[2, 2, 2, 2, 2, 2, 2, 3, 19]), (0,[2]),
    (7,[]), (0,[2, 653]), (3,[]), (17,[]), (31,[]), (3,[]), (13,[]), (7,[]), (3,[]),
    (0,[2, 16301]), (103,[]), (3,[]), (7,[]), (11,[]), (3,[]), (0,[2, 41729]), (71,[]),
    (3,[]), (11,[])]
private def proofRow2 : Array (ℕ × List ℕ) :=
  #[(7,[]), (3,[]), (7,[]), (37,[]), (3,[]), (11,[]), (31,[]), (3,[]), (0,[2, 47, 2719]),
    (7,[]), (3,[]), (0,[2, 2, 2, 39161]), (13,[]), (3,[]), (7,[]), (0,[2, 2, 2, 49919]),
    (3,[]), (43,[]), (17,[]), (3,[]), (0,[2, 41, 6361]), (7,[]), (3,[]), (7,[])]
private def proofRow3 : Array (ℕ × List ℕ) :=
  #[(0,[2, 315569]), (3,[]), (13,[]), (11,[]), (3,[]), (43,[]), (7,[]), (3,[]), (11,[]),
    (0,[2, 2, 2, 114467]), (3,[]), (7,[]), (79,[]), (3,[]), (11,[]), (13,[]), (3,[]),
    (0,[2, 2, 2, 151631]), (7,[]), (3,[]), (7,[]), (0,[2, 2, 2, 172169]), (3,[]), (31,[])]
private def proofRow4 : Array (ℕ × List ℕ) :=
  #[(0,[2, 53, 14221]), (3,[]), (107,[]), (7,[]), (3,[]), (0,[2, 2, 2, 217157]), (11,[]),
    (3,[]), (7,[]), (53,[]), (3,[]), (0,[2, 2, 2, 263, 967]), (11,[]), (3,[]), (53,[]),
    (7,[]), (3,[]), (7,[]), (89,[]), (3,[]), (31,[]), (17,[]), (3,[]), (11,[])]
private def proofRow5 : Array (ℕ × List ℕ) :=
  #[(7,[]), (3,[]), (313,[]), (47,[]), (3,[]), (7,[]), (13,[]), (3,[]), (0,[2, 43, 37907]),
    (1439,[]), (3,[]), (0,[2, 2, 2, 432317]), (7,[]), (3,[]), (7,[]), (11,[]), (3,[]),
    (0,[2, 2, 2, 484151]), (13,[]), (3,[]), (0,[2, 2044673]), (7,[]), (3,[]), (17,[])]
private def proofRow6 : Array (ℕ × List ℕ) :=
  #[(953,[]), (3,[]), (7,[]), (31,[]), (3,[]), (2087,[]), (0,[2, 41, 47, 1259]), (3,[]),
    (11,[]), (7,[]), (3,[]), (7,[]), (0,[2, 307, 8699]), (3,[]), (53,[]),
    (0,[2, 2, 2, 419, 1669]), (3,[]), (359,[]), (7,[]), (3,[]), (13,[]), (13,[]), (3,[]),
    (7,[])]
private def proofRow7 : Array (ℕ × List ℕ) :=
  #[(11,[]), (3,[]), (47,[]), (157,[]), (3,[]), (0,[2, 2, 2, 281, 3049]), (7,[]), (3,[]),
    (7,[]), (13,[]), (3,[]), (11,[]), (277,[]), (3,[]), (59,[]), (7,[]), (3,[]), (11,[]),
    (109,[]), (3,[]), (7,[]), (2887,[]), (3,[]), (13,[])]
private def proofRow8 : Array (ℕ × List ℕ) :=
  #[(691,[]), (3,[]), (17,[]), (7,[]), (3,[]), (7,[]), (0,[2, 4710701]), (3,[]),
    (0,[2, 4822193]), (11,[]), (3,[]), (13,[]), (7,[]), (3,[]), (43,[]), (11,[]), (3,[]),
    (7,[]), (787,[]), (3,[]), (11,[]), (0,[2, 2, 2, 1394669]), (3,[]), (47,[])]
private def proofRow9 : Array (ℕ × List ℕ) :=
  #[(7,[]), (3,[]), (7,[]), (17,[]), (3,[]), (617,[]), (541,[]), (3,[]), (71,[]), (7,[]),
    (3,[]), (37,[]), (17,[]), (3,[]), (7,[]), (0,[2, 2, 2, 1679267]), (3,[]),
    (0,[2, 2, 2, 1712519]), (11,[]), (3,[]), (17,[]), (7,[]), (3,[]), (7,[])]
private def proofRow10 : Array (ℕ × List ℕ) :=
  #[(11,[]), (3,[]), (13,[]), (13,[]), (3,[]), (11,[]), (7,[]), (3,[]), (0,[2, 409, 19289]),
    (43,[]), (3,[]), (7,[]), (0,[2, 179, 45691]), (3,[]), (359,[]), (13,[]), (3,[]),
    (0,[2, 2, 2, 43, 49697]), (7,[]), (3,[]), (7,[]), (0,[2, 2, 2, 2212277]), (3,[]),
    (353,[])]
private def proofRow11 : Array (ℕ × List ℕ) :=
  #[(37,[]), (3,[]), (0,[2, 2677, 3449]), (7,[]), (3,[]), (13,[]), (17,[]), (3,[]), (7,[]),
    (11,[]), (3,[]), (491,[]), (0,[2, 1063, 9431]), (3,[]), (11,[]), (7,[]), (3,[]), (7,[]),
    (13,[]), (3,[]), (11,[]), (0,[2, 2, 2, 1091, 2467]), (3,[]), (17,[])]
private def proofRow12 : Array (ℕ × List ℕ) :=
  #[(7,[]), (3,[]), (0,[2, 11188973]), (271,[]), (3,[]), (7,[]), (13,[]), (3,[]), (17,[]),
    (0,[2, 2, 2, 2948711]), (3,[]), (3701,[]), (7,[]), (3,[]), (7,[]), (257,[]), (3,[]),
    (181,[]), (11,[]), (3,[]), (13,[]), (7,[]), (3,[]), (11,[])]
private def proofRow13 : Array (ℕ × List ℕ) :=
  #[(31,[]), (3,[]), (7,[]), (0,[2, 2, 2, 43, 78059]), (3,[]), (11,[]), (0,[2, 13708301]),
    (3,[]), (13,[]), (7,[]), (3,[]), (7,[]), (173,[]), (3,[]), (103,[]),
    (0,[2, 2, 2, 373, 9767]), (3,[]), (71,[]), (7,[]), (3,[]), (3719,[]), (11,[]), (3,[]),
    (7,[])]
private def proofRow14 : Array (ℕ × List ℕ) :=
  #[(5059,[]), (3,[]), (17,[]), (11,[]), (3,[]), (0,[2, 2, 2, 179, 22303]), (7,[]), (3,[]),
    (7,[]), (0,[2, 2, 2, 4094927]), (3,[]), (13,[]), (103,[]), (3,[]), (11,[]), (7,[]),
    (3,[]), (3727,[]), (521,[]), (3,[]), (7,[]), (127,[]), (3,[]), (13,[])]
private def proofRow15 : Array (ℕ × List ℕ) :=
  #[(13,[]), (3,[]), (0,[2, 18183629]), (7,[]), (3,[]), (7,[]), (11,[]), (3,[]), (997,[]),
    (0,[2, 2, 2, 4738451]), (3,[]), (0,[2, 2, 2, 4794197]), (7,[]), (3,[]), (31,[]), (37,[]),
    (3,[]), (7,[]), (43,[]), (3,[]), (0,[2, 4219, 4787]), (17,[]), (3,[]), (11,[])]
private def proofRow16 : Array (ℕ × List ℕ) :=
  #[(7,[]), (3,[]), (7,[]), (89,[]), (3,[]), (17,[]), (0,[2, 21360173]), (3,[]), (2843,[]),
    (7,[]), (3,[]), (31,[]), (3709,[]), (3,[]), (7,[]), (11,[]), (3,[]), (2207,[]),
    (0,[2, 22799789]), (3,[]), (109,[]), (7,[]), (3,[]), (7,[])]
private def proofRow17 : Array (ℕ × List ℕ) :=
  #[(0,[2, 23537201]), (3,[]), (11,[]), (13,[]), (3,[]), (0,[2, 2, 2, 457, 13217]), (7,[]),
    (3,[]), (11,[]), (0,[2, 2, 2, 547, 11273]), (3,[]), (7,[]), (929,[]), (3,[]), (229,[]),
    (17,[]), (3,[]), (13,[]), (7,[]), (3,[]), (7,[]), (103,[]), (3,[]), (757,[])]
private def proofRow18 : Array (ℕ × List ℕ) :=
  #[(11,[]), (3,[]), (1427,[]), (7,[]), (3,[]), (13,[]), (11,[]), (3,[]), (7,[]),
    (0,[2, 2, 2, 71, 223, 439]), (3,[]), (11,[]), (0,[2, 43, 461, 1423]), (3,[]), (79,[]),
    (7,[]), (3,[]), (7,[]), (13,[]), (3,[]), (43,[]), (97,[]), (3,[]), (743,[])]
private def proofRow19 : Array (ℕ × List ℕ) :=
  #[(7,[]), (3,[]), (37,[]), (3467,[]), (3,[]), (7,[]), (0,[2, 853, 35993]), (3,[]), (13,[]),
    (11,[]), (3,[]), (31,[]), (7,[]), (3,[]), (7,[]), (11,[]), (3,[]), (1409,[]), (17,[]),
    (3,[]), (11,[]), (7,[]), (3,[]), (79,[])]
private def proofRow20 : Array (ℕ × List ℕ) :=
  #[(167,[]), (3,[]), (7,[]), (17,[]), (3,[]), (157,[]), (37,[]), (3,[]), (31,[]), (7,[]),
    (3,[]), (7,[]), (2383,[]), (3,[]), (0,[2, 83, 347, 1229]), (37,[]), (3,[]), (47,[]),
    (7,[]), (3,[]), (17,[]), (0,[2, 2, 2, 9116957]), (3,[]), (7,[])]
private def proofRow21 : Array (ℕ × List ℕ) :=
  #[(11,[]), (3,[]), (0,[2, 3121, 11933]), (43,[]), (3,[]), (11,[]), (7,[]), (3,[]), (7,[]),
    (109,[]), (3,[]), (11,[]), (13,[]), (3,[]), (0,[2, 39136301]), (7,[]), (3,[]), (523,[]),
    (1373,[]), (3,[]), (7,[]), (17,[]), (3,[]), (1913,[])]
private def proofRow22 : Array (ℕ × List ℕ) :=
  #[(13,[]), (3,[]), (6577,[]), (7,[]), (3,[]), (7,[]), (17,[]), (3,[]), (59,[]), (11,[]),
    (3,[]), (0,[2, 2, 2, 2897, 3673]), (7,[]), (3,[]), (11,[]), (0,[2, 2, 2, 53, 61, 3343]),
    (3,[]), (7,[]), (47,[]), (3,[]), (11,[]), (263,[]), (3,[]), (17,[])]
private def proofRow23 : Array (ℕ × List ℕ) :=
  #[(7,[]), (3,[]), (7,[]), (13,[]), (3,[]), (0,[2, 2, 2, 457, 24953]), (79,[]), (3,[]),
    (31,[]), (7,[]), (3,[]), (881,[]), (11,[]), (3,[]), (7,[]), (13,[]), (3,[]), (37,[]),
    (11,[]), (3,[]), (1291,[]), (7,[]), (3,[]), (7,[])]
private def proofRow24 : Array (ℕ × List ℕ) :=
  #[(17,[]), (3,[]), (167,[]), (71,[]), (3,[]), (11,[]), (7,[]), (3,[]), (0,[2, 6397, 7877]),
    (17,[]), (3,[]), (7,[]), (127,[]), (3,[]), (3697,[]), (31,[]), (3,[]), (13,[]), (7,[]),
    (3,[]), (7,[]), (11,[]), (3,[]), (0,[2, 2, 2, 13286171])]
private def proofRow25 : Array (ℕ × List ℕ) :=
  #[(107,[]), (3,[]), (17,[]), (7,[]), (3,[]), (0,[2, 2, 2, 13566857]), (13,[]), (3,[]),
    (7,[]), (9049,[]), (3,[]), (127,[]), (31,[]), (3,[]), (11,[]), (7,[]), (3,[]), (7,[]),
    (0,[2, 383, 148147]), (3,[]), (13,[]), (3457,[]), (3,[]), (0,[2, 2, 2, 97, 148727])]
private def proofRow26 : Array (ℕ × List ℕ) :=
  #[(7,[]), (3,[]), (0,[2, 53, 409, 2689]), (17,[]), (3,[]), (7,[]), (11,[]), (3,[]),
    (13,[]), (13,[]), (3,[]), (53,[]), (7,[]), (3,[]), (7,[]), (0,[2, 2, 2, 15212831]),
    (3,[]), (11,[]), (157,[]), (3,[]), (17,[]), (7,[]), (3,[]), (11,[])]
private def proofRow27 : Array (ℕ × List ℕ) :=
  #[(89,[]), (3,[]), (7,[]), (229,[]), (3,[]), (17,[]), (59,[]), (3,[]), (181,[]), (7,[]),
    (3,[]), (7,[]), (1543,[]), (3,[]), (2689,[]), (11,[]), (3,[]), (3203,[]), (7,[]), (3,[]),
    (6007,[]), (11,[]), (3,[]), (7,[])]
private def proofRow28 : Array (ℕ × List ℕ) :=
  #[(13,[]), (3,[]), (11,[]), (0,[2, 2, 2, 17058317]), (3,[]), (5563,[]), (7,[]), (3,[]),
    (7,[]), (2377,[]), (3,[]), (79,[]), (13,[]), (3,[]), (0,[2, 113, 624541]), (7,[]),
    (3,[]), (0,[2, 2, 2, 17804531]), (1949,[]), (3,[]), (7,[]), (53,[]), (3,[]), (17,[])]
private def proofRow29 : Array (ℕ × List ℕ) :=
  #[(11,[]), (3,[]), (13,[]), (7,[]), (3,[]), (7,[]), (11,[]), (3,[]), (17,[]), (31,[]),
    (3,[]), (11,[]), (7,[]), (3,[]), (13,[]), (13,[]), (3,[]), (7,[]),
    (0,[2, 47, 397, 4111]), (3,[]), (79,[]), (37,[]), (3,[]), (0,[2, 2, 2, 19457351])]
private def proofRow30 : Array (ℕ × List ℕ) :=
  #[(7,[]), (3,[]), (7,[]), (13,[]), (3,[]), (7789,[]), (0,[2, 41, 61, 113, 281]), (3,[]),
    (0,[2, 79870001]), (7,[]), (3,[]), (109,[]), (47,[]), (3,[]), (7,[]), (11,[]), (3,[]),
    (13,[]), (17,[]), (3,[]), (11,[]), (7,[]), (3,[]), (7,[])]
private def proofRow31 : Array (ℕ × List ℕ) :=
  #[(97,[]), (3,[]), (11,[]), (0,[2, 2, 2, 151, 139511]), (3,[]), (13,[]), (7,[]), (3,[]),
    (3671,[]), (43,[]), (3,[]), (7,[]), (0,[2, 5479, 15767]), (3,[]), (0,[2, 86862701]),
    (59,[]), (3,[]), (2039,[]), (7,[]), (3,[]), (7,[]), (43,[]), (3,[]), (31,[])]
private def proofRow32 : Array (ℕ × List ℕ) :=
  #[(11,[]), (3,[]), (173,[]), (7,[]), (3,[]), (11,[]), (8681,[]), (3,[]), (7,[]), (31,[]),
    (3,[]), (11,[]), (17,[]), (3,[]), (37,[]), (7,[]), (3,[]), (7,[]), (0,[2, 821, 114073]),
    (3,[]), (13,[]), (13,[]), (3,[]), (37,[])]
private def proofRow33 : Array (ℕ × List ℕ) :=
  #[(7,[]), (3,[]), (53,[]), (11,[]), (3,[]), (7,[]), (31,[]), (3,[]), (1193,[]), (11,[]),
    (3,[]), (0,[2, 2, 2, 24475469]), (7,[]), (3,[]), (7,[]), (1877,[]), (3,[]),
    (0,[2, 2, 2, 24855911]), (349,[]), (3,[]), (11,[]), (7,[]), (3,[]), (13,[])]
private def proofRow34 : Array (ℕ × List ℕ) :=
  #[(0,[2, 43, 421, 5591]), (3,[]), (7,[]), (37,[]), (3,[]), (0,[2, 2, 2, 307, 83471]),
    (263,[]), (3,[]), (5857,[]), (7,[]), (3,[]), (7,[]), (11,[]), (3,[]), (1553,[]), (17,[]),
    (3,[]), (271,[]), (7,[]), (3,[]), (0,[2, 8087, 13159]), (181,[]), (3,[]), (7,[])]
private def proofRow35 : Array (ℕ × List ℕ) :=
  #[(13,[]), (3,[]), (127,[]), (173,[]), (3,[]), (11,[]), (7,[]), (3,[]), (7,[]), (271,[]),
    (3,[]), (43,[]), (53,[]), (3,[]), (13,[]), (7,[]), (3,[]), (17,[]), (1489,[]), (3,[]),
    (7,[]), (11,[]), (3,[]), (71,[])]
private def proofRow36 : Array (ℕ × List ℕ) :=
  #[(97,[]), (3,[]), (13,[]), (7,[]), (3,[]), (7,[]), (31,[]), (3,[]), (11,[]), (47,[]),
    (3,[]), (47,[]), (7,[]), (3,[]), (11,[]), (13,[]), (3,[]), (7,[]), (17,[]), (3,[]),
    (0,[2, 119435969]), (0,[2, 2, 2, 2437, 12281]), (3,[]), (0,[2, 2, 2, 223, 134837])]
private def proofRow37 : Array (ℕ × List ℕ) :=
  #[(7,[]), (3,[]), (7,[]), (17,[]), (3,[]), (13,[]), (11,[]), (3,[]), (613,[]), (7,[]),
    (3,[]), (17,[]), (11,[]), (3,[]), (7,[]), (0,[2, 2, 2, 31199219]), (3,[]), (11,[]),
    (13,[]), (3,[]), (17,[]), (7,[]), (3,[]), (7,[])]
private def proofRow38 : Array (ℕ × List ℕ) :=
  #[(167,[]), (3,[]), (0,[2, 53, 97, 24889]), (89,[]), (3,[]), (0,[2, 2, 2, 43, 503, 1489]),
    (7,[]), (3,[]), (47,[]), (89,[]), (3,[]), (7,[]), (0,[2, 421, 310829]), (3,[]),
    (2239,[]), (11,[]), (3,[]), (1531,[]), (7,[]), (3,[]), (7,[]), (11,[]), (3,[]),
    (0,[2, 2, 2, 33522947])]
private def proofRow39 : Array (ℕ × List ℕ) :=
  #[(59,[]), (3,[]), (11,[]), (7,[]), (3,[]), (463,[]), (17,[]), (3,[]), (7,[]), (13,[]),
    (3,[]), (0,[2, 2, 2, 167, 206083]), (10067,[]), (3,[]), (17,[]), (7,[]), (3,[]), (7,[]),
    (107,[]), (3,[]), (157,[]), (13,[]), (3,[]), (17,[])]
private def proofRow40 : Array (ℕ × List ℕ) :=
  #[(7,[]), (3,[]), (0,[2, 142194029]), (31,[]), (3,[]), (7,[]), (11,[]), (3,[]), (43,[]),
    (47,[]), (3,[]), (11,[]), (7,[]), (3,[]), (7,[]), (0,[2, 2, 2, 487, 75041]), (3,[]),
    (11,[]), (0,[2, 147107501]), (3,[]), (43,[]), (7,[]), (3,[]), (13,[])]
private def proofRow41 : Array (ℕ × List ℕ) :=
  #[(13,[]), (3,[]), (7,[]), (9007,[]), (3,[]), (7583,[]), (9547,[]), (3,[]), (127,[]),
    (7,[]), (3,[]), (7,[]), (13,[]), (3,[]), (0,[2, 153366701]), (11,[]), (3,[]), (17,[]),
    (7,[]), (3,[]), (11,[]), (71,[]), (3,[]), (7,[])]
private def proofRow42 : Array (ℕ × List ℕ) :=
  #[(59,[]), (3,[]), (11,[]), (43,[]), (3,[]), (37,[]), (7,[]), (3,[]), (7,[]),
    (0,[2, 2, 2, 1093, 36467]), (3,[]), (10651,[]), (13291,[]), (3,[]), (13,[]), (7,[]),
    (3,[]), (31,[]), (11,[]), (3,[]), (7,[]), (181,[]), (3,[]), (6679,[])]
private def proofRow43 : Array (ℕ × List ℕ) :=
  #[(11,[]), (3,[]), (4973,[]), (7,[]), (3,[]), (7,[]), (257,[]), (3,[]), (457,[]), (37,[]),
    (3,[]), (11,[]), (7,[]), (3,[]), (31,[]), (103,[]), (3,[]), (7,[]), (37,[]), (3,[]),
    (17,[]), (0,[2, 2, 2, 42812969]), (3,[]), (1621,[])]
private def proofRow44 : Array (ℕ × List ℕ) :=
  #[(7,[]), (3,[]), (7,[]), (11,[]), (3,[]), (13,[]), (13,[]), (3,[]), (53,[]), (7,[]),
    (3,[]), (59,[]), (0,[2, 176300801]), (3,[]), (7,[]), (443,[]), (3,[]), (7121,[]),
    (13,[]), (3,[]), (11,[]), (7,[]), (3,[]), (7,[])]
private def proofRow45 : Array (ℕ × List ℕ) :=
  #[(0,[2, 71, 2540743]), (3,[]), (0,[2, 97, 709, 2633]), (0,[2, 2, 2, 45355769]), (3,[]),
    (263,[]), (7,[]), (3,[]), (13,[]), (1667,[]), (3,[]), (7,[]), (11,[]), (3,[]), (233,[]),
    (17,[]), (3,[]), (43,[]), (7,[]), (3,[]), (7,[]), (13,[]), (3,[]), (11,[])]
private def proofRow46 : Array (ℕ × List ℕ) :=
  #[(271,[]), (3,[]), (137,[]), (7,[]), (3,[]), (11,[]), (47,[]), (3,[]), (7,[]), (13,[]),
    (3,[]), (37,[]), (173,[]), (3,[]), (31,[]), (7,[]), (3,[]), (7,[]), (4019,[]), (3,[]),
    (37,[]), (11,[]), (3,[]), (13,[])]
private def proofRow47 : Array (ℕ × List ℕ) :=
  #[(7,[]), (3,[]), (503,[]), (11,[]), (3,[]), (7,[]), (1997,[]), (3,[]), (11,[]), (17,[]),
    (3,[]), (13,[]), (7,[]), (3,[]), (7,[]), (1699,[]), (3,[]), (0,[2, 2, 2, 131, 388117]),
    (17,[]), (3,[]), (167,[]), (7,[]), (3,[]), (401,[])]
private def proofRow48 : Array (ℕ × List ℕ) :=
  #[(13,[]), (3,[]), (7,[]), (47,[]), (3,[]), (47,[]), (11,[]), (3,[]),
    (0,[2, 43, 61, 79631]), (7,[]), (3,[]), (7,[]), (11,[]), (3,[]), (13,[]), (109,[]),
    (3,[]), (11,[]), (7,[]), (3,[]), (59,[]), (9767,[]), (3,[]), (7,[])]
private def proofRow49 : Array (ℕ × List ℕ) :=
  #[(2341,[]), (3,[]), (13,[]), (13,[]), (3,[]), (71,[]), (7,[]), (3,[]), (7,[]), (59,[]),
    (3,[]), (0,[2, 2, 2, 7211, 7591]), (17,[]), (3,[]), (79,[]), (7,[]), (3,[]), (461,[]),
    (0,[2, 221607629]), (3,[]), (7,[]), (11,[]), (3,[]), (181,[])]
private def proofRow50 : Array (ℕ × List ℕ) :=
  #[(443,[]), (3,[]), (11,[]), (7,[]), (3,[]), (7,[]), (3677,[]), (3,[]), (11,[]),
    (0,[2, 2, 2, 53, 1072387]), (3,[]), (31,[]), (7,[]), (3,[]), (17,[]),
    (0,[2, 2, 2, 57415487]), (3,[]), (7,[]), (13,[]), (3,[]), (0,[2, 231600833]), (2341,[]),
    (3,[]), (53,[])]
private def proofRow51 : Array (ℕ × List ℕ) :=
  #[(7,[]), (3,[]), (7,[]), (1301,[]), (3,[]), (97,[]), (11,[]), (3,[]), (31,[]), (7,[]),
    (3,[]), (11,[]), (79,[]), (3,[]), (7,[]), (17,[]), (3,[]), (11,[]), (31,[]), (3,[]),
    (13,[]), (7,[]), (3,[]), (7,[])]
private def proofRow52 : Array (ℕ × List ℕ) :=
  #[(17,[]), (3,[]), (1229,[]), (47,[]), (3,[]), (103,[]), (7,[]), (3,[]), (13,[]), (11,[]),
    (3,[]), (7,[]), (307,[]), (3,[]), (17851,[]), (11,[]), (3,[]), (17,[]), (7,[]), (3,[]),
    (7,[]), (13,[]), (3,[]), (53,[])]
private def proofRow53 : Array (ℕ × List ℕ) :=
  #[(37,[]), (3,[]), (11,[]), (7,[]), (3,[]), (89,[]), (0,[2, 47, 5418883]), (3,[]), (7,[]),
    (43,[]), (3,[]), (13,[]), (20107,[]), (3,[]), (0,[2, 257957933]), (7,[]), (3,[]), (7,[]),
    (11,[]), (3,[]), (233,[]), (547,[]), (3,[]), (13,[])]
private def proofRow54 : Array (ℕ × List ℕ) :=
  #[(7,[]), (3,[]), (47,[]), (17,[]), (3,[]), (7,[]), (13883,[]), (3,[]), (31,[]),
    (0,[2, 2, 2, 83, 227, 3527]), (3,[]), (11,[]), (7,[]), (3,[]), (7,[]), (401,[]), (3,[]),
    (21401,[]), (0,[2, 787, 342527]), (3,[]), (17,[]), (7,[]), (3,[]),
    (0,[2, 2, 2, 71, 439, 2179])]
private def proofRow55 : Array (ℕ × List ℕ) :=
  #[(0,[2, 272090033]), (3,[]), (7,[]), (11,[]), (3,[]), (31,[]), (97,[]), (3,[]), (587,[]),
    (7,[]), (3,[]), (7,[]), (827,[]), (3,[]), (11,[]), (13,[]), (3,[]), (37,[]), (7,[]),
    (3,[]), (11,[]), (17,[]), (3,[]), (7,[])]
private def proofRow56 : Array (ℕ × List ℕ) :=
  #[(0,[2, 197, 1432957]), (3,[]), (37,[]), (13,[]), (3,[]), (59,[]), (7,[]), (3,[]), (7,[]),
    (0,[2, 2, 2, 383, 186793]), (3,[]), (43,[]), (11,[]), (3,[]), (17,[]), (7,[]), (3,[]),
    (13,[]), (11,[]), (3,[]), (7,[]), (577,[]), (3,[]), (11,[])]
private def proofRow57 : Array (ℕ × List ℕ) :=
  #[(197,[]), (3,[]), (0,[2, 293557133]), (7,[]), (3,[]), (7,[]), (13,[]), (3,[]),
    (0,[2, 1091, 271483]), (53,[]), (3,[]), (3121,[]), (7,[]), (3,[]), (53,[]), (37,[]),
    (3,[]), (7,[]), (13,[]), (3,[]), (0,[2, 83, 199, 18253]), (11,[]), (3,[]), (181,[])]
private def proofRow58 : Array (ℕ × List ℕ) :=
  #[(7,[]), (3,[]), (7,[]), (11,[]), (3,[]), (31,[]), (43,[]), (3,[]), (11,[]), (7,[]),
    (3,[]), (0,[2, 2, 2, 77042969]), (463,[]), (3,[]), (7,[]), (0,[2, 2, 2, 83, 131, 7127]),
    (3,[]), (17,[]), (43,[]), (3,[]), (13,[]), (7,[]), (3,[]), (7,[])]
private def proofRow59 : Array (ℕ × List ℕ) :=
  #[(137,[]), (3,[]), (17,[]), (569,[]), (3,[]), (59,[]), (7,[]), (3,[]), (673,[]), (13,[]),
    (3,[]), (7,[]), (11,[]), (3,[]), (53,[]), (71,[]), (3,[]), (11,[]), (7,[]), (3,[]),
    (7,[]), (47,[]), (3,[]), (11,[])]
private def proofRow60 : Array (ℕ × List ℕ) :=
  #[(0,[2, 1481, 219433]), (3,[]), (1913,[]), (7,[]), (3,[]), (13757,[]), (97,[]), (3,[]),
    (7,[]), (31,[]), (3,[]), (13,[]), (13,[]), (3,[]), (2293,[]), (7,[]), (3,[]), (7,[]),
    (0,[2, 61, 1049, 5209]), (3,[]), (17,[]), (11,[]), (3,[]), (0,[2, 2, 2, 1399, 59981])]
private def proofRow61 : Array (ℕ × List ℕ) :=
  #[(7,[]), (3,[]), (11,[]), (59,[]), (3,[]), (7,[]), (0,[2, 97, 197, 17737]), (3,[]),
    (11,[]), (79,[]), (3,[]), (1109,[]), (7,[]), (3,[]), (7,[]), (4567,[]), (3,[]), (103,[]),
    (167,[]), (3,[]), (43,[]), (7,[]), (3,[]), (24623,[])]
private def proofRow62 : Array (ℕ × List ℕ) :=
  #[(11,[]), (3,[]), (7,[]), (13,[]), (3,[]), (2557,[]), (11,[]), (3,[]), (43,[]), (7,[]),
    (3,[]), (7,[]), (127,[]), (3,[]), (71,[]), (13,[]), (3,[]), (11,[]), (7,[]), (3,[]),
    (349,[]), (613,[]), (3,[]), (7,[])]
private def proofRow63 : Array (ℕ × List ℕ) :=
  #[(701,[]), (3,[]), (443,[]), (2221,[]), (3,[]), (13,[]), (7,[]), (3,[]), (7,[]), (11,[]),
    (3,[]), (0,[2, 2, 2, 2777, 32797]), (0,[2, 364796609]), (3,[]), (59,[]), (7,[]), (3,[]),
    (13,[]), (13,[]), (3,[]), (7,[]), (47,[]), (3,[]), (173,[])]
private def proofRow64 : Array (ℕ × List ℕ) :=
  #[(53,[]), (3,[]), (11,[]), (7,[]), (3,[]), (7,[]), (13,[]), (3,[]), (89,[]), (17,[]),
    (3,[]), (0,[2, 2, 2, 43, 2186627]), (7,[]), (3,[]), (5081,[]), (13219,[]), (3,[]),
    (7,[]), (11,[]), (3,[]), (13,[]), (0,[2, 2, 2, 95267021]), (3,[]), (37,[])]
private def proofRow65 : Array (ℕ × List ℕ) :=
  #[(7,[]), (3,[]), (7,[]), (107,[]), (3,[]), (11,[]), (21017,[]), (3,[]), (13,[]), (7,[]),
    (3,[]), (11,[]), (181,[]), (3,[]), (7,[]), (0,[2, 2, 2, 97523267]), (3,[]), (409,[]),
    (47,[]), (3,[]), (47,[]), (7,[]), (3,[]), (7,[])]
private def proofRow66 : Array (ℕ × List ℕ) :=
  #[(103,[]), (3,[]), (0,[2, 395660333]), (11,[]), (3,[]), (53,[]), (7,[]), (3,[]),
    (0,[2, 398713649]), (11,[]), (3,[]), (7,[]), (17,[]), (3,[]), (11,[]),
    (0,[2, 2, 2, 100572671]), (3,[]), (263,[]), (7,[]), (3,[]), (7,[]), (17,[]), (3,[]),
    (13,[])]
private def proofRow67 : Array (ℕ × List ℕ) :=
  #[(13,[]), (3,[]), (0,[2, 407944013]), (7,[]), (3,[]), (17,[]), (31,[]), (3,[]), (7,[]),
    (97,[]), (3,[]), (0,[2, 2, 2, 103149701]), (11,[]), (3,[]), (17,[]), (7,[]), (3,[]),
    (7,[]), (11,[]), (3,[]), (21491,[]), (461,[]), (3,[]), (11,[])]
private def proofRow68 : Array (ℕ × List ℕ) :=
  #[(7,[]), (3,[]), (13,[]), (31,[]), (3,[]), (7,[]), (0,[2, 422512301]), (3,[]), (97,[]),
    (0,[2, 2, 2, 61, 1738067]), (3,[]), (197,[]), (7,[]), (3,[]), (7,[]), (13,[]), (3,[]),
    (167,[]), (0,[2, 428834093]), (3,[]), (0,[2, 429892289]), (7,[]), (3,[]), (823,[])]
private def proofRow69 : Array (ℕ × List ℕ) :=
  #[(17,[]), (3,[]), (7,[]), (11,[]), (3,[]), (20857,[]), (271,[]), (3,[]), (11,[]), (7,[]),
    (3,[]), (7,[]), (43,[]), (3,[]), (11,[]), (941,[]), (3,[]), (13,[]), (7,[]), (3,[]),
    (31,[]), (0,[2, 2, 2, 499, 222059]), (3,[]), (7,[])]
private def proofRow70 : Array (ℕ × List ℕ) :=
  #[(5923,[]), (3,[]), (997,[]), (0,[2, 2, 2, 111615269]), (3,[]), (13,[]), (7,[]), (3,[]),
    (7,[]), (349,[]), (3,[]), (0,[2, 2, 2, 43, 307, 8537]), (11,[]), (3,[]), (5011,[]),
    (7,[]), (3,[]), (11,[]), (13,[]), (3,[]), (7,[]), (0,[2, 2, 2, 47, 2426731]), (3,[]),
    (11,[])]
private def proofRow71 : Array (ℕ × List ℕ) :=
  #[(0,[2, 5953, 76913]), (3,[]), (4349,[]), (7,[]), (3,[]), (7,[]), (79,[]), (3,[]),
    (13,[]), (1303,[]), (3,[]), (17,[]), (7,[]), (3,[]), (3461,[]), (11,[]), (3,[]), (7,[]),
    (89,[]), (3,[]), (13,[]), (11,[]), (3,[]), (4007,[])]
private def proofRow72 : Array (ℕ × List ℕ) :=
  #[(7,[]), (3,[]), (7,[]), (127,[]), (3,[]), (0,[2, 2, 2, 821, 144289]),
    (0,[2, 43, 1013, 10891]), (3,[]), (11,[]), (7,[]), (3,[]),
    (0,[2, 2, 2, 47, 53, 83, 577]), (0,[2, 13999, 34127]), (3,[]), (7,[]), (79,[]), (3,[]),
    (491,[]), (29231,[]), (3,[]), (53,[]), (7,[]), (3,[]), (7,[])]
private def proofRow73 : Array (ℕ × List ℕ) :=
  #[(11,[]), (3,[]), (43,[]), (683,[]), (3,[]), (0,[2, 2, 2, 1889, 64489]), (7,[]), (3,[]),
    (13003,[]), (977,[]), (3,[]), (7,[]), (13,[]), (3,[]), (17,[]),
    (0,[2, 2, 2, 383, 321757]), (3,[]), (11,[]), (7,[]), (3,[]), (7,[]),
    (0,[2, 2, 2, 173, 179, 4007]), (3,[]), (17,[])]
private def proofRow74 : Array (ℕ × List ℕ) :=
  #[(13,[]), (3,[]), (0,[2, 499187501]), (7,[]), (3,[]), (37,[]), (0,[2, 167, 167, 17981]),
    (3,[]), (7,[]), (11,[]), (3,[]), (21191,[]), (0,[2, 16007, 31543]), (3,[]), (13,[]),
    (7,[]), (3,[]), (7,[]), (0,[2, 641, 793069]), (3,[]), (11,[]), (43,[]), (3,[]), (3461,[])]
private def proofRow75 : Array (ℕ × List ℕ) :=
  #[(7,[]), (3,[]), (11,[]), (13,[]), (3,[]), (7,[]), (53,[]), (3,[]), (173,[]), (17,[]),
    (3,[]), (89,[]), (7,[]), (3,[]), (7,[]), (13,[]), (3,[]), (17,[]), (11,[]), (3,[]),
    (71,[]), (7,[]), (3,[]), (0,[2, 2, 2, 131297519])]
private def proofRow76 : Array (ℕ × List ℕ) :=
  #[(11,[]), (3,[]), (7,[]), (37,[]), (3,[]), (11,[]), (743,[]), (3,[]), (109,[]), (7,[]),
    (3,[]), (7,[]), (0,[2, 532824833]), (3,[]), (0,[2, 15541, 34361]), (797,[]), (3,[]),
    (13,[]), (7,[]), (3,[]), (0,[2, 537550529]), (257,[]), (3,[]), (7,[])]
private def proofRow77 : Array (ℕ × List ℕ) :=
  #[(2237,[]), (3,[]), (1031,[]), (11,[]), (3,[]), (0,[2, 2, 2, 409, 331841]), (7,[]),
    (3,[]), (7,[]), (11,[]), (3,[]), (53,[]), (17,[]), (3,[]), (11,[]), (7,[]), (3,[]),
    (3643,[]), (307,[]), (3,[]), (7,[]), (631,[]), (3,[]), (43,[])]
private def proofRow78 : Array (ℕ × List ℕ) :=
  #[(7919,[]), (3,[]), (263,[]), (7,[]), (3,[]), (7,[]), (4241,[]), (3,[]), (13,[]), (13,[]),
    (3,[]), (31,[]), (7,[]), (3,[]), (0,[2, 83, 1123, 6037]), (0,[2, 2, 2, 71, 313, 6337]),
    (3,[]), (7,[]), (11,[]), (3,[]), (37,[]), (13,[]), (3,[]), (11,[])]
private def proofRow79 : Array (ℕ × List ℕ) :=
  #[(7,[]), (3,[]), (7,[]), (0,[2, 2, 2, 142651121]), (3,[]), (11,[]), (17,[]), (3,[]),
    (5639,[]), (7,[]), (3,[]), (13,[]), (97,[]), (3,[]), (7,[]), (17,[]), (3,[]),
    (0,[2, 2, 2, 41, 3531559]), (31,[]), (3,[]), (0,[2, 173, 3358501]), (7,[]), (3,[]),
    (7,[])]
private def proofRow80 : Array (ℕ × List ℕ) :=
  #[(13,[]), (3,[]), (0,[2, 584719469]), (11,[]), (3,[]), (16091,[]), (7,[]), (3,[]),
    (11,[]), (37,[]), (3,[]), (7,[]), (13,[]), (3,[]), (11,[]), (0,[2, 2, 2, 197, 752251]),
    (3,[]), (691,[]), (7,[]), (3,[]), (7,[]), (109,[]), (3,[]), (0,[2, 2, 2, 8171, 18289])]
private def proofRow81 : Array (ℕ × List ℕ) :=
  #[(503,[]), (3,[]), (13,[]), (7,[]), (3,[]), (0,[2, 2, 2, 43, 43, 167, 487]), (11,[]),
    (3,[]), (7,[]), (17,[]), (3,[]), (31,[]), (11,[]), (3,[]), (13,[]), (7,[]), (3,[]),
    (7,[]), (17,[]), (3,[]), (137,[]), (53,[]), (3,[]), (11,[])]
private def proofRow82 : Array (ℕ × List ℕ) :=
  #[(7,[]), (3,[]), (17,[]), (13,[]), (3,[]), (7,[]), (103,[]), (3,[]), (31,[]), (8693,[]),
    (3,[]), (17,[]), (7,[]), (3,[]), (7,[]), (11,[]), (3,[]), (13,[]), (31,[]), (3,[]),
    (569,[]), (7,[]), (3,[]), (107,[])]
private def proofRow83 : Array (ℕ × List ℕ) :=
  #[(0,[2, 43, 419, 34897]), (3,[]), (7,[]), (0,[2, 2, 2, 41, 3845497]), (3,[]), (13,[]),
    (13,[]), (3,[]), (11,[]), (7,[]), (3,[]), (7,[]), (17,[]), (3,[]), (0,[2, 637734893]),
    (31,[]), (3,[]), (499,[]), (7,[]), (3,[]), (37,[]), (17,[]), (3,[]), (7,[])]
private def proofRow84 : Array (ℕ × List ℕ) :=
  #[(11,[]), (3,[]), (53,[]), (0,[2, 2, 2, 161536301]), (3,[]), (17,[]), (7,[]), (3,[]),
    (7,[]), (229,[]), (3,[]), (11,[]), (97,[]), (3,[]), (17,[]), (7,[]), (3,[]), (11,[]),
    (0,[2, 655917869]), (3,[]), (7,[]), (13,[]), (3,[]), (109,[])]
private def proofRow85 : Array (ℕ × List ℕ) :=
  #[(37,[]), (3,[]), (13151,[]), (7,[]), (3,[]), (7,[]), (0,[2, 3181, 208673]), (3,[]),
    (31,[]), (11,[]), (3,[]), (569,[]), (7,[]), (3,[]), (173,[]), (11,[]), (3,[]), (7,[]),
    (0,[2, 547, 1227983]), (3,[]), (11,[]), (0,[2, 2, 2, 197, 839, 1019]), (3,[]), (13,[])]
private def proofRow86 : Array (ℕ × List ℕ) :=
  #[(7,[]), (3,[]), (7,[]), (449,[]), (3,[]), (31,[]), (59,[]), (3,[]), (17,[]), (7,[]),
    (3,[]), (13,[]), (13,[]), (3,[]), (7,[]), (31,[]), (3,[]), (17,[]), (11,[]), (3,[]),
    (0,[2, 689023169]), (7,[]), (3,[]), (7,[])]
private def proofRow87 : Array (ℕ × List ℕ) :=
  #[(11,[]), (3,[]), (461,[]), (0,[2, 2, 2, 739, 234683]), (3,[]), (11,[]), (7,[]), (3,[]),
    (1499,[]), (47,[]), (3,[]), (7,[]), (31,[]), (3,[]), (13,[]), (9377,[]), (3,[]), (79,[]),
    (7,[]), (3,[]), (7,[]), (3433,[]), (3,[]), (0,[2, 2, 2, 1163, 152029])]
private def proofRow88 : Array (ℕ × List ℕ) :=
  #[(127,[]), (3,[]), (13,[]), (7,[]), (3,[]), (0,[2, 2, 2, 1489, 119429]), (991,[]), (3,[]),
    (7,[]), (11,[]), (3,[]), (17,[]), (53,[]), (3,[]), (11,[]), (7,[]), (3,[]), (7,[]),
    (3187,[]), (3,[]), (11,[]), (0,[2, 2, 2, 53, 3406873]), (3,[]), (127,[])]
private def proofRow89 : Array (ℕ × List ℕ) :=
  #[(7,[]), (3,[]), (79,[]), (0,[2, 2, 2, 181595081]), (3,[]), (7,[]), (47,[]), (3,[]),
    (47,[]), (3083,[]), (3,[]), (36943,[]), (7,[]), (3,[]), (7,[]), (37,[]), (3,[]), (13,[]),
    (11,[]), (3,[]), (197,[]), (7,[]), (3,[]), (11,[])]
private def proofRow90 : Array (ℕ × List ℕ) :=
  #[(37,[]), (3,[]), (7,[]), (21871,[]), (3,[]), (11,[]), (13,[]), (3,[]), (1607,[]), (7,[]),
    (3,[]), (7,[]), (31,[]), (3,[]), (17,[]), (59,[]), (3,[]), (53,[]), (7,[]), (3,[]),
    (13,[]), (11,[]), (3,[]), (7,[])]
private def proofRow91 : Array (ℕ × List ℕ) :=
  #[(43,[]), (3,[]), (14281,[]), (11,[]), (3,[]), (47,[]), (7,[]), (3,[]), (7,[]), (13,[]),
    (3,[]), (0,[2, 2, 2, 113, 1693429]), (0,[2, 766136513]), (3,[]), (11,[]), (7,[]), (3,[]),
    (0,[2, 2, 2, 5563, 34589]), (103,[]), (3,[]), (7,[]), (13,[]), (3,[]), (787,[])]
private def proofRow92 : Array (ℕ × List ℕ) :=
  #[(17,[]), (3,[]), (0,[2, 3373, 230081]), (7,[]), (3,[]), (7,[]), (11,[]), (3,[]),
    (739,[]), (17,[]), (3,[]), (13,[]), (7,[]), (3,[]), (97,[]), (0,[2, 2, 2, 2917, 67307]),
    (3,[]), (7,[]), (0,[2, 787486253]), (3,[]), (0,[2, 788920001]), (2389,[]), (3,[]),
    (11,[])]
private def proofRow93 : Array (ℕ × List ℕ) :=
  #[(7,[]), (3,[]), (7,[]), (0,[2, 2, 2, 43, 4615979]), (3,[]), (0,[2, 2, 2, 83, 2395747]),
    (47,[]), (3,[]), (157,[]), (7,[]), (3,[]), (1621,[]), (13,[]), (3,[]), (7,[]), (11,[]),
    (3,[]), (32413,[]), (89,[]), (3,[]), (1303,[]), (7,[]), (3,[]), (7,[])]
private def proofRow94 : Array (ℕ × List ℕ) :=
  #[(89,[]), (3,[]), (11,[]), (17,[]), (3,[]), (11839,[]), (7,[]), (3,[]), (11,[]), (31,[]),
    (3,[]), (7,[]), (17,[]), (3,[]), (13,[]), (13,[]), (3,[]), (9677,[]), (7,[]), (3,[]),
    (7,[]), (0,[2, 2, 2, 206113541]), (3,[]), (0,[2, 2, 2, 206480291])]
private def proofRow95 : Array (ℕ × List ℕ) :=
  #[(11,[]), (3,[]), (30347,[]), (7,[]), (3,[]), (17,[]), (11,[]), (3,[]), (7,[]),
    (0,[2, 2, 2, 208318931]), (3,[]), (11,[]), (0,[2, 53, 173, 91121]), (3,[]),
    (0,[2, 947, 883807]), (7,[]), (3,[]), (7,[]), (0,[2, 11117, 75553]), (3,[]), (4027,[]),
    (43,[]), (3,[]), (617,[])]
private def proofRow96 : Array (ℕ × List ℕ) :=
  #[(7,[]), (3,[]), (59,[]), (521,[]), (3,[]), (7,[]), (13,[]), (3,[]), (107,[]), (11,[]),
    (3,[]), (359,[]), (7,[]), (3,[]), (7,[]), (11,[]), (3,[]), (1087,[]), (13,[]), (3,[]),
    (11,[]), (7,[]), (3,[]), (17,[])]
private def proofRow97 : Array (ℕ × List ℕ) :=
  #[(0,[2, 3511, 245591]), (3,[]), (7,[]), (53,[]), (3,[]), (0,[2, 2, 2, 216505769]),
    (0,[2, 22093, 39233]), (3,[]), (13,[]), (7,[]), (3,[]), (7,[]), (1283,[]), (3,[]),
    (79,[]), (1879,[]), (3,[]), (37,[]), (7,[]), (3,[]), (13,[]), (13,[]), (3,[]), (7,[])]
private def proofRow98 : Array (ℕ × List ℕ) :=
  #[(11,[]), (3,[]), (71,[]), (0,[2, 2, 2, 220658357]), (3,[]), (11,[]), (7,[]), (3,[]),
    (7,[]), (13,[]), (3,[]), (11,[]), (0,[2, 41, 43, 504523]), (3,[]), (109,[]), (7,[]),
    (3,[]), (157,[]), (17,[]), (3,[]), (7,[]), (37,[]), (3,[]), (13,[])]
private def proofRow99 : Array (ℕ × List ℕ) :=
  #[(1493,[]), (3,[]), (17,[]), (7,[]), (3,[]), (7,[]), (37,[]), (3,[]), (53,[]), (11,[]),
    (3,[]), (13,[]), (7,[]), (3,[]), (11,[]), (11117,[]), (3,[]), (7,[]),
    (0,[2, 919, 992891]), (3,[]), (11,[]), (157,[]), (3,[]), (43,[])]
private def proofRow100 : Array (ℕ × List ℕ) :=
  #[(7,[]), (3,[]), (7,[]), (0,[2, 2, 2, 83, 2769343])]
private def proofRow (p : ℕ) : ℕ × List ℕ :=
  ((if p<1200 then
    (if p<600 then
      (if p<288 then
        (if p<144 then
          (if p<72 then
            (if p<24 then
              proofRow0 else
              (if p<48 then
                proofRow1 else
                proofRow2)) else
            (if p<96 then
              proofRow3 else
              (if p<120 then
                proofRow4 else
                proofRow5))) else
          (if p<216 then
            (if p<168 then
              proofRow6 else
              (if p<192 then
                proofRow7 else
                proofRow8)) else
            (if p<240 then
              proofRow9 else
              (if p<264 then
                proofRow10 else
                proofRow11)))) else
        (if p<432 then
          (if p<360 then
            (if p<312 then
              proofRow12 else
              (if p<336 then
                proofRow13 else
                proofRow14)) else
            (if p<384 then
              proofRow15 else
              (if p<408 then
                proofRow16 else
                proofRow17))) else
          (if p<504 then
            (if p<456 then
              proofRow18 else
              (if p<480 then
                proofRow19 else
                proofRow20)) else
            (if p<552 then
              (if p<528 then
                proofRow21 else
                proofRow22) else
              (if p<576 then
                proofRow23 else
                proofRow24))))) else
      (if p<888 then
        (if p<744 then
          (if p<672 then
            (if p<624 then
              proofRow25 else
              (if p<648 then
                proofRow26 else
                proofRow27)) else
            (if p<696 then
              proofRow28 else
              (if p<720 then
                proofRow29 else
                proofRow30))) else
          (if p<816 then
            (if p<768 then
              proofRow31 else
              (if p<792 then
                proofRow32 else
                proofRow33)) else
            (if p<840 then
              proofRow34 else
              (if p<864 then
                proofRow35 else
                proofRow36)))) else
        (if p<1032 then
          (if p<960 then
            (if p<912 then
              proofRow37 else
              (if p<936 then
                proofRow38 else
                proofRow39)) else
            (if p<984 then
              proofRow40 else
              (if p<1008 then
                proofRow41 else
                proofRow42))) else
          (if p<1104 then
            (if p<1056 then
              proofRow43 else
              (if p<1080 then
                proofRow44 else
                proofRow45)) else
            (if p<1152 then
              (if p<1128 then
                proofRow46 else
                proofRow47) else
              (if p<1176 then
                proofRow48 else
                proofRow49)))))) else
    (if p<1800 then
      (if p<1488 then
        (if p<1344 then
          (if p<1272 then
            (if p<1224 then
              proofRow50 else
              (if p<1248 then
                proofRow51 else
                proofRow52)) else
            (if p<1296 then
              proofRow53 else
              (if p<1320 then
                proofRow54 else
                proofRow55))) else
          (if p<1416 then
            (if p<1368 then
              proofRow56 else
              (if p<1392 then
                proofRow57 else
                proofRow58)) else
            (if p<1440 then
              proofRow59 else
              (if p<1464 then
                proofRow60 else
                proofRow61)))) else
        (if p<1632 then
          (if p<1560 then
            (if p<1512 then
              proofRow62 else
              (if p<1536 then
                proofRow63 else
                proofRow64)) else
            (if p<1584 then
              proofRow65 else
              (if p<1608 then
                proofRow66 else
                proofRow67))) else
          (if p<1704 then
            (if p<1656 then
              proofRow68 else
              (if p<1680 then
                proofRow69 else
                proofRow70)) else
            (if p<1752 then
              (if p<1728 then
                proofRow71 else
                proofRow72) else
              (if p<1776 then
                proofRow73 else
                proofRow74))))) else
      (if p<2112 then
        (if p<1944 then
          (if p<1872 then
            (if p<1824 then
              proofRow75 else
              (if p<1848 then
                proofRow76 else
                proofRow77)) else
            (if p<1896 then
              proofRow78 else
              (if p<1920 then
                proofRow79 else
                proofRow80))) else
          (if p<2016 then
            (if p<1968 then
              proofRow81 else
              (if p<1992 then
                proofRow82 else
                proofRow83)) else
            (if p<2064 then
              (if p<2040 then
                proofRow84 else
                proofRow85) else
              (if p<2088 then
                proofRow86 else
                proofRow87)))) else
        (if p<2256 then
          (if p<2184 then
            (if p<2136 then
              proofRow88 else
              (if p<2160 then
                proofRow89 else
                proofRow90)) else
            (if p<2208 then
              proofRow91 else
              (if p<2232 then
                proofRow92 else
                proofRow93))) else
          (if p<2328 then
            (if p<2280 then
              proofRow94 else
              (if p<2304 then
                proofRow95 else
                proofRow96)) else
            (if p<2376 then
              (if p<2352 then
                proofRow97 else
                proofRow98) else
              (if p<2400 then
                proofRow99 else
                proofRow100)))))))).getD (p%24) (0,[])
private def endpoint (k : ℕ) := k==27 || k==2403
private def checkRow (k : ℕ) : Bool := if k>2403 then true else
  let p := cval k; let (d,qs) := proofRow k
  if d != 0 then 1<d && d<p && p%d==0 else
    let a := if endpoint k then (if k=27 then 5 else 3) else base k
    qs.prod == p-1 && qs.all checkedPrime && powMod a (p-1) p == 1 &&
      qs.all (fun q => powMod a ((p-1)/q) p != 1)
private lemma allRowsAt0 : (List.range' 0 24).all checkRow=true := by decide +kernel
private lemma allRowsAt1 : (List.range' 24 24).all checkRow=true := by decide +kernel
private lemma allRowsAt2 : (List.range' 48 24).all checkRow=true := by decide +kernel
private lemma allRowsAt3 : (List.range' 72 24).all checkRow=true := by decide +kernel
private lemma allRowsAt4 : (List.range' 96 24).all checkRow=true := by decide +kernel
private lemma allRowsAt5 : (List.range' 120 24).all checkRow=true := by decide +kernel
private lemma allRowsAt6 : (List.range' 144 24).all checkRow=true := by decide +kernel
private lemma allRowsAt7 : (List.range' 168 24).all checkRow=true := by decide +kernel
private lemma allRowsAt8 : (List.range' 192 24).all checkRow=true := by decide +kernel
private lemma allRowsAt9 : (List.range' 216 24).all checkRow=true := by decide +kernel
private lemma allRowsAt10 : (List.range' 240 24).all checkRow=true := by decide +kernel
private lemma allRowsAt11 : (List.range' 264 24).all checkRow=true := by decide +kernel
private lemma allRowsAt12 : (List.range' 288 24).all checkRow=true := by decide +kernel
private lemma allRowsAt13 : (List.range' 312 24).all checkRow=true := by decide +kernel
private lemma allRowsAt14 : (List.range' 336 24).all checkRow=true := by decide +kernel
private lemma allRowsAt15 : (List.range' 360 24).all checkRow=true := by decide +kernel
private lemma allRowsAt16 : (List.range' 384 24).all checkRow=true := by decide +kernel
private lemma allRowsAt17 : (List.range' 408 24).all checkRow=true := by decide +kernel
private lemma allRowsAt18 : (List.range' 432 24).all checkRow=true := by decide +kernel
private lemma allRowsAt19 : (List.range' 456 24).all checkRow=true := by decide +kernel
private lemma allRowsAt20 : (List.range' 480 24).all checkRow=true := by decide +kernel
private lemma allRowsAt21 : (List.range' 504 24).all checkRow=true := by decide +kernel
private lemma allRowsAt22 : (List.range' 528 24).all checkRow=true := by decide +kernel
private lemma allRowsAt23 : (List.range' 552 24).all checkRow=true := by decide +kernel
private lemma allRowsAt24 : (List.range' 576 24).all checkRow=true := by decide +kernel
private lemma allRowsAt25 : (List.range' 600 24).all checkRow=true := by decide +kernel
private lemma allRowsAt26 : (List.range' 624 24).all checkRow=true := by decide +kernel
private lemma allRowsAt27 : (List.range' 648 24).all checkRow=true := by decide +kernel
private lemma allRowsAt28 : (List.range' 672 24).all checkRow=true := by decide +kernel
private lemma allRowsAt29 : (List.range' 696 24).all checkRow=true := by decide +kernel
private lemma allRowsAt30 : (List.range' 720 24).all checkRow=true := by decide +kernel
private lemma allRowsAt31 : (List.range' 744 24).all checkRow=true := by decide +kernel
private lemma allRowsAt32 : (List.range' 768 24).all checkRow=true := by decide +kernel
private lemma allRowsAt33 : (List.range' 792 24).all checkRow=true := by decide +kernel
private lemma allRowsAt34 : (List.range' 816 24).all checkRow=true := by decide +kernel
private lemma allRowsAt35 : (List.range' 840 24).all checkRow=true := by decide +kernel
private lemma allRowsAt36 : (List.range' 864 24).all checkRow=true := by decide +kernel
private lemma allRowsAt37 : (List.range' 888 24).all checkRow=true := by decide +kernel
private lemma allRowsAt38 : (List.range' 912 24).all checkRow=true := by decide +kernel
private lemma allRowsAt39 : (List.range' 936 24).all checkRow=true := by decide +kernel
private lemma allRowsAt40 : (List.range' 960 24).all checkRow=true := by decide +kernel
private lemma allRowsAt41 : (List.range' 984 24).all checkRow=true := by decide +kernel
private lemma allRowsAt42 : (List.range' 1008 24).all checkRow=true := by decide +kernel
private lemma allRowsAt43 : (List.range' 1032 24).all checkRow=true := by decide +kernel
private lemma allRowsAt44 : (List.range' 1056 24).all checkRow=true := by decide +kernel
private lemma allRowsAt45 : (List.range' 1080 24).all checkRow=true := by decide +kernel
private lemma allRowsAt46 : (List.range' 1104 24).all checkRow=true := by decide +kernel
private lemma allRowsAt47 : (List.range' 1128 24).all checkRow=true := by decide +kernel
private lemma allRowsAt48 : (List.range' 1152 24).all checkRow=true := by decide +kernel
private lemma allRowsAt49 : (List.range' 1176 24).all checkRow=true := by decide +kernel
private lemma allRowsAt50 : (List.range' 1200 24).all checkRow=true := by decide +kernel
private lemma allRowsAt51 : (List.range' 1224 24).all checkRow=true := by decide +kernel
private lemma allRowsAt52 : (List.range' 1248 24).all checkRow=true := by decide +kernel
private lemma allRowsAt53 : (List.range' 1272 24).all checkRow=true := by decide +kernel
private lemma allRowsAt54 : (List.range' 1296 24).all checkRow=true := by decide +kernel
private lemma allRowsAt55 : (List.range' 1320 24).all checkRow=true := by decide +kernel
private lemma allRowsAt56 : (List.range' 1344 24).all checkRow=true := by decide +kernel
private lemma allRowsAt57 : (List.range' 1368 24).all checkRow=true := by decide +kernel
private lemma allRowsAt58 : (List.range' 1392 24).all checkRow=true := by decide +kernel
private lemma allRowsAt59 : (List.range' 1416 24).all checkRow=true := by decide +kernel
private lemma allRowsAt60 : (List.range' 1440 24).all checkRow=true := by decide +kernel
private lemma allRowsAt61 : (List.range' 1464 24).all checkRow=true := by decide +kernel
private lemma allRowsAt62 : (List.range' 1488 24).all checkRow=true := by decide +kernel
private lemma allRowsAt63 : (List.range' 1512 24).all checkRow=true := by decide +kernel
private lemma allRowsAt64 : (List.range' 1536 24).all checkRow=true := by decide +kernel
private lemma allRowsAt65 : (List.range' 1560 24).all checkRow=true := by decide +kernel
private lemma allRowsAt66 : (List.range' 1584 24).all checkRow=true := by decide +kernel
private lemma allRowsAt67 : (List.range' 1608 24).all checkRow=true := by decide +kernel
private lemma allRowsAt68 : (List.range' 1632 24).all checkRow=true := by decide +kernel
private lemma allRowsAt69 : (List.range' 1656 24).all checkRow=true := by decide +kernel
private lemma allRowsAt70 : (List.range' 1680 24).all checkRow=true := by decide +kernel
private lemma allRowsAt71 : (List.range' 1704 24).all checkRow=true := by decide +kernel
private lemma allRowsAt72 : (List.range' 1728 24).all checkRow=true := by decide +kernel
private lemma allRowsAt73 : (List.range' 1752 24).all checkRow=true := by decide +kernel
private lemma allRowsAt74 : (List.range' 1776 24).all checkRow=true := by decide +kernel
private lemma allRowsAt75 : (List.range' 1800 24).all checkRow=true := by decide +kernel
private lemma allRowsAt76 : (List.range' 1824 24).all checkRow=true := by decide +kernel
private lemma allRowsAt77 : (List.range' 1848 24).all checkRow=true := by decide +kernel
private lemma allRowsAt78 : (List.range' 1872 24).all checkRow=true := by decide +kernel
private lemma allRowsAt79 : (List.range' 1896 24).all checkRow=true := by decide +kernel
private lemma allRowsAt80 : (List.range' 1920 24).all checkRow=true := by decide +kernel
private lemma allRowsAt81 : (List.range' 1944 24).all checkRow=true := by decide +kernel
private lemma allRowsAt82 : (List.range' 1968 24).all checkRow=true := by decide +kernel
private lemma allRowsAt83 : (List.range' 1992 24).all checkRow=true := by decide +kernel
private lemma allRowsAt84 : (List.range' 2016 24).all checkRow=true := by decide +kernel
private lemma allRowsAt85 : (List.range' 2040 24).all checkRow=true := by decide +kernel
private lemma allRowsAt86 : (List.range' 2064 24).all checkRow=true := by decide +kernel
private lemma allRowsAt87 : (List.range' 2088 24).all checkRow=true := by decide +kernel
private lemma allRowsAt88 : (List.range' 2112 24).all checkRow=true := by decide +kernel
private lemma allRowsAt89 : (List.range' 2136 24).all checkRow=true := by decide +kernel
private lemma allRowsAt90 : (List.range' 2160 24).all checkRow=true := by decide +kernel
private lemma allRowsAt91 : (List.range' 2184 24).all checkRow=true := by decide +kernel
private lemma allRowsAt92 : (List.range' 2208 24).all checkRow=true := by decide +kernel
private lemma allRowsAt93 : (List.range' 2232 24).all checkRow=true := by decide +kernel
private lemma allRowsAt94 : (List.range' 2256 24).all checkRow=true := by decide +kernel
private lemma allRowsAt95 : (List.range' 2280 24).all checkRow=true := by decide +kernel
private lemma allRowsAt96 : (List.range' 2304 24).all checkRow=true := by decide +kernel
private lemma allRowsAt97 : (List.range' 2328 24).all checkRow=true := by decide +kernel
private lemma allRowsAt98 : (List.range' 2352 24).all checkRow=true := by decide +kernel
private lemma allRowsAt99 : (List.range' 2376 24).all checkRow=true := by decide +kernel
private lemma allRowsAt100 : (List.range' 2400 24).all checkRow=true := by decide +kernel
private lemma allRows (p : ℕ) (hp : p ≤ 2403) : checkRow p = true := by
  let j : Fin 101 := ⟨p/24,by omega⟩
  have v : ∀ k : Fin 101,(List.range' (k.val*24) 24).all checkRow=true := by
    intro k; fin_cases k
    · exact allRowsAt0
    · exact allRowsAt1
    · exact allRowsAt2
    · exact allRowsAt3
    · exact allRowsAt4
    · exact allRowsAt5
    · exact allRowsAt6
    · exact allRowsAt7
    · exact allRowsAt8
    · exact allRowsAt9
    · exact allRowsAt10
    · exact allRowsAt11
    · exact allRowsAt12
    · exact allRowsAt13
    · exact allRowsAt14
    · exact allRowsAt15
    · exact allRowsAt16
    · exact allRowsAt17
    · exact allRowsAt18
    · exact allRowsAt19
    · exact allRowsAt20
    · exact allRowsAt21
    · exact allRowsAt22
    · exact allRowsAt23
    · exact allRowsAt24
    · exact allRowsAt25
    · exact allRowsAt26
    · exact allRowsAt27
    · exact allRowsAt28
    · exact allRowsAt29
    · exact allRowsAt30
    · exact allRowsAt31
    · exact allRowsAt32
    · exact allRowsAt33
    · exact allRowsAt34
    · exact allRowsAt35
    · exact allRowsAt36
    · exact allRowsAt37
    · exact allRowsAt38
    · exact allRowsAt39
    · exact allRowsAt40
    · exact allRowsAt41
    · exact allRowsAt42
    · exact allRowsAt43
    · exact allRowsAt44
    · exact allRowsAt45
    · exact allRowsAt46
    · exact allRowsAt47
    · exact allRowsAt48
    · exact allRowsAt49
    · exact allRowsAt50
    · exact allRowsAt51
    · exact allRowsAt52
    · exact allRowsAt53
    · exact allRowsAt54
    · exact allRowsAt55
    · exact allRowsAt56
    · exact allRowsAt57
    · exact allRowsAt58
    · exact allRowsAt59
    · exact allRowsAt60
    · exact allRowsAt61
    · exact allRowsAt62
    · exact allRowsAt63
    · exact allRowsAt64
    · exact allRowsAt65
    · exact allRowsAt66
    · exact allRowsAt67
    · exact allRowsAt68
    · exact allRowsAt69
    · exact allRowsAt70
    · exact allRowsAt71
    · exact allRowsAt72
    · exact allRowsAt73
    · exact allRowsAt74
    · exact allRowsAt75
    · exact allRowsAt76
    · exact allRowsAt77
    · exact allRowsAt78
    · exact allRowsAt79
    · exact allRowsAt80
    · exact allRowsAt81
    · exact allRowsAt82
    · exact allRowsAt83
    · exact allRowsAt84
    · exact allRowsAt85
    · exact allRowsAt86
    · exact allRowsAt87
    · exact allRowsAt88
    · exact allRowsAt89
    · exact allRowsAt90
    · exact allRowsAt91
    · exact allRowsAt92
    · exact allRowsAt93
    · exact allRowsAt94
    · exact allRowsAt95
    · exact allRowsAt96
    · exact allRowsAt97
    · exact allRowsAt98
    · exact allRowsAt99
    · exact allRowsAt100
  apply List.all_eq_true.mp (v j) p
  rw [List.mem_range']; refine ⟨p%24,Nat.mod_lt _ (by decide),?_⟩
  change p = p/24*24+1*(p%24); omega

private def witness (k : ℕ) := if endpoint k then (if k=27 then 5 else 3) else base k
private lemma classified (k : ℕ) (hk : k ≤ 2403) :
    ((cval k).Prime ↔ (proofRow k).1=0) ∧ ((proofRow k).1=0 →
      orderOf ((witness k:ℕ):ZMod (cval k))=cval k-1) := by
  let p := cval k; let d := (proofRow k).1; let qs := (proofRow k).2
  have hp : 1<p := by dsimp [p,cval,value]; split_ifs <;> omega
  have e := allRows k hk; simp only [checkRow,ite_eq_right (Nat.not_lt_of_ge hk)] at e
  by_cases hd : d=0
  · have v : qs.prod=p-1 ∧ (∀ q∈qs,checkedPrime q=true) ∧ powMod (witness k) (p-1) p=1 ∧
        ∀ q∈qs,powMod (witness k) ((p-1)/q) p≠1 := by
      simpa only [hd,ne_eq,not_true_eq_false,bne_self_eq_false,ite_false,Bool.and_eq_true,
        Bool.false_eq_true,beq_iff_eq,List.all_eq_true,bne_iff_ne,witness,p,qs,d,and_assoc] using e
    have cp : ∀ q ∈ qs,q.Prime := fun q m => checkedPrime_sound (v.2.1 q m)
    have ord := cert hp qs v.1 cp ⟨v.2.2.1,List.all_eq_true.mpr (fun q m => bne_iff_ne.mpr
      (v.2.2.2 q m))⟩
    have hprime := lucas_primality p (witness k) ((powerOne _ _ _ hp).mp v.2.2.1) (by
      intro q h dv pow; obtain ⟨a,ha,vd⟩ := h.prime.dvd_prod_iff.mp (v.1.symm ▸ dv)
      obtain rfl := (Nat.prime_dvd_prime_iff_eq h (cp _ ha)).mp vd
      exact v.2.2.2 _ ha ((powerOne _ _ _ hp).mpr pow))
    exact ⟨⟨fun _ => hd,fun _ => hprime⟩,fun _ => ord⟩
  · have h : (proofRow k).1≠0 := hd
    have v : 1<d ∧ d<p ∧ p%d=0 := by simpa [h,d,p,and_assoc] using e
    exact ⟨iff_of_false (fun pp => by
        have := (Nat.prime_def_lt.mp pp).2 d v.2.1 (Nat.dvd_of_mod_eq_zero v.2.2)
        omega) hd,fun z => (hd z).elim⟩
/-- The prime-producing indices in the inclusive range ending at the first failure. -/
public noncomputable def indices (b : Bool) : Finset ℕ := (range (stop b+1)).filter fun n =>
    (value b n).Prime
private def pos (b : Bool) (n : ℕ) := if b then 28+n else n
private def table (b : Bool) := (range (stop b+1)).filter fun n => (proofRow (pos b n)).1=0
private lemma transfer (b : Bool) {n : ℕ} (hn : n ≤ stop b) :
    cval (pos b n)=value b n ∧ pos b n≤2403 := by
  cases b
  · dsimp [pos,cval]; have v : n≤27 := hn; simp [v,value]; omega
  · change n≤2375 at hn; simp [pos,cval,value]; omega
private lemma actual (b : Bool) : indices b=table b := by
  ext n; simp only [indices,table,mem_filter,mem_range]; by_cases hn : n≤stop b
  · obtain ⟨e,h⟩ := transfer b hn; rw [←e,(classified _ h).1]
  · have ne : ¬n<stop b+1 := by omega
    simp [ne]
private lemma every (b : Bool) {n : ℕ} (hn : n ∈ indices b) (lt : n < stop b) :
    orderOf ((g b:ℕ):ZMod (value b n))=value b n-1 := by
  obtain ⟨e,h⟩ := transfer b lt.le
  have z := (classified _ h).2 ((classified _ h).1.mp (e.symm ▸ (mem_filter.mp hn).2))
  have w : witness (pos b n)=g b := by
    cases b <;> dsimp [stop] at lt <;> simp [witness,endpoint,pos,base,g] <;> split_ifs <;> omega
  rwa [w,e] at z
private lemma lastSmall : orderOf (10:ZMod 7297)=2432 := by
  apply cert (by decide) [2,2,2,2,2,2,2,19] <;> decide +kernel
private lemma lastLarge : orderOf (326:ZMod 1838843753)=22154744 := by
  apply cert (by decide) [2,2,2,2769343] <;> first | decide +kernel | norm_num
private lemma cube (x : ZMod 7297) : x^3=10 ↔ x=206 ∨ x=1284 ∨ x=5807 := by
  let prime7297 : Fact (Nat.Prime 7297) := ⟨by norm_num⟩
  have fac : x^3-10=(x-206)*(x-1284)*(x-5807) := by
    have e : (206+1284+5807:ZMod 7297)=0 := by decide +kernel
    have h : (206*1284+206*5807+1284*5807:ZMod 7297)=0 := by decide +kernel
    have v : (206*1284*5807:ZMod 7297)=10 := by decide +kernel
    linear_combination x^2*e-x*h+v
  rw [←sub_eq_zero,fac,mul_eq_zero,mul_eq_zero,sub_eq_zero,sub_eq_zero,sub_eq_zero,or_assoc]
end QuadraticRootRuns
open QuadraticRootRuns

/-- **The first failures in two quadratic families of primitive roots.**
For p=10n²+7 and 0≤n≤27 there are 17 prime values. At n=0,1,2,3,4,5,6,8,11,12,13,17,
19,20,23,25 the order of 10 modulo p is p−1. At n=27, p=7297 and the order is
2432=(p−1)/3. The three cube roots of 10 in 𝔽₇₂₉₇ are 206,1284 and 5807.
For p=326n²+3 there are 206 prime values through n=2366, the last being 1824933659;
326 generates at every one. There is no prime value for 2366<n<2375. At n=2375 the
207th prime value is 1838843753, with p−1=2³·83·2769343. The order of 326 there is
22154744=(p−1)/83. All indices start at zero.

Source: Pieter Moree, *Artin’s primitive root conjecture — a survey*,
[§9.7.12, p. 43](https://arxiv.org/pdf/math/0412262#page=43), reports Griffin’s first
failure and Lehmer’s 206 successes. The exact orders and Lehmer’s first failure are computed
  here. -/
public theorem the_first_failures_in_two_quadratic_families_of_primitive_roots :
    indices false={0,1,2,3,4,5,6,8,11,12,13,17,19,20,23,25,27} ∧
    ((indices true).filter (fun n => n ≤ 2366)).card = 206 ∧
    (indices true).card=207 ∧ (indices true).filter (fun n => 2366≤n)={2366,2375} ∧
    (∀ b n,n∈indices b → n<(if b then 2375 else 27) →
      orderOf (((if b then 326 else 10:ℕ):ZMod (value b n)))=value b n-1) ∧
    value false 27=7297 ∧ value true 2366=1824933659 ∧ value true 2375=1838843753 ∧
    orderOf (10:ZMod 7297)=2432 ∧ orderOf (326:ZMod 1838843753)=22154744 ∧
    (7297 - 1) / orderOf (10 : ZMod 7297) = 3 ∧
    (1838843753 - 1) / orderOf (326 : ZMod 1838843753) = 83 ∧
    (∀ x : ZMod 7297,x^3=10 ↔ x=206 ∨ x=1284 ∨ x=5807) := by
  refine ⟨?_, ?_, ?_, ?_, fun b n m h => every b m h, rfl, rfl, rfl, lastSmall,
    lastLarge, ?_, ?_, cube⟩
  · rw [actual]; decide +kernel
  · rw [actual]; decide +kernel
  · rw [actual]; decide +kernel
  · rw [actual]; decide +kernel
  · rw [lastSmall]
  · rw [lastLarge]
end MetaMathlibExt

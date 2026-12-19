/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Compare periodic points of two reciprocal twist classes -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def p (i : Fin 3) : ℕ :=
  ![19, 31, 43] i

private def g (i : Fin 3) : ℕ :=
  ![2, 3, 3] i

private def mapC (i : Fin 3) (b c : ℕ) (x : Fin (p i + 1)) : Fin (p i + 1) :=
  if x.val = 0 ∨ x.val = p i then Fin.ofNat (p i + 1) (p i)
  else Fin.ofNat (p i + 1) ((b * x.val + c * ((x.val : ZMod (p i))⁻¹).val) % p i)

private def f (i : Fin 3) (b : ℕ) (j : Fin 2) : Fin (p i + 1) → Fin (p i + 1) :=
  mapC i b (if j = 0 then 1 else g i)

private noncomputable def per (i : Fin 3) (b : ℕ) (j : Fin 2) (x : Fin (p i + 1)) : ℕ :=
  Function.minimalPeriod (f i b j) x

private noncomputable def h (i : Fin 3) (b : ℕ) (j : Fin 2) (n : ℕ) : ℕ :=
  (List.finRange (p i + 1)).countP (fun x ↦ decide (per i b j x = n))

private noncomputable def live (i : Fin 3) (b : ℕ) (j : Fin 2) : ℕ :=
  (List.finRange (p i + 1)).countP (fun x ↦ decide (0 < per i b j x))

private noncomputable def gap (i : Fin 3) (b : ℕ) : ℕ :=
  Nat.dist (live i b 0) (live i b 1)

private def maxC (i : Fin 3) : ℕ :=
  ![8, 16, 12] i

private def atC (i : Fin 3) : List ℕ :=
  ![([1, 18] : List ℕ), [15, 16], [2, 21, 22, 41]] i

private theorem scaling {K : Type*} [Field K] [DecidableEq K] (b c u : K) (hu : u ≠ 0) :
    Function.Semiconj (Option.map (fun x : K ↦ u * x))
      (fun z : Option K ↦ z.bind (fun x ↦ if x = 0 then none else some (b * x + c / x)))
      (fun z : Option K ↦
        z.bind (fun x ↦ if x = 0 then none else some (b * x + (c * u ^ 2) / x))) := by
  intro z
  cases z with
  | none => rfl
  | some x =>
    by_cases hx : x = 0
    · simp [hx]
    · simp [hx, hu]; field_simp

private def witness {α : Type*} [DecidableEq α] [Fintype α] (f : α → α) (x : α) (v : ℕ) :
    Bool :=
  if v = 0 then !(List.iterate f (f x) (Fintype.card α)).contains x
  else decide (f^[v] x = x) && !((List.iterate f (f x) (v - 1)).contains x)

private theorem certPeriod {α : Type*} [DecidableEq α] [Fintype α] (f : α → α) (x : α) (v : ℕ)
    (h : witness f x v = true) : Function.minimalPeriod f x = v := by
  let m := Function.minimalPeriod f x
  have bad (k : ℕ) (no : x ∉ List.iterate f (f x) k) (hp : 0 < m) (le : m ≤ k) : False := by
    apply no; apply List.mem_iff_getElem.mpr
    have l : m - 1 < (List.iterate f (f x) k).length := by rw [List.length_iterate]; omega
    refine ⟨m - 1, l, ?_⟩; rw [List.getElem_iterate, ← Function.iterate_succ_apply];
    have e : (m - 1).succ = m := by omega
    rw [e]; exact Function.isPeriodicPt_minimalPeriod f x
  by_cases hv : v = 0
  · subst v; have no : x ∉ List.iterate f (f x) (Fintype.card α) := by simpa [witness] using h
    by_contra hn; exact bad _ no (by change m ≠ 0 at hn; omega) Function.minimalPeriod_le_card
  · have ht : f^[v] x = x ∧ x ∉ List.iterate f (f x) (v - 1) := by simpa [witness, hv] using h
    have hp : Function.IsPeriodicPt f v x := ht.1;
    have hm : 0 < m := hp.minimalPeriod_pos (by
    omega)
    have le : m ≤ v := Nat.le_of_dvd (by
    omega) hp.minimalPeriod_dvd; by_contra hn
    exact bad _ ht.2 hm (by change m ≠ v at hn; omega)

private def tablePP0 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 8935713546304 else 8935713546370)
      else (if x < 3 then 8935679725698 else 8935713546370))
    else
      (if x < 6 then (if x < 5 then 4537667035266 else 13194140070080)
      else (if x < 7 then 50331648 else 274626)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 4398046511104)
      else (if x < 11 then 2147483648 else 137438953472))
    else
      (if x < 14 then (if x < 13 then 4295229440 else 4100)
      else (if x < 15 then 4672925466688 else 262144))))

private def tablePP1 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 0 else 8796093284353)
      else (if x < 3 then 0 else 4398080065536))
    else
      (if x < 6 then (if x < 5 then 1073741824 else 68719476736)
      else (if x < 7 then 4295229440 else 540672)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 4672924418306 else 4294967296)
      else (if x < 11 then 274877923584 else 4398046773248))
    else
      (if x < 14 then (if x < 13 then 128 else 4398063296512)
      else (if x < 15 then 6543114240 else 26800595952000))))

private def tablePP2 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 262144 else 262146)
      else (if x < 3 then 4398047035393 else 0))
    else
      (if x < 6 then (if x < 5 then 524290 else 262144)
      else (if x < 7 then 64 else 4398046515200)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 13400297963520 else 3271569600)
      else (if x < 11 then 137439215616 else 1))
    else
      (if x < 14 then (if x < 13 then 4400194256896 else 137439752192)
      else (if x < 15 then 2147758273 else 4295229635))))

private def tablePP3 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 17592253153280 else 4672924418048)
      else (if x < 3 then 4296015872 else 274877906944))
    else
      (if x < 6 then (if x < 5 then 26463441256452 else 139588009984)
      else (if x < 7 then 4811537776646 else 8864812498944)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 1107296256 else 26800596189184)
      else (if x < 11 then 6 else 4404591198208))
    else
      (if x < 14 then (if x < 13 then 33554432 else 8796093022208)
      else (if x < 15 then 262144 else 69793218560))))

private def tablePP4 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 4398046511104 else 4398046519296)
      else (if x < 3 then 16777216 else 13194139795584))
    else
      (if x < 6 then (if x < 5 then 13194189865152 else 4398096855040)
      else (if x < 7 then 16777216 else 4398046519424)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 17592186306560 else 17592253153280)
      else (if x < 11 then 4398113619968 else 1052928))
    else
      (if x < 14 then (if x < 13 then 0 else 278596)
      else (if x < 15 then 8796126576640 else 4398046511104))))

private def tablePP5 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 0 else 4160) else (if x < 3 then 2147745792 else 0))
    else
      (if x < 6 then (if x < 5 then 4535485464576 else 17592187093120)
      else (if x < 7 then 67108864 else 270340)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 4398063288320 else 4398046511104)
      else (if x < 11 then 0 else 0))
    else
      (if x < 14 then (if x < 13 then 1074003968 else 1597446)
      else (if x < 15 then 4466767561094 else 8935713546304))))

private def tablePP6 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 8935713546370 else 8935713546370)
      else (if x < 3 then 4468947558530 else 8935713546368))
    else
      (if x < 6 then (if x < 5 then 8935713546370 else 8935713546370)
      else (if x < 7 then 4537667035266 else 274877923584)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 4294967296 else 16384)
      else (if x < 11 then 4677219385600 else 68157440))
    else
      (if x < 14 then (if x < 13 then 2147483648 else 8192)
      else (if x < 15 then 4398114668544 else 102236160))))

private def tablePP7 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 26525719068676 else 17592253153414)
      else (if x < 3 then 4398148747264 else 0))
    else
      (if x < 6 then (if x < 5 then 262144 else 16777216)
      else (if x < 7 then 4398046511104 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 6544687104 else 102260736)
      else (if x < 11 then 4398046511104 else 0))
    else
      (if x < 14 then (if x < 13 then 275951657216 else 277025394944)
      else (if x < 15 then 4398046511104 else 0))))

private def tablePP8 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 68719476736 else 64)
      else (if x < 3 then 4398046511104 else 9075265912832))
    else
      (if x < 6 then (if x < 5 then 256 else 274877906944)
      else (if x < 7 then 4402341495042 else 137438953472)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 26388280664064 else 6543114246)
      else (if x < 11 then 4398046511232 else 0))
    else
      (if x < 14 then (if x < 13 then 4096 else 1073741824)
      else (if x < 15 then 4398046511104 else 17596481011712))))

private def tablePP9 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 1064960 else 4362076160)
      else (if x < 3 then 4398046527492 else 4398046519296))
    else
      (if x < 6 then (if x < 5 then 0 else 0)
      else (if x < 7 then 4400193994753 else 68719489216)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 3 else 13194139533312)
      else (if x < 11 then 4607426166848 else 256))
    else
      (if x < 14 then (if x < 13 then 16512 else 141733920768)
      else (if x < 15 then 4672924418048 else 206158430208))))

private def tablePP10 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 13194189864960 else 786435)
      else (if x < 3 then 4398046511296 else 4096))
    else
      (if x < 6 then (if x < 5 then 137438953472 else 128)
      else (if x < 7 then 4399120252928 else 4294967296)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 274877907204 else 17867063951616)
      else (if x < 11 then 4398046527488 else 67649536))
    else
      (if x < 14 then (if x < 13 then 64 else 68719476736)
      else (if x < 15 then 4402376081408 else 1048576))))

private def tablePP11 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 2148532224 else 67117056)
      else (if x < 3 then 4398113619968 else 0))
    else
      (if x < 6 then (if x < 5 then 68719476736 else 64)
      else (if x < 7 then 4398046511104 else 8796093022208)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 206208774144 else 3222012096)
      else (if x < 11 then 4398046511106 else 262144))
    else
      (if x < 14 then (if x < 13 then 0 else 0) else (if x < 15 then 4398063288320 else 0))))

private def tablePP12 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 1073741952 else 137438957568)
      else (if x < 3 then 4398046511104 else 279173922816))
    else
      (if x < 6 then (if x < 5 then 1048576 else 67108864)
      else (if x < 7 then 4398113636608 else 4402342543360)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 1048576 else 67108864)
      else (if x < 11 then 4402408603649 else 412318433664))
    else
      (if x < 14 then (if x < 13 then 26800595927426 else 9208409883014)
      else (if x < 15 then 4810464035200 else 0))))

private def tablePP13 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 66 else 8864812498944)
      else (if x < 3 then 4398046511104 else 0))
    else (if x < 6 then (if x < 5 then 0 else 0) else (if x < 7 then 4398046511104 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 0)
      else (if x < 11 then 4398046511104 else 2147500288))
    else
      (if x < 14 then (if x < 13 then 17871358918913 else 4672924434692)
      else (if x < 15 then 4677219393536 else 17592254218240))))

private def tablePP14 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 274911477761 else 4402342002944)
      else (if x < 3 then 4402409635844 else 0))
    else (if x < 6 then (if x < 5 then 0 else 0) else (if x < 7 then 4398046511104 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 0)
      else (if x < 11 then 4398046511104 else 138512695296))
    else
      (if x < 14 then (if x < 13 then 0 else 0)
      else (if x < 15 then 4398046515328 else 26388279091200))))

private def tablePP15 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 412335235456 else 418860237184)
      else (if x < 3 then 4404488962054 else 17592187109376))
    else
      (if x < 6 then (if x < 5 then 8796093022464 else 274877906946)
      else (if x < 7 then 4402408587268 else 256)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 1048836 else 17867131060224)
      else (if x < 11 then 4672924418048 else 68719476736))
    else
      (if x < 14 then (if x < 13 then 33554432 else 524288)
      else (if x < 15 then 4398046511168 else 0))))

private def tablePP16 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 524288 else 33554432)
      else (if x < 3 then 4398046511104 else 384))
    else
      (if x < 6 then (if x < 5 then 4810363371526 else 26388279067009)
      else (if x < 7 then 4810363371520 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 8192 else 2147483648)
      else (if x < 11 then 4398046511104 else 1064960))
    else
      (if x < 14 then (if x < 13 then 16777216 else 262144)
      else (if x < 15 then 4402408587264 else 274878963712))))

private def tablePP17 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 262144 else 16777216)
      else (if x < 3 then 4400261103872 else 17871358918912))
    else
      (if x < 6 then (if x < 5 then 0 else 0) else (if x < 7 then 4672924434692 else 524288)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 4096 else 1073741824)
      else (if x < 11 then 4398080065536 else 100663296))
    else
      (if x < 14 then (if x < 13 then 24582 else 26394721517568)
      else (if x < 15 then 4398048083968 else 4096))))

private def tablePP18 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 17867063951360 else 260)
      else (if x < 3 then 4399120252928 else 6476005376))
    else
      (if x < 6 then (if x < 5 then 1573248 else 412417523712)
      else (if x < 7 then 4398047059968 else 2147745792)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 0)
      else (if x < 11 then 4398063296512 else 17592187092992))
    else
      (if x < 14 then (if x < 13 then 17867063951360 else 260)
      else (if x < 15 then 4398113619972 else 0))))

private def tablePP19 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 8796093022208 else 2)
      else (if x < 3 then 4398046511104 else 17563648))
    else
      (if x < 6 then (if x < 5 then 206158442496 else 3221225664)
      else (if x < 7 then 4398097104896 else 1074806784)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 260 else 17867063951360)
      else (if x < 11 then 4402408591360 else 128))
    else
      (if x < 14 then (if x < 13 then 0 else 0)
      else (if x < 15 then 4535485464576 else 33570816))))

private def tablePP20 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 4398046527488 else 4294967297)
      else (if x < 3 then 4402342002688 else 786432))
    else
      (if x < 6 then (if x < 5 then 50331651 else 13194140319744)
      else (if x < 7 then 4398096842752 else 128)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 0)
      else (if x < 11 then 4535485464576 else 4296028224))
    else
      (if x < 14 then (if x < 13 then 3221237760 else 3221237760)
      else (if x < 15 then 4470054338560 else 274894684160))))

private def tablePP21 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 1048576 else 67108864)
      else (if x < 3 then 4398046773504 else 67108864))
    else
      (if x < 6 then (if x < 5 then 68157696 else 274946064384)
      else (if x < 7 then 4398047559680 else 8935713546304)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 8935713546370 else 8935713546370)
      else (if x < 11 then 8935713546370 else 8935713546370))
    else
      (if x < 14 then (if x < 13 then 8935679725698 else 8935713546370)
      else (if x < 15 then 8935713546370 else 8935713546370))))

private def tablePP22 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 8935713546370 else 4537667035266)
      else (if x < 3 then 8589934592 else 8724152322))
    else
      (if x < 6 then (if x < 5 then 35184506306560 else 35734127902720)
      else (if x < 7 then 549756338176 else 262144)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 26388279066624 else 412316860416)
      else (if x < 11 then 6444023814 else 100663296))
    else
      (if x < 14 then (if x < 13 then 4398046511104 else 0)
      else (if x < 15 then 8192 else 0))))

private def tablePP23 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 0 else 128)
      else (if x < 3 then 824633982976 else 52789644361740))
    else
      (if x < 6 then (if x < 5 then 201326656 else 52776558133248)
      else (if x < 7 then 53601393184768 else 4410934558720)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 274877939712 else 35184373137409)
      else (if x < 11 then 35184506339328 else 134218240))
    else
      (if x < 14 then (if x < 13 then 4295229444 else 17592186307072)
      else (if x < 15 then 274878955520 else 4295491584))))

private def tablePP24 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 274877906944 else 4294967298)
      else (if x < 3 then 4398113619972 else 0))
    else (if x < 6 then (if x < 5 then 4096 else 524288) else (if x < 7 then 2 else 64)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 35184372350976 else 274878988296)
      else (if x < 11 then 512 else 0))
    else
      (if x < 14 then (if x < 13 then 4295000064 else 4398182826500)
      else (if x < 15 then 206158430400 else 0))))

private def tablePP25 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 13194189864960 else 0)
      else (if x < 3 then 3221225472 else 274432))
    else
      (if x < 6 then (if x < 5 then 33554432 else 262144)
      else (if x < 7 then 0 else 8796093022209)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 4398046511104 else 8796093042688)
      else (if x < 11 then 1311045 else 262149))
    else
      (if x < 14 then (if x < 13 then 1310721 else 34885637)
      else (if x < 15 then 35192962285888 else 8589934592))))

private def tablePP26 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 35184372088832 else 134217728)
      else (if x < 3 then 549755813888 else 4947936542720))
    else (if x < 6 then (if x < 5 then 33554432 else 0) else (if x < 7 then 0 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 8796093022208 else 262144)
      else (if x < 11 then 4311760896 else 4))
    else
      (if x < 14 then (if x < 13 then 16640 else 4672925466624)
      else (if x < 15 then 4398046511360 else 4398046511104))))

private def tablePP27 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 0 else 0) else (if x < 3 then 0 else 16777216))
    else
      (if x < 6 then (if x < 5 then 262144 else 137489285120)
      else (if x < 7 then 206208761856 else 13197360758784)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 13196287016960 else 4398046511104)
      else (if x < 11 then 17575936 else 3221250048))
    else
      (if x < 14 then (if x < 13 then 1573248 else 206158454790)
      else (if x < 15 then 4398046511488 else 137439215811))))

private def tablePP28 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 26394721517568 else 26807039950848)
      else (if x < 3 then 418859974656 else 412417523718))
    else
      (if x < 6 then (if x < 5 then 4400193994752 else 17592186044800)
      else (if x < 7 then 26388280639488 else 279172874240)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 100663296 else 67108870)
      else (if x < 11 then 286720 else 68719476736))
    else
      (if x < 14 then (if x < 13 then 2147483648 else 137438953472)
      else (if x < 15 then 1073741824 else 4398046511104))))

private def tablePP29 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 2147483648 else 274877906944)
      else (if x < 3 then 279172874240 else 4294967296))
    else
      (if x < 6 then (if x < 5 then 137438953472 else 52858162774016)
      else (if x < 7 then 12884901888 else 201375744)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 52776561278988 else 824633721600)
      else (if x < 11 then 5223955300352 else 412451078144))
    else
      (if x < 14 then (if x < 13 then 134250502 else 418759311368)
      else (if x < 15 then 35184374185984 else 35190816113152))))

private def tablePP30 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 262144 else 3271557312)
      else (if x < 3 then 1073758464 else 68720001026))
    else
      (if x < 6 then (if x < 5 then 13400297980160 else 4398046523392)
      else (if x < 7 then 26389352808832 else 412316860416)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 6442450944)
      else (if x < 11 then 68820140032 else 8806830727168))
    else
      (if x < 14 then (if x < 13 then 4294967936 else 4462780426)
      else (if x < 15 then 44255343017984 else 274880529024))))

private def tablePP31 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 5085274873856 else 0)
      else (if x < 3 then 256 else 279172874240))
    else (if x < 6 then (if x < 5 then 0 else 16384) else (if x < 7 then 262144 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 8796093022208 else 33816577)
      else (if x < 11 then 0 else 4398046511104))
    else
      (if x < 14 then (if x < 13 then 0 else 6442475904)
      else (if x < 15 then 1064960 else 412316860676))))

private def tablePP32 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 24960 else 4398046773248)
      else (if x < 3 then 0 else 8192))
    else
      (if x < 6 then (if x < 5 then 0 else 128)
      else (if x < 7 then 4398063288320 else 167772160)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 2622090 else 640)
      else (if x < 11 then 40960 else 43980467773450))
    else
      (if x < 14 then (if x < 13 then 262144 else 0)
      else (if x < 15 then 4398046511106 else 16777216))))

private def tablePP33 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 524288 else 4398046511104) else (if x < 3 then 0 else 0))
    else (if x < 6 then (if x < 5 then 128 else 8192) else (if x < 7 then 0 else 262144)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 558345781760 else 4096)
      else (if x < 11 then 0 else 558345748544))
    else
      (if x < 14 then (if x < 13 then 4398046544384 else 524288)
      else (if x < 15 then 274877907200 else 0))))

private def tablePP34 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 4294967296 else 16384)
      else (if x < 3 then 262146 else 650))
    else
      (if x < 6 then (if x < 5 then 43980467773441 else 167772160)
      else (if x < 7 then 262794 else 4398049173504)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 33554432)
      else (if x < 11 then 64 else 8796093026304))
    else
      (if x < 14 then (if x < 13 then 0 else 10737680384)
      else (if x < 15 then 2662400 else 40960))))

private def tablePP35 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 41600 else 640)
      else (if x < 3 then 5085241279114 else 262144))
    else (if x < 6 then (if x < 5 then 1048832 else 0) else (if x < 7 then 0 else 16388)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 262145 else 52789443608576)
      else (if x < 11 then 52789443035904 else 824835047424))
    else
      (if x < 14 then (if x < 13 then 824835096576 else 4398046511874)
      else (if x < 15 then 412318457856 else 16802182))))

private def tablePP36 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 26807139065858 else 4398047035776)
      else (if x < 3 then 6444048768 else 21990232818054))
    else
      (if x < 6 then (if x < 5 then 21990232555840 else 1310720)
      else (if x < 7 then 20800 else 83886085)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 4398130417664 else 43991202529280)
      else (if x < 11 then 10737418240 else 697934807040))
    else
      (if x < 14 then (if x < 13 then 687194767370 else 687362539520)
      else (if x < 15 then 418759573504 else 100925446))))

private def tablePP37 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 26803851493379 else 9008794566656)
      else (if x < 3 then 26388279853059 else 4816807395329))
    else
      (if x < 6 then (if x < 5 then 201376512 else 0)
      else (if x < 7 then 3195649 else 312076)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 52776558133248 else 312064)
      else (if x < 11 then 2 else 16388))
    else
      (if x < 14 then (if x < 13 then 0 else 1048832)
      else (if x < 15 then 4398047035392 else 5368709120))))

private def tablePP38 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 1331200 else 325)
      else (if x < 3 then 1331200 else 343597384005))
    else
      (if x < 6 then (if x < 5 then 262144 else 8192)
      else (if x < 7 then 16777216 else 4398046511104)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 4398046511232)
      else (if x < 11 then 21990233866240 else 1310848))
    else
      (if x < 14 then (if x < 13 then 348966113280 else 320)
      else (if x < 15 then 83894277 else 262149))))

private def tablePP39 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 274877906945 else 4)
      else (if x < 3 then 0 else 4296015872))
    else
      (if x < 6 then (if x < 5 then 4398046773248 else 35184506306560)
      else (if x < 7 then 549756338176 else 512)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 8589967360 else 35184506306562)
      else (if x < 11 then 262144 else 4096))
    else
      (if x < 14 then (if x < 13 then 0 else 0) else (if x < 15 then 0 else 4398046511168))))

private def tablePP40 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 0 else 64) else (if x < 3 then 8192 else 128))
    else
      (if x < 6 then (if x < 5 then 4096 else 262144)
      else (if x < 7 then 5368729600 else 343597404165)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 5368709120 else 343598694720)
      else (if x < 11 then 4398046511424 else 0))
    else
      (if x < 14 then (if x < 13 then 2147745792 else 0)
      else (if x < 15 then 137438953472 else 1))))

private def tablePP41 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 13197361020928 else 17592186044416)
      else (if x < 3 then 17592186044419 else 67108864))
    else
      (if x < 6 then (if x < 5 then 67895296 else 4604255272960)
      else (if x < 7 then 0 else 8796093022208)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 4096 else 33554496) else (if x < 11 then 0 else 262144))
    else
      (if x < 14 then (if x < 13 then 0 else 1048580) else (if x < 15 then 0 else 1048580))))

private def tablePP42 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 4398046511104 else 21990299680768)
      else (if x < 3 then 1158959424 else 0))
    else
      (if x < 6 then (if x < 5 then 22058952032256 else 17592269951301)
      else (if x < 7 then 262400 else 206158430400)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 192 else 8320)
      else (if x < 11 then 3221237760 else 4398046523392))
    else
      (if x < 14 then (if x < 13 then 26800696598784 else 4398047559680)
      else (if x < 15 then 0 else 16777216))))

private def tablePP43 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 26394822180868 else 8590213248)
      else (if x < 3 then 8642363392 else 206293434368))
    else
      (if x < 6 then (if x < 5 then 35187593314304 else 13743895347203)
      else (if x < 7 then 4947802325000 else 201326592)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 52789647556608 else 8796126576640)
      else (if x < 11 then 53601393180672 else 52776558134028))
    else
      (if x < 14 then (if x < 13 then 262144 else 274877906944)
      else (if x < 15 then 1048576 else 4160))))

private def tablePP44 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 4294967300 else 4398046511104)
      else (if x < 3 then 4096 else 137438953472))
    else (if x < 6 then (if x < 5 then 0 else 2147483648) else (if x < 7 then 0 else 262208)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 256 else 1061056)
      else (if x < 11 then 786435 else 12484))
    else
      (if x < 14 then (if x < 13 then 4398046527488 else 100687872)
      else (if x < 15 then 6 else 4816824197120))))

private def tablePP45 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 390 else 26388280639488)
      else (if x < 3 then 26391500554624 else 13196287029254))
    else
      (if x < 6 then (if x < 5 then 6442450944 else 412316860416)
      else (if x < 7 then 137489285120 else 4604307177664)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 412316860416 else 68820140038)
      else (if x < 11 then 0 else 26389352808448))
    else
      (if x < 14 then (if x < 13 then 6444023808 else 262144)
      else (if x < 15 then 128 else 0))))

private def tablePP46 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 0 else 0)
      else (if x < 3 then 4398046519296 else 141801029632))
    else
      (if x < 6 then (if x < 5 then 256 else 256)
      else (if x < 7 then 16384 else 17869211451392)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 262144 else 1073741824) else (if x < 11 then 0 else 0))
    else
      (if x < 14 then (if x < 13 then 68719476736 else 4398046511104)
      else (if x < 15 then 134217728 else 8589967360))))

private def tablePP47 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 32768 else 549755814400)
      else (if x < 3 then 35184372089344 else 262144))
    else
      (if x < 6 then (if x < 5 then 8796095643712 else 697932226570)
      else (if x < 7 then 697932185600 else 36176512)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 4398046515210 else 68719476736)
      else (if x < 11 then 0 else 139586437120))
    else
      (if x < 14 then (if x < 13 then 0 else 1073741824)
      else (if x < 15 then 412317122560 else 100663296))))

private def tablePP48 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 384 else 0)
      else (if x < 3 then 26388279091200 else 4404488962048))
    else
      (if x < 6 then (if x < 5 then 2097664 else 283467841536)
      else (if x < 7 then 516 else 554051862528)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 2147778568)
      else (if x < 11 then 4398046511104 else 0))
    else
      (if x < 14 then (if x < 13 then 0 else 16777216)
      else (if x < 15 then 4535485464576 else 16384))))

private def tablePP49 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 279172874240 else 69793218564)
      else (if x < 3 then 279173922816 else 0))
    else
      (if x < 6 then (if x < 5 then 549756076288 else 67108864)
      else (if x < 7 then 35330400993280 else 552039612424)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 17592186044672 else 4406636445696)
      else (if x < 11 then 824838193280 else 201326592))
    else
      (if x < 14 then (if x < 13 then 52776762605568 else 52776558133260)
      else (if x < 15 then 52789443035136 else 1074012172))))

private def tablePP50 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then (if x < 2 then (if x < 1 then 0 else 0) else (if x < 3 then 0 else 0))
    else
      (if x < 6 then (if x < 5 then 4466765987840 else 0)
      else (if x < 7 then 13194139533315 else 786432)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 50331651 else 786432)
      else (if x < 11 then 35734128164864 else 0))
    else
      (if x < 14 then (if x < 13 then 68853694464 else 35185445863936)
      else (if x < 15 then 0 else 4406770663424))))

private def tableP (n : ℕ) : ℕ :=
  let j := n / 8 % 16;
  let s := n / 128;
  let v :=
    (if s < 25 then
      (if s < 12 then
        (if s < 6 then
          (if s < 3 then
            (if s < 1 then tablePP0 j else (if s < 2 then tablePP1 j else tablePP2 j))
          else (if s < 4 then tablePP3 j else (if s < 5 then tablePP4 j else tablePP5 j)))
        else
          (if s < 9 then
            (if s < 7 then tablePP6 j else (if s < 8 then tablePP7 j else tablePP8 j))
          else
            (if s < 10 then tablePP9 j else (if s < 11 then tablePP10 j else tablePP11 j))))
      else
        (if s < 18 then
          (if s < 15 then
            (if s < 13 then tablePP12 j else (if s < 14 then tablePP13 j else tablePP14 j))
          else
            (if s < 16 then tablePP15 j else (if s < 17 then tablePP16 j else tablePP17 j)))
        else
          (if s < 21 then
            (if s < 19 then tablePP18 j else (if s < 20 then tablePP19 j else tablePP20 j))
          else
            (if s < 23 then (if s < 22 then tablePP21 j else tablePP22 j)
            else (if s < 24 then tablePP23 j else tablePP24 j)))))
    else
      (if s < 38 then
        (if s < 31 then
          (if s < 28 then
            (if s < 26 then tablePP25 j else (if s < 27 then tablePP26 j else tablePP27 j))
          else
            (if s < 29 then tablePP28 j else (if s < 30 then tablePP29 j else tablePP30 j)))
        else
          (if s < 34 then
            (if s < 32 then tablePP31 j else (if s < 33 then tablePP32 j else tablePP33 j))
          else
            (if s < 36 then (if s < 35 then tablePP34 j else tablePP35 j)
            else (if s < 37 then tablePP36 j else tablePP37 j))))
      else
        (if s < 44 then
          (if s < 41 then
            (if s < 39 then tablePP38 j else (if s < 40 then tablePP39 j else tablePP40 j))
          else
            (if s < 42 then tablePP41 j else (if s < 43 then tablePP42 j else tablePP43 j)))
        else
          (if s < 47 then
            (if s < 45 then tablePP44 j else (if s < 46 then tablePP45 j else tablePP46 j))
          else
            (if s < 49 then (if s < 48 then tablePP47 j else tablePP48 j)
            else (if s < 50 then tablePP49 j else tablePP50 j))))));
  (v >>> (6 * (n % 8))) % 64

private def tableLP0 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 13407864788179 else 13405785444803)
      else (if x < 3 then 31141819363655 else 13680630321347))
    else
      (if x < 6 then (if x < 5 then 138479426891971 else 48594452009417)
      else (if x < 7 then 22478937428169 else 39929389019721)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 5584548287435 else 39794099679553)
      else (if x < 11 then 40071057412547 else 31408209015365))
    else
      (if x < 14 then (if x < 13 then 31589134529347 else 22485314368451)
      else (if x < 15 then 67011206722127 else 75401627726155))))

private def tableLP1 (x : ℕ) : ℕ :=
  (if x < 4 then
    (if x < 2 then (if x < 1 then 48590224666949 else 49975286059847)
    else (if x < 3 then 31685233931723 else 22345727889611))
  else
    (if x < 6 then (if x < 5 then 48729880851025 else 66592579556303)
    else (if x < 7 then 14241223725509 else 711)))

private def tableL (n : ℕ) : ℕ :=
  let j := n / 8 % 16;
  let s := n / 128;
  let v := (if s < 1 then tableLP0 j else tableLP1 j);
  (v >>> (6 * (n % 8))) % 64

private def tableHP0 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 65729 else 0) else (if x < 3 then 79234630418432 else 0))
    else
      (if x < 6 then (if x < 5 then 0 else 6476312576)
      else (if x < 7 then 0 else 83562883710976)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 1 else 0) else (if x < 11 then 138797907968 else 0))
    else
      (if x < 14 then (if x < 13 then 0 else 4294980416)
      else (if x < 15 then 0 else 14362370637824))))

private def tableHP1 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 0 else 0) else (if x < 3 then 2168717312 else 0))
    else (if x < 6 then (if x < 5 then 0 else 209) else (if x < 7 then 0 else 8878771142656)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 256 else 0) else (if x < 11 then 274878230528 else 0))
    else
      (if x < 14 then (if x < 13 then 65970697666560 else 131)
      else (if x < 15 then 0 else 1291845632))))

private def tableHP2 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 24576 else 0) else (if x < 3 then 537536 else 0))
    else
      (if x < 6 then (if x < 5 then 5566277615616 else 2)
      else (if x < 7 then 0 else 54788096)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 0) else (if x < 11 then 1572941 else 0))
    else
      (if x < 14 then (if x < 13 then 9018357579776 else 0)
      else (if x < 15 then 0 else 6476828672))))

private def tableHP3 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 0 else 65970697666560)
      else (if x < 3 then 1048577 else 0))
    else
      (if x < 6 then (if x < 5 then 1325400064 else 4)
      else (if x < 7 then 0 else 26388279603776)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 14224931684352) else (if x < 11 then 2 else 0))
    else
      (if x < 14 then (if x < 13 then 20185088 else 384) else (if x < 15 then 0 else 8273))))

private def tableHP4 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 0 else 224412041216) else (if x < 3 then 0 else 0))
    else
      (if x < 6 then (if x < 5 then 34402304 else 0)
      else (if x < 7 then 57174604644352 else 24577)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 140911837184) else (if x < 11 then 0 else 0))
    else
      (if x < 14 then (if x < 13 then 4294972352 else 0)
      else (if x < 15 then 14087492730880 else 16384))))

private def tableHP5 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 0 else 2168717312) else (if x < 3 then 0 else 0))
    else (if x < 6 then (if x < 5 then 209 else 0) else (if x < 7 then 8883066109952 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 274911776768)
      else (if x < 11 then 0 else 74766790688768))
    else (if x < 14 then (if x < 13 then 3 else 0) else (if x < 15 then 1392508928 else 0))))

private def tableHP6 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 0 else 26388279079616)
      else (if x < 3 then 0 else 13262859010048))
    else (if x < 6 then (if x < 5 then 28 else 0) else (if x < 7 then 0 else 4398046511104)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 1921 else 0) else (if x < 11 then 0 else 0))
    else (if x < 14 then (if x < 13 then 134217815 else 0) else (if x < 15 then 0 else 0))))

private def tableHP7 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 4295497280 else 0) else (if x < 3 then 0 else 0))
    else (if x < 6 then (if x < 5 then 274911801344 else 6) else (if x < 7 then 0 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 57933824 else 0) else (if x < 11 then 0 else 0))
    else
      (if x < 14 then (if x < 13 then 1493172224 else 24576) else (if x < 15 then 0 else 0))))

private def tableHP8 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 9026947514368 else 256) else (if x < 3 then 0 else 0))
    else (if x < 6 then (if x < 5 then 15187004358656 else 0) else (if x < 7 then 0 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 92358976733184 else 2097281)
      else (if x < 11 then 0 else 0))
    else
      (if x < 14 then (if x < 13 then 0 else 412316868695) else (if x < 15 then 0 else 0))))

private def tableHP9 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then (if x < 2 then (if x < 1 then 0 else 14144) else (if x < 3 then 0 else 0))
    else (if x < 6 then (if x < 5 then 0 else 549756170240) else (if x < 7 then 0 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 2204893184) else (if x < 11 then 0 else 0))
    else
      (if x < 14 then (if x < 13 then 0 else 26391886168064) else (if x < 15 then 0 else 0))))

private def tableHP10 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 0 else 8891656044544) else (if x < 3 then 256 else 0))
    else (if x < 6 then (if x < 5 then 0 else 6116033429504) else (if x < 7 then 384 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 118747255799808) else (if x < 11 then 131 else 0))
    else (if x < 14 then (if x < 13 then 0 else 0) else (if x < 15 then 134217815 else 0))))

private def tableHP11 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 0 else 0) else (if x < 3 then 4295505344 else 0))
    else (if x < 6 then (if x < 5 then 0 else 0) else (if x < 7 then 274911825920 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 0) else (if x < 11 then 57933824 else 0))
    else
      (if x < 14 then (if x < 13 then 0 else 0) else (if x < 15 then 26527177637888 else 0))))

private def tableHP12 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 0 else 0) else (if x < 3 then 237296943104 else 0))
    else (if x < 6 then (if x < 5 then 0 else 0) else (if x < 7 then 15049565405184 else 2)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 0)
      else (if x < 11 then 101155069755392 else 2097153))
    else (if x < 14 then (if x < 13 then 0 else 0) else (if x < 15 then 0 else 134217941))))

private def tableHP13 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 0 else 0) else (if x < 3 then 0 else 52776558662720))
    else (if x < 6 then (if x < 5 then 0 else 0) else (if x < 7 then 0 else 34451456)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 0) else (if x < 11 then 0 else 24903680))
    else (if x < 14 then (if x < 13 then 0 else 0) else (if x < 15 then 0 else 1593835520))))

private def tableHP14 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 0 else 0) else (if x < 3 then 0 else 9018357579776))
    else
      (if x < 6 then (if x < 5 then 768 else 0) else (if x < 7 then 0 else 14224931684352)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 49154 else 0)
      else (if x < 11 then 0 else 136339441844224))
    else (if x < 14 then (if x < 13 then 1 else 0) else (if x < 15 then 0 else 0))))

private def tableHP15 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then (if x < 2 then (if x < 1 then 95 else 0) else (if x < 3 then 0 else 0))
    else (if x < 6 then (if x < 5 then 538304 else 0) else (if x < 7 then 0 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 856064 else 12) else (if x < 11 then 0 else 0))
    else
      (if x < 14 then (if x < 13 then 35186541854720 else 0) else (if x < 15 then 0 else 0))))

private def tableHP16 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 1459617792 else 8) else (if x < 3 then 0 else 0))
    else (if x < 6 then (if x < 5 then 9031242481664 else 0) else (if x < 7 then 0 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 6390911336448 else 2) else (if x < 11 then 0 else 0))
    else
      (if x < 14 then (if x < 13 then 101155069755392 else 6442450947)
      else (if x < 15 then 0 else 0))))

private def tableHP17 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then (if x < 2 then (if x < 1 then 0 else 8285) else (if x < 3 then 0 else 0))
    else (if x < 6 then (if x < 5 then 0 else 4294981184) else (if x < 7 then 0 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 274912342016) else (if x < 11 then 0 else 0))
    else
      (if x < 14 then (if x < 13 then 0 else 35184394895360) else (if x < 15 then 0 else 0))))

private def tableHP18 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 0 else 141113163776) else (if x < 3 then 0 else 0))
    else
      (if x < 6 then (if x < 5 then 0 else 95563022336) else (if x < 7 then 1572864 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 14912126451712)
      else (if x < 11 then 16384 else 0))
    else
      (if x < 14 then (if x < 13 then 0 else 101155069755392)
      else (if x < 15 then 6442451073 else 0))))

private def tableHP19 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then (if x < 2 then (if x < 1 then 0 else 0) else (if x < 3 then 8411 else 0))
    else (if x < 6 then (if x < 5 then 0 else 0) else (if x < 7 then 8589940160 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 0) else (if x < 11 then 33935360 else 0))
    else
      (if x < 14 then (if x < 13 then 0 else 0) else (if x < 15 then 412373221376 else 0))))

private def tableHP20 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 0 else 0) else (if x < 3 then 3573547008 else 8))
    else (if x < 6 then (if x < 5 then 0 else 0) else (if x < 7 then 8895951011840 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 0)
      else (if x < 11 then 14774687498240 else 16386))
    else
      (if x < 14 then (if x < 13 then 0 else 0)
      else (if x < 15 then 109951162777600 else 24577))))

private def tableHP21 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then (if x < 2 then (if x < 1 then 0 else 0) else (if x < 3 then 0 else 8285))
    else (if x < 6 then (if x < 5 then 0 else 0) else (if x < 7 then 0 else 4395644096)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 0) else (if x < 11 then 0 else 274878795776))
    else
      (if x < 14 then (if x < 13 then 0 else 0) else (if x < 15 then 0 else 35184394895360))))

private def tableHP22 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 0 else 0) else (if x < 3 then 0 else 2752017072128))
    else (if x < 6 then (if x < 5 then 0 else 0) else (if x < 7 then 0 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 11014208) else (if x < 11 then 0 else 0))
    else
      (if x < 14 then (if x < 13 then 0 else 0)
      else (if x < 15 then 6665789243392 else 549755813890))))

private def tableHP23 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then (if x < 2 then (if x < 1 then 0 else 0) else (if x < 3 then 0 else 0))
    else (if x < 6 then (if x < 5 then 26476544 else 384) else (if x < 7 then 0 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 0) else (if x < 11 then 8297 else 0))
    else
      (if x < 14 then (if x < 13 then 0 else 0) else (if x < 15 then 0 else 237296943104))))

private def tableHP24 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then (if x < 2 then (if x < 1 then 0 else 768) else (if x < 3 then 0 else 0))
    else
      (if x < 6 then (if x < 5 then 0 else 274878812160) else (if x < 7 then 32768 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 0)
      else (if x < 11 then 145135534866432 else 2097281))
    else (if x < 14 then (if x < 13 then 0 else 0) else (if x < 15 then 0 else 0))))

private def tableHP25 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 141314490368 else 0) else (if x < 3 then 0 else 0))
    else (if x < 6 then (if x < 5 then 0 else 0) else (if x < 7 then 4294973376 else 512)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 0) else (if x < 11 then 0 else 6940667150336))
    else (if x < 14 then (if x < 13 then 384 else 0) else (if x < 15 then 0 else 0))))

private def tableHP26 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 0 else 2208038912) else (if x < 3 then 0 else 0))
    else (if x < 6 then (if x < 5 then 0 else 0) else (if x < 7 then 0 else 10737426653)))
  else
    (if x < 12 then (if x < 10 then (if x < 9 then 0 else 0) else (if x < 11 then 0 else 0))
    else
      (if x < 14 then (if x < 13 then 106300440576 else 8589934592)
      else (if x < 15 then 0 else 0))))

private def tableHP27 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 0 else 0) else (if x < 3 then 33984512 else 0))
    else (if x < 6 then (if x < 5 then 0 else 0) else (if x < 7 then 0 else 145135534866432)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 2097155 else 0) else (if x < 11 then 0 else 0))
    else (if x < 14 then (if x < 13 then 0 else 3909091328) else (if x < 15 then 0 else 0))))

private def tableHP28 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 0 else 0) else (if x < 3 then 0 else 101193920))
    else (if x < 6 then (if x < 5 then 0 else 0) else (if x < 7 then 0 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 15187004358656 else 100663680)
      else (if x < 11 then 0 else 0))
    else
      (if x < 14 then (if x < 13 then 0 else 0) else (if x < 15 then 2171863040 else 768))))

private def tableHP29 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then (if x < 2 then (if x < 1 then 0 else 0) else (if x < 3 then 0 else 0))
    else (if x < 6 then (if x < 5 then 412383969377 else 0) else (if x < 7 then 0 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 9044127383552) else (if x < 11 then 0 else 0))
    else
      (if x < 14 then (if x < 13 then 0 else 0) else (if x < 15 then 0 else 274911875072))))

private def tableHP30 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then (if x < 2 then (if x < 1 then 0 else 0) else (if x < 3 then 0 else 0))
    else
      (if x < 6 then (if x < 5 then 127543348822016 else 3)
      else (if x < 7 then 3145728 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 0)
      else (if x < 11 then 1560281088 else 134242304))
    else (if x < 14 then (if x < 13 then 0 else 0) else (if x < 15 then 0 else 0))))

private def tableHP31 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 4396169024 else 0) else (if x < 3 then 0 else 0))
    else
      (if x < 6 then (if x < 5 then 0 else 15599321219072)
      else (if x < 7 then 100663296 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 0) else (if x < 11 then 0 else 17594357383168))
    else (if x < 14 then (if x < 13 then 10737418240 else 0) else (if x < 15 then 0 else 0))))

private def tableHP32 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 0 else 67108967) else (if x < 3 then 0 else 0))
    else (if x < 6 then (if x < 5 then 0 else 0) else (if x < 7 then 9044127383552 else 0)))
  else
    (if x < 12 then (if x < 10 then (if x < 9 then 0 else 0) else (if x < 11 then 0 else 0))
    else
      (if x < 14 then (if x < 13 then 274878304256 else 6) else (if x < 15 then 0 else 0))))

private def tableHP33 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 0 else 171523813933056) else (if x < 3 then 131 else 0))
    else (if x < 6 then (if x < 5 then 0 else 0) else (if x < 7 then 0 else 1627389952)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 687194767360 else 0) else (if x < 11 then 0 else 0))
    else (if x < 14 then (if x < 13 then 0 else 539072) else (if x < 15 then 0 else 0))))

private def tableHP34 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 0 else 0) else (if x < 3 then 7215545057280 else 2))
    else (if x < 6 then (if x < 5 then 0 else 0) else (if x < 7 then 0 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 58982400 else 2097152) else (if x < 11 then 0 else 0))
    else (if x < 14 then (if x < 13 then 0 else 0) else (if x < 15 then 67117157 else 0))))

private def tableHP35 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 0 else 0) else (if x < 3 then 0 else 239444426752))
    else (if x < 6 then (if x < 5 then 43980465111040 else 0) else (if x < 7 then 0 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 34500608) else (if x < 11 then 0 else 0))
    else
      (if x < 14 then (if x < 13 then 0 else 0)
      else (if x < 15 then 145135534866432 else 1))))

private def tableHP36 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then (if x < 2 then (if x < 1 then 640 else 0) else (if x < 3 then 0 else 0))
    else (if x < 6 then (if x < 5 then 3841982464 else 4) else (if x < 7 then 0 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 0) else (if x < 11 then 530240 else 12884901888))
    else
      (if x < 14 then (if x < 13 then 0 else 0) else (if x < 15 then 0 else 14637248544768))))

private def tableHP37 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 301989890 else 0) else (if x < 3 then 0 else 0))
    else (if x < 6 then (if x < 5 then 0 else 25427968) else (if x < 7 then 10 else 0)))
  else
    (if x < 12 then (if x < 10 then (if x < 9 then 0 else 0) else (if x < 11 then 0 else 97))
    else (if x < 14 then (if x < 13 then 40960 else 0) else (if x < 15 then 0 else 0))))

private def tableHP38 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 9024800030720 else 3145734) else (if x < 3 then 0 else 0))
    else
      (if x < 6 then (if x < 5 then 0 else 0) else (if x < 7 then 905216 else 824633720832)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 0) else (if x < 11 then 0 else 162727720910848))
    else (if x < 14 then (if x < 13 then 1048705 else 0) else (if x < 15 then 0 else 0))))

private def tableHP39 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 0 else 1627389952) else (if x < 3 then 640 else 0))
    else (if x < 6 then (if x < 5 then 0 else 0) else (if x < 7 then 0 else 539072)))
  else
    (if x < 12 then (if x < 10 then (if x < 9 then 0 else 0) else (if x < 11 then 0 else 0))
    else
      (if x < 14 then (if x < 13 then 6528350289920 else 2621442)
      else (if x < 15 then 0 else 0))))

private def tableHP40 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 0 else 0) else (if x < 3 then 17592246075392 else 0))
    else (if x < 6 then (if x < 5 then 0 else 0) else (if x < 7 then 0 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 8289 else 8) else (if x < 11 then 0 else 0))
    else
      (if x < 14 then (if x < 13 then 0 else 250181844992) else (if x < 15 then 0 else 0))))

private def tableHP41 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 0 else 0) else (if x < 3 then 0 else 34500608))
    else (if x < 6 then (if x < 5 then 0 else 0) else (if x < 7 then 0 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 145135534866432 else 167772161)
      else (if x < 11 then 0 else 0))
    else
      (if x < 14 then (if x < 13 then 0 else 0) else (if x < 15 then 141314490368 else 0))))

private def tableHP42 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then (if x < 2 then (if x < 1 then 0 else 0) else (if x < 3 then 0 else 0))
    else (if x < 6 then (if x < 5 then 4395636800 else 0) else (if x < 7 then 0 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 15874199126016) else (if x < 11 then 2 else 0))
    else
      (if x < 14 then (if x < 13 then 0 else 0) else (if x < 15 then 0 else 17592213045248))))

private def tableHP43 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then (if x < 2 then (if x < 1 then 0 else 0) else (if x < 3 then 0 else 0))
    else (if x < 6 then (if x < 5 then 0 else 10804527323) else (if x < 7 then 0 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 0) else (if x < 11 then 8902393462784 else 6))
    else (if x < 14 then (if x < 13 then 0 else 0) else (if x < 15 then 0 else 0))))

private def tableHP44 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 274912366592 else 6) else (if x < 3 then 0 else 0))
    else
      (if x < 6 then (if x < 5 then 0 else 127543348822016)
      else (if x < 7 then 35184372113409 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 0) else (if x < 11 then 0 else 138999234560))
    else (if x < 14 then (if x < 13 then 0 else 12) else (if x < 15 then 0 else 0))))

private def tableHP45 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 0 else 4294981952) else (if x < 3 then 0 else 0))
    else (if x < 6 then (if x < 5 then 0 else 0) else (if x < 7 then 15874199126016 else 2)))
  else
    (if x < 12 then (if x < 10 then (if x < 9 then 0 else 0) else (if x < 11 then 0 else 0))
    else
      (if x < 14 then (if x < 13 then 18004528332800 else 0) else (if x < 15 then 0 else 0))))

private def tableHP46 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 0 else 0) else (if x < 3 then 824633721053 else 0))
    else (if x < 6 then (if x < 5 then 0 else 0) else (if x < 7 then 0 else 8895951011840)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 1572870 else 0) else (if x < 11 then 0 else 0))
    else (if x < 14 then (if x < 13 then 0 else 929792) else (if x < 15 then 6 else 0))))

private def tableHP47 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 0 else 0) else (if x < 3 then 180319906955264 else 129))
    else (if x < 6 then (if x < 5 then 0 else 0) else (if x < 7 then 0 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 139066343424 else 8) else (if x < 11 then 0 else 0))
    else (if x < 14 then (if x < 13 then 0 else 0) else (if x < 15 then 14912 else 0))))

private def tableHP48 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 0 else 0) else (if x < 3 then 0 else 6803228196864))
    else (if x < 6 then (if x < 5 then 549755813888 else 0) else (if x < 7 then 0 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 2205417472)
      else (if x < 11 then 10737418240 else 0))
    else (if x < 14 then (if x < 13 then 0 else 0) else (if x < 15 then 0 else 8423))))

private def tableHP49 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then (if x < 2 then (if x < 1 then 0 else 0) else (if x < 3 then 0 else 0))
    else
      (if x < 6 then (if x < 5 then 108447924224 else 1572864) else (if x < 7 then 0 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 0) else (if x < 11 then 274878296064 else 32768))
    else
      (if x < 14 then (if x < 13 then 0 else 0)
      else (if x < 15 then 0 else 171523813933056))))

private def tableHP50 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then (if x < 2 then (if x < 1 then 131 else 0) else (if x < 3 then 0 else 0))
    else (if x < 6 then (if x < 5 then 0 else 3774873600) else (if x < 7 then 8 else 0)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 0 else 0) else (if x < 11 then 0 else 4295497536))
    else (if x < 14 then (if x < 13 then 512 else 0) else (if x < 15 then 0 else 0))))

private def tableHP51 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 6390911336448 else 2) else (if x < 3 then 49152 else 0))
    else (if x < 6 then (if x < 5 then 0 else 0) else (if x < 7 then 61079552 else 0)))
  else
    (if x < 12 then (if x < 10 then (if x < 9 then 0 else 0) else (if x < 11 then 0 else 0))
    else (if x < 14 then (if x < 13 then 1572965 else 0) else (if x < 15 then 0 else 0))))

private def tableHP52 (x : ℕ) : ℕ :=
  (if x < 4 then
    (if x < 2 then (if x < 1 then 0 else 241591910400) else (if x < 3 then 8589934592 else 0))
  else (if x < 6 then (if x < 5 then 0 else 0) else (if x < 7 then 0 else 0)))

private def tableH (n : ℕ) : ℕ :=
  let j := n / 8 % 16;
  let s := n / 128;
  let v :=
    (if s < 26 then
      (if s < 13 then
        (if s < 6 then
          (if s < 3 then
            (if s < 1 then tableHP0 j else (if s < 2 then tableHP1 j else tableHP2 j))
          else (if s < 4 then tableHP3 j else (if s < 5 then tableHP4 j else tableHP5 j)))
        else
          (if s < 9 then
            (if s < 7 then tableHP6 j else (if s < 8 then tableHP7 j else tableHP8 j))
          else
            (if s < 11 then (if s < 10 then tableHP9 j else tableHP10 j)
            else (if s < 12 then tableHP11 j else tableHP12 j))))
      else
        (if s < 19 then
          (if s < 16 then
            (if s < 14 then tableHP13 j else (if s < 15 then tableHP14 j else tableHP15 j))
          else
            (if s < 17 then tableHP16 j else (if s < 18 then tableHP17 j else tableHP18 j)))
        else
          (if s < 22 then
            (if s < 20 then tableHP19 j else (if s < 21 then tableHP20 j else tableHP21 j))
          else
            (if s < 24 then (if s < 23 then tableHP22 j else tableHP23 j)
            else (if s < 25 then tableHP24 j else tableHP25 j)))))
    else
      (if s < 39 then
        (if s < 32 then
          (if s < 29 then
            (if s < 27 then tableHP26 j else (if s < 28 then tableHP27 j else tableHP28 j))
          else
            (if s < 30 then tableHP29 j else (if s < 31 then tableHP30 j else tableHP31 j)))
        else
          (if s < 35 then
            (if s < 33 then tableHP32 j else (if s < 34 then tableHP33 j else tableHP34 j))
          else
            (if s < 37 then (if s < 36 then tableHP35 j else tableHP36 j)
            else (if s < 38 then tableHP37 j else tableHP38 j))))
      else
        (if s < 46 then
          (if s < 42 then
            (if s < 40 then tableHP39 j else (if s < 41 then tableHP40 j else tableHP41 j))
          else
            (if s < 44 then (if s < 43 then tableHP42 j else tableHP43 j)
            else (if s < 45 then tableHP44 j else tableHP45 j)))
        else
          (if s < 49 then
            (if s < 47 then tableHP46 j else (if s < 48 then tableHP47 j else tableHP48 j))
          else
            (if s < 51 then (if s < 50 then tableHP49 j else tableHP50 j)
            else (if s < 52 then tableHP51 j else tableHP52 j))))));
  (v >>> (6 * (n % 8))) % 64

private def witnessNP0 (x : ℕ) : ℕ :=
  (if x < 6 then
    (if x < 3 then
      (if x < 1 then 4467856773249 else (if x < 2 then 4467856773185 else 4467873550401))
    else (if x < 4 then 4467856773185 else (if x < 5 then 4467856773185 else 4467856773185)))
  else
    (if x < 9 then
      (if x < 7 then 4467857035329 else (if x < 8 then 4467856773185 else 4467856773185))
    else (if x < 10 then 4467856773185 else (if x < 11 then 4467856773185 else 17043521))))

private def witnessN (n : ℕ) : ℕ :=
  let j := n / 8 % 16;
  let v := witnessNP0 j;
  (v >>> (6 * (n % 8))) % 64

private def off (i : Fin 3) : ℕ :=
  ![0, 760, 2744] i

private def pi0 (i : Fin 3) : ℕ :=
  ![0, 38, 100] i

private def fi0 (i : Fin 3) : ℕ :=
  ![0, 798, 2844] i

private def ptP (i : Fin 3) (b : ℕ) (j : Fin 2) (x : ℕ) : ℕ :=
  tableP (off i + (2 * b + j.val) * (p i + 1) + x)

private def ptL (i : Fin 3) (b : ℕ) (j : Fin 2) : ℕ :=
  tableL (pi0 i + 2 * b + j.val)

private def ptH (i : Fin 3) (b : ℕ) (j : Fin 2) (n : ℕ) : ℕ :=
  tableH (fi0 i + (2 * b + j.val) * (p i + 2) + n)

private def delta (i : Fin 3) (b : ℕ) : ℕ :=
  Nat.dist (ptL i b 0) (ptL i b 1)

private def pick (i : Fin 3) (b : ℕ) : ℕ :=
  witnessN (pi0 i / 2 + b)

private def verify (i : Fin 3) (b : ℕ) : Prop :=
  (∀ j : Fin 2,
      (List.finRange (p i + 1)).all (fun x ↦ witness (f i b j) x (ptP i b j x)) = true) ∧
    (∀ j : Fin 2,
        (List.finRange (p i + 1)).countP (fun x : Fin (p i + 1) ↦ decide (0 < ptP i b j x)) =
          ptL i b j) ∧
      (∀ j : Fin 2,
          ∀ n : Fin (p i + 2),
            (List.finRange (p i + 1)).countP
                (fun x : Fin (p i + 1) ↦ decide (ptP i b j x = n.val)) =
              ptH i b j n) ∧
        (0 < b →
          0 < pick i b ∧
            pick i b < p i + 2 ∧
              ptH i b 0 (pick i b) ≠ ptH i b 1 (pick i b) ∧
                delta i b ≤ maxC i ∧ (delta i b = maxC i ↔ b ∈ atC i))

private theorem w0_0 : verify 0 0 := by unfold verify; decide +kernel

private theorem w0_1 : verify 0 1 := by unfold verify; decide +kernel

private theorem w0_2 : verify 0 2 := by unfold verify; decide +kernel

private theorem w0_3 : verify 0 3 := by unfold verify; decide +kernel

private theorem w0_4 : verify 0 4 := by unfold verify; decide +kernel

private theorem w0_5 : verify 0 5 := by unfold verify; decide +kernel

private theorem w0_6 : verify 0 6 := by unfold verify; decide +kernel

private theorem w0_7 : verify 0 7 := by unfold verify; decide +kernel

private theorem w0_8 : verify 0 8 := by unfold verify; decide +kernel

private theorem w0_9 : verify 0 9 := by unfold verify; decide +kernel

private theorem w0_10 : verify 0 10 := by unfold verify; decide +kernel

private theorem w0_11 : verify 0 11 := by unfold verify; decide +kernel

private theorem w0_12 : verify 0 12 := by unfold verify; decide +kernel

private theorem w0_13 : verify 0 13 := by unfold verify; decide +kernel

private theorem w0_14 : verify 0 14 := by unfold verify; decide +kernel

private theorem w0_15 : verify 0 15 := by unfold verify; decide +kernel

private theorem w0_16 : verify 0 16 := by unfold verify; decide +kernel

private theorem w0_17 : verify 0 17 := by unfold verify; decide +kernel

private theorem w0_18 : verify 0 18 := by unfold verify; decide +kernel

private theorem case0 : ∀ b : Fin 19, verify 0 b.val := by
  intro b; fin_cases b
  · exact w0_0
  · exact w0_1
  · exact w0_2
  · exact w0_3
  · exact w0_4
  · exact w0_5
  · exact w0_6
  · exact w0_7
  · exact w0_8
  · exact w0_9
  · exact w0_10
  · exact w0_11
  · exact w0_12
  · exact w0_13
  · exact w0_14
  · exact w0_15
  · exact w0_16
  · exact w0_17
  · exact w0_18

private theorem w1_0 : verify 1 0 := by unfold verify; decide +kernel

private theorem w1_1 : verify 1 1 := by unfold verify; decide +kernel

private theorem w1_2 : verify 1 2 := by unfold verify; decide +kernel

private theorem w1_3 : verify 1 3 := by unfold verify; decide +kernel

private theorem w1_4 : verify 1 4 := by unfold verify; decide +kernel

private theorem w1_5 : verify 1 5 := by unfold verify; decide +kernel

private theorem w1_6 : verify 1 6 := by unfold verify; decide +kernel

private theorem w1_7 : verify 1 7 := by unfold verify; decide +kernel

private theorem w1_8 : verify 1 8 := by unfold verify; decide +kernel

private theorem w1_9 : verify 1 9 := by unfold verify; decide +kernel

private theorem w1_10 : verify 1 10 := by unfold verify; decide +kernel

private theorem w1_11 : verify 1 11 := by unfold verify; decide +kernel

private theorem w1_12 : verify 1 12 := by unfold verify; decide +kernel

private theorem w1_13 : verify 1 13 := by unfold verify; decide +kernel

private theorem w1_14 : verify 1 14 := by unfold verify; decide +kernel

private theorem w1_15 : verify 1 15 := by unfold verify; decide +kernel

private theorem w1_16 : verify 1 16 := by unfold verify; decide +kernel

private theorem w1_17 : verify 1 17 := by unfold verify; decide +kernel

private theorem w1_18 : verify 1 18 := by unfold verify; decide +kernel

private theorem w1_19 : verify 1 19 := by unfold verify; decide +kernel

private theorem w1_20 : verify 1 20 := by unfold verify; decide +kernel

private theorem w1_21 : verify 1 21 := by unfold verify; decide +kernel

private theorem w1_22 : verify 1 22 := by unfold verify; decide +kernel

private theorem w1_23 : verify 1 23 := by unfold verify; decide +kernel

private theorem w1_24 : verify 1 24 := by unfold verify; decide +kernel

private theorem w1_25 : verify 1 25 := by unfold verify; decide +kernel

private theorem w1_26 : verify 1 26 := by unfold verify; decide +kernel

private theorem w1_27 : verify 1 27 := by unfold verify; decide +kernel

private theorem w1_28 : verify 1 28 := by unfold verify; decide +kernel

private theorem w1_29 : verify 1 29 := by unfold verify; decide +kernel

private theorem w1_30 : verify 1 30 := by unfold verify; decide +kernel

private theorem case1 : ∀ b : Fin 31, verify 1 b.val := by
  intro b; fin_cases b
  · exact w1_0
  · exact w1_1
  · exact w1_2
  · exact w1_3
  · exact w1_4
  · exact w1_5
  · exact w1_6
  · exact w1_7
  · exact w1_8
  · exact w1_9
  · exact w1_10
  · exact w1_11
  · exact w1_12
  · exact w1_13
  · exact w1_14
  · exact w1_15
  · exact w1_16
  · exact w1_17
  · exact w1_18
  · exact w1_19
  · exact w1_20
  · exact w1_21
  · exact w1_22
  · exact w1_23
  · exact w1_24
  · exact w1_25
  · exact w1_26
  · exact w1_27
  · exact w1_28
  · exact w1_29
  · exact w1_30

private theorem w2_0 : verify 2 0 := by unfold verify; decide +kernel

private theorem w2_1 : verify 2 1 := by unfold verify; decide +kernel

private theorem w2_2 : verify 2 2 := by unfold verify; decide +kernel

private theorem w2_3 : verify 2 3 := by unfold verify; decide +kernel

private theorem w2_4 : verify 2 4 := by unfold verify; decide +kernel

private theorem w2_5 : verify 2 5 := by unfold verify; decide +kernel

private theorem w2_6 : verify 2 6 := by unfold verify; decide +kernel

private theorem w2_7 : verify 2 7 := by unfold verify; decide +kernel

private theorem w2_8 : verify 2 8 := by unfold verify; decide +kernel

private theorem w2_9 : verify 2 9 := by unfold verify; decide +kernel

private theorem w2_10 : verify 2 10 := by unfold verify; decide +kernel

private theorem w2_11 : verify 2 11 := by unfold verify; decide +kernel

private theorem w2_12 : verify 2 12 := by unfold verify; decide +kernel

private theorem w2_13 : verify 2 13 := by unfold verify; decide +kernel

private theorem w2_14 : verify 2 14 := by unfold verify; decide +kernel

private theorem w2_15 : verify 2 15 := by unfold verify; decide +kernel

private theorem w2_16 : verify 2 16 := by unfold verify; decide +kernel

private theorem w2_17 : verify 2 17 := by unfold verify; decide +kernel

private theorem w2_18 : verify 2 18 := by unfold verify; decide +kernel

private theorem w2_19 : verify 2 19 := by unfold verify; decide +kernel

private theorem w2_20 : verify 2 20 := by unfold verify; decide +kernel

private theorem w2_21 : verify 2 21 := by unfold verify; decide +kernel

private theorem w2_22 : verify 2 22 := by unfold verify; decide +kernel

private theorem w2_23 : verify 2 23 := by unfold verify; decide +kernel

private theorem w2_24 : verify 2 24 := by unfold verify; decide +kernel

private theorem w2_25 : verify 2 25 := by unfold verify; decide +kernel

private theorem w2_26 : verify 2 26 := by unfold verify; decide +kernel

private theorem w2_27 : verify 2 27 := by unfold verify; decide +kernel

private theorem w2_28 : verify 2 28 := by unfold verify; decide +kernel

private theorem w2_29 : verify 2 29 := by unfold verify; decide +kernel

private theorem w2_30 : verify 2 30 := by unfold verify; decide +kernel

private theorem w2_31 : verify 2 31 := by unfold verify; decide +kernel

private theorem w2_32 : verify 2 32 := by unfold verify; decide +kernel

private theorem w2_33 : verify 2 33 := by unfold verify; decide +kernel

private theorem w2_34 : verify 2 34 := by unfold verify; decide +kernel

private theorem w2_35 : verify 2 35 := by unfold verify; decide +kernel

private theorem w2_36 : verify 2 36 := by unfold verify; decide +kernel

private theorem w2_37 : verify 2 37 := by unfold verify; decide +kernel

private theorem w2_38 : verify 2 38 := by unfold verify; decide +kernel

private theorem w2_39 : verify 2 39 := by unfold verify; decide +kernel

private theorem w2_40 : verify 2 40 := by unfold verify; decide +kernel

private theorem w2_41 : verify 2 41 := by unfold verify; decide +kernel

private theorem w2_42 : verify 2 42 := by unfold verify; decide +kernel

private theorem case2 : ∀ b : Fin 43, verify 2 b.val := by
  intro b; fin_cases b
  · exact w2_0
  · exact w2_1
  · exact w2_2
  · exact w2_3
  · exact w2_4
  · exact w2_5
  · exact w2_6
  · exact w2_7
  · exact w2_8
  · exact w2_9
  · exact w2_10
  · exact w2_11
  · exact w2_12
  · exact w2_13
  · exact w2_14
  · exact w2_15
  · exact w2_16
  · exact w2_17
  · exact w2_18
  · exact w2_19
  · exact w2_20
  · exact w2_21
  · exact w2_22
  · exact w2_23
  · exact w2_24
  · exact w2_25
  · exact w2_26
  · exact w2_27
  · exact w2_28
  · exact w2_29
  · exact w2_30
  · exact w2_31
  · exact w2_32
  · exact w2_33
  · exact w2_34
  · exact w2_35
  · exact w2_36
  · exact w2_37
  · exact w2_38
  · exact w2_39
  · exact w2_40
  · exact w2_41
  · exact w2_42

private theorem verifiedP (i : Fin 3) (b : ℕ) (hb : b < p i) : verify i b := by
  fin_cases i
  · exact case0 ⟨b, hb⟩
  · exact case1 ⟨b, hb⟩
  · exact case2 ⟨b, hb⟩

private theorem valP (i : Fin 3) (b : ℕ) (hb : b < p i) (j : Fin 2) (x : Fin (p i + 1)) :
    per i b j x = ptP i b j x :=
  certPeriod _ _ _ (List.all_eq_true.mp ((verifiedP i b hb).1 j) x (List.mem_finRange _))

private theorem counts (i : Fin 3) (b : ℕ) (hb : b < p i) (j : Fin 2) (n : Fin (p i + 2)) :
    h i b j n = ptH i b j n := by
  unfold h; simp only [valP i b hb]
  exact (verifiedP i b hb).2.2.1 j n

private theorem eqL (i : Fin 3) (b : ℕ) (hb : b < p i) (j : Fin 2) : live i b j = ptL i b j :=
  by unfold live; simp only [valP i b hb]; exact (verifiedP i b hb).2.1 j

private theorem gapE (i : Fin 3) (b : ℕ) (hb : b < p i) : gap i b = delta i b := by
  unfold gap delta; rw [eqL i b hb, eqL i b hb]

private theorem totals :
    ∀ i : Fin 3,
      ((List.range (p i)).filter (fun b ↦ decide (0 < b ∧ gap i b = 0))).length =
        ![6, 2, 6] i := by
  intro i;
  have eq :
    (List.range (p i)).filter (fun b ↦ decide (0 < b ∧ gap i b = 0)) =
      (List.range (p i)).filter (fun b ↦ decide (0 < b ∧ delta i b = 0)) :=
    by apply List.filter_congr; intro b hb; rw [gapE i b (List.mem_range.mp hb)]
  rw [eq]; fin_cases i <;> decide +kernel

private theorem endC :
    ∀ n : Fin 33,
      0 < n.val →
        h 1 15 0 n = (if n.val = 1 then 1 else 0) ∧
          h 1 15 1 n =
              (if n.val = 1 then 3
              else if n.val = 2 then 2 else if n.val = 4 then 12 else 0) ∧
            h 1 16 0 n = h 1 15 1 n ∧ h 1 16 1 n = h 1 15 0 n := by
  intro n hp; have ne : n.val < p 1 + 2 := n.isLt;
  have aux (b : ℕ) (hb : b < p 1) (j : Fin 2) : h 1 b j n = ptH 1 b j n :=
    counts 1 b hb j ⟨n, ne⟩
  rw [aux 15 (by decide) 0, aux 15 (by decide) 1, aux 16 (by decide) 1, aux 16 (by decide) 0];
  exact
    (by decide +kernel :
        ∀ n : Fin 33,
          0 < n.val →
            ptH 1 15 0 n = (if n.val = 1 then 1 else 0) ∧
              ptH 1 15 1 n =
                  (if n.val = 1 then 3
                  else if n.val = 2 then 2 else if n.val = 4 then 12 else 0) ∧
                ptH 1 16 0 n = ptH 1 15 1 n ∧ ptH 1 16 1 n = ptH 1 15 0 n)
      n hp

/-- **Compare periodic points of two reciprocal twist classes**

On the projective line let $f_{b,c}(z)=bz+c/z$, sending zero to infinity and fixing infinity.
Over every field $K$, for all $b,c,u\in K$ with $u\ne0$, the scaling $z\mapsto uz$, fixing
infinity, satisfies $u\,f_{b,c}(z)=f_{b,cu^2}(uz)$ for every $z\in\mathbb P^1(K)$. For
$(p,g)=(19,2),(31,3),(43,3)$, compare $c=1$ with the nonsquare $c=g$ for every nonzero $b$ in
$\mathbb F_p$.

The exact cycle lengths with multiplicity differ for all $b$. The numbers of periodic points
nevertheless agree for six, two and six parameters, respectively. Their greatest absolute
differences are $8,16,12$, attained precisely for $b\in\{1,18\},\{15,16\},\{2,21,22,41\}$ in
the three fields. At $p=31,b=15$, among the periods $1$ to $32$, the first map has exactly one
point of period one and no point of any other of these periods, while the other has three
fixed points, two points of period two, twelve points of period four and no point of any other
of these periods. At $b=16$ these counts for periods $1$ to $32$ are exchanged.

Source: Joseph H. Silverman, [*Moduli Spaces for Dynamical Systems*](https://www.math.brown.edu/johsilve/Presentations/2016CalgaryCNTAPlenaryTalk.pdf#page=19)
CNTA Calgary, 21 June 2016, printed slides 17–18, “Automorphisms and Twists,” where $f_{b,c}$
and the conjugating scale are explicit. The three finite-field comparisons and their
extremizers are derived here. -/
public theorem periodic_points_of_two_reciprocal_twist_classes :
    let p (i : Fin 3) : ℕ := ![19, 31, 43] i
    let g (i : Fin 3) : ℕ := ![2, 3, 3] i
    let mapC (i : Fin 3) (b c : ℕ) (x : Fin (p i + 1)) : Fin (p i + 1) :=
      if x.val = 0 ∨ x.val = p i then Fin.ofNat (p i + 1) (p i)
      else Fin.ofNat (p i + 1) ((b * x.val + c * ((x.val : ZMod (p i))⁻¹).val) % p i)
    let f (i : Fin 3) (b : ℕ) (j : Fin 2) : Fin (p i + 1) → Fin (p i + 1) :=
      mapC i b (if j = 0 then 1 else g i)
    let per (i : Fin 3) (b : ℕ) (j : Fin 2) (x : Fin (p i + 1)) : ℕ :=
      Function.minimalPeriod (f i b j) x
    let h (i : Fin 3) (b : ℕ) (j : Fin 2) (n : ℕ) : ℕ :=
      (List.finRange (p i + 1)).countP (fun x ↦ decide (per i b j x = n))
    let live (i : Fin 3) (b : ℕ) (j : Fin 2) : ℕ :=
      (List.finRange (p i + 1)).countP (fun x ↦ decide (0 < per i b j x))
    let gap (i : Fin 3) (b : ℕ) : ℕ := Nat.dist (live i b 0) (live i b 1)
    let maxC (i : Fin 3) : ℕ := ![8, 16, 12] i
    let atC (i : Fin 3) : List ℕ := ![([1, 18] : List ℕ), [15, 16], [2, 21, 22, 41]] i
    (∀ {K : Type} [Field K] [DecidableEq K],
        ∀ b c u : K,
          u ≠ 0 →
            Function.Semiconj (Option.map (fun x : K ↦ u * x))
              (fun z : Option K ↦
                z.bind (fun x ↦ if x = 0 then none else some (b * x + c / x)))
              (fun z : Option K ↦
                z.bind (fun x ↦ if x = 0 then none else some (b * x + (c * u ^ 2) / x)))) ∧
      (∀ i : Fin 3, ¬∃ x : Fin (p i), x.val ^ 2 % p i = g i) ∧
        (∀ i : Fin 3,
            ∀ b : ℕ,
              0 < b →
                b < p i →
                  (∃ n : ℕ, 0 < n ∧ h i b 0 n ≠ h i b 1 n) ∧
                    gap i b ≤ maxC i ∧ (gap i b = maxC i ↔ b ∈ atC i)) ∧
          (∀ i : Fin 3,
              ((List.range (p i)).filter (fun b ↦ decide (0 < b ∧ gap i b = 0))).length =
                ![6, 2, 6] i) ∧
            (∀ n : Fin 33,
              0 < n.val →
                h 1 15 0 n = (if n.val = 1 then 1 else 0) ∧
                  h 1 15 1 n =
                      (if n.val = 1 then 3
                      else if n.val = 2 then 2 else if n.val = 4 then 12 else 0) ∧
                    h 1 16 0 n = h 1 15 1 n ∧ h 1 16 1 n = h 1 15 0 n) := by
  intro p g mapC f per h live gap maxC atC
  refine ⟨fun b c u hu ↦ scaling b c u hu, by decide +kernel, ?_, totals, endC⟩
  intro i b hp hb; have v := (verifiedP i b hb).2.2.2 hp
  refine ⟨⟨pick i b, v.1, ?_⟩, ?_, ?_⟩
  · change MetaMathlibExt.h i b 0 (pick i b) ≠ MetaMathlibExt.h i b 1 (pick i b);
    have cn (j : Fin 2) : MetaMathlibExt.h i b j (pick i b) = ptH i b j (pick i b) :=
      counts i b hb j ⟨_, v.2.1⟩;
    rw [cn, cn]; exact v.2.2.1
  · change MetaMathlibExt.gap i b ≤ _; rw [gapE i b hb]; exact v.2.2.2.1
  · change MetaMathlibExt.gap i b = _ ↔ _; rw [gapE i b hb]; exact v.2.2.2.2

end MetaMathlibExt

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# Finite descent defects of cyclotomic logarithmic differentials
-/
namespace CyclotomicDifferentialDescent
variable {m n l : ℕ}
open Finset Matrix
private abbrev Vec (n : ℕ) :=
  Fin n → ℤ

private abbrev Row (n : ℕ) :=
  List (Fin n × ℤ)

private abbrev Lin (m n : ℕ) :=
  Fin m → Row n

private def value (x : Vec n) : Row n → ℤ
  | [] => 0
  | (j, c) :: t => c * x j + value x t

private def insert (j : Fin n) (v : ℤ) : Row n → Row n
  | [] => if v = 0 then [] else [(j, v)]
  | (k, c) :: t =>
    if j < k then if v = 0 then (k, c) :: t else (j, v) :: (k, c) :: t
    else
      if j = k then if v + c = 0 then t else (k, v + c) :: t else (k, c) :: insert j v t

private lemma valueInsert (x : Vec n) (j : Fin n) (v : ℤ) (t : Row n) :
    value x (insert j v t) = v * x j + value x t := by
  induction t with
  | nil => by_cases h : v = 0 <;> simp [insert, value, h]
  | cons z t ih =>
    obtain ⟨k, c⟩ := z; by_cases h : j < k
    · by_cases e : v = 0 <;> simp [insert, value, h, e]
    · by_cases e : j = k
      · subst k; by_cases d : v + c = 0
        · simp [insert, value, d]; linear_combination -(x j) * d
        · simp [insert, value, d]; ring
      · simp only [insert, h, ↓reduceIte, e, value, ih]; ring

private def add : Row n → Row n → Row n
  | [], t => t
  | (j, c) :: s, t => insert j c (add s t)

private lemma valueAdd (x : Vec n) (s t : Row n) :
    value x (add s t) = value x s + value x t := by
  induction s with
  | nil => simp [add, value]
  | cons z s ih => obtain ⟨j, c⟩ := z; simp [add, valueInsert, value, ih, add_assoc]

private def scale (v : ℤ) (s : Row n) : Row n :=
  if v = 0 then [] else s.map fun z => (z.1, v * z.2)

private lemma valueScale (x : Vec n) (v : ℤ) (s : Row n) :
    value x (scale v s) = v * value x s := by
  by_cases hv : v = 0
  · simp [hv, scale, value]
  · induction s with
    | nil => simp [scale, hv, value]
    | cons z s ih =>
      obtain ⟨j, c⟩ := z; unfold scale at *
      simp only [hv, ↓reduceIte] at ih
      simp only [hv, ↓reduceIte, List.map_cons, value, ih]; ring

private def act (A : Lin m n) (x : Vec n) : Vec m := fun j => value x (A j)

private def comb (B : Lin m n) : Row m → Row n
  | [] => []
  | (j, c) :: r => add (scale c (B j)) (comb B r)

private lemma valueComb (x : Vec n) (B : Lin m n) (r : Row m) :
    value x (comb B r) = value (act B x) r := by
  induction r with
  | nil => rfl
  | cons z r ih => obtain ⟨j, c⟩ := z; simp [value, comb, valueAdd, valueScale, ih, act]

private def prod (A : Lin m n) (B : Lin n l) : Lin m l := fun j => comb B (A j)

private def plus (A B : Lin m n) : Lin m n := fun j => add (A j) (B j)

private def times (t : ℤ) (A : Lin m n) : Lin m n := fun j => scale t (A j)

private def ident (n : ℕ) : Lin n n := fun j => [(j, 1)]

private lemma actProd (A : Lin m n) (B : Lin n l) (x : Vec l) :
    act (prod A B) x = act A (act B x) :=
  funext fun j => valueComb x B (A j)

private lemma actPlus (A B : Lin m n) (x : Vec n) :
    act (plus A B) x = act A x + act B x :=
  funext fun j => valueAdd x (A j) (B j)

private lemma actTimes (t : ℤ) (A : Lin m n) (x : Vec n) :
    act (times t A) x = t • act A x :=
  funext fun j => by rw [act, times, valueScale]; rfl

private lemma actId (x : Vec n) : act (ident n) x = x := by
  funext j
  simp [act, ident, value]

private lemma calcAdd (A : Lin m n) (x y : Vec n) : act A (x + y) = act A x + act A y := by
  funext j; change value (x + y) _ = value x _ + value y _
  induction A j with
  | nil => simp [value]
  | cons a l ih => obtain ⟨k, c⟩ := a; simp only [value, Pi.add_apply, ih]; ring

private lemma calcZ (A : Lin m n) (t : ℤ) (x : Vec n) : act A (t • x) = t • act A x := by
  funext j; change value (t • x) _ = t * value x _
  induction A j with
  | nil => simp [value]
  | cons z xs ih =>
    obtain ⟨k, c⟩ := z; rw [value, value, ih]
    change c * (t * x k) + t * value x xs = _; ring

private def toHom (A : Lin m n) : Vec n →+ Vec m
    where
  toFun := act A
  map_zero' := by have eq := calcZ A 0 (0 : Vec n); simpa only [zero_smul] using eq
  map_add' := calcAdd A

private lemma valueKronecker (c : Fin n) (s : Row n) :
    value (fun j => if j = c then 1 else 0) s =
      s.foldr (fun z a => if z.1 = c then z.2 + a else a) 0 := by
  induction s with
  | nil => rfl
  | cons z s ih => obtain ⟨j, g⟩ := z; by_cases h : j = c <;> simp [value, h, ih]

private lemma valueTotal (v : Vec n) (s : Row n) :
    value v s = ∑ j : Fin n, value (fun k => if k = j then 1 else 0) s * v j := by
  induction s with
  | nil => simp [value]
  | cons z t ih =>
    obtain ⟨k, c⟩ := z; simp only [value, add_mul, sum_add_distrib]
    rw [ih]; congr 1; simp [mul_ite, ite_mul]

private lemma injectiveOfScale (A : Lin m n) (B : Lin n m) (p : ℕ) (hp : 0 < p)
    (h : prod B A = times (p : ℤ) (ident n)) : Function.Injective (act A) := by
  intro x y eq
  have f (z : Vec n) : act B (act A z) = (p : ℤ) • z := by
    rw [← actProd, h, actTimes, actId]
  have e := (f x).symm.trans ((congrArg (act B) eq).trans (f y)); funext j
  have h' : (p : ℤ) * x j = (p : ℤ) * y j := congrFun e j
  exact mul_left_cancel₀ (by exact_mod_cast hp.ne') h'

private structure Solver (m n : ℕ) where
  B : Lin n n
  U : Lin m n
  P : Lin n n
  Q : Lin n m
  inverse : Lin n n

private def validSolver (T : Lin m n) (D adj : Lin m m) (N : ℕ) (z : Solver m n) : Prop :=
  prod T z.B = prod D z.U ∧
    prod z.inverse z.B = times (N : ℤ) (ident n) ∧
      prod adj D = times (N : ℤ) (ident m) ∧
        plus (times (N : ℤ) (prod z.B z.P)) (prod (prod (prod z.B z.Q) adj) T) =
          times (N : ℤ) (ident n)

private lemma preimage {T : Lin m n} {D adj : Lin m m} {N : ℕ} (hp : 0 < N)
    (z : Solver m n) (ok : validSolver T D adj N z) :
    Function.Injective (act z.B) ∧
      ∀ x : Vec n, (∃ y : Vec m, act T x = act D y) ↔ ∃ v : Vec n, act z.B v = x := by
  refine ⟨injectiveOfScale _ _ N hp ok.2.1, ?_⟩; intro x; constructor
  · rintro ⟨y, e⟩; refine ⟨act z.P x + act z.Q y, ?_⟩
    have h := congrArg (fun M : Lin n n => act M x) ok.2.2.2
    change act _ x = act _ x at h
    rw [actPlus, actTimes, actProd, actProd, actProd, actProd, e, ← actProd adj D,
      ok.2.2.1, actTimes, actId, calcZ, calcZ, actTimes, actId] at h
    rw [calcAdd]; funext j; have hj := congrFun h j
    change (N : ℤ) * _ + (N : ℤ) * _ = (N : ℤ) * _ at hj; rw [← mul_add] at hj
    exact mul_left_cancel₀ (by exact_mod_cast hp.ne') hj
  · rintro ⟨v, rfl⟩; exact ⟨act z.U v, by rw [← actProd, ok.1, actProd]⟩

private def diagonal (d : Fin n → ℕ) : Lin n n := fun j => [(j, (d j : ℤ))]

private lemma actDiag (d : Fin n → ℕ) (x : Vec n) (j : Fin n) :
    act (diagonal d) x j = (d j : ℤ) * x j := by simp [act, diagonal, value]

private def isSmith (a n : ℕ) (B : Lin n n) (G : Lin n a) (C : Lin n n) (H : Lin n a)
    (S : Lin a n) (V Vi W Wi : Lin n n) (ds : Fin n → ℕ) : Prop :=
  G = prod B (prod C H) ∧
    prod G S = prod B C ∧
      prod V Vi = ident n ∧
        prod Vi V = ident n ∧
          prod W Wi = ident n ∧ prod Wi W = ident n ∧ prod (prod V C) W = diagonal ds

private def diagHom (V : Lin n n) (ds : Fin n → ℕ) : Vec n →+ (∀ j : Fin n, ZMod (ds j))
    where
  toFun x := fun j => (act V x j : ZMod (ds j))
  map_zero' := by
    funext j; have z := congrFun (toHom V).map_zero j
    change act V 0 j = 0 at z; change (act V 0 j : ZMod (ds j)) = 0; rw [z, Int.cast_zero]
  map_add' x
    y := by
    funext j; change (act V (x + y) j : ZMod (ds j)) = _
    rw [calcAdd, Pi.add_apply, Int.cast_add]; rfl

private lemma smithExact {a n : ℕ} (B : Lin n n) (G : Lin n a) (C : Lin n n) (H : Lin n a)
    (S : Lin a n) (V Vi W Wi : Lin n n) (ds : Fin n → ℕ)
    (inj : Function.Injective (act B)) (h : isSmith a n B G C H S V Vi W Wi ds) :
    let f := diagHom V ds
    Function.Surjective f ∧ ∀ x : Vec n, f x = 0 ↔ ∃ z : Vec a, act G z = act B x := by
  obtain ⟨g1, g2, v1, v2, w1, _, d⟩ := h; dsimp only; constructor
  · intro y; let x : Vec n := fun j => ZMod.cast (y j); refine ⟨act Vi x, ?_⟩; funext j
    change (act V (act Vi x) j : ZMod (ds j)) = y j; rw [← actProd, v1, actId]
    exact ZMod.intCast_zmod_cast _
  · intro x; constructor
    · intro z
      have div (j : Fin n) : (ds j : ℤ) ∣ act V x j :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (congrFun z j)
      choose u hu using div
      have hu' : act V x = act (diagonal ds) u := by funext j; rw [actDiag, hu]
      rw [← d, actProd, actProd] at hu'; have eq := congrArg (act Vi) hu'
      rw [← actProd Vi V, ← actProd Vi V, v2, actId, actId] at eq
      exact ⟨act S (act W u), by rw [← actProd, g2, actProd, ← eq]⟩
    · rintro ⟨u, hu⟩; rw [g1, actProd, actProd] at hu; have eq := inj hu; rw [← eq]
      funext j; change (act V (act C (act H u)) j : ZMod (ds j)) = 0
      let y := act H u; have yy : y = act W (act Wi y) := by rw [← actProd, w1, actId]
      have e : act V (act C y) = act (diagonal ds) (act Wi y) := by
        rw [← d, actProd, actProd, ← yy]
      rw [show act V (act C (act H u)) = act (diagonal ds) (act Wi y) from e, actDiag,
        Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

private abbrev I :=
  Fin 6

private def p (i : I) : ℕ :=
  (![1, 1, 2, 2, 4, 6] : I → ℕ) i + 1

private def lower (i : I) : ℕ :=
  (![3, 7, 2, 8, 4, 6] : I → ℕ) i + 1

private def low (i : I) : ℕ :=
  (![1, 3, 1, 5, 3, 5] : I → ℕ) i + 1

private def high (i : I) : ℕ :=
  (![3, 7, 5, 17, 19, 41] : I → ℕ) i + 1

private def N (i : I) : ℕ :=
  p i * lower i

private def DAt0 : Array (List (ℕ × ℤ)) :=
  #[[(1, -4)], [(2, -4)], [(3, -4)], [(0, 4)]]

private def annAt0 : Array (List (ℕ × ℤ)) :=
  #[[(3, 2)], [(0, -2)], [(1, -2)], [(2, -2)]]

private def lowDAt0 : Array (List (ℕ × ℤ)) :=
  #[[(1, -2)], [(0, 2)]]

private def TAt0 : Array (List (ℕ × ℤ)) :=
  #[[(0, 4)], [(1, -6)], [(2, 4)], [(3, -6)]]

private def sigAt0 : Array (List (ℕ × ℤ)) :=
  #[[(0, 5)], [(1, -5)], [(2, 5)], [(3, -5)]]

private def normAt0 : Array (List (ℕ × ℤ)) :=
  #[[(0, 6)], [(1, -4)], [(2, 6)], [(3, -4)]]

private def P0At0 : Array (List (ℕ × ℤ)) :=
  #[[(0, 2)], [], [(1, 2)], []]

private def lowInvAt0 : Array (List (ℕ × ℤ)) :=
  #[[(1, 2)], [(0, -2)]]

private def fixBAt0 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 2)], [(2, 1)], [(3, 2)]]

private def fixUAt0 : Array (List (ℕ × ℤ)) :=
  #[[(3, -3)], [(0, -1)], [(1, 3)], [(2, -1)]]

private def fixPAt0 : Array (List (ℕ × ℤ)) :=
  #[[], [(1, -1)], [], [(3, -1)]]

private def fixQAt0 : Array (List (ℕ × ℤ)) :=
  #[[(1, -1)], [(2, 1)], [(3, -1)], [(0, -1)]]

private def fixIAt0 : Array (List (ℕ × ℤ)) :=
  #[[(0, 8)], [(1, 4)], [(2, 8)], [(3, 4)]]

private def normBAt0 : Array (List (ℕ × ℤ)) :=
  #[[(0, 2)], [(1, 1)], [(2, 2)], [(3, 1)]]

private def normUAt0 : Array (List (ℕ × ℤ)) :=
  #[[(3, -1)], [(0, -3)], [(1, 1)], [(2, -3)]]

private def normPAt0 : Array (List (ℕ × ℤ)) :=
  #[[(0, -1)], [(1, 1)], [(2, -1)], []]

private def normQAt0 : Array (List (ℕ × ℤ)) :=
  #[[(1, -1)], [], [(3, -1)], [(0, -1)]]

private def normIAt0 : Array (List (ℕ × ℤ)) :=
  #[[(0, 4)], [(1, 8)], [(2, 4)], [(3, 8)]]

private def oldBAt0 : Array (List (ℕ × ℤ)) :=
  #[[(0, 2)], [(1, 2)]]

private def oldUAt0 : Array (List (ℕ × ℤ)) :=
  #[[], [(0, -1)], [], [(1, -1)]]

private def oldPAt0 : Array (List (ℕ × ℤ)) :=
  #[[], []]

private def oldQAt0 : Array (List (ℕ × ℤ)) :=
  #[[(1, -1)], [(3, -1)]]

private def oldIAt0 : Array (List (ℕ × ℤ)) :=
  #[[(0, 4)], [(1, 4)]]

private def lowToAt0 : Array (List (ℕ × ℤ)) :=
  #[[(1, 1)], [(0, -1)]]

private def lowFromAt0 : Array (List (ℕ × ℤ)) :=
  #[[(1, -1)], [(0, 1)]]

private def FCAt0 : Array (List (ℕ × ℤ)) :=
  #[[(0, 2)], [(1, 2)], [(2, 2)], [(3, 2)]]

private def FneedAt0 : Array (List (ℕ × ℤ)) :=
  #[[(1, -2), (4, 1)], [(2, -1)], [(3, -2), (5, 1)], [(0, 1)]]

private def FsectionAt0 : Array (List (ℕ × ℤ)) :=
  #[[(3, 1)], [], [(1, -1)], [], [(0, 1)], [(2, 1)]]

private def FVAt0 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)]]

private def FViAt0 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)]]

private def FrightAt0 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)]]

private def FrInvAt0 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)]]

private def FGAt0 : Array (List (ℕ × ℤ)) :=
  #[[(1, -4), (4, 2)], [(2, -4)], [(3, -4), (5, 2)], [(0, 4)]]

private def HCAt0 : Array (List (ℕ × ℤ)) :=
  #[[(0, 2)], [(1, 2)], [(2, 2)], [(3, 2)]]

private def HneedAt0 : Array (List (ℕ × ℤ)) :=
  #[[(1, -1), (4, 1)], [(2, -2), (5, -3)], [(3, -1), (6, 1)], [(0, 2), (7, -3)]]

private def HsectionAt0 : Array (List (ℕ × ℤ)) :=
  #[[(3, 5)], [], [(1, -5)], [], [(0, 1)], [(1, 3)], [(2, 1)], [(3, 3)]]

private def HVAt0 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)]]

private def HViAt0 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)]]

private def HrightAt0 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)]]

private def HrInvAt0 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)]]

private def HGAt0 : Array (List (ℕ × ℤ)) :=
  #[[(1, -4), (4, 4)], [(2, -4), (5, -6)], [(3, -4), (6, 4)], [(0, 4), (7, -6)]]

private def RCAt0 : Array (List (ℕ × ℤ)) :=
  #[]

private def RneedAt0 : Array (List (ℕ × ℤ)) :=
  #[]

private def RsectionAt0 : Array (List (ℕ × ℤ)) :=
  #[]

private def RVAt0 : Array (List (ℕ × ℤ)) :=
  #[]

private def RViAt0 : Array (List (ℕ × ℤ)) :=
  #[]

private def RrightAt0 : Array (List (ℕ × ℤ)) :=
  #[]

private def RrInvAt0 : Array (List (ℕ × ℤ)) :=
  #[]

private def RGAt0 : Array (List (ℕ × ℤ)) :=
  #[]

private def assets0 : Array (Array (List (ℕ × ℤ))) :=
  #[DAt0, annAt0, lowDAt0, TAt0, sigAt0, normAt0, P0At0, lowInvAt0, fixBAt0, fixUAt0,
    fixPAt0, fixQAt0, fixIAt0, normBAt0, normUAt0, normPAt0, normQAt0, normIAt0, oldBAt0,
    oldUAt0, oldPAt0, oldQAt0, oldIAt0, lowToAt0, lowFromAt0, FCAt0, FneedAt0,
    FsectionAt0, FVAt0, FViAt0, FrightAt0, FrInvAt0, FGAt0, HCAt0, HneedAt0, HsectionAt0,
    HVAt0, HViAt0, HrightAt0, HrInvAt0, HGAt0, RCAt0, RneedAt0, RsectionAt0, RVAt0,
    RViAt0, RrightAt0, RrInvAt0, RGAt0]

private def DAt1 : Array (List (ℕ × ℤ)) :=
  #[[(1, -8)], [(2, -8)], [(3, -8)], [(4, -8)], [(5, -8)], [(6, -8)], [(7, -8)], [(0, 8)]]

private def annAt1 : Array (List (ℕ × ℤ)) :=
  #[[(7, 2)], [(0, -2)], [(1, -2)], [(2, -2)], [(3, -2)], [(4, -2)], [(5, -2)], [(6, -2)]]

private def lowDAt1 : Array (List (ℕ × ℤ)) :=
  #[[(1, -4)], [(2, -4)], [(3, -4)], [(0, 4)]]

private def TAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 8)], [(1, -10)], [(2, 8)], [(3, -10)], [(4, 8)], [(5, -10)], [(6, 8)],
    [(7, -10)]]

private def sigAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 9)], [(1, -9)], [(2, 9)], [(3, -9)], [(4, 9)], [(5, -9)], [(6, 9)], [(7, -9)]]

private def normAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 10)], [(1, -8)], [(2, 10)], [(3, -8)], [(4, 10)], [(5, -8)], [(6, 10)],
    [(7, -8)]]

private def P0At1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 2)], [], [(1, 2)], [], [(2, 2)], [], [(3, 2)], []]

private def lowInvAt1 : Array (List (ℕ × ℤ)) :=
  #[[(3, 2)], [(0, -2)], [(1, -2)], [(2, -2)]]

private def fixBAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 4)], [(2, 1)], [(3, 4)], [(4, 1)], [(5, 4)], [(6, 1)], [(7, 4)]]

private def fixUAt1 : Array (List (ℕ × ℤ)) :=
  #[[(7, -5)], [(0, -1)], [(1, 5)], [(2, -1)], [(3, 5)], [(4, -1)], [(5, 5)], [(6, -1)]]

private def fixPAt1 : Array (List (ℕ × ℤ)) :=
  #[[], [(1, -1)], [], [(3, -1)], [], [(5, -1)], [], [(7, -1)]]

private def fixQAt1 : Array (List (ℕ × ℤ)) :=
  #[[(1, -1)], [(2, 1)], [(3, -1)], [(4, 1)], [(5, -1)], [(6, 1)], [(7, -1)], [(0, -1)]]

private def fixIAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 16)], [(1, 4)], [(2, 16)], [(3, 4)], [(4, 16)], [(5, 4)], [(6, 16)], [(7, 4)]]

private def normBAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 4)], [(1, 1)], [(2, 4)], [(3, 1)], [(4, 4)], [(5, 1)], [(6, 4)], [(7, 1)]]

private def normUAt1 : Array (List (ℕ × ℤ)) :=
  #[[(7, -1)], [(0, -5)], [(1, 1)], [(2, -5)], [(3, 1)], [(4, -5)], [(5, 1)], [(6, -5)]]

private def normPAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, -1)], [(1, 1)], [(2, -1)], [(3, 1)], [(4, -1)], [(5, 1)], [(6, -1)], []]

private def normQAt1 : Array (List (ℕ × ℤ)) :=
  #[[(1, -1)], [], [(3, -1)], [], [(5, -1)], [], [(7, -1)], [(0, -1)]]

private def normIAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 4)], [(1, 16)], [(2, 4)], [(3, 16)], [(4, 4)], [(5, 16)], [(6, 4)], [(7, 16)]]

private def oldBAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 4)], [(1, 4)], [(2, 4)], [(3, 4)]]

private def oldUAt1 : Array (List (ℕ × ℤ)) :=
  #[[], [(0, -1)], [], [(1, -1)], [], [(2, -1)], [], [(3, -1)]]

private def oldPAt1 : Array (List (ℕ × ℤ)) :=
  #[[], [], [], []]

private def oldQAt1 : Array (List (ℕ × ℤ)) :=
  #[[(1, -1)], [(3, -1)], [(5, -1)], [(7, -1)]]

private def oldIAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 4)], [(1, 4)], [(2, 4)], [(3, 4)]]

private def lowToAt1 : Array (List (ℕ × ℤ)) :=
  #[[(3, 1)], [(0, -1)], [(1, -1)], [(2, -1)]]

private def lowFromAt1 : Array (List (ℕ × ℤ)) :=
  #[[(1, -1)], [(2, -1)], [(3, -1)], [(0, 1)]]

private def FCAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 2)], [(1, 2)], [(2, 2)], [(3, 2)], [(4, 2)], [(5, 2)], [(6, 2)], [(7, 2)]]

private def FneedAt1 : Array (List (ℕ × ℤ)) :=
  #[[(1, -4), (8, 1)], [(2, -1)], [(3, -4), (9, 1)], [(4, -1)], [(5, -4), (10, 1)],
    [(6, -1)], [(7, -4), (11, 1)], [(0, 1)]]

private def FsectionAt1 : Array (List (ℕ × ℤ)) :=
  #[[(7, 1)], [], [(1, -1)], [], [(3, -1)], [], [(5, -1)], [], [(0, 1)], [(2, 1)],
    [(4, 1)], [(6, 1)]]

private def FVAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)]]

private def FViAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)]]

private def FrightAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)]]

private def FrInvAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)]]

private def FGAt1 : Array (List (ℕ × ℤ)) :=
  #[[(1, -8), (8, 2)], [(2, -8)], [(3, -8), (9, 2)], [(4, -8)], [(5, -8), (10, 2)],
    [(6, -8)], [(7, -8), (11, 2)], [(0, 8)]]

private def HCAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 2)], [(1, 2)], [(2, 2)], [(3, 2)], [(4, 2)], [(5, 2)], [(6, 2)], [(7, 2)]]

private def HneedAt1 : Array (List (ℕ × ℤ)) :=
  #[[(1, -1), (8, 1)], [(2, -4), (9, -5)], [(3, -1), (10, 1)], [(4, -4), (11, -5)],
    [(5, -1), (12, 1)], [(6, -4), (13, -5)], [(7, -1), (14, 1)], [(0, 4), (15, -5)]]

private def HsectionAt1 : Array (List (ℕ × ℤ)) :=
  #[[(7, 9)], [], [(1, -9)], [], [(3, -9)], [], [(5, -9)], [], [(0, 1)], [(1, 7)],
    [(2, 1)], [(3, 7)], [(4, 1)], [(5, 7)], [(6, 1)], [(7, 7)]]

private def HVAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)]]

private def HViAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)]]

private def HrightAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)]]

private def HrInvAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)]]

private def HGAt1 : Array (List (ℕ × ℤ)) :=
  #[[(1, -8), (8, 8)], [(2, -8), (9, -10)], [(3, -8), (10, 8)], [(4, -8), (11, -10)],
    [(5, -8), (12, 8)], [(6, -8), (13, -10)], [(7, -8), (14, 8)], [(0, 8), (15, -10)]]

private def RCAt1 : Array (List (ℕ × ℤ)) :=
  #[]

private def RneedAt1 : Array (List (ℕ × ℤ)) :=
  #[]

private def RsectionAt1 : Array (List (ℕ × ℤ)) :=
  #[]

private def RVAt1 : Array (List (ℕ × ℤ)) :=
  #[]

private def RViAt1 : Array (List (ℕ × ℤ)) :=
  #[]

private def RrightAt1 : Array (List (ℕ × ℤ)) :=
  #[]

private def RrInvAt1 : Array (List (ℕ × ℤ)) :=
  #[]

private def RGAt1 : Array (List (ℕ × ℤ)) :=
  #[]

private def assets1 : Array (Array (List (ℕ × ℤ))) :=
  #[DAt1, annAt1, lowDAt1, TAt1, sigAt1, normAt1, P0At1, lowInvAt1, fixBAt1, fixUAt1,
    fixPAt1, fixQAt1, fixIAt1, normBAt1, normUAt1, normPAt1, normQAt1, normIAt1, oldBAt1,
    oldUAt1, oldPAt1, oldQAt1, oldIAt1, lowToAt1, lowFromAt1, FCAt1, FneedAt1,
    FsectionAt1, FVAt1, FViAt1, FrightAt1, FrInvAt1, FGAt1, HCAt1, HneedAt1, HsectionAt1,
    HVAt1, HViAt1, HrightAt1, HrInvAt1, HGAt1, RCAt1, RneedAt1, RsectionAt1, RVAt1,
    RViAt1, RrightAt1, RrInvAt1, RGAt1]

private def DAt2 : Array (List (ℕ × ℤ)) :=
  #[[(1, -6), (4, 3)], [(2, -6), (5, 3)], [(0, 3), (3, -6)], [(1, -3), (4, -3)],
    [(2, -3), (5, -3)], [(0, 6), (3, -3)]]

private def annAt2 : Array (List (ℕ × ℤ)) :=
  #[[(2, -1), (5, 2)], [(0, -1), (3, -1)], [(1, -1), (4, -1)], [(2, -2), (5, 1)],
    [(0, 1), (3, -2)], [(1, 1), (4, -2)]]

private def lowDAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1), (1, -2)], [(0, 2), (1, -1)]]

private def TAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 3)], [(1, -1), (4, -4)], [(2, -5), (5, 4)], [(3, 3)], [(1, 4), (4, -5)],
    [(2, -4), (5, -1)]]

private def sigAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 4)], [(4, -4)], [(2, -4), (5, 4)], [(3, 4)], [(1, 4), (4, -4)], [(2, -4)]]

private def normAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 21)], [(1, -15), (4, 12)], [(2, -3), (5, -12)], [(3, 21)], [(1, -12), (4, -3)],
    [(2, 12), (5, -15)]]

private def P0At2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 3)], [], [], [(1, 3)], [], []]

private def lowInvAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, -1), (1, 2)], [(0, -2), (1, 1)]]

private def fixBAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 3), (3, 2)], [(1, 3)], [(2, 3)], [(3, 1)], [(4, 3)], [(5, 3)]]

private def fixUAt2 : Array (List (ℕ × ℤ)) :=
  #[[(2, -1), (5, -2)], [(0, -1), (3, -1)], [(1, -1), (4, 3)], [(2, 2), (5, -3)],
    [(0, 1)], [(1, -3), (4, 2)]]

private def fixPAt2 : Array (List (ℕ × ℤ)) :=
  #[[], [(4, 1)], [(2, 1), (5, -1)], [(3, 1)], [(1, -1), (4, 1)], [(2, 1)]]

private def fixQAt2 : Array (List (ℕ × ℤ)) :=
  #[[(4, 1)], [(2, -1)], [(3, -1)], [], [(5, -1)], [(0, 1), (3, -1)]]

private def fixIAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 3), (3, -6)], [(1, 3)], [(2, 3)], [(3, 9)], [(4, 3)], [(5, 3)]]

private def normBAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 3), (3, 2)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)]]

private def normUAt2 : Array (List (ℕ × ℤ)) :=
  #[[(2, 3), (5, -2)], [(0, -7), (3, -7)], [(1, 3), (4, -1)], [(2, 2), (5, 1)], [(0, 7)],
    [(1, 1), (4, 2)]]

private def normPAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, -2), (3, -3)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)]]

private def normQAt2 : Array (List (ℕ × ℤ)) :=
  #[[(1, -1)], [], [], [], [], []]

private def normIAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 3), (3, -6)], [(1, 9)], [(2, 9)], [(3, 9)], [(4, 9)], [(5, 9)]]

private def oldBAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 3), (1, 2)], [(1, 1)]]

private def oldUAt2 : Array (List (ℕ × ℤ)) :=
  #[[], [(0, -1), (1, -1)], [], [], [(0, 1)], []]

private def oldPAt2 : Array (List (ℕ × ℤ)) :=
  #[[], [(1, 1)]]

private def oldQAt2 : Array (List (ℕ × ℤ)) :=
  #[[(4, 1)], []]

private def oldIAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 3), (1, -6)], [(1, 9)]]

private def lowToAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, -1)], [(0, -2), (1, -1)]]

private def lowFromAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, -1)], [(0, 2), (1, -1)]]

private def FCAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 3), (4, 2)], [(2, 3), (5, 2)], [(3, 3)], [(4, 1)], [(5, 1)]]

private def FneedAt2 : Array (List (ℕ × ℤ)) :=
  #[[(4, 3), (6, 1), (7, -2)], [(5, 1)], [(0, -1)], [(1, -1), (4, -1), (7, 1)],
    [(2, -1), (5, -1)], [(0, 2), (3, -1)]]

private def FsectionAt2 : Array (List (ℕ × ℤ)) :=
  #[[(2, -1)], [(3, -1)], [(1, -1), (4, -1)], [(2, -2), (5, -1)], [], [(1, 1)], [(0, 1)],
    []]

private def FVAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(1, -1), (4, -1)], [(2, -1), (5, -1)]]

private def FViAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(1, -1), (4, -1)], [(2, -1), (5, -1)]]

private def FrightAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1), (4, 2)], [(2, 1), (5, 2)], [(3, 1)], [(1, -1), (4, -3)],
    [(2, -1), (5, -3)]]

private def FrInvAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 3), (4, 2)], [(2, 3), (5, 2)], [(3, 1)], [(1, -1), (4, -1)],
    [(2, -1), (5, -1)]]

private def FGAt2 : Array (List (ℕ × ℤ)) :=
  #[[(1, -6), (4, 3), (6, 3)], [(2, -6), (5, 3)], [(0, 3), (3, -6)],
    [(1, -3), (4, -3), (7, 3)], [(2, -3), (5, -3)], [(0, 6), (3, -3)]]

private def HCAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 3), (4, 2)], [(2, 3), (5, 2)], [(3, 3)], [(4, 1)], [(5, 1)]]

private def HneedAt2 : Array (List (ℕ × ℤ)) :=
  #[[(4, 3), (6, 1), (9, -2)], [(5, 3), (7, -3), (10, 2)], [(0, -3), (8, 1), (11, 2)],
    [(1, -1), (4, -1), (9, 1)], [(2, -3), (5, -3), (7, 4), (10, -5)],
    [(0, 6), (3, -3), (8, -4), (11, -1)]]

private def HsectionAt2 : Array (List (ℕ × ℤ)) :=
  #[[(2, 6), (5, 4)], [(0, -1), (3, -1)], [(1, -176), (4, -110)], [(2, -32), (5, -20)],
    [(0, -1)], [(1, -67), (4, -42)], [], [(1, 64), (4, 40)], [(2, 35), (5, 22)],
    [(0, -2)], [(1, 197), (4, 123)], [(2, -8), (5, -5)]]

private def HVAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(1, -1), (4, -1)], [(2, -1), (5, -1)]]

private def HViAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(1, -1), (4, -1)], [(2, -1), (5, -1)]]

private def HrightAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1), (4, 2)], [(2, 1), (5, 2)], [(3, 1)], [(1, -1), (4, -3)],
    [(2, -1), (5, -3)]]

private def HrInvAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 3), (4, 2)], [(2, 3), (5, 2)], [(3, 1)], [(1, -1), (4, -1)],
    [(2, -1), (5, -1)]]

private def HGAt2 : Array (List (ℕ × ℤ)) :=
  #[[(1, -6), (4, 3), (6, 3)], [(2, -6), (5, 3), (7, -1), (10, -4)],
    [(0, 3), (3, -6), (8, -5), (11, 4)], [(1, -3), (4, -3), (9, 3)],
    [(2, -3), (5, -3), (7, 4), (10, -5)], [(0, 6), (3, -3), (8, -4), (11, -1)]]

private def RCAt2 : Array (List (ℕ × ℤ)) :=
  #[]

private def RneedAt2 : Array (List (ℕ × ℤ)) :=
  #[]

private def RsectionAt2 : Array (List (ℕ × ℤ)) :=
  #[]

private def RVAt2 : Array (List (ℕ × ℤ)) :=
  #[]

private def RViAt2 : Array (List (ℕ × ℤ)) :=
  #[]

private def RrightAt2 : Array (List (ℕ × ℤ)) :=
  #[]

private def RrInvAt2 : Array (List (ℕ × ℤ)) :=
  #[]

private def RGAt2 : Array (List (ℕ × ℤ)) :=
  #[]

private def assets2 : Array (Array (List (ℕ × ℤ))) :=
  #[DAt2, annAt2, lowDAt2, TAt2, sigAt2, normAt2, P0At2, lowInvAt2, fixBAt2, fixUAt2,
    fixPAt2, fixQAt2, fixIAt2, normBAt2, normUAt2, normPAt2, normQAt2, normIAt2, oldBAt2,
    oldUAt2, oldPAt2, oldQAt2, oldIAt2, lowToAt2, lowFromAt2, FCAt2, FneedAt2,
    FsectionAt2, FVAt2, FViAt2, FrightAt2, FrInvAt2, FGAt2, HCAt2, HneedAt2, HsectionAt2,
    HVAt2, HViAt2, HrightAt2, HrInvAt2, HGAt2, RCAt2, RneedAt2, RsectionAt2, RVAt2,
    RViAt2, RrightAt2, RrInvAt2, RGAt2]

private def DAt3 : Array (List (ℕ × ℤ)) :=
  #[[(1, -18), (10, 9)], [(2, -18), (11, 9)], [(3, -18), (12, 9)], [(4, -18), (13, 9)],
    [(5, -18), (14, 9)], [(6, -18), (15, 9)], [(7, -18), (16, 9)], [(8, -18), (17, 9)],
    [(0, 9), (9, -18)], [(1, -9), (10, -9)], [(2, -9), (11, -9)], [(3, -9), (12, -9)],
    [(4, -9), (13, -9)], [(5, -9), (14, -9)], [(6, -9), (15, -9)], [(7, -9), (16, -9)],
    [(8, -9), (17, -9)], [(0, 18), (9, -9)]]

private def annAt3 : Array (List (ℕ × ℤ)) :=
  #[[(8, -1), (17, 2)], [(0, -1), (9, -1)], [(1, -1), (10, -1)], [(2, -1), (11, -1)],
    [(3, -1), (12, -1)], [(4, -1), (13, -1)], [(5, -1), (14, -1)], [(6, -1), (15, -1)],
    [(7, -1), (16, -1)], [(8, -2), (17, 1)], [(0, 1), (9, -2)], [(1, 1), (10, -2)],
    [(2, 1), (11, -2)], [(3, 1), (12, -2)], [(4, 1), (13, -2)], [(5, 1), (14, -2)],
    [(6, 1), (15, -2)], [(7, 1), (16, -2)]]

private def lowDAt3 : Array (List (ℕ × ℤ)) :=
  #[[(1, -6), (4, 3)], [(2, -6), (5, 3)], [(0, 3), (3, -6)], [(1, -3), (4, -3)],
    [(2, -3), (5, -3)], [(0, 6), (3, -3)]]

private def TAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 9)], [(1, -1), (10, -10)], [(2, -11), (11, 10)], [(3, 9)], [(4, -1), (13, -10)],
    [(5, -11), (14, 10)], [(6, 9)], [(7, -1), (16, -10)], [(8, -11), (17, 10)], [(9, 9)],
    [(1, 10), (10, -11)], [(2, -10), (11, -1)], [(12, 9)], [(4, 10), (13, -11)],
    [(5, -10), (14, -1)], [(15, 9)], [(7, 10), (16, -11)], [(8, -10), (17, -1)]]

private def sigAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 10)], [(10, -10)], [(2, -10), (11, 10)], [(3, 10)], [(13, -10)],
    [(5, -10), (14, 10)], [(6, 10)], [(16, -10)], [(8, -10), (17, 10)], [(9, 10)],
    [(1, 10), (10, -10)], [(2, -10)], [(12, 10)], [(4, 10), (13, -10)], [(5, -10)],
    [(15, 10)], [(7, 10), (16, -10)], [(8, -10)]]

private def normAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 111)], [(1, -99), (10, 90)], [(2, -9), (11, -90)], [(3, 111)],
    [(4, -99), (13, 90)], [(5, -9), (14, -90)], [(6, 111)], [(7, -99), (16, 90)],
    [(8, -9), (17, -90)], [(9, 111)], [(1, -90), (10, -9)], [(2, 90), (11, -99)],
    [(12, 111)], [(4, -90), (13, -9)], [(5, 90), (14, -99)], [(15, 111)],
    [(7, -90), (16, -9)], [(8, 90), (17, -99)]]

private def P0At3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 3)], [], [], [(1, 3)], [], [], [(2, 3)], [], [], [(3, 3)], [], [], [(4, 3)], [],
    [], [(5, 3)], [], []]

private def lowInvAt3 : Array (List (ℕ × ℤ)) :=
  #[[(2, -1), (5, 2)], [(0, -1), (3, -1)], [(1, -1), (4, -1)], [(2, -2), (5, 1)],
    [(0, 1), (3, -2)], [(1, 1), (4, -2)]]

private def fixBAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 3), (9, 2)], [(1, 9)], [(2, 9)], [(3, 3), (12, 2)], [(4, 9)], [(5, 9)],
    [(6, 3), (15, 2)], [(7, 9)], [(8, 9)], [(9, 1)], [(10, 9)], [(11, 9)], [(12, 1)],
    [(13, 9)], [(14, 9)], [(15, 1)], [(16, 9)], [(17, 9)]]

private def fixUAt3 : Array (List (ℕ × ℤ)) :=
  #[[(8, -3), (17, -4)], [(0, -1), (9, -1)], [(1, -3), (10, 7)], [(2, 7), (11, -3)],
    [(3, -1), (12, -1)], [(4, -3), (13, 7)], [(5, 7), (14, -3)], [(6, -1), (15, -1)],
    [(7, -3), (16, 7)], [(8, 4), (17, -7)], [(0, 1)], [(1, -7), (10, 4)],
    [(2, 3), (11, 4)], [(3, 1)], [(4, -7), (13, 4)], [(5, 3), (14, 4)], [(6, 1)],
    [(7, -7), (16, 4)]]

private def fixPAt3 : Array (List (ℕ × ℤ)) :=
  #[[], [(1, 3), (10, -4)], [(2, -4)], [], [(4, 3), (13, -4)], [(5, -4)], [],
    [(7, 3), (16, -4)], [(8, -1), (17, 4)], [(9, 1)], [(1, -3), (10, 3)], [(2, 3)],
    [(12, 1)], [(4, -3), (13, 3)], [(5, 3)], [(15, 1)], [(7, -3), (16, 3)], [(17, -4)]]

private def fixQAt3 : Array (List (ℕ × ℤ)) :=
  #[[(10, 1)], [(2, 4), (11, 2)], [(3, 4), (12, 3)], [(13, 1)], [(5, 4), (14, 2)],
    [(6, 4), (15, 3)], [(16, 1)], [(8, 4), (17, 2)], [(0, 2), (9, 4)], [],
    [(2, -2), (11, -3)], [(3, -3), (12, -2)], [], [(5, -2), (14, -3)],
    [(6, -3), (15, -2)], [], [(8, -2), (17, -3)], [(0, -4), (9, -3)]]

private def fixIAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 9), (9, -18)], [(1, 3)], [(2, 3)], [(3, 9), (12, -18)], [(4, 3)], [(5, 3)],
    [(6, 9), (15, -18)], [(7, 3)], [(8, 3)], [(9, 27)], [(10, 3)], [(11, 3)], [(12, 27)],
    [(13, 3)], [(14, 3)], [(15, 27)], [(16, 3)], [(17, 3)]]

private def normBAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 9), (9, 6)], [(1, 1)], [(2, 1)], [(3, 9), (12, 6)], [(4, 1)], [(5, 1)],
    [(6, 9), (15, 6)], [(7, 1)], [(8, 1)], [(9, 3)], [(10, 1)], [(11, 1)], [(12, 3)],
    [(13, 1)], [(14, 1)], [(15, 3)], [(16, 1)], [(17, 1)]]

private def normUAt3 : Array (List (ℕ × ℤ)) :=
  #[[(8, 7), (17, -4)], [(0, -37), (9, -37)], [(1, 7), (10, -3)], [(2, -3), (11, 7)],
    [(3, -37), (12, -37)], [(4, 7), (13, -3)], [(5, -3), (14, 7)], [(6, -37), (15, -37)],
    [(7, 7), (16, -3)], [(8, 4), (17, 3)], [(0, 37)], [(1, 3), (10, 4)],
    [(2, -7), (11, 4)], [(3, 37)], [(4, 3), (13, 4)], [(5, -7), (14, 4)], [(6, 37)],
    [(7, 3), (16, 4)]]

private def normPAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, -4), (9, 8)], [(1, 1)], [(2, 1)], [(3, -4), (12, 8)], [(4, 1)], [(5, 1)],
    [(6, -4), (15, 8)], [(7, 1)], [(8, 1)], [(9, -12)], [(10, 1)], [(11, 1)], [(12, -12)],
    [(13, 1)], [(14, 1)], [(15, -12)], [(16, 1)], [(17, 1)]]

private def normQAt3 : Array (List (ℕ × ℤ)) :=
  #[[(10, 1)], [], [], [(13, 1)], [], [], [(16, 1)], [], [], [(1, -1), (10, -1)], [], [],
    [(4, -1), (13, -1)], [], [], [(7, -1), (16, -1)], [], []]

private def normIAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 3), (9, -6)], [(1, 27)], [(2, 27)], [(3, 3), (12, -6)], [(4, 27)], [(5, 27)],
    [(6, 3), (15, -6)], [(7, 27)], [(8, 27)], [(9, 9)], [(10, 27)], [(11, 27)], [(12, 9)],
    [(13, 27)], [(14, 27)], [(15, 9)], [(16, 27)], [(17, 27)]]

private def oldBAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 9), (3, 6)], [(1, 9), (4, 6)], [(2, 9), (5, 6)], [(3, 3)], [(4, 3)], [(5, 3)]]

private def oldUAt3 : Array (List (ℕ × ℤ)) :=
  #[[], [(0, -1), (3, -1)], [], [], [(1, -1), (4, -1)], [], [], [(2, -1), (5, -1)], [],
    [], [(0, 1)], [], [], [(1, 1)], [], [], [(2, 1)], []]

private def oldPAt3 : Array (List (ℕ × ℤ)) :=
  #[[], [], [], [], [], []]

private def oldQAt3 : Array (List (ℕ × ℤ)) :=
  #[[(10, 1)], [(13, 1)], [(16, 1)], [(1, -1), (10, -1)], [(4, -1), (13, -1)],
    [(7, -1), (16, -1)]]

private def oldIAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 3), (3, -6)], [(1, 3), (4, -6)], [(2, 3), (5, -6)], [(3, 9)], [(4, 9)], [(5, 9)]]

private def lowToAt3 : Array (List (ℕ × ℤ)) :=
  #[[(2, -1)], [(0, -1), (3, -1)], [(1, -1), (4, -1)], [(2, -2), (5, -1)], [(0, 1)],
    [(1, 1)]]

private def lowFromAt3 : Array (List (ℕ × ℤ)) :=
  #[[(4, 1)], [(5, 1)], [(0, -1)], [(1, -1), (4, -1)], [(2, -1), (5, -1)],
    [(0, 2), (3, -1)]]

private def FCAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 3), (10, 2)], [(2, 3), (11, 2)], [(3, 1)], [(4, 3), (13, 2)],
    [(5, 3), (14, 2)], [(6, 1)], [(7, 3), (16, 2)], [(8, 3), (17, 2)], [(9, 3)],
    [(10, 1)], [(11, 1)], [(12, 3)], [(13, 1)], [(14, 1)], [(15, 3)], [(16, 1)],
    [(17, 1)]]

private def FneedAt3 : Array (List (ℕ × ℤ)) :=
  #[[(10, 9), (18, 1), (21, -2)], [(11, 1)], [(12, 1)], [(13, 9), (19, 1), (22, -2)],
    [(14, 1)], [(15, 1)], [(16, 9), (20, 1), (23, -2)], [(17, 1)], [(0, -1)],
    [(1, -3), (10, -3), (21, 1)], [(2, -1), (11, -1)], [(3, -1), (12, -1)],
    [(4, -3), (13, -3), (22, 1)], [(5, -1), (14, -1)], [(6, -1), (15, -1)],
    [(7, -3), (16, -3), (23, 1)], [(8, -1), (17, -1)], [(0, 2), (9, -1)]]

private def FsectionAt3 : Array (List (ℕ × ℤ)) :=
  #[[(8, -1)], [], [(1, -1), (10, -1)], [(2, -1), (11, -1)], [], [(4, -1), (13, -1)],
    [(5, -1), (14, -1)], [], [(7, -1), (16, -1)], [(8, -2), (17, -1)], [], [(1, 1)],
    [(2, 1)], [], [(4, 1)], [(5, 1)], [], [(7, 1)], [(0, 1), (9, 2)], [(3, 1), (12, 2)],
    [(6, 1), (15, 2)], [(9, 1)], [(12, 1)], [(15, 1)]]

private def FVAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)],
    [(8, 1)], [(9, 1)], [(1, -1), (10, -1)], [(2, -1), (11, -1)], [(12, 1)],
    [(4, -1), (13, -1)], [(5, -1), (14, -1)], [(15, 1)], [(7, -1), (16, -1)],
    [(8, -1), (17, -1)]]

private def FViAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)],
    [(8, 1)], [(9, 1)], [(1, -1), (10, -1)], [(2, -1), (11, -1)], [(12, 1)],
    [(4, -1), (13, -1)], [(5, -1), (14, -1)], [(15, 1)], [(7, -1), (16, -1)],
    [(8, -1), (17, -1)]]

private def FrightAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1), (10, 2)], [(2, 1), (11, 2)], [(3, 1)], [(4, 1), (13, 2)],
    [(5, 1), (14, 2)], [(6, 1)], [(7, 1), (16, 2)], [(8, 1), (17, 2)], [(9, 1)],
    [(1, -1), (10, -3)], [(2, -1), (11, -3)], [(12, 1)], [(4, -1), (13, -3)],
    [(5, -1), (14, -3)], [(15, 1)], [(7, -1), (16, -3)], [(8, -1), (17, -3)]]

private def FrInvAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 3), (10, 2)], [(2, 3), (11, 2)], [(3, 1)], [(4, 3), (13, 2)],
    [(5, 3), (14, 2)], [(6, 1)], [(7, 3), (16, 2)], [(8, 3), (17, 2)], [(9, 1)],
    [(1, -1), (10, -1)], [(2, -1), (11, -1)], [(12, 1)], [(4, -1), (13, -1)],
    [(5, -1), (14, -1)], [(15, 1)], [(7, -1), (16, -1)], [(8, -1), (17, -1)]]

private def FGAt3 : Array (List (ℕ × ℤ)) :=
  #[[(1, -18), (10, 9), (18, 3)], [(2, -18), (11, 9)], [(3, -18), (12, 9)],
    [(4, -18), (13, 9), (19, 3)], [(5, -18), (14, 9)], [(6, -18), (15, 9)],
    [(7, -18), (16, 9), (20, 3)], [(8, -18), (17, 9)], [(0, 9), (9, -18)],
    [(1, -9), (10, -9), (21, 3)], [(2, -9), (11, -9)], [(3, -9), (12, -9)],
    [(4, -9), (13, -9), (22, 3)], [(5, -9), (14, -9)], [(6, -9), (15, -9)],
    [(7, -9), (16, -9), (23, 3)], [(8, -9), (17, -9)], [(0, 18), (9, -9)]]

private def HCAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 3), (10, 2)], [(2, 3), (11, 2)], [(3, 1)], [(4, 3), (13, 2)],
    [(5, 3), (14, 2)], [(6, 1)], [(7, 3), (16, 2)], [(8, 3), (17, 2)], [(9, 3)],
    [(10, 1)], [(11, 1)], [(12, 3)], [(13, 1)], [(14, 1)], [(15, 3)], [(16, 1)],
    [(17, 1)]]

private def HneedAt3 : Array (List (ℕ × ℤ)) :=
  #[[(10, 3), (18, 1), (27, -2)], [(11, 9), (19, -7), (28, 4)],
    [(12, 9), (20, 3), (29, 4)], [(13, 3), (21, 1), (30, -2)],
    [(14, 9), (22, -7), (31, 4)], [(15, 9), (23, 3), (32, 4)],
    [(16, 3), (24, 1), (33, -2)], [(17, 9), (25, -7), (34, 4)],
    [(0, -9), (26, 3), (35, 4)], [(1, -1), (10, -1), (27, 1)],
    [(2, -9), (11, -9), (19, 10), (28, -11)], [(3, -9), (12, -9), (20, -10), (29, -1)],
    [(4, -1), (13, -1), (30, 1)], [(5, -9), (14, -9), (22, 10), (31, -11)],
    [(6, -9), (15, -9), (23, -10), (32, -1)], [(7, -1), (16, -1), (33, 1)],
    [(8, -9), (17, -9), (25, 10), (34, -11)], [(0, 18), (9, -9), (26, -10), (35, -1)]]

private def HsectionAt3 : Array (List (ℕ × ℤ)) :=
  #[[(8, 7415), (17, 4836)], [(0, -1), (9, -1)], [(1, -303073), (10, -197016)],
    [(2, 59844), (11, 37482)], [(3, -1), (12, -1)], [(4, -303073), (13, -197016)],
    [(5, 59844), (14, 37482)], [(6, -1), (15, -1)], [(7, -303073), (16, -197016)],
    [(8, -10675), (17, -6962)], [(0, -1)], [(1, -172879), (10, -112382)],
    [(2, -79803), (11, -49983)], [(3, -1)], [(4, -172879), (13, -112382)],
    [(5, -79803), (14, -49983)], [(6, -1)], [(7, -172879), (16, -112382)], [],
    [(1, 520), (10, 338)], [(2, 8), (11, 5)], [], [(4, 520), (13, 338)],
    [(5, 8), (14, 5)], [], [(7, 520), (16, 338)], [(8, 23012), (17, 15008)], [(0, -2)],
    [(1, 389888), (10, 253451)], [(2, 179551), (11, 112458)], [(3, -2)],
    [(4, 389888), (13, 253451)], [(5, 179551), (14, 112458)], [(6, -2)],
    [(7, 389888), (16, 253451)], [(8, -575), (17, -375)]]

private def HVAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)],
    [(8, 1)], [(9, 1)], [(1, -1), (10, -1)], [(2, -1), (11, -1)], [(12, 1)],
    [(4, -1), (13, -1)], [(5, -1), (14, -1)], [(15, 1)], [(7, -1), (16, -1)],
    [(8, -1), (17, -1)]]

private def HViAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)],
    [(8, 1)], [(9, 1)], [(1, -1), (10, -1)], [(2, -1), (11, -1)], [(12, 1)],
    [(4, -1), (13, -1)], [(5, -1), (14, -1)], [(15, 1)], [(7, -1), (16, -1)],
    [(8, -1), (17, -1)]]

private def HrightAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1), (10, 2)], [(2, 1), (11, 2)], [(3, 1)], [(4, 1), (13, 2)],
    [(5, 1), (14, 2)], [(6, 1)], [(7, 1), (16, 2)], [(8, 1), (17, 2)], [(9, 1)],
    [(1, -1), (10, -3)], [(2, -1), (11, -3)], [(12, 1)], [(4, -1), (13, -3)],
    [(5, -1), (14, -3)], [(15, 1)], [(7, -1), (16, -3)], [(8, -1), (17, -3)]]

private def HrInvAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 3), (10, 2)], [(2, 3), (11, 2)], [(3, 1)], [(4, 3), (13, 2)],
    [(5, 3), (14, 2)], [(6, 1)], [(7, 3), (16, 2)], [(8, 3), (17, 2)], [(9, 1)],
    [(1, -1), (10, -1)], [(2, -1), (11, -1)], [(12, 1)], [(4, -1), (13, -1)],
    [(5, -1), (14, -1)], [(15, 1)], [(7, -1), (16, -1)], [(8, -1), (17, -1)]]

private def HGAt3 : Array (List (ℕ × ℤ)) :=
  #[[(1, -18), (10, 9), (18, 9)], [(2, -18), (11, 9), (19, -1), (28, -10)],
    [(3, -18), (12, 9), (20, -11), (29, 10)], [(4, -18), (13, 9), (21, 9)],
    [(5, -18), (14, 9), (22, -1), (31, -10)], [(6, -18), (15, 9), (23, -11), (32, 10)],
    [(7, -18), (16, 9), (24, 9)], [(8, -18), (17, 9), (25, -1), (34, -10)],
    [(0, 9), (9, -18), (26, -11), (35, 10)], [(1, -9), (10, -9), (27, 9)],
    [(2, -9), (11, -9), (19, 10), (28, -11)], [(3, -9), (12, -9), (20, -10), (29, -1)],
    [(4, -9), (13, -9), (30, 9)], [(5, -9), (14, -9), (22, 10), (31, -11)],
    [(6, -9), (15, -9), (23, -10), (32, -1)], [(7, -9), (16, -9), (33, 9)],
    [(8, -9), (17, -9), (25, 10), (34, -11)], [(0, 18), (9, -9), (26, -10), (35, -1)]]

private def RCAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 9)], [(1, 3), (10, 2)], [(2, 3), (11, 2)], [(3, 9)], [(4, 3), (13, 2)],
    [(5, 3), (14, 2)], [(6, 9)], [(7, 3), (16, 2)], [(8, 3), (17, 2)], [(9, 9)],
    [(10, 1)], [(11, 1)], [(12, 9)], [(13, 1)], [(14, 1)], [(15, 9)], [(16, 1)],
    [(17, 1)]]

private def RneedAt3 : Array (List (ℕ × ℤ)) :=
  #[[(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)], [(15, 1)], [(16, 1)],
    [(17, 1)], [(0, -1)], [(1, -1), (10, -1)], [(2, -1), (11, -1)], [(3, -1), (12, -1)],
    [(4, -1), (13, -1)], [(5, -1), (14, -1)], [(6, -1), (15, -1)], [(7, -1), (16, -1)],
    [(8, -1), (17, -1)], [(0, 2), (9, -1)]]

private def RsectionAt3 : Array (List (ℕ × ℤ)) :=
  #[[(8, -1)], [(0, -1), (9, -1)], [(1, -1), (10, -1)], [(2, -1), (11, -1)],
    [(3, -1), (12, -1)], [(4, -1), (13, -1)], [(5, -1), (14, -1)], [(6, -1), (15, -1)],
    [(7, -1), (16, -1)], [(8, -2), (17, -1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)],
    [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)]]

private def RVAt3 : Array (List (ℕ × ℤ)) :=
  #[[(1, 1)], [(2, 1)], [(4, 1)], [(5, 1)], [(7, 1)], [(8, 1)], [(1, -1), (10, -1)],
    [(2, -1), (11, -1)], [(4, -1), (13, -1)], [(5, -1), (14, -1)], [(7, -1), (16, -1)],
    [(8, -1), (17, -1)],
    [(0, 1), (1, -6), (2, 6), (4, -6), (5, 6), (7, -6), (8, 6), (10, 3), (11, -3),
      (13, 3), (14, -3), (16, 3), (17, -3)],
    [(1, 3), (2, -3), (3, 1), (4, -6), (5, 6), (7, -6), (8, 6), (10, 3), (11, -3),
      (13, 3), (14, -3), (16, 3), (17, -3)],
    [(1, 3), (2, -3), (4, 3), (5, -3), (6, 1), (7, -6), (8, 6), (10, 3), (11, -3),
      (13, 3), (14, -3), (16, 3), (17, -3)],
    [(1, 3), (2, -3), (4, 3), (5, -3), (7, 3), (8, -3), (9, 1), (10, 3), (11, -3),
      (13, 3), (14, -3), (16, 3), (17, -3)],
    [(4, 3), (5, -3), (7, 3), (8, -3), (12, 1), (13, 3), (14, -3), (16, 3), (17, -3)],
    [(7, 3), (8, -3), (15, 1), (16, 3), (17, -3)]]

private def RViAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 9), (1, -9), (2, 9), (3, -9), (4, 9), (5, -9), (6, 3), (7, -3), (8, 3), (9, -3),
      (10, 3), (11, -3), (12, 1)],
    [(0, 1)], [(1, 1)],
    [(2, 9), (3, -9), (4, 9), (5, -9), (6, 3), (7, -3), (8, 3), (9, -3), (10, 3),
      (11, -3), (13, 1)],
    [(2, 1)], [(3, 1)],
    [(4, 9), (5, -9), (6, 3), (7, -3), (8, 3), (9, -3), (10, 3), (11, -3), (14, 1)],
    [(4, 1)], [(5, 1)], [(6, 3), (7, -3), (8, 3), (9, -3), (10, 3), (11, -3), (15, 1)],
    [(0, -1), (6, -1)], [(1, -1), (7, -1)], [(8, 3), (9, -3), (10, 3), (11, -3), (16, 1)],
    [(2, -1), (8, -1)], [(3, -1), (9, -1)], [(10, 3), (11, -3), (17, 1)],
    [(4, -1), (10, -1)], [(5, -1), (11, -1)]]

private def RrightAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1), (1, -1), (2, 1), (3, -1), (4, 1), (5, -1), (6, 1), (7, -1), (8, 1), (9, -1),
      (10, 1), (11, -1), (12, 1)],
    [(0, 1), (6, 2)], [(1, 1), (7, 2)],
    [(2, 1), (3, -1), (4, 1), (5, -1), (6, 1), (7, -1), (8, 1), (9, -1), (10, 1),
      (11, -1), (13, 1)],
    [(2, 1), (8, 2)], [(3, 1), (9, 2)],
    [(4, 1), (5, -1), (6, 1), (7, -1), (8, 1), (9, -1), (10, 1), (11, -1), (14, 1)],
    [(4, 1), (10, 2)], [(5, 1), (11, 2)],
    [(6, 1), (7, -1), (8, 1), (9, -1), (10, 1), (11, -1), (15, 1)], [(0, -1), (6, -3)],
    [(1, -1), (7, -3)], [(8, 1), (9, -1), (10, 1), (11, -1), (16, 1)], [(2, -1), (8, -3)],
    [(3, -1), (9, -3)], [(10, 1), (11, -1), (17, 1)], [(4, -1), (10, -3)],
    [(5, -1), (11, -3)]]

private def RrInvAt3 : Array (List (ℕ × ℤ)) :=
  #[[(1, 3), (10, 2)], [(2, 3), (11, 2)], [(4, 3), (13, 2)], [(5, 3), (14, 2)],
    [(7, 3), (16, 2)], [(8, 3), (17, 2)], [(1, -1), (10, -1)], [(2, -1), (11, -1)],
    [(4, -1), (13, -1)], [(5, -1), (14, -1)], [(7, -1), (16, -1)], [(8, -1), (17, -1)],
    [(0, 1), (1, -2), (2, 2), (4, -2), (5, 2), (7, -2), (8, 2), (10, -1), (11, 1),
      (13, -1), (14, 1), (16, -1), (17, 1)],
    [(1, 1), (2, -1), (3, 1), (4, -2), (5, 2), (7, -2), (8, 2), (10, 1), (11, -1),
      (13, -1), (14, 1), (16, -1), (17, 1)],
    [(1, 1), (2, -1), (4, 1), (5, -1), (6, 1), (7, -2), (8, 2), (10, 1), (11, -1),
      (13, 1), (14, -1), (16, -1), (17, 1)],
    [(1, 1), (2, -1), (4, 1), (5, -1), (7, 1), (8, -1), (9, 1), (10, 1), (11, -1),
      (13, 1), (14, -1), (16, 1), (17, -1)],
    [(4, 1), (5, -1), (7, 1), (8, -1), (12, 1), (13, 1), (14, -1), (16, 1), (17, -1)],
    [(7, 1), (8, -1), (15, 1), (16, 1), (17, -1)]]

private def RGAt3 : Array (List (ℕ × ℤ)) :=
  #[[(1, -18), (10, 9)], [(2, -18), (11, 9)], [(3, -18), (12, 9)], [(4, -18), (13, 9)],
    [(5, -18), (14, 9)], [(6, -18), (15, 9)], [(7, -18), (16, 9)], [(8, -18), (17, 9)],
    [(0, 9), (9, -18)], [(1, -9), (10, -9)], [(2, -9), (11, -9)], [(3, -9), (12, -9)],
    [(4, -9), (13, -9)], [(5, -9), (14, -9)], [(6, -9), (15, -9)], [(7, -9), (16, -9)],
    [(8, -9), (17, -9)], [(0, 18), (9, -9)]]

private def assets3 : Array (Array (List (ℕ × ℤ))) :=
  #[DAt3, annAt3, lowDAt3, TAt3, sigAt3, normAt3, P0At3, lowInvAt3, fixBAt3, fixUAt3,
    fixPAt3, fixQAt3, fixIAt3, normBAt3, normUAt3, normPAt3, normQAt3, normIAt3, oldBAt3,
    oldUAt3, oldPAt3, oldQAt3, oldIAt3, lowToAt3, lowFromAt3, FCAt3, FneedAt3,
    FsectionAt3, FVAt3, FViAt3, FrightAt3, FrInvAt3, FGAt3, HCAt3, HneedAt3, HsectionAt3,
    HVAt3, HViAt3, HrightAt3, HrInvAt3, HGAt3, RCAt3, RneedAt3, RsectionAt3, RVAt3,
    RViAt3, RrightAt3, RrInvAt3, RGAt3]

private def DAt4 : Array (List (ℕ × ℤ)) :=
  #[[(1, -20), (6, 5), (11, 5), (16, 5)], [(2, -20), (7, 5), (12, 5), (17, 5)],
    [(3, -20), (8, 5), (13, 5), (18, 5)], [(4, -20), (9, 5), (14, 5), (19, 5)],
    [(0, 5), (5, -20), (10, 5), (15, 5)], [(1, -15), (6, -15), (11, 10), (16, 10)],
    [(2, -15), (7, -15), (12, 10), (17, 10)], [(3, -15), (8, -15), (13, 10), (18, 10)],
    [(4, -15), (9, -15), (14, 10), (19, 10)], [(0, 10), (5, -15), (10, -15), (15, 10)],
    [(1, -10), (6, -10), (11, -10), (16, 15)], [(2, -10), (7, -10), (12, -10), (17, 15)],
    [(3, -10), (8, -10), (13, -10), (18, 15)], [(4, -10), (9, -10), (14, -10), (19, 15)],
    [(0, 15), (5, -10), (10, -10), (15, -10)], [(1, -5), (6, -5), (11, -5), (16, -5)],
    [(2, -5), (7, -5), (12, -5), (17, -5)], [(3, -5), (8, -5), (13, -5), (18, -5)],
    [(4, -5), (9, -5), (14, -5), (19, -5)], [(0, 20), (5, -5), (10, -5), (15, -5)]]

private def annAt4 : Array (List (ℕ × ℤ)) :=
  #[[(14, -1), (19, 2)], [(0, -1), (15, -1)], [(1, -1), (16, -1)], [(2, -1), (17, -1)],
    [(3, -1), (18, -1)], [(4, -1), (14, -1), (19, 1)], [(0, 1), (5, -1), (15, -1)],
    [(1, 1), (6, -1), (16, -1)], [(2, 1), (7, -1), (17, -1)], [(3, 1), (8, -1), (18, -1)],
    [(4, 1), (9, -1), (14, -1), (19, 1)], [(5, 1), (10, -1), (15, -1)],
    [(6, 1), (11, -1), (16, -1)], [(7, 1), (12, -1), (17, -1)],
    [(8, 1), (13, -1), (18, -1)], [(9, 1), (14, -2), (19, 1)], [(10, 1), (15, -2)],
    [(11, 1), (16, -2)], [(12, 1), (17, -2)], [(13, 1), (18, -2)]]

private def lowDAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1), (1, -4), (2, 1), (3, 1)], [(0, 2), (1, -3), (2, -3), (3, 2)],
    [(0, 3), (1, -2), (2, -2), (3, -2)], [(0, 4), (1, -1), (2, -1), (3, -1)]]

private def TAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 5)], [(1, -1), (16, -6)], [(2, -1), (12, -6), (17, 6)],
    [(3, -1), (8, -6), (13, 6)], [(4, -7), (9, 6)], [(5, 5)], [(1, 6), (6, -1), (16, -6)],
    [(7, -1), (12, -6)], [(8, -7), (18, 6)], [(4, -6), (9, -1), (14, 6)], [(10, 5)],
    [(6, 6), (11, -1), (16, -6)], [(2, 6), (12, -7)], [(8, -6), (13, -1)],
    [(4, -6), (14, -1), (19, 6)], [(15, 5)], [(11, 6), (16, -7)],
    [(7, 6), (12, -6), (17, -1)], [(3, 6), (8, -6), (18, -1)], [(4, -6), (19, -1)]]

private def sigAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 6)], [(16, -6)], [(12, -6), (17, 6)], [(8, -6), (13, 6)], [(4, -6), (9, 6)],
    [(5, 6)], [(1, 6), (16, -6)], [(12, -6)], [(8, -6), (18, 6)], [(4, -6), (14, 6)],
    [(10, 6)], [(6, 6), (16, -6)], [(2, 6), (12, -6)], [(8, -6)], [(4, -6), (19, 6)],
    [(15, 6)], [(11, 6), (16, -6)], [(7, 6), (12, -6)], [(3, 6), (8, -6)], [(4, -6)]]

private def normAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1555)], [(1, -1295), (6, 1080), (11, 180), (16, 30)],
    [(2, -35), (7, -1260), (12, 1290), (17, -210)],
    [(3, -215), (8, 210), (13, -1290), (18, 1260)],
    [(4, -5), (9, -30), (14, -180), (19, -1080)], [(5, 1555)],
    [(1, -1290), (6, -215), (11, 1260), (16, 210)],
    [(2, 180), (7, -1295), (12, 30), (17, 1080)],
    [(3, -180), (8, -5), (13, -1080), (18, -30)],
    [(4, 1290), (9, -35), (14, -210), (19, -1260)], [(10, 1555)],
    [(1, -1260), (6, -210), (11, -35), (16, 1290)],
    [(2, -30), (7, -1080), (12, -5), (17, -180)],
    [(3, 1080), (8, 30), (13, -1295), (18, 180)],
    [(4, 210), (9, 1260), (14, -215), (19, -1290)], [(15, 1555)],
    [(1, -1080), (6, -180), (11, -30), (16, -5)],
    [(2, 1260), (7, -1290), (12, 210), (17, -215)],
    [(3, -210), (8, 1290), (13, -1260), (18, -35)],
    [(4, 30), (9, 180), (14, 1080), (19, -1295)]]

private def P0At4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 5)], [], [], [], [], [(1, 5)], [], [], [], [], [(2, 5)], [], [], [], [],
    [(3, 5)], [], [], [], []]

private def lowInvAt4 : Array (List (ℕ × ℤ)) :=
  #[[(2, -1), (3, 2)], [(0, -1), (2, -1), (3, 1)], [(0, 1), (1, -1), (2, -1), (3, 1)],
    [(1, 1), (2, -2), (3, 1)]]

private def fixBAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 5), (15, 4)], [(1, 25), (11, 5), (16, 10)], [(2, 25), (12, 5), (17, 10)],
    [(3, 25), (13, 5), (18, 10)], [(4, 25), (14, 5), (19, 10)], [(5, 5), (15, 3)],
    [(6, 25), (11, 15), (16, 10)], [(7, 25), (12, 15), (17, 10)],
    [(8, 25), (13, 15), (18, 10)], [(9, 25), (14, 15), (19, 10)], [(10, 5), (15, 2)],
    [(11, 5)], [(12, 5)], [(13, 5)], [(14, 5)], [(15, 1)], [(16, 5)], [(17, 5)],
    [(18, 5)], [(19, 5)]]

private def fixUAt4 : Array (List (ℕ × ℤ)) :=
  #[[(4, -6), (14, -1), (19, -4)], [(0, -1), (15, -1)], [(1, 1), (11, -1), (16, 3)],
    [(2, 1), (7, -6), (12, -1), (17, -3)], [(3, -5), (8, 12), (13, 5), (18, 3)],
    [(4, 7), (9, -6), (14, -2), (19, -1)], [(0, 1), (5, -1)],
    [(1, -7), (6, 1), (11, -2), (16, -1)], [(2, -1), (7, -5), (12, -2), (17, -1)],
    [(3, -7), (8, 7), (13, 4), (18, -1)], [(4, -1), (9, 7), (14, 3), (19, 1)],
    [(5, 1), (10, -1)], [(1, 6), (6, -7), (11, -4), (16, 1)],
    [(2, -6), (7, -7), (12, -4), (17, -5)], [(3, -6), (8, 5), (13, 2), (18, 1)],
    [(9, -1), (14, 1), (19, -3)], [(10, 1)], [(6, 6), (11, 1), (16, 4)],
    [(2, 6), (7, -12), (12, -5), (17, -2)], [(3, -12), (8, 6), (13, 1), (18, -2)]]

private def fixPAt4 : Array (List (ℕ × ℤ)) :=
  #[[(15, -1)], [(6, 1), (11, 1), (16, -1)], [(7, 1), (12, -1)], [(3, 1), (8, -1)],
    [(4, -1), (9, -1), (19, 1)], [], [(1, -2), (6, 1), (16, -3)],
    [(2, 1), (7, 1), (12, -2), (17, 1)], [(3, 1), (8, -2), (13, 1), (18, -1)],
    [(4, -1), (14, 1), (19, 4)], [], [(1, 2), (6, -1), (11, 2), (16, -1)],
    [(2, -2), (12, 2), (17, -1)], [(8, 2), (13, -1), (18, 1)],
    [(4, -2), (9, 2), (19, -2)], [(15, 1)], [(6, -1), (11, -2), (16, 2)],
    [(2, 1), (7, 3), (12, -3), (17, -2)], [(3, -3), (8, 3), (13, -1)],
    [(4, 1), (14, -1), (19, -3)]]

private def fixQAt4 : Array (List (ℕ × ℤ)) :=
  #[[(1, -1)], [(2, -2), (7, 3), (12, 4)], [(3, 1), (13, 1), (18, 1)],
    [(4, 1), (9, 1), (19, 1)], [(0, -5), (10, 4), (15, 3)], [(11, 1), (16, 1)],
    [(2, 9), (7, -5), (12, 1), (17, -2)], [(3, 3), (8, -2), (13, 4), (18, -1)],
    [(4, 4), (9, -1), (14, 2)], [(0, 3), (5, 7), (10, 6), (15, -1)], [(16, 1)],
    [(2, -2), (7, 6), (12, -1), (17, 2)], [(3, -3), (8, 1), (13, -5), (18, 4)],
    [(4, -5), (9, 1), (14, -3), (19, 3)], [(0, -3), (5, 4), (10, -4), (15, -2)], [],
    [(2, 2), (7, -4), (12, -5), (17, -1)], [(8, 7), (13, 4), (18, 1)],
    [(4, -4), (9, -1), (14, 2), (19, -5)], [(0, -2), (5, -6), (10, -5), (15, 1)]]

private def fixIAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 5), (15, -20)], [(1, 1), (11, -1), (16, -2)], [(2, 1), (12, -1), (17, -2)],
    [(3, 1), (13, -1), (18, -2)], [(4, 1), (14, -1), (19, -2)], [(5, 5), (15, -15)],
    [(6, 1), (11, -3), (16, -2)], [(7, 1), (12, -3), (17, -2)],
    [(8, 1), (13, -3), (18, -2)], [(9, 1), (14, -3), (19, -2)], [(10, 5), (15, -10)],
    [(11, 5)], [(12, 5)], [(13, 5)], [(14, 5)], [(15, 25)], [(16, 5)], [(17, 5)],
    [(18, 5)], [(19, 5)]]

private def normBAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 5), (15, 4)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 5), (15, 3)],
    [(6, 1)], [(7, 1)], [(8, 1)], [(9, 1)], [(10, 5), (15, 2)], [(11, 1)], [(12, 1)],
    [(13, 1)], [(14, 1)], [(15, 1)], [(16, 1)], [(17, 1)], [(18, 1)], [(19, 1)]]

private def normUAt4 : Array (List (ℕ × ℤ)) :=
  #[[(4, -6), (9, -36), (14, 95), (19, -52)], [(0, -311), (15, -311)],
    [(1, 95), (6, -36), (11, -6), (16, -1)], [(2, -49), (7, 102), (12, -60), (17, 17)],
    [(3, 17), (8, -60), (13, 102), (18, -49)], [(4, -7), (9, -42), (14, 59), (19, 43)],
    [(0, 311), (5, -311)], [(1, 43), (6, 59), (11, -42), (16, -7)],
    [(2, -59), (7, 53), (12, 42), (17, -43)], [(3, 7), (8, -43), (13, 42), (18, 53)],
    [(4, -59), (9, -43), (14, 53), (19, 7)], [(5, 311), (10, -311)],
    [(1, 42), (6, 7), (11, 53), (16, -43)], [(2, -42), (7, 43), (12, -7), (17, 59)],
    [(3, -42), (8, -53), (13, 59), (18, -7)], [(4, 36), (9, -95), (14, 52), (19, 1)],
    [(10, 311)], [(1, 36), (6, 6), (11, 1), (16, 52)],
    [(2, -102), (7, 60), (12, -17), (17, 10)], [(3, 60), (8, -102), (13, 49), (18, 10)]]

private def normPAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, -62), (15, -63)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, -62), (15, -125)],
    [(6, 1)], [(7, 1)], [(8, 1)], [(9, 1)], [(10, -62), (15, 124)], [(11, 1)], [(12, 1)],
    [(13, 1)], [(14, 1)], [(15, 1)], [(16, 1)], [(17, 1)], [(18, 1)], [(19, 1)]]

private def normQAt4 : Array (List (ℕ × ℤ)) :=
  #[[(1, -1)], [], [], [], [], [(1, -1), (6, -1)], [], [], [], [], [(16, 1)], [], [], [],
    [], [], [], [], [], []]

private def normIAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 5), (15, -20)], [(1, 25)], [(2, 25)], [(3, 25)], [(4, 25)], [(5, 5), (15, -15)],
    [(6, 25)], [(7, 25)], [(8, 25)], [(9, 25)], [(10, 5), (15, -10)], [(11, 25)],
    [(12, 25)], [(13, 25)], [(14, 25)], [(15, 25)], [(16, 25)], [(17, 25)], [(18, 25)],
    [(19, 25)]]

private def oldBAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 5), (3, 4)], [(1, 5), (3, 3)], [(2, 5), (3, 2)], [(3, 1)]]

private def oldUAt4 : Array (List (ℕ × ℤ)) :=
  #[[], [(0, -1), (3, -1)], [], [], [], [], [(0, 1), (1, -1)], [], [], [], [],
    [(1, 1), (2, -1)], [], [], [], [], [(2, 1)], [], [], []]

private def oldPAt4 : Array (List (ℕ × ℤ)) :=
  #[[(3, -1)], [], [], [(3, 1)]]

private def oldQAt4 : Array (List (ℕ × ℤ)) :=
  #[[(1, -1)], [(11, 1), (16, 1)], [(16, 1)], []]

private def oldIAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 5), (3, -20)], [(1, 5), (3, -15)], [(2, 5), (3, -10)], [(3, 25)]]

private def lowToAt4 : Array (List (ℕ × ℤ)) :=
  #[[(2, -1)], [(0, -1), (2, -1), (3, -1)], [(0, 1), (1, -1), (2, -1)], [(1, 1), (2, -2)]]

private def lowFromAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, -3), (2, 1), (3, 1)], [(0, -2), (3, 1)], [(0, -1)],
    [(0, 4), (1, -1), (2, -1), (3, -1)]]

private def FCAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)],
    [(8, 1)], [(9, 1)], [(10, 1)], [(11, 5), (16, 2)], [(12, 5), (17, 2)],
    [(13, 5), (18, 2)], [(14, 5), (19, 2)], [(15, 5)], [(16, 1)], [(17, 1)], [(18, 1)],
    [(19, 1)]]

private def FneedAt4 : Array (List (ℕ × ℤ)) :=
  #[[(6, 5), (11, 5), (16, 5), (20, 1), (23, -4)], [(7, 1), (12, 1)], [(8, 1), (13, 1)],
    [(9, 1), (14, 1)], [(0, -2), (10, 1), (15, 1)], [(11, 5), (16, 5), (21, 1), (23, -3)],
    [(2, 1), (7, 1), (12, 2), (17, -1)], [(3, 1), (8, 1), (13, 2), (18, -1)],
    [(4, 1), (9, 1), (14, 2), (19, -1)], [(0, -3), (5, 1), (10, 1), (15, 2)],
    [(16, 5), (22, 1), (23, -2)], [(17, 1)], [(18, 1)], [(19, 1)], [(0, -1)],
    [(1, -1), (6, -1), (11, -1), (16, -1), (23, 1)],
    [(2, -1), (7, -1), (12, -1), (17, -1)], [(3, -1), (8, -1), (13, -1), (18, -1)],
    [(4, -1), (9, -1), (14, -1), (19, -1)], [(0, 4), (5, -1), (10, -1), (15, -1)]]

private def FsectionAt4 : Array (List (ℕ × ℤ)) :=
  #[[(14, -1)], [], [(1, -1), (11, -1), (16, -1)], [(2, -1), (12, -1), (17, -1)],
    [(3, -1), (13, -1), (18, -1)], [(4, -1), (14, -2), (19, -1)], [],
    [(1, 1), (6, -1), (11, -2), (16, -1)], [(2, 1), (7, -1), (12, -2), (17, -1)],
    [(3, 1), (8, -1), (13, -2), (18, -1)], [(4, 1), (9, -1), (14, -3), (19, -1)], [],
    [(6, 1), (11, 2), (16, 1)], [(7, 1), (12, 2), (17, 1)], [(8, 1), (13, 2), (18, 1)],
    [(9, 1), (14, 1), (19, 1)], [(15, -1)], [(11, 1)], [(12, 1)], [(13, 1)],
    [(0, 1), (15, 5)], [(5, 1), (15, 5)], [(10, 1), (15, 5)], []]

private def FVAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)],
    [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)], [(15, 1)],
    [(11, -2), (16, -1)], [(12, -2), (17, -1)], [(13, -2), (18, -1)],
    [(14, -2), (19, -1)]]

private def FViAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)],
    [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)], [(15, 1)],
    [(11, -2), (16, -1)], [(12, -2), (17, -1)], [(13, -2), (18, -1)],
    [(14, -2), (19, -1)]]

private def FrightAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)],
    [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1), (16, 2)], [(12, 1), (17, 2)],
    [(13, 1), (18, 2)], [(14, 1), (19, 2)], [(15, 1)], [(11, -2), (16, -5)],
    [(12, -2), (17, -5)], [(13, -2), (18, -5)], [(14, -2), (19, -5)]]

private def FrInvAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)],
    [(8, 1)], [(9, 1)], [(10, 1)], [(11, 5), (16, 2)], [(12, 5), (17, 2)],
    [(13, 5), (18, 2)], [(14, 5), (19, 2)], [(15, 1)], [(11, -2), (16, -1)],
    [(12, -2), (17, -1)], [(13, -2), (18, -1)], [(14, -2), (19, -1)]]

private def FGAt4 : Array (List (ℕ × ℤ)) :=
  #[[(1, -20), (6, 5), (11, 5), (16, 5), (20, 5)], [(2, -20), (7, 5), (12, 5), (17, 5)],
    [(3, -20), (8, 5), (13, 5), (18, 5)], [(4, -20), (9, 5), (14, 5), (19, 5)],
    [(0, 5), (5, -20), (10, 5), (15, 5)],
    [(1, -15), (6, -15), (11, 10), (16, 10), (21, 5)],
    [(2, -15), (7, -15), (12, 10), (17, 10)], [(3, -15), (8, -15), (13, 10), (18, 10)],
    [(4, -15), (9, -15), (14, 10), (19, 10)], [(0, 10), (5, -15), (10, -15), (15, 10)],
    [(1, -10), (6, -10), (11, -10), (16, 15), (22, 5)],
    [(2, -10), (7, -10), (12, -10), (17, 15)], [(3, -10), (8, -10), (13, -10), (18, 15)],
    [(4, -10), (9, -10), (14, -10), (19, 15)], [(0, 15), (5, -10), (10, -10), (15, -10)],
    [(1, -5), (6, -5), (11, -5), (16, -5), (23, 5)],
    [(2, -5), (7, -5), (12, -5), (17, -5)], [(3, -5), (8, -5), (13, -5), (18, -5)],
    [(4, -5), (9, -5), (14, -5), (19, -5)], [(0, 20), (5, -5), (10, -5), (15, -5)]]

private def HCAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 5), (6, 4), (11, 4), (16, 4)], [(2, 5), (7, 4), (12, 4), (17, 4)],
    [(3, 5), (8, 4), (13, 4), (18, 4)], [(4, 5), (9, 4), (14, 4), (19, 4)], [(5, 1)],
    [(6, 1)], [(7, 1)], [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)],
    [(14, 1)], [(15, 5)], [(16, 1)], [(17, 1)], [(18, 1)], [(19, 1)]]

private def HneedAt4 : Array (List (ℕ × ℤ)) :=
  #[[(6, 5), (11, 5), (16, 5), (20, 1), (35, -4)],
    [(2, 20), (7, 25), (12, 5), (17, -15), (21, -5), (26, -4), (31, -4), (36, 14)],
    [(3, 20), (8, 25), (13, 5), (18, -15), (22, -5), (27, -4), (32, 14), (37, 2)],
    [(4, 20), (9, 25), (14, 5), (19, -15), (23, -5), (28, 14), (33, 2), (38, -4)],
    [(0, -35), (5, 20), (10, 25), (15, 5), (24, 13), (29, 2), (34, -4), (39, -4)],
    [(11, 5), (16, 5), (25, 1), (35, -3)],
    [(2, -15), (7, -15), (12, 10), (17, 10), (21, 6), (26, -1), (36, -6)],
    [(3, -15), (8, -15), (13, 10), (18, 10), (27, -1), (32, -6)],
    [(4, -15), (9, -15), (14, 10), (19, 10), (28, -7), (38, 6)],
    [(0, 10), (5, -15), (10, -15), (15, 10), (24, -6), (29, -1), (34, 6)],
    [(16, 5), (30, 1), (35, -2)],
    [(2, -10), (7, -10), (12, -10), (17, 15), (26, 6), (31, -1), (36, -6)],
    [(3, -10), (8, -10), (13, -10), (18, 15), (22, 6), (32, -7)],
    [(4, -10), (9, -10), (14, -10), (19, 15), (28, -6), (33, -1)],
    [(0, 15), (5, -10), (10, -10), (15, -10), (24, -6), (34, -1), (39, 6)],
    [(1, -1), (6, -1), (11, -1), (16, -1), (35, 1)],
    [(2, -5), (7, -5), (12, -5), (17, -5), (31, 6), (36, -7)],
    [(3, -5), (8, -5), (13, -5), (18, -5), (27, 6), (32, -6), (37, -1)],
    [(4, -5), (9, -5), (14, -5), (19, -5), (23, 6), (28, -6), (38, -1)],
    [(0, 20), (5, -5), (10, -5), (15, -5), (24, -6), (39, -1)]]

private def HsectionAt4 : Array (List (ℕ × ℤ)) :=
  #[[(4, -166653342906), (9, -137097231674), (14, -279739386125), (19, -127426704306)],
    [(0, 37), (10, -14), (15, -1)],
    [(1, 55880508313), (6, 58948054238), (11, 46876231778), (16, 44130246018)],
    [(2, 183428691890), (7, 369968194303), (12, 228568657257), (17, 137533045242)],
    [(3, -33747099), (8, -28425591), (13, -32029189), (18, -26639344)],
    [(4, 103036179801), (9, 84762626219), (14, 172953492465), (19, 78783663066)],
    [(0, 71), (10, -27)],
    [(1, 30089395463), (6, 31741144978), (11, 25240956433), (16, 23762354073)],
    [(2, -4003606082806), (7, -8075110267152), (12, -4988853472719),
      (17, -3001864816484)],
    [(3, 49690114), (8, 41854586), (13, 47160619), (18, 39224469)],
    [(4, 325510630275), (9, 267781044850), (14, 546392543365), (19, 248892378090)], [],
    [(1, 30089583503), (6, 31741343338), (11, 25241114173), (16, 23762502573)],
    [(2, -1581421509040), (7, -3189662719113), (12, -1970593515952),
      (17, -1185734432867)],
    [(3, -956123), (8, -805354), (13, -907452), (18, -754746)],
    [(4, -729251809125), (9, -599918384359), (14, -1224100578234), (19, -557601503970)],
    [(0, 72), (10, -27)],
    [(1, 34387995951), (6, 36275716018), (11, 28846904175), (16, 27157067235)],
    [(2, -1683840686438), (7, -3396238024943), (12, -2098217027924),
      (17, -1262527333768)],
    [], [(0, 6), (10, -2)], [(1, -361304), (6, -381134), (11, -303085), (16, -285331)],
    [(2, 4003), (7, 8084), (12, 4991), (17, 3001)],
    [(3, 19397612), (8, 16338844), (13, 18410169), (18, 15312121)],
    [(4, -304923643811), (9, -250845177837), (14, -511835835078), (19, -233151128674)],
    [(0, 180), (5, 1), (10, -69)], [(1, 452), (6, 475), (11, 379), (16, 357)],
    [(2, 96), (7, 192), (12, 120), (17, 72)], [(3, 19), (8, 16), (13, 18), (18, 15)],
    [(4, 463038449688), (9, 380918189240), (14, 777242684788), (19, 354049085256)], [],
    [(1, -437), (6, -460), (11, -368), (16, -345)],
    [(2, 4108339818144), (7, 8286353941997), (12, 5119361132175), (17, 3080393150368)],
    [(3, -149869034), (8, -126236506), (13, -142239889), (18, -118303880)],
    [(4, 2336791709712), (9, 1922359724764), (14, 3922469642560), (19, 1786760835552)],
    [(0, 180), (10, -68)],
    [(1, -107462488396), (6, -113361613660), (11, -90146576429), (16, -84865835938)],
    [(2, 10777159023682), (7, 21737090433695), (12, 13429310004360), (17, 8080608787608)],
    [(3, 41451098), (8, 34914763), (13, 39341016), (18, 32720740)],
    [(4, -9), (9, -8), (14, -12), (19, -7)]]

private def HVAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(1, 1), (6, 1)],
    [(2, 1), (7, 1)], [(3, 1), (8, 1)], [(4, 1), (9, 1)], [(10, 1)],
    [(1, 1), (6, 1), (11, 1)], [(2, 1), (7, 1), (12, 1)], [(3, 1), (8, 1), (13, 1)],
    [(4, 1), (9, 1), (14, 1)], [(15, 1)], [(1, -1), (6, -1), (11, -1), (16, -1)],
    [(2, -1), (7, -1), (12, -1), (17, -1)], [(3, -1), (8, -1), (13, -1), (18, -1)],
    [(4, -1), (9, -1), (14, -1), (19, -1)]]

private def HViAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(1, -1), (6, 1)],
    [(2, -1), (7, 1)], [(3, -1), (8, 1)], [(4, -1), (9, 1)], [(10, 1)],
    [(6, -1), (11, 1)], [(7, -1), (12, 1)], [(8, -1), (13, 1)], [(9, -1), (14, 1)],
    [(15, 1)], [(11, -1), (16, -1)], [(12, -1), (17, -1)], [(13, -1), (18, -1)],
    [(14, -1), (19, -1)]]

private def HrightAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1), (16, 4)], [(2, 1), (17, 4)], [(3, 1), (18, 4)], [(4, 1), (19, 4)],
    [(5, 1)], [(1, -1), (6, 1)], [(2, -1), (7, 1)], [(3, -1), (8, 1)], [(4, -1), (9, 1)],
    [(10, 1)], [(6, -1), (11, 1)], [(7, -1), (12, 1)], [(8, -1), (13, 1)],
    [(9, -1), (14, 1)], [(15, 1)], [(11, -1), (16, -5)], [(12, -1), (17, -5)],
    [(13, -1), (18, -5)], [(14, -1), (19, -5)]]

private def HrInvAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 5), (6, 4), (11, 4), (16, 4)], [(2, 5), (7, 4), (12, 4), (17, 4)],
    [(3, 5), (8, 4), (13, 4), (18, 4)], [(4, 5), (9, 4), (14, 4), (19, 4)], [(5, 1)],
    [(1, 5), (6, 5), (11, 4), (16, 4)], [(2, 5), (7, 5), (12, 4), (17, 4)],
    [(3, 5), (8, 5), (13, 4), (18, 4)], [(4, 5), (9, 5), (14, 4), (19, 4)], [(10, 1)],
    [(1, 5), (6, 5), (11, 5), (16, 4)], [(2, 5), (7, 5), (12, 5), (17, 4)],
    [(3, 5), (8, 5), (13, 5), (18, 4)], [(4, 5), (9, 5), (14, 5), (19, 4)], [(15, 1)],
    [(1, -1), (6, -1), (11, -1), (16, -1)], [(2, -1), (7, -1), (12, -1), (17, -1)],
    [(3, -1), (8, -1), (13, -1), (18, -1)], [(4, -1), (9, -1), (14, -1), (19, -1)]]

private def HGAt4 : Array (List (ℕ × ℤ)) :=
  #[[(1, -20), (6, 5), (11, 5), (16, 5), (20, 5)],
    [(2, -20), (7, 5), (12, 5), (17, 5), (21, -1), (36, -6)],
    [(3, -20), (8, 5), (13, 5), (18, 5), (22, -1), (32, -6), (37, 6)],
    [(4, -20), (9, 5), (14, 5), (19, 5), (23, -1), (28, -6), (33, 6)],
    [(0, 5), (5, -20), (10, 5), (15, 5), (24, -7), (29, 6)],
    [(1, -15), (6, -15), (11, 10), (16, 10), (25, 5)],
    [(2, -15), (7, -15), (12, 10), (17, 10), (21, 6), (26, -1), (36, -6)],
    [(3, -15), (8, -15), (13, 10), (18, 10), (27, -1), (32, -6)],
    [(4, -15), (9, -15), (14, 10), (19, 10), (28, -7), (38, 6)],
    [(0, 10), (5, -15), (10, -15), (15, 10), (24, -6), (29, -1), (34, 6)],
    [(1, -10), (6, -10), (11, -10), (16, 15), (30, 5)],
    [(2, -10), (7, -10), (12, -10), (17, 15), (26, 6), (31, -1), (36, -6)],
    [(3, -10), (8, -10), (13, -10), (18, 15), (22, 6), (32, -7)],
    [(4, -10), (9, -10), (14, -10), (19, 15), (28, -6), (33, -1)],
    [(0, 15), (5, -10), (10, -10), (15, -10), (24, -6), (34, -1), (39, 6)],
    [(1, -5), (6, -5), (11, -5), (16, -5), (35, 5)],
    [(2, -5), (7, -5), (12, -5), (17, -5), (31, 6), (36, -7)],
    [(3, -5), (8, -5), (13, -5), (18, -5), (27, 6), (32, -6), (37, -1)],
    [(4, -5), (9, -5), (14, -5), (19, -5), (23, 6), (28, -6), (38, -1)],
    [(0, 20), (5, -5), (10, -5), (15, -5), (24, -6), (39, -1)]]

private def RCAt4 : Array (List (ℕ × ℤ)) :=
  #[]

private def RneedAt4 : Array (List (ℕ × ℤ)) :=
  #[]

private def RsectionAt4 : Array (List (ℕ × ℤ)) :=
  #[]

private def RVAt4 : Array (List (ℕ × ℤ)) :=
  #[]

private def RViAt4 : Array (List (ℕ × ℤ)) :=
  #[]

private def RrightAt4 : Array (List (ℕ × ℤ)) :=
  #[]

private def RrInvAt4 : Array (List (ℕ × ℤ)) :=
  #[]

private def RGAt4 : Array (List (ℕ × ℤ)) :=
  #[]

private def assets4 : Array (Array (List (ℕ × ℤ))) :=
  #[DAt4, annAt4, lowDAt4, TAt4, sigAt4, normAt4, P0At4, lowInvAt4, fixBAt4, fixUAt4,
    fixPAt4, fixQAt4, fixIAt4, normBAt4, normUAt4, normPAt4, normQAt4, normIAt4, oldBAt4,
    oldUAt4, oldPAt4, oldQAt4, oldIAt4, lowToAt4, lowFromAt4, FCAt4, FneedAt4,
    FsectionAt4, FVAt4, FViAt4, FrightAt4, FrInvAt4, FGAt4, HCAt4, HneedAt4, HsectionAt4,
    HVAt4, HViAt4, HrightAt4, HrInvAt4, HGAt4, RCAt4, RneedAt4, RsectionAt4, RVAt4,
    RViAt4, RrightAt4, RrInvAt4, RGAt4]

private def DAt5 : Array (List (ℕ × ℤ)) :=
  #[[(1, -42), (8, 7), (15, 7), (22, 7), (29, 7), (36, 7)],
    [(2, -42), (9, 7), (16, 7), (23, 7), (30, 7), (37, 7)],
    [(3, -42), (10, 7), (17, 7), (24, 7), (31, 7), (38, 7)],
    [(4, -42), (11, 7), (18, 7), (25, 7), (32, 7), (39, 7)],
    [(5, -42), (12, 7), (19, 7), (26, 7), (33, 7), (40, 7)],
    [(6, -42), (13, 7), (20, 7), (27, 7), (34, 7), (41, 7)],
    [(0, 7), (7, -42), (14, 7), (21, 7), (28, 7), (35, 7)],
    [(1, -35), (8, -35), (15, 14), (22, 14), (29, 14), (36, 14)],
    [(2, -35), (9, -35), (16, 14), (23, 14), (30, 14), (37, 14)],
    [(3, -35), (10, -35), (17, 14), (24, 14), (31, 14), (38, 14)],
    [(4, -35), (11, -35), (18, 14), (25, 14), (32, 14), (39, 14)],
    [(5, -35), (12, -35), (19, 14), (26, 14), (33, 14), (40, 14)],
    [(6, -35), (13, -35), (20, 14), (27, 14), (34, 14), (41, 14)],
    [(0, 14), (7, -35), (14, -35), (21, 14), (28, 14), (35, 14)],
    [(1, -28), (8, -28), (15, -28), (22, 21), (29, 21), (36, 21)],
    [(2, -28), (9, -28), (16, -28), (23, 21), (30, 21), (37, 21)],
    [(3, -28), (10, -28), (17, -28), (24, 21), (31, 21), (38, 21)],
    [(4, -28), (11, -28), (18, -28), (25, 21), (32, 21), (39, 21)],
    [(5, -28), (12, -28), (19, -28), (26, 21), (33, 21), (40, 21)],
    [(6, -28), (13, -28), (20, -28), (27, 21), (34, 21), (41, 21)],
    [(0, 21), (7, -28), (14, -28), (21, -28), (28, 21), (35, 21)],
    [(1, -21), (8, -21), (15, -21), (22, -21), (29, 28), (36, 28)],
    [(2, -21), (9, -21), (16, -21), (23, -21), (30, 28), (37, 28)],
    [(3, -21), (10, -21), (17, -21), (24, -21), (31, 28), (38, 28)],
    [(4, -21), (11, -21), (18, -21), (25, -21), (32, 28), (39, 28)],
    [(5, -21), (12, -21), (19, -21), (26, -21), (33, 28), (40, 28)],
    [(6, -21), (13, -21), (20, -21), (27, -21), (34, 28), (41, 28)],
    [(0, 28), (7, -21), (14, -21), (21, -21), (28, -21), (35, 28)],
    [(1, -14), (8, -14), (15, -14), (22, -14), (29, -14), (36, 35)],
    [(2, -14), (9, -14), (16, -14), (23, -14), (30, -14), (37, 35)],
    [(3, -14), (10, -14), (17, -14), (24, -14), (31, -14), (38, 35)],
    [(4, -14), (11, -14), (18, -14), (25, -14), (32, -14), (39, 35)],
    [(5, -14), (12, -14), (19, -14), (26, -14), (33, -14), (40, 35)],
    [(6, -14), (13, -14), (20, -14), (27, -14), (34, -14), (41, 35)],
    [(0, 35), (7, -14), (14, -14), (21, -14), (28, -14), (35, -14)],
    [(1, -7), (8, -7), (15, -7), (22, -7), (29, -7), (36, -7)],
    [(2, -7), (9, -7), (16, -7), (23, -7), (30, -7), (37, -7)],
    [(3, -7), (10, -7), (17, -7), (24, -7), (31, -7), (38, -7)],
    [(4, -7), (11, -7), (18, -7), (25, -7), (32, -7), (39, -7)],
    [(5, -7), (12, -7), (19, -7), (26, -7), (33, -7), (40, -7)],
    [(6, -7), (13, -7), (20, -7), (27, -7), (34, -7), (41, -7)],
    [(0, 42), (7, -7), (14, -7), (21, -7), (28, -7), (35, -7)]]

private def annAt5 : Array (List (ℕ × ℤ)) :=
  #[[(34, -1), (41, 2)], [(0, -1), (35, -1)], [(1, -1), (36, -1)], [(2, -1), (37, -1)],
    [(3, -1), (38, -1)], [(4, -1), (39, -1)], [(5, -1), (40, -1)],
    [(6, -1), (34, -1), (41, 1)], [(0, 1), (7, -1), (35, -1)],
    [(1, 1), (8, -1), (36, -1)], [(2, 1), (9, -1), (37, -1)],
    [(3, 1), (10, -1), (38, -1)], [(4, 1), (11, -1), (39, -1)],
    [(5, 1), (12, -1), (40, -1)], [(6, 1), (13, -1), (34, -1), (41, 1)],
    [(7, 1), (14, -1), (35, -1)], [(8, 1), (15, -1), (36, -1)],
    [(9, 1), (16, -1), (37, -1)], [(10, 1), (17, -1), (38, -1)],
    [(11, 1), (18, -1), (39, -1)], [(12, 1), (19, -1), (40, -1)],
    [(13, 1), (20, -1), (34, -1), (41, 1)], [(14, 1), (21, -1), (35, -1)],
    [(15, 1), (22, -1), (36, -1)], [(16, 1), (23, -1), (37, -1)],
    [(17, 1), (24, -1), (38, -1)], [(18, 1), (25, -1), (39, -1)],
    [(19, 1), (26, -1), (40, -1)], [(20, 1), (27, -1), (34, -1), (41, 1)],
    [(21, 1), (28, -1), (35, -1)], [(22, 1), (29, -1), (36, -1)],
    [(23, 1), (30, -1), (37, -1)], [(24, 1), (31, -1), (38, -1)],
    [(25, 1), (32, -1), (39, -1)], [(26, 1), (33, -1), (40, -1)],
    [(27, 1), (34, -2), (41, 1)], [(28, 1), (35, -2)], [(29, 1), (36, -2)],
    [(30, 1), (37, -2)], [(31, 1), (38, -2)], [(32, 1), (39, -2)], [(33, 1), (40, -2)]]

private def lowDAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1), (1, -6), (2, 1), (3, 1), (4, 1), (5, 1)],
    [(0, 2), (1, -5), (2, -5), (3, 2), (4, 2), (5, 2)],
    [(0, 3), (1, -4), (2, -4), (3, -4), (4, 3), (5, 3)],
    [(0, 4), (1, -3), (2, -3), (3, -3), (4, -3), (5, 4)],
    [(0, 5), (1, -2), (2, -2), (3, -2), (4, -2), (5, -2)],
    [(0, 6), (1, -1), (2, -1), (3, -1), (4, -1), (5, -1)]]

private def TAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 7)], [(1, -1), (36, -8)], [(2, -1), (30, -8), (37, 8)],
    [(3, -1), (24, -8), (31, 8)], [(4, -1), (18, -8), (25, 8)],
    [(5, -1), (12, -8), (19, 8)], [(6, -9), (13, 8)], [(7, 7)],
    [(1, 8), (8, -1), (36, -8)], [(9, -1), (30, -8)], [(10, -1), (24, -8), (38, 8)],
    [(11, -1), (18, -8), (32, 8)], [(12, -9), (26, 8)], [(6, -8), (13, -1), (20, 8)],
    [(14, 7)], [(8, 8), (15, -1), (36, -8)], [(2, 8), (16, -1), (30, -8)],
    [(17, -1), (24, -8)], [(18, -9), (39, 8)], [(12, -8), (19, -1), (33, 8)],
    [(6, -8), (20, -1), (27, 8)], [(21, 7)], [(15, 8), (22, -1), (36, -8)],
    [(9, 8), (23, -1), (30, -8)], [(3, 8), (24, -9)], [(18, -8), (25, -1)],
    [(12, -8), (26, -1), (40, 8)], [(6, -8), (27, -1), (34, 8)], [(28, 7)],
    [(22, 8), (29, -1), (36, -8)], [(16, 8), (30, -9)], [(10, 8), (24, -8), (31, -1)],
    [(4, 8), (18, -8), (32, -1)], [(12, -8), (33, -1)], [(6, -8), (34, -1), (41, 8)],
    [(35, 7)], [(29, 8), (36, -9)], [(23, 8), (30, -8), (37, -1)],
    [(17, 8), (24, -8), (38, -1)], [(11, 8), (18, -8), (39, -1)],
    [(5, 8), (12, -8), (40, -1)], [(6, -8), (41, -1)]]

private def sigAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 8)], [(36, -8)], [(30, -8), (37, 8)], [(24, -8), (31, 8)], [(18, -8), (25, 8)],
    [(12, -8), (19, 8)], [(6, -8), (13, 8)], [(7, 8)], [(1, 8), (36, -8)], [(30, -8)],
    [(24, -8), (38, 8)], [(18, -8), (32, 8)], [(12, -8), (26, 8)], [(6, -8), (20, 8)],
    [(14, 8)], [(8, 8), (36, -8)], [(2, 8), (30, -8)], [(24, -8)], [(18, -8), (39, 8)],
    [(12, -8), (33, 8)], [(6, -8), (27, 8)], [(21, 8)], [(15, 8), (36, -8)],
    [(9, 8), (30, -8)], [(3, 8), (24, -8)], [(18, -8)], [(12, -8), (40, 8)],
    [(6, -8), (34, 8)], [(28, 8)], [(22, 8), (36, -8)], [(16, 8), (30, -8)],
    [(10, 8), (24, -8)], [(4, 8), (18, -8)], [(12, -8)], [(6, -8), (41, 8)], [(35, 8)],
    [(29, 8), (36, -8)], [(23, 8), (30, -8)], [(17, 8), (24, -8)], [(11, 8), (18, -8)],
    [(5, 8), (12, -8)], [(6, -8)]]

private def normAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 299593)],
    [(1, -262143), (8, 229376), (15, 28672), (22, 3584), (29, 448), (36, 56)],
    [(2, -511), (9, -261632), (16, 262080), (23, -32704), (30, 32760), (37, -4088)],
    [(3, -63), (10, -4032), (17, -258048), (24, 262136), (31, -504), (38, -32256)],
    [(4, -32767), (11, 32256), (18, 504), (25, -262136), (32, 258048), (39, 4032)],
    [(5, -4095), (12, 4088), (19, -32760), (26, 32704), (33, -262080), (40, 261632)],
    [(6, -7), (13, -56), (20, -448), (27, -3584), (34, -28672), (41, -229376)],
    [(7, 299593)],
    [(1, -262136), (8, -32767), (15, 258048), (22, 32256), (29, 4032), (36, 504)],
    [(2, 3584), (9, -262143), (16, 448), (23, 229376), (30, 56), (37, 28672)],
    [(3, 32704), (10, -4095), (17, -262080), (24, 4088), (31, 261632), (38, -32760)],
    [(4, -32704), (11, -511), (18, 32760), (25, -261632), (32, -4088), (39, 262080)],
    [(5, -3584), (12, -7), (19, -28672), (26, -56), (33, -229376), (40, -448)],
    [(6, 262136), (13, -63), (20, -504), (27, -4032), (34, -32256), (41, -258048)],
    [(14, 299593)],
    [(1, -262080), (8, -32760), (15, -4095), (22, 261632), (29, 32704), (36, 4088)],
    [(2, -504), (9, -258048), (16, -63), (23, -32256), (30, 262136), (37, -4032)],
    [(3, 448), (10, 28672), (17, -262143), (24, 56), (31, 3584), (38, 229376)],
    [(4, -28672), (11, -448), (18, -7), (25, -229376), (32, -3584), (39, -56)],
    [(5, 258048), (12, 504), (19, -32767), (26, 4032), (33, -262136), (40, 32256)],
    [(6, 32760), (13, 262080), (20, -511), (27, -4088), (34, -32704), (41, -261632)],
    [(21, 299593)],
    [(1, -261632), (8, -32704), (15, -4088), (22, -511), (29, 262080), (36, 32760)],
    [(2, 32256), (9, -262136), (16, 4032), (23, -32767), (30, 504), (37, 258048)],
    [(3, -56), (10, -3584), (17, -229376), (24, -7), (31, -448), (38, -28672)],
    [(4, 229376), (11, 3584), (18, 56), (25, -262143), (32, 28672), (39, 448)],
    [(5, -4032), (12, 262136), (19, -32256), (26, -63), (33, -258048), (40, -504)],
    [(6, 4088), (13, 32704), (20, 261632), (27, -4095), (34, -32760), (41, -262080)],
    [(28, 299593)],
    [(1, -258048), (8, -32256), (15, -4032), (22, -504), (29, -63), (36, 262136)],
    [(2, -448), (9, -229376), (16, -56), (23, -28672), (30, -7), (37, -3584)],
    [(3, 262080), (10, -4088), (17, -261632), (24, 32760), (31, -511), (38, -32704)],
    [(4, -32760), (11, 261632), (18, 4088), (25, -262080), (32, -4095), (39, 32704)],
    [(5, 28672), (12, 56), (19, 229376), (26, 448), (33, -262143), (40, 3584)],
    [(6, 504), (13, 4032), (20, 32256), (27, 258048), (34, -32767), (41, -262136)],
    [(35, 299593)],
    [(1, -229376), (8, -28672), (15, -3584), (22, -448), (29, -56), (36, -7)],
    [(2, 261632), (9, -262080), (16, 32704), (23, -32760), (30, 4088), (37, -4095)],
    [(3, 4032), (10, 258048), (17, -262136), (24, 504), (31, 32256), (38, -32767)],
    [(4, -32256), (11, -504), (18, 262136), (25, -258048), (32, -4032), (39, -63)],
    [(5, -4088), (12, 32760), (19, -32704), (26, 262080), (33, -261632), (40, -511)],
    [(6, 56), (13, 448), (20, 3584), (27, 28672), (34, 229376), (41, -262143)]]

private def P0At5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 7)], [], [], [], [], [], [], [(1, 7)], [], [], [], [], [], [], [(2, 7)], [], [],
    [], [], [], [], [(3, 7)], [], [], [], [], [], [], [(4, 7)], [], [], [], [], [], [],
    [(5, 7)], [], [], [], [], [], []]

private def lowInvAt5 : Array (List (ℕ × ℤ)) :=
  #[[(4, -1), (5, 2)], [(0, -1), (4, -1), (5, 1)], [(0, 1), (1, -1), (4, -1), (5, 1)],
    [(1, 1), (2, -1), (4, -1), (5, 1)], [(2, 1), (3, -1), (4, -1), (5, 1)],
    [(3, 1), (4, -2), (5, 1)]]

private def fixBAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 7), (35, 6)], [(1, 49), (29, 7), (36, 28)], [(2, 49), (30, 7), (37, 28)],
    [(3, 49), (31, 7), (38, 28)], [(4, 49), (32, 7), (39, 28)],
    [(5, 49), (33, 7), (40, 28)], [(6, 49), (34, 7), (41, 28)], [(7, 7), (35, 5)],
    [(8, 49), (29, 21), (36, 42)], [(9, 49), (30, 21), (37, 42)],
    [(10, 49), (31, 21), (38, 42)], [(11, 49), (32, 21), (39, 42)],
    [(12, 49), (33, 21), (40, 42)], [(13, 49), (34, 21), (41, 42)], [(14, 7), (35, 4)],
    [(15, 49), (29, 42), (36, 42)], [(16, 49), (30, 42), (37, 42)],
    [(17, 49), (31, 42), (38, 42)], [(18, 49), (32, 42), (39, 42)],
    [(19, 49), (33, 42), (40, 42)], [(20, 49), (34, 42), (41, 42)], [(21, 7), (35, 3)],
    [(22, 49), (29, 21), (36, 28)], [(23, 49), (30, 21), (37, 28)],
    [(24, 49), (31, 21), (38, 28)], [(25, 49), (32, 21), (39, 28)],
    [(26, 49), (33, 21), (40, 28)], [(27, 49), (34, 21), (41, 28)], [(28, 7), (35, 2)],
    [(29, 7)], [(30, 7)], [(31, 7)], [(32, 7)], [(33, 7)], [(34, 7)], [(35, 1)],
    [(36, 7)], [(37, 7)], [(38, 7)], [(39, 7)], [(40, 7)], [(41, 7)]]

private def fixUAt5 : Array (List (ℕ × ℤ)) :=
  #[[(6, -8), (34, -1), (41, -6)], [(0, -1), (35, -1)], [(1, 1), (29, -1), (36, 3)],
    [(2, 1), (23, -8), (30, -1), (37, -5)],
    [(3, 1), (17, -8), (24, 16), (31, -1), (38, 3)],
    [(4, 1), (11, -8), (18, 16), (25, -8), (32, 7), (39, 3)],
    [(5, -7), (12, 16), (19, -8), (33, -1), (40, 3)],
    [(6, 9), (13, -8), (34, -2), (41, -3)], [(0, 1), (7, -1)],
    [(1, -9), (8, 1), (29, -2), (36, -3)],
    [(2, -1), (9, 1), (23, -8), (30, -2), (37, -3)],
    [(3, -1), (10, 1), (17, -8), (24, 8), (31, -2), (38, -3)],
    [(4, -1), (11, -7), (18, 8), (25, 8), (32, 6), (39, 5)],
    [(5, -9), (12, 9), (19, 8), (26, -8), (33, 6), (40, 5)],
    [(6, -1), (13, 9), (20, -8), (34, -3), (41, -1)], [(7, 1), (14, -1)],
    [(1, 8), (8, -9), (15, 1), (29, -3), (36, -1)],
    [(2, -8), (9, -1), (16, 1), (23, -8), (30, -3), (37, -9)],
    [(10, -1), (17, -7), (24, 8), (31, -3), (38, -1)],
    [(11, -9), (18, 9), (32, 5), (39, -1)],
    [(5, -8), (12, 7), (19, 1), (26, 8), (33, 5), (40, 7)],
    [(13, -1), (20, 9), (27, -8), (34, 4), (41, 1)], [(14, 1), (21, -1)],
    [(8, 8), (15, -9), (22, 1), (29, -5), (36, 1)],
    [(2, 8), (9, -8), (16, -1), (23, -7), (30, -5), (37, -7)],
    [(3, -8), (17, -9), (24, 9), (31, -5), (38, -7)],
    [(11, -8), (18, 7), (25, 1), (32, 3), (39, 1)],
    [(5, -8), (12, 8), (19, -1), (26, 1), (33, 3), (40, 1)],
    [(20, -1), (27, 9), (34, 2), (41, 3)], [(21, 1), (28, -1)],
    [(15, 8), (22, -9), (29, 2), (36, 3)],
    [(9, 8), (16, -8), (23, -9), (30, -6), (37, -5)],
    [(3, 8), (10, -8), (17, -8), (24, 7), (31, -6), (38, -5)],
    [(4, -8), (11, -8), (18, 8), (25, -1), (32, 2), (39, -5)],
    [(5, -8), (12, 8), (26, -1), (33, 2), (40, 3)], [(27, -1), (34, 1), (41, -3)],
    [(28, 1)], [(22, 8), (29, 1), (36, 6)], [(16, 8), (23, -16), (30, 1), (37, -2)],
    [(10, 8), (17, -16), (24, 8), (31, -7), (38, -2)],
    [(4, 8), (11, -16), (18, 8), (32, 1), (39, -2)],
    [(5, -16), (12, 8), (33, 1), (40, -2)]]

private def fixPAt5 : Array (List (ℕ × ℤ)) :=
  #[[(35, -1)], [(1, -3), (8, -1), (22, 1), (29, 1), (36, -3)],
    [(9, 1), (16, -1), (23, 3), (30, -3), (37, 1)],
    [(3, 4), (10, -1), (17, 1), (24, 2), (31, -3)],
    [(4, -1), (11, 1), (18, 3), (25, -4), (39, -2)],
    [(5, 3), (12, -3), (19, 1), (26, -1), (40, 1)],
    [(6, -1), (13, -1), (27, 1), (34, 2), (41, 4)], [(35, -1)],
    [(1, 1), (8, 3), (15, -3), (29, -1)],
    [(2, 1), (9, 1), (16, -1), (23, -3), (30, 2), (37, 4)],
    [(3, 1), (10, -1), (17, -1), (24, 5), (31, -4), (38, -1)],
    [(4, 1), (11, 2), (25, -3), (32, 1), (39, -3)],
    [(5, -1), (12, -4), (19, 5), (33, 3), (40, -4)],
    [(6, -2), (13, -1), (27, 3), (34, -3), (41, -2)], [],
    [(8, 2), (15, -3), (22, 1), (29, -2), (36, 5)],
    [(2, 1), (9, 1), (23, -3), (30, 1), (37, 4)],
    [(3, -2), (10, 1), (17, -2), (24, 1), (31, 4)], [(11, -1), (18, 1), (25, 3)],
    [(5, -2), (12, 2), (19, 4), (26, -1), (33, 2), (40, -5)],
    [(6, -2), (20, 3), (27, -3), (41, 3)], [],
    [(1, 2), (8, -5), (15, 5), (22, -2), (29, -2), (36, 1)],
    [(2, 1), (23, -5), (30, 4), (37, 3)],
    [(3, 1), (10, -1), (17, -2), (24, 6), (31, -4), (38, -1)],
    [(4, 1), (11, 1), (18, 1), (25, -3), (32, 1), (39, -3)],
    [(5, 3), (12, -4), (19, 2), (26, -2), (33, 1)],
    [(6, 5), (13, -2), (20, -1), (34, 1), (41, 4)], [],
    [(1, -1), (8, -3), (15, 3), (29, -3), (36, 3)],
    [(2, -2), (9, 1), (16, -3), (30, 3), (37, -1)],
    [(3, -2), (10, -2), (17, -3), (24, 3), (31, 2), (38, 2)],
    [(11, 5), (18, -4), (25, -4), (32, 2)],
    [(5, 4), (12, -8), (19, 3), (26, -1), (33, 2), (40, -3)],
    [(6, 2), (20, -3), (27, 3), (34, 1)], [(35, 1)],
    [(1, 3), (8, 1), (22, -1), (29, -2), (36, 4)],
    [(9, -2), (16, 3), (23, 2), (30, -2), (37, -4)],
    [(3, -3), (10, 1), (17, 5), (24, -8), (31, 3), (38, -2)],
    [(4, 1), (11, -3), (18, -1), (25, 4), (32, -1), (39, 2)],
    [(12, 4), (19, -5), (26, -1), (33, -2), (40, 3)],
    [(6, -5), (13, 2), (20, 1), (34, -1), (41, -3)]]

private def fixQAt5 : Array (List (ℕ × ℤ)) :=
  #[[(1, -1)], [(2, 11), (9, -17), (16, -2), (23, 6), (30, 7), (37, 1)],
    [(3, 5), (10, -4), (17, 5), (24, 4), (31, -1), (38, 5)],
    [(4, -17), (11, 2), (18, 1), (25, 18), (32, -4), (39, 2)],
    [(5, -19), (12, 3), (19, 4), (26, 15), (33, -5), (40, 4)],
    [(6, 5), (13, -1), (20, 4), (27, 5), (34, -4), (41, 5)],
    [(0, 1), (7, 8), (14, 14), (21, 13), (28, 5), (35, -10)], [(1, -1), (8, -1)],
    [(2, 6), (9, 7), (16, 1), (23, -18), (30, -2)],
    [(3, 5), (10, -18), (17, 6), (24, -3), (31, -6), (38, -1)],
    [(4, -22), (11, 3), (18, 9), (32, -3), (39, 4)],
    [(5, -11), (12, 6), (19, -1), (26, 15), (33, 4)],
    [(6, 27), (13, -6), (20, -3), (27, -22), (34, 2)],
    [(0, -14), (7, -1), (14, 5), (21, 3), (28, -13), (35, 6)],
    [(22, 1), (29, 1), (36, 1)], [(2, -16), (16, 2), (23, -10), (30, 7), (37, 3)],
    [(3, 6), (10, -17), (17, 8), (24, -1), (31, -4), (38, -5)],
    [(4, 10), (11, -16), (18, -15), (25, -2), (32, 7), (39, 1)],
    [(5, 6), (12, -10), (19, -11), (26, -11), (33, 8), (40, 6)],
    [(6, 8), (13, -18), (20, -8), (27, -21), (34, 10), (41, 10)],
    [(0, -4), (7, 8), (14, 6), (21, -10), (28, 8), (35, 5)], [(29, 1), (36, 1)],
    [(2, 5), (9, -1), (16, -14), (23, 15), (30, -12), (37, -3)],
    [(3, 1), (10, -14), (17, 2), (24, -6), (31, -4), (38, -5)],
    [(4, -23), (11, 2), (18, 9), (25, -1), (32, -4), (39, 3)],
    [(5, -12), (12, 5), (19, -2), (26, 15), (33, 3), (40, -1)],
    [(6, 9), (13, -4), (20, 8), (27, 2), (34, -1), (41, 3)],
    [(0, 18), (7, -11), (14, 2), (21, 8), (28, 7), (35, -2)], [(36, 1)],
    [(2, -2), (9, -11), (16, -6), (23, 13), (30, -3), (37, -5)],
    [(3, -4), (10, 2), (17, -13), (31, -8), (38, 12)],
    [(4, 7), (11, -3), (18, -13), (25, -16), (32, -5), (39, 6)],
    [(5, -5), (12, 19), (19, 8), (26, 4), (40, 3)],
    [(6, 20), (20, 8), (27, -5), (34, 10), (41, -3)],
    [(0, 9), (7, -3), (14, -1), (21, 15), (28, -4), (35, -9)], [],
    [(2, -11), (9, 16), (16, 1), (23, -7), (30, -8), (37, -2)],
    [(3, -7), (10, 17), (17, -1), (24, 2), (31, 12), (38, -6)],
    [(4, 20), (11, 1), (18, 10), (25, -9), (32, 7), (39, 2)],
    [(5, 16), (12, -7), (19, -2), (26, -11), (33, 1), (40, -8)],
    [(6, -27), (13, 5), (20, 9), (27, 20), (34, 3), (41, -7)],
    [(0, -17), (7, 12), (14, -1), (21, -7), (28, -6), (35, 2)]]

private def fixIAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 7), (35, -42)], [(1, 1), (29, -1), (36, -4)], [(2, 1), (30, -1), (37, -4)],
    [(3, 1), (31, -1), (38, -4)], [(4, 1), (32, -1), (39, -4)],
    [(5, 1), (33, -1), (40, -4)], [(6, 1), (34, -1), (41, -4)], [(7, 7), (35, -35)],
    [(8, 1), (29, -3), (36, -6)], [(9, 1), (30, -3), (37, -6)],
    [(10, 1), (31, -3), (38, -6)], [(11, 1), (32, -3), (39, -6)],
    [(12, 1), (33, -3), (40, -6)], [(13, 1), (34, -3), (41, -6)], [(14, 7), (35, -28)],
    [(15, 1), (29, -6), (36, -6)], [(16, 1), (30, -6), (37, -6)],
    [(17, 1), (31, -6), (38, -6)], [(18, 1), (32, -6), (39, -6)],
    [(19, 1), (33, -6), (40, -6)], [(20, 1), (34, -6), (41, -6)], [(21, 7), (35, -21)],
    [(22, 1), (29, -3), (36, -4)], [(23, 1), (30, -3), (37, -4)],
    [(24, 1), (31, -3), (38, -4)], [(25, 1), (32, -3), (39, -4)],
    [(26, 1), (33, -3), (40, -4)], [(27, 1), (34, -3), (41, -4)], [(28, 7), (35, -14)],
    [(29, 7)], [(30, 7)], [(31, 7)], [(32, 7)], [(33, 7)], [(34, 7)], [(35, 49)],
    [(36, 7)], [(37, 7)], [(38, 7)], [(39, 7)], [(40, 7)], [(41, 7)]]

private def normBAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 7), (35, 6)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)],
    [(7, 7), (35, 5)], [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)],
    [(14, 7), (35, 4)], [(15, 1)], [(16, 1)], [(17, 1)], [(18, 1)], [(19, 1)], [(20, 1)],
    [(21, 7), (35, 3)], [(22, 1)], [(23, 1)], [(24, 1)], [(25, 1)], [(26, 1)], [(27, 1)],
    [(28, 7), (35, 2)], [(29, 1)], [(30, 1)], [(31, 1)], [(32, 1)], [(33, 1)], [(34, 1)],
    [(35, 1)], [(36, 1)], [(37, 1)], [(38, 1)], [(39, 1)], [(40, 1)], [(41, 1)]]

private def normUAt5 : Array (List (ℕ × ℤ)) :=
  #[[(6, -8), (13, -64), (20, -512), (27, -4096), (34, 10031), (41, -5350)],
    [(0, -42799), (35, -42799)],
    [(1, 10031), (8, -4096), (15, -512), (22, -64), (29, -8), (36, -1)],
    [(2, -5329), (9, 10688), (16, -6016), (23, 1336), (30, -752), (37, 167)],
    [(3, -81), (10, -5184), (17, 10616), (24, -5360), (31, -648), (38, 1327)],
    [(4, 1327), (11, -648), (18, -5360), (25, 10616), (32, -5184), (39, -81)],
    [(5, 167), (12, -752), (19, 1336), (26, -6016), (33, 10688), (40, -5329)],
    [(6, -9), (13, -72), (20, -576), (27, -4608), (34, 5935), (41, 4681)],
    [(0, 42799), (7, -42799)],
    [(1, 4681), (8, 5935), (15, -4608), (22, -576), (29, -72), (36, -9)],
    [(2, -5423), (9, 5359), (16, 4672), (23, -4680), (30, 584), (37, -585)],
    [(3, -751), (10, -5265), (17, 5432), (24, 5256), (31, -6008), (38, 679)],
    [(4, 657), (11, 679), (18, -6008), (25, 5256), (32, 5432), (39, -5265)],
    [(5, 73), (12, -585), (19, 584), (26, -4680), (33, 4672), (40, 5359)],
    [(6, -5359), (13, -73), (20, -584), (27, -4672), (34, 5423), (41, 585)],
    [(7, 42799), (14, -42799)],
    [(1, 4680), (8, 585), (15, 5423), (22, -4672), (29, -584), (36, -73)],
    [(2, -5256), (9, 5265), (16, -657), (23, 6008), (30, -5432), (37, 751)],
    [(3, 576), (10, -5935), (17, 5351), (24, 72), (31, 4608), (38, -4681)],
    [(4, 576), (11, 9), (18, -4681), (25, 4608), (32, 72), (39, 5351)],
    [(5, -5256), (12, -679), (19, 751), (26, -5432), (33, 6008), (40, -657)],
    [(6, 4672), (13, -5423), (20, -585), (27, -4680), (34, 5359), (41, 73)],
    [(14, 42799), (21, -42799)],
    [(1, 4672), (8, 584), (15, 73), (22, 5359), (29, -4680), (36, -585)],
    [(2, -6008), (9, 5432), (16, -751), (23, 679), (30, 5256), (37, -5265)],
    [(3, -72), (10, -4608), (17, 4681), (24, -9), (31, -576), (38, 5935)],
    [(4, -4608), (11, -72), (18, -5351), (25, 5935), (32, -576), (39, -9)],
    [(5, 5432), (12, -6008), (19, 657), (26, -5265), (33, 5256), (40, 679)],
    [(6, 576), (13, 4608), (20, -5935), (27, -4681), (34, 5351), (41, 9)],
    [(21, 42799), (28, -42799)],
    [(1, 4608), (8, 576), (15, 72), (22, 9), (29, 5351), (36, -4681)],
    [(2, -4672), (9, 4680), (16, -584), (23, 585), (30, -73), (37, 5423)],
    [(3, -5432), (10, -5256), (17, 6008), (24, -679), (31, -657), (38, 751)],
    [(4, 6008), (11, -5256), (18, -5432), (25, 5265), (32, 751), (39, -657)],
    [(5, -584), (12, 4680), (19, -4672), (26, -5359), (33, 5423), (40, -73)],
    [(6, 64), (13, 512), (20, 4096), (27, -10031), (34, 5350), (41, 1)], [(28, 42799)],
    [(1, 4096), (8, 512), (15, 64), (22, 8), (29, 1), (36, 5350)],
    [(2, -10688), (9, 6016), (16, -1336), (23, 752), (30, -167), (37, 94)],
    [(3, 5184), (10, -10616), (17, 5360), (24, 648), (31, -1327), (38, 670)],
    [(4, 648), (11, 5360), (18, -10616), (25, 5184), (32, 81), (39, 670)],
    [(5, 752), (12, -1336), (19, 6016), (26, -10688), (33, 5329), (40, 94)]]

private def normPAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, -6114), (35, -6115)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)],
    [(7, -6114), (35, -12229)], [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)],
    [(13, 1)], [(14, -6114), (35, -18343)], [(15, 1)], [(16, 1)], [(17, 1)], [(18, 1)],
    [(19, 1)], [(20, 1)], [(21, -6114), (35, 18342)], [(22, 1)], [(23, 1)], [(24, 1)],
    [(25, 1)], [(26, 1)], [(27, 1)], [(28, -6114), (35, 12228)], [(29, 1)], [(30, 1)],
    [(31, 1)], [(32, 1)], [(33, 1)], [(34, 1)], [(35, 1)], [(36, 1)], [(37, 1)],
    [(38, 1)], [(39, 1)], [(40, 1)], [(41, 1)]]

private def normQAt5 : Array (List (ℕ × ℤ)) :=
  #[[(1, -1)], [], [], [], [], [], [], [(1, -1), (8, -1)], [], [], [], [], [], [],
    [(1, -1), (8, -1), (15, -1)], [], [], [], [], [], [], [(29, 1), (36, 1)], [], [], [],
    [], [], [], [(36, 1)], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def normIAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 7), (35, -42)], [(1, 49)], [(2, 49)], [(3, 49)], [(4, 49)], [(5, 49)], [(6, 49)],
    [(7, 7), (35, -35)], [(8, 49)], [(9, 49)], [(10, 49)], [(11, 49)], [(12, 49)],
    [(13, 49)], [(14, 7), (35, -28)], [(15, 49)], [(16, 49)], [(17, 49)], [(18, 49)],
    [(19, 49)], [(20, 49)], [(21, 7), (35, -21)], [(22, 49)], [(23, 49)], [(24, 49)],
    [(25, 49)], [(26, 49)], [(27, 49)], [(28, 7), (35, -14)], [(29, 49)], [(30, 49)],
    [(31, 49)], [(32, 49)], [(33, 49)], [(34, 49)], [(35, 49)], [(36, 49)], [(37, 49)],
    [(38, 49)], [(39, 49)], [(40, 49)], [(41, 49)]]

private def oldBAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 7), (5, 6)], [(1, 7), (5, 5)], [(2, 7), (5, 4)], [(3, 7), (5, 3)],
    [(4, 7), (5, 2)], [(5, 1)]]

private def oldUAt5 : Array (List (ℕ × ℤ)) :=
  #[[], [(0, -1), (5, -1)], [], [], [], [], [], [], [(0, 1), (1, -1)], [], [], [], [], [],
    [], [(1, 1), (2, -1)], [], [], [], [], [], [], [(2, 1), (3, -1)], [], [], [], [], [],
    [], [(3, 1), (4, -1)], [], [], [], [], [], [], [(4, 1)], [], [], [], [], []]

private def oldPAt5 : Array (List (ℕ × ℤ)) :=
  #[[(5, -1)], [(5, -1)], [], [], [], [(5, 1)]]

private def oldQAt5 : Array (List (ℕ × ℤ)) :=
  #[[(1, -1)], [(1, -1), (8, -1)], [(22, 1), (29, 1), (36, 1)], [(29, 1), (36, 1)],
    [(36, 1)], []]

private def oldIAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 7), (5, -42)], [(1, 7), (5, -35)], [(2, 7), (5, -28)], [(3, 7), (5, -21)],
    [(4, 7), (5, -14)], [(5, 49)]]

private def lowToAt5 : Array (List (ℕ × ℤ)) :=
  #[[(4, -1)], [(0, -1), (4, -1), (5, -1)], [(0, 1), (1, -1), (4, -1)],
    [(1, 1), (2, -1), (4, -1)], [(2, 1), (3, -1), (4, -1)], [(3, 1), (4, -2)]]

private def lowFromAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, -5), (2, 1), (3, 1), (4, 1), (5, 1)], [(0, -4), (3, 1), (4, 1), (5, 1)],
    [(0, -3), (4, 1), (5, 1)], [(0, -2), (5, 1)], [(0, -1)],
    [(0, 6), (1, -1), (2, -1), (3, -1), (4, -1), (5, -1)]]

private def FCAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)],
    [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)], [(15, 1)],
    [(16, 1)], [(17, 1)], [(18, 1)], [(19, 1)], [(20, 1)], [(21, 1)], [(22, 1)],
    [(23, 1)], [(24, 1)], [(25, 1)], [(26, 1)], [(27, 1)], [(28, 1)], [(29, 7), (36, 2)],
    [(30, 7), (37, 2)], [(31, 7), (38, 2)], [(32, 7), (39, 2)], [(33, 7), (40, 2)],
    [(34, 7), (41, 2)], [(35, 7)], [(36, 1)], [(37, 1)], [(38, 1)], [(39, 1)], [(40, 1)],
    [(41, 1)]]

private def FneedAt5 : Array (List (ℕ × ℤ)) :=
  #[[(8, 7), (15, 7), (22, 7), (29, 7), (36, 7), (42, 1), (47, -6)],
    [(9, 1), (16, 1), (23, 1), (30, 1)], [(10, 1), (17, 1), (24, 1), (31, 1)],
    [(11, 1), (18, 1), (25, 1), (32, 1)], [(12, 1), (19, 1), (26, 1), (33, 1)],
    [(13, 1), (20, 1), (27, 1), (34, 1)], [(0, -4), (14, 1), (21, 1), (28, 1), (35, 1)],
    [(15, 7), (22, 7), (29, 7), (36, 7), (43, 1), (47, -5)],
    [(2, 1), (9, 1), (16, 2), (23, 2), (30, 2), (37, -1)],
    [(3, 1), (10, 1), (17, 2), (24, 2), (31, 2), (38, -1)],
    [(4, 1), (11, 1), (18, 2), (25, 2), (32, 2), (39, -1)],
    [(5, 1), (12, 1), (19, 2), (26, 2), (33, 2), (40, -1)],
    [(6, 1), (13, 1), (20, 2), (27, 2), (34, 2), (41, -1)],
    [(0, -7), (7, 1), (14, 1), (21, 2), (28, 2), (35, 2)],
    [(22, 7), (29, 7), (36, 7), (44, 1), (47, -4)],
    [(2, 2), (9, 2), (16, 2), (23, 3), (30, 3), (37, -3)],
    [(3, 2), (10, 2), (17, 2), (24, 3), (31, 3), (38, -3)],
    [(4, 2), (11, 2), (18, 2), (25, 3), (32, 3), (39, -3)],
    [(5, 2), (12, 2), (19, 2), (26, 3), (33, 3), (40, -3)],
    [(6, 2), (13, 2), (20, 2), (27, 3), (34, 3), (41, -3)],
    [(0, -9), (7, 2), (14, 2), (21, 2), (28, 3), (35, 3)],
    [(29, 7), (36, 7), (45, 1), (47, -3)],
    [(2, 1), (9, 1), (16, 1), (23, 1), (30, 2), (37, -1)],
    [(3, 1), (10, 1), (17, 1), (24, 1), (31, 2), (38, -1)],
    [(4, 1), (11, 1), (18, 1), (25, 1), (32, 2), (39, -1)],
    [(5, 1), (12, 1), (19, 1), (26, 1), (33, 2), (40, -1)],
    [(6, 1), (13, 1), (20, 1), (27, 1), (34, 2), (41, -1)],
    [(0, -5), (7, 1), (14, 1), (21, 1), (28, 1), (35, 2)], [(36, 7), (46, 1), (47, -2)],
    [(37, 1)], [(38, 1)], [(39, 1)], [(40, 1)], [(41, 1)], [(0, -1)],
    [(1, -1), (8, -1), (15, -1), (22, -1), (29, -1), (36, -1), (47, 1)],
    [(2, -1), (9, -1), (16, -1), (23, -1), (30, -1), (37, -1)],
    [(3, -1), (10, -1), (17, -1), (24, -1), (31, -1), (38, -1)],
    [(4, -1), (11, -1), (18, -1), (25, -1), (32, -1), (39, -1)],
    [(5, -1), (12, -1), (19, -1), (26, -1), (33, -1), (40, -1)],
    [(6, -1), (13, -1), (20, -1), (27, -1), (34, -1), (41, -1)],
    [(0, 6), (7, -1), (14, -1), (21, -1), (28, -1), (35, -1)]]

private def FsectionAt5 : Array (List (ℕ × ℤ)) :=
  #[[(34, -1)], [], [(1, -1), (29, -1), (36, -1)], [(2, -1), (30, -1), (37, -1)],
    [(3, -1), (31, -1), (38, -1)], [(4, -1), (32, -1), (39, -1)],
    [(5, -1), (33, -1), (40, -1)], [(6, -1), (34, -2), (41, -1)], [],
    [(1, 1), (8, -1), (29, -2), (36, -1)], [(2, 1), (9, -1), (30, -2), (37, -1)],
    [(3, 1), (10, -1), (31, -2), (38, -1)], [(4, 1), (11, -1), (32, -2), (39, -1)],
    [(5, 1), (12, -1), (33, -2), (40, -1)], [(6, 1), (13, -1), (34, -3), (41, -1)], [],
    [(8, 1), (15, -1), (29, -3), (36, -1)], [(9, 1), (16, -1), (30, -3), (37, -1)],
    [(10, 1), (17, -1), (31, -3), (38, -1)], [(11, 1), (18, -1), (32, -3), (39, -1)],
    [(12, 1), (19, -1), (33, -3), (40, -1)], [(13, 1), (20, -1), (34, -4), (41, -1)], [],
    [(15, 1), (22, -1), (29, 3), (36, 1)], [(16, 1), (23, -1), (30, 3), (37, 1)],
    [(17, 1), (24, -1), (31, 3), (38, 1)], [(18, 1), (25, -1), (32, 3), (39, 1)],
    [(19, 1), (26, -1), (33, 3), (40, 1)], [(20, 1), (27, -1), (34, 2), (41, 1)], [],
    [(22, 1), (29, 2), (36, 1)], [(23, 1), (30, 2), (37, 1)], [(24, 1), (31, 2), (38, 1)],
    [(25, 1), (32, 2), (39, 1)], [(26, 1), (33, 2), (40, 1)], [(27, 1), (34, 1), (41, 1)],
    [(35, -1)], [(29, 1)], [(30, 1)], [(31, 1)], [(32, 1)], [(33, 1)], [(0, 1), (35, 7)],
    [(7, 1), (35, 7)], [(14, 1), (35, 7)], [(21, 1), (35, 7)], [(28, 1), (35, 7)], []]

private def FVAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)],
    [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)], [(15, 1)],
    [(16, 1)], [(17, 1)], [(18, 1)], [(19, 1)], [(20, 1)], [(21, 1)], [(22, 1)],
    [(23, 1)], [(24, 1)], [(25, 1)], [(26, 1)], [(27, 1)], [(28, 1)], [(29, 1)],
    [(30, 1)], [(31, 1)], [(32, 1)], [(33, 1)], [(34, 1)], [(35, 1)],
    [(29, -3), (36, -1)], [(30, -3), (37, -1)], [(31, -3), (38, -1)],
    [(32, -3), (39, -1)], [(33, -3), (40, -1)], [(34, -3), (41, -1)]]

private def FViAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)],
    [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)], [(15, 1)],
    [(16, 1)], [(17, 1)], [(18, 1)], [(19, 1)], [(20, 1)], [(21, 1)], [(22, 1)],
    [(23, 1)], [(24, 1)], [(25, 1)], [(26, 1)], [(27, 1)], [(28, 1)], [(29, 1)],
    [(30, 1)], [(31, 1)], [(32, 1)], [(33, 1)], [(34, 1)], [(35, 1)],
    [(29, -3), (36, -1)], [(30, -3), (37, -1)], [(31, -3), (38, -1)],
    [(32, -3), (39, -1)], [(33, -3), (40, -1)], [(34, -3), (41, -1)]]

private def FrightAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)],
    [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)], [(15, 1)],
    [(16, 1)], [(17, 1)], [(18, 1)], [(19, 1)], [(20, 1)], [(21, 1)], [(22, 1)],
    [(23, 1)], [(24, 1)], [(25, 1)], [(26, 1)], [(27, 1)], [(28, 1)], [(29, 1), (36, 2)],
    [(30, 1), (37, 2)], [(31, 1), (38, 2)], [(32, 1), (39, 2)], [(33, 1), (40, 2)],
    [(34, 1), (41, 2)], [(35, 1)], [(29, -3), (36, -7)], [(30, -3), (37, -7)],
    [(31, -3), (38, -7)], [(32, -3), (39, -7)], [(33, -3), (40, -7)],
    [(34, -3), (41, -7)]]

private def FrInvAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)],
    [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)], [(15, 1)],
    [(16, 1)], [(17, 1)], [(18, 1)], [(19, 1)], [(20, 1)], [(21, 1)], [(22, 1)],
    [(23, 1)], [(24, 1)], [(25, 1)], [(26, 1)], [(27, 1)], [(28, 1)], [(29, 7), (36, 2)],
    [(30, 7), (37, 2)], [(31, 7), (38, 2)], [(32, 7), (39, 2)], [(33, 7), (40, 2)],
    [(34, 7), (41, 2)], [(35, 1)], [(29, -3), (36, -1)], [(30, -3), (37, -1)],
    [(31, -3), (38, -1)], [(32, -3), (39, -1)], [(33, -3), (40, -1)],
    [(34, -3), (41, -1)]]

private def FGAt5 : Array (List (ℕ × ℤ)) :=
  #[[(1, -42), (8, 7), (15, 7), (22, 7), (29, 7), (36, 7), (42, 7)],
    [(2, -42), (9, 7), (16, 7), (23, 7), (30, 7), (37, 7)],
    [(3, -42), (10, 7), (17, 7), (24, 7), (31, 7), (38, 7)],
    [(4, -42), (11, 7), (18, 7), (25, 7), (32, 7), (39, 7)],
    [(5, -42), (12, 7), (19, 7), (26, 7), (33, 7), (40, 7)],
    [(6, -42), (13, 7), (20, 7), (27, 7), (34, 7), (41, 7)],
    [(0, 7), (7, -42), (14, 7), (21, 7), (28, 7), (35, 7)],
    [(1, -35), (8, -35), (15, 14), (22, 14), (29, 14), (36, 14), (43, 7)],
    [(2, -35), (9, -35), (16, 14), (23, 14), (30, 14), (37, 14)],
    [(3, -35), (10, -35), (17, 14), (24, 14), (31, 14), (38, 14)],
    [(4, -35), (11, -35), (18, 14), (25, 14), (32, 14), (39, 14)],
    [(5, -35), (12, -35), (19, 14), (26, 14), (33, 14), (40, 14)],
    [(6, -35), (13, -35), (20, 14), (27, 14), (34, 14), (41, 14)],
    [(0, 14), (7, -35), (14, -35), (21, 14), (28, 14), (35, 14)],
    [(1, -28), (8, -28), (15, -28), (22, 21), (29, 21), (36, 21), (44, 7)],
    [(2, -28), (9, -28), (16, -28), (23, 21), (30, 21), (37, 21)],
    [(3, -28), (10, -28), (17, -28), (24, 21), (31, 21), (38, 21)],
    [(4, -28), (11, -28), (18, -28), (25, 21), (32, 21), (39, 21)],
    [(5, -28), (12, -28), (19, -28), (26, 21), (33, 21), (40, 21)],
    [(6, -28), (13, -28), (20, -28), (27, 21), (34, 21), (41, 21)],
    [(0, 21), (7, -28), (14, -28), (21, -28), (28, 21), (35, 21)],
    [(1, -21), (8, -21), (15, -21), (22, -21), (29, 28), (36, 28), (45, 7)],
    [(2, -21), (9, -21), (16, -21), (23, -21), (30, 28), (37, 28)],
    [(3, -21), (10, -21), (17, -21), (24, -21), (31, 28), (38, 28)],
    [(4, -21), (11, -21), (18, -21), (25, -21), (32, 28), (39, 28)],
    [(5, -21), (12, -21), (19, -21), (26, -21), (33, 28), (40, 28)],
    [(6, -21), (13, -21), (20, -21), (27, -21), (34, 28), (41, 28)],
    [(0, 28), (7, -21), (14, -21), (21, -21), (28, -21), (35, 28)],
    [(1, -14), (8, -14), (15, -14), (22, -14), (29, -14), (36, 35), (46, 7)],
    [(2, -14), (9, -14), (16, -14), (23, -14), (30, -14), (37, 35)],
    [(3, -14), (10, -14), (17, -14), (24, -14), (31, -14), (38, 35)],
    [(4, -14), (11, -14), (18, -14), (25, -14), (32, -14), (39, 35)],
    [(5, -14), (12, -14), (19, -14), (26, -14), (33, -14), (40, 35)],
    [(6, -14), (13, -14), (20, -14), (27, -14), (34, -14), (41, 35)],
    [(0, 35), (7, -14), (14, -14), (21, -14), (28, -14), (35, -14)],
    [(1, -7), (8, -7), (15, -7), (22, -7), (29, -7), (36, -7), (47, 7)],
    [(2, -7), (9, -7), (16, -7), (23, -7), (30, -7), (37, -7)],
    [(3, -7), (10, -7), (17, -7), (24, -7), (31, -7), (38, -7)],
    [(4, -7), (11, -7), (18, -7), (25, -7), (32, -7), (39, -7)],
    [(5, -7), (12, -7), (19, -7), (26, -7), (33, -7), (40, -7)],
    [(6, -7), (13, -7), (20, -7), (27, -7), (34, -7), (41, -7)],
    [(0, 42), (7, -7), (14, -7), (21, -7), (28, -7), (35, -7)]]

private def HCAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 7), (8, 6), (15, 6), (22, 6), (29, 6), (36, 6)],
    [(2, 7), (9, 6), (16, 6), (23, 6), (30, 6), (37, 6)],
    [(3, 7), (10, 6), (17, 6), (24, 6), (31, 6), (38, 6)],
    [(4, 7), (11, 6), (18, 6), (25, 6), (32, 6), (39, 6)],
    [(5, 7), (12, 6), (19, 6), (26, 6), (33, 6), (40, 6)],
    [(6, 7), (13, 6), (20, 6), (27, 6), (34, 6), (41, 6)], [(7, 1)], [(8, 1)], [(9, 1)],
    [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)], [(15, 1)], [(16, 1)],
    [(17, 1)], [(18, 1)], [(19, 1)], [(20, 1)], [(21, 1)], [(22, 1)], [(23, 1)],
    [(24, 1)], [(25, 1)], [(26, 1)], [(27, 1)], [(28, 1)], [(29, 1)], [(30, 1)],
    [(31, 1)], [(32, 1)], [(33, 1)], [(34, 1)], [(35, 7)], [(36, 1)], [(37, 1)],
    [(38, 1)], [(39, 1)], [(40, 1)], [(41, 1)]]

private def HneedAt5 : Array (List (ℕ × ℤ)) :=
  #[[(8, 7), (15, 7), (22, 7), (29, 7), (36, 7), (42, 1), (77, -6)],
    [(2, 84), (9, 91), (16, 49), (23, 7), (30, -35), (37, -77), (43, -7), (50, -6),
      (57, -6), (64, -6), (71, -6), (78, 34)],
    [(3, 84), (10, 91), (17, 49), (24, 7), (31, -35), (38, -77), (44, -7), (51, -6),
      (58, -6), (65, -6), (72, 34), (79, 2)],
    [(4, 84), (11, 91), (18, 49), (25, 7), (32, -35), (39, -77), (45, -7), (52, -6),
      (59, -6), (66, 34), (73, 2), (80, -6)],
    [(5, 84), (12, 91), (19, 49), (26, 7), (33, -35), (40, -77), (46, -7), (53, -6),
      (60, 34), (67, 2), (74, -6), (81, -6)],
    [(6, 84), (13, 91), (20, 49), (27, 7), (34, -35), (41, -77), (47, -7), (54, 34),
      (61, 2), (68, -6), (75, -6), (82, -6)],
    [(0, -119), (7, 84), (14, 91), (21, 49), (28, 7), (35, -35), (48, 33), (55, 2),
      (62, -6), (69, -6), (76, -6), (83, -6)],
    [(15, 7), (22, 7), (29, 7), (36, 7), (49, 1), (77, -5)],
    [(2, -35), (9, -35), (16, 14), (23, 14), (30, 14), (37, 14), (43, 8), (50, -1),
      (78, -8)],
    [(3, -35), (10, -35), (17, 14), (24, 14), (31, 14), (38, 14), (51, -1), (72, -8)],
    [(4, -35), (11, -35), (18, 14), (25, 14), (32, 14), (39, 14), (52, -1), (66, -8),
      (80, 8)],
    [(5, -35), (12, -35), (19, 14), (26, 14), (33, 14), (40, 14), (53, -1), (60, -8),
      (74, 8)],
    [(6, -35), (13, -35), (20, 14), (27, 14), (34, 14), (41, 14), (54, -9), (68, 8)],
    [(0, 14), (7, -35), (14, -35), (21, 14), (28, 14), (35, 14), (48, -8), (55, -1),
      (62, 8)],
    [(22, 7), (29, 7), (36, 7), (56, 1), (77, -4)],
    [(2, -28), (9, -28), (16, -28), (23, 21), (30, 21), (37, 21), (50, 8), (57, -1),
      (78, -8)],
    [(3, -28), (10, -28), (17, -28), (24, 21), (31, 21), (38, 21), (44, 8), (58, -1),
      (72, -8)],
    [(4, -28), (11, -28), (18, -28), (25, 21), (32, 21), (39, 21), (59, -1), (66, -8)],
    [(5, -28), (12, -28), (19, -28), (26, 21), (33, 21), (40, 21), (60, -9), (81, 8)],
    [(6, -28), (13, -28), (20, -28), (27, 21), (34, 21), (41, 21), (54, -8), (61, -1),
      (75, 8)],
    [(0, 21), (7, -28), (14, -28), (21, -28), (28, 21), (35, 21), (48, -8), (62, -1),
      (69, 8)],
    [(29, 7), (36, 7), (63, 1), (77, -3)],
    [(2, -21), (9, -21), (16, -21), (23, -21), (30, 28), (37, 28), (57, 8), (64, -1),
      (78, -8)],
    [(3, -21), (10, -21), (17, -21), (24, -21), (31, 28), (38, 28), (51, 8), (65, -1),
      (72, -8)],
    [(4, -21), (11, -21), (18, -21), (25, -21), (32, 28), (39, 28), (45, 8), (66, -9)],
    [(5, -21), (12, -21), (19, -21), (26, -21), (33, 28), (40, 28), (60, -8), (67, -1)],
    [(6, -21), (13, -21), (20, -21), (27, -21), (34, 28), (41, 28), (54, -8), (68, -1),
      (82, 8)],
    [(0, 28), (7, -21), (14, -21), (21, -21), (28, -21), (35, 28), (48, -8), (69, -1),
      (76, 8)],
    [(36, 7), (70, 1), (77, -2)],
    [(2, -14), (9, -14), (16, -14), (23, -14), (30, -14), (37, 35), (64, 8), (71, -1),
      (78, -8)],
    [(3, -14), (10, -14), (17, -14), (24, -14), (31, -14), (38, 35), (58, 8), (72, -9)],
    [(4, -14), (11, -14), (18, -14), (25, -14), (32, -14), (39, 35), (52, 8), (66, -8),
      (73, -1)],
    [(5, -14), (12, -14), (19, -14), (26, -14), (33, -14), (40, 35), (46, 8), (60, -8),
      (74, -1)],
    [(6, -14), (13, -14), (20, -14), (27, -14), (34, -14), (41, 35), (54, -8), (75, -1)],
    [(0, 35), (7, -14), (14, -14), (21, -14), (28, -14), (35, -14), (48, -8), (76, -1),
      (83, 8)],
    [(1, -1), (8, -1), (15, -1), (22, -1), (29, -1), (36, -1), (77, 1)],
    [(2, -7), (9, -7), (16, -7), (23, -7), (30, -7), (37, -7), (71, 8), (78, -9)],
    [(3, -7), (10, -7), (17, -7), (24, -7), (31, -7), (38, -7), (65, 8), (72, -8),
      (79, -1)],
    [(4, -7), (11, -7), (18, -7), (25, -7), (32, -7), (39, -7), (59, 8), (66, -8),
      (80, -1)],
    [(5, -7), (12, -7), (19, -7), (26, -7), (33, -7), (40, -7), (53, 8), (60, -8),
      (81, -1)],
    [(6, -7), (13, -7), (20, -7), (27, -7), (34, -7), (41, -7), (47, 8), (54, -8),
      (82, -1)],
    [(0, 42), (7, -7), (14, -7), (21, -7), (28, -7), (35, -7), (48, -8), (83, -1)]]

private def HsectionAt5 : Array (List (ℕ × ℤ)) :=
  #[[(6, -151974638276929656815494765), (13, -145755919434176817467623755),
      (20, -139595580289071624986204961), (27, -133242050911942898307197767),
      (34, -173675146349138903437913480), (41, -129375767570119773410524546)],
    [(0, 158), (14, 395), (28, -112), (35, -1)],
    [(1, 161644288958987908), (8, 166381177611563010), (15, 171117965737098176),
      (22, 142859819256678110), (29, 147262783018278216), (36, 137874441121285088)],
    [(2, 2218556047964530971), (9, 1841071849535931902), (16, 2588586071461215343),
      (23, 2773128238656046611), (30, 3283732803199952956), (37, 1848796701781884018)],
    [(3, -405396427725705443041856642990664), (10, -364691893124205948045231795855498),
      (17, -485441007650735370015791958435962), (24, -425441881097970065143120717933938),
      (31, -384635613815943276009205779563420), (38, -344616867736605256576022418918892)],
    [(4, 7927431663845170512667747666047073), (11, 8514134683355691938962135310332911),
      (18, 7046502346232689272559228502850947), (25, 7633632507563261401251298338768854),
      (32, 8220421036166675301085184924614796), (39, 6753014606141422097307673834837006)],
    [(5, 4654651240506574513349), (12, 4766328274609291735966),
      (19, 4541123147738096062250), (26, 4654959703530451350098),
      (33, 4427595055084535220870), (40, 3973482767192775143815)],
    [(6, 1198872657861870088196777687), (13, 1149815446263699394159367983),
      (20, 1101218770871290023470721101), (27, 1051098087989440454600643909),
      (34, 1370060074949684395074994368), (41, 1020598384627013030699842214)],
    [(0, 310), (14, 776), (28, -220)],
    [(1, 85576349594610514), (8, 88084113041956057), (15, 90591823269128040),
      (22, 75631634835142049), (29, 77962614596577916), (36, 72992318191644890)],
    [(2, 10163913266564234175), (9, 8434537686512112276), (16, 11859138892392170708),
      (23, 12704585453506973661), (30, 15043827913618594030), (37, 8469927699893526063)],
    [(3, 550717876341407260264010976754932), (10, 495422088514755601750146728263799),
      (17, 659455837640806652776318410083210), (24, 577948973500811967798702730239246),
      (31, 522514985132806703871927069518486), (38, 468150818733267418973743901479094)],
    [(4, -10375136724538745762155341141697157),
      (11, -11142992481893687981055202525759074),
      (18, -9222208197060162077391165870563145),
      (25, -9990622982227858068497272554783366),
      (32, -10758590650800401421476203209064342),
      (39, -8838102025030943381932057964657062)],
    [(5, -4653835386491553981593), (12, -4765492846161741137621),
      (19, -4540327192603897524426), (26, -4654143795448910361289),
      (33, -4426818998831138534546), (40, -3972786306448086502181)],
    [(6, -1175385668309980959416596953), (13, -1127289531442053886005660212),
      (20, -1079644908462978954155034739), (27, -1030506134666685643044423933),
      (34, -1343219370513908382725950884), (41, -1000603947820721792991279850)],
    [],
    [(1, 85576418860561139), (8, 88084184337703697), (15, 90591896594629620),
      (22, 75631696051787874), (29, 77962677699931106), (36, 72992377272013845)],
    [(2, 4368946711275720266), (9, 3625576558965939204), (16, 5097637544086703028),
      (23, 5461051799587379086), (30, 6466572545873314572), (37, 3640788916501827312)],
    [(3, 95191924909706663764935995015264), (10, 85634013847174609174326321679048),
      (17, 113987348649374998212633796992043), (24, 99898836864749149870018430967448),
      (31, 90317037753326418515409309168000), (38, 80920158029604541862139763064389)],
    [(4, 4171089236079868027188041941166269), (11, 4479788289345360602342267599613685),
      (18, 3707580378450897534764627961538872), (25, 4016504176214159626837527488597276),
      (32, 4325248220855431245972449523432964), (39, 3553159173005612801349715811328581)],
    [(5, -875343434468146997), (12, -896345170910177383), (19, -853993592020710904),
      (26, -875401443343307617), (33, -832643749594885962), (40, -747244395448193750)],
    [(6, 1088629309104832734446621443), (13, 1044083194871172981752161228),
      (20, 999955267847145525708372158), (27, 954443474730735281402848466),
      (34, 1244075042535863932175656966), (41, 926748397374848807478754742)],
    [(0, 312), (14, 779), (28, -221)],
    [(1, 85576385864656391), (8, 88084150374873810), (15, 90591861664895112),
      (22, 75631666890293714), (29, 77962647639674770), (36, 72992349128168147)],
    [(2, 4368946711348029104), (9, 3625576559025944800), (16, 5097637544171072159),
      (23, 5461051799677762953), (30, 6466572545980340442), (37, 3640788916562084677)],
    [(3, 68308469287512698601826795141548), (10, 61449838422688425136576678424407),
      (17, 81795817363357778417060102520614), (24, 71686087200219290089844410803927),
      (31, 64810314586706404841593106917470), (38, 58067237685854136819244582182164)],
    [(4, -4136105078060630633386786908514435), (11, -4442214981142901814825057615676626),
      (18, -3676483806191836291197063897204732),
      (25, -3982816568773360076410997015475588),
      (32, -4288971085875446266821760127438739),
      (39, -3523357777029544780187189548696750)],
    [(5, -42492370607693995), (12, -43511871677970592), (19, -41455971199222344),
      (26, -42495186570577591), (33, -40419571791799778), (40, -36273974917284116)],
    [(6, -1080159367927266232212714634), (13, -1035959839040971881493019949),
      (20, -992175243712183091292579555), (27, -947017549284240593983349070),
      (34, -1234395675700313671222628250), (41, -919537949937397805748886348)],
    [],
    [(1, 85576386126560394), (8, 88084150644452752), (15, 90591861942148832),
      (22, 75631667121762198), (29, 77962647878277152), (36, 72992349351559077)],
    [(2, 4824518697800188197), (9, 4003633611253116826), (16, 5629193778578556604),
      (23, 6030503061245038968), (30, 7140874499047715105), (37, 4020432237608548706)],
    [(3, 119514289140019129641424988282228), (10, 107514248722876949603662714042063),
      (17, 143112107016510509183721124150956), (24, 125423858012432993486349930112546),
      (31, 113393825942271722780938930690974), (38, 101595961770703094888174270561923)],
    [(4, 909130651105427345286816669052230), (11, 976414699805053971575830155258259),
      (18, 808104255917249695439040288949155), (25, 875437289929830592654059516652210),
      (32, 942731144950166524428703300895806), (39, 774446608452747331478307558533981)],
    [(5, -72619507713835399261), (12, -74361836154880514622), (19, -70848299994384372679),
      (26, -72624320197474757611), (33, -69077092276726232355),
      (40, -61992262696687896680)],
    [(6, 120017707547474025801407048), (13, 115106648782330209054774538),
      (20, 110241693745798121254725836), (27, 105224172142693399331478242),
      (34, 137155075077812630135841082), (41, 102170883326377533972093640)],
    [(0, 312), (14, 780), (28, -221)],
    [(1, 95084873472711578), (8, 97871278492555509), (15, 100657624378848020),
      (22, 84035185689747084), (29, 86625164308063136), (36, 81102610389559773)],
    [(2, 4637745544230942427), (9, 3848639647678982488), (16, 5411268978213104778),
      (23, 5797042244755448773), (30, 6864427513768648575), (37, 3864787943376256473)],
    [(3, 1131630041728191535577520), (10, 1018006755879240398314390),
      (17, 1355067756334707327802855), (24, 1187585239368621998842695),
      (31, 1073677975295797324331340), (38, 961969010444453480311125)],
    [(4, -909147593971899378381106080737072), (11, -976432896599827101348853464811376),
      (18, -808119316021632756080433819559922), (25, -875453604875421619262790358226060),
      (32, -942748714006812559002378150087255), (39, -774461041301822191431914047979544)],
    [(5, 72721489441009697779), (12, 74466264685528376640), (19, 70947794362058440759),
      (26, 72726308682962476180), (33, 69174099284902587801), (40, 62079320268685821311)],
    [(0, 15), (14, 35), (28, -10)],
    [(1, -198713455807), (8, -204536634091), (15, -210359688798), (22, -175621227097),
      (29, -181033902982), (36, -169492574338)],
    [(2, -221801310), (9, -184062156), (16, -258795249), (23, -277244949),
      (30, -328292898), (37, -184834425)],
    [(3, -1360123), (10, -1223557), (17, -1628672), (24, -1427376), (31, -1290468),
      (38, -1156205)],
    [(4, -412788780), (11, -443339016), (18, -366917976), (25, -397490418),
      (32, -428045064), (39, -351635784)],
    [(5, -55020960054), (12, -56341054152), (19, -53678985256), (26, -55024606282),
      (33, -52337010458), (40, -46969112252)],
    [(6, -930844659446194147994905280), (13, -892755006534333006989195350),
      (20, -855022929270563703040505243), (27, -816107561835650252131586186),
      (34, -1063760271388475783557219888), (41, -792426576366983612139462712)],
    [(0, 1092), (7, 1), (14, 2737), (28, -776)],
    [(1, 1589598026), (8, 1636180238), (15, 1682761464), (22, 1404872935),
      (29, 1448171356), (36, 1355847094)],
    [(2, -812538), (9, -674307), (16, -948059), (23, -1015648), (30, -1202650),
      (37, -677115)],
    [(3, 23292), (10, 20952), (17, 27888), (24, 24444), (31, 22098), (38, 19800)],
    [(4, -1618956), (11, -1738860), (18, -1439064), (25, -1559004), (32, -1678866),
      (39, -1379112)],
    [(5, -75440), (12, -77250), (19, -73600), (26, -75445), (33, -71760), (40, -64400)],
    [(6, 6295894787526985873710995046), (13, 6038270226014034156363284274),
      (20, 5783064176157267227837598486), (27, 5519854781870216250780909618),
      (34, 7194887653754781663332468304), (41, 5359685207427598249379638140)],
    [(14, 8), (28, -2)],
    [(1, -6851653), (8, -7052437), (15, -7253221), (22, -6055432), (29, -6242062),
      (36, -5844115)],
    [(2, -72), (9, -78), (16, -84), (23, -90), (30, -102), (37, -60)],
    [(3, 960), (10, 864), (17, 1152), (24, 1008), (31, 912), (38, 816)],
    [(4, 27), (11, 29), (18, 24), (25, 26), (32, 28), (39, 23)],
    [(5, 28509738848150912083195), (12, 29193760682031210150434),
      (19, 27814379279942807345951), (26, 28511628184172160898722),
      (33, 27119019712438572968236), (40, 24337581949096845600087)],
    [(6, -2423599), (13, -2324426), (20, -2226185), (27, -2124863), (34, -2769664),
      (41, -2063206)],
    [(0, 1092), (14, 2730), (21, 1), (28, -775)],
    [(1, 3224), (8, 3318), (15, 3412), (22, 2848), (29, 2936), (36, 2750)],
    [(2, -12), (9, -14), (16, -14), (23, -16), (30, -16), (37, -10)],
    [(3, -348762063496129774779777438350080), (10, -313744000902658077201209938506072),
      (17, -417624320183854868075403414742297), (24, -366007143135945186109458659586956),
      (31, -330901560038692192162842521838912), (38, -296473480493302079260849485416239)],
    [(4, 50666664555899878042773003775787458), (11, 54416464786792634712448349193783676),
      (18, 45036373167013917088592820513837550),
      (25, 48788903393223190708163855036681295),
      (32, 52539250139142474997984010880200945),
      (39, 43160602361408422453998033506476777)],
    [(5, 4997105952042440892), (12, 5116999353929281278), (19, 4875225304323784224),
      (26, 4997437109487532782), (33, 4753344656728499952), (40, 4265822155155952860)],
    [(6, 5880867669826227264268955561), (13, 5640225790334180243683962154),
      (20, 5401842993544107941481575339), (27, 5155984434991976567242442815),
      (34, 6720598678812818876656224680), (41, 5006373282992499164632597050)],
    [], [(1, -1598), (8, -1645), (15, -1692), (22, -1410), (29, -1457), (36, -1363)],
    [(2, -22323027337917205957), (9, -18524795560593138184), (16, -26046255488021931470),
      (23, -27903111818998234619), (30, -33040795702908460018),
      (37, -18602522732744579421)],
    [(3, -3206609299765074670499866318646136), (10, -2884644106514553853289635602533624),
      (17, -3839746833372193543717196863090649),
      (24, -3365165056070361838647687742263681),
      (31, -3042395176500084963353630387756161),
      (38, -2725854441144203103899253682783805)],
    [(4, -10769902267051731097745411292863696),
      (11, -11566974313567182585209495747878690),
      (18, -9573105743640880341260524417936628),
      (25, -10370758088524225335882286550467056),
      (32, -11167946304388394929720480451581452),
      (39, -9174384643113893652347290171211080)],
    [(5, 3563352983489809944743), (12, 3648846970492346699928),
      (19, 3476441924599726768807), (26, 3563589126345554426000),
      (33, 3389530865797618391908), (40, 3041886693917110521853)],
    [(6, 975), (13, 935), (20, 895), (27, 855), (34, 1115), (41, 830)],
    [(0, 1092), (14, 2730), (28, -774)],
    [(1, -465915880016292028), (8, -479569264613527445), (15, -493222359456360904),
      (22, -411772409879765387), (29, -424463305109514192), (36, -397402790908847405)],
    [(2, -35494170150947868420), (9, -29454886906059087112), (16, -41414195758144306692),
      (23, -44366643630014673540), (30, -52535689127152279744),
      (37, -29578475048112255456)],
    [(3, -208256423622954258471516027657476), (10, -187346074587810136881367806021975),
      (17, -249376169149837329757314303848420), (24, -218553984587238539417248204519756),
      (31, -197591374400384107772479552721358), (38, -177033322167133990795339167422182)],
    [(4, 16889164918785669221464394969829780), (11, 18139118809912172690442163773384435),
      (18, 15012370370709562353340367826409071),
      (25, 16263234275185717003997222078794478),
      (32, 17513370340972710230698026150096238),
      (39, 14387103190337696863908250485403435)],
    [(5, -1886), (12, -1932), (19, -1840), (26, -1886), (33, -1794), (40, -1610)],
    [(6, -27), (13, -26), (20, -25), (27, -24), (34, -30), (41, -23)]]

private def HVAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)],
    [(1, 1), (8, 1)], [(2, 1), (9, 1)], [(3, 1), (10, 1)], [(4, 1), (11, 1)],
    [(5, 1), (12, 1)], [(6, 1), (13, 1)], [(14, 1)], [(1, 1), (8, 1), (15, 1)],
    [(2, 1), (9, 1), (16, 1)], [(3, 1), (10, 1), (17, 1)], [(4, 1), (11, 1), (18, 1)],
    [(5, 1), (12, 1), (19, 1)], [(6, 1), (13, 1), (20, 1)], [(21, 1)],
    [(1, 1), (8, 1), (15, 1), (22, 1)], [(2, 1), (9, 1), (16, 1), (23, 1)],
    [(3, 1), (10, 1), (17, 1), (24, 1)], [(4, 1), (11, 1), (18, 1), (25, 1)],
    [(5, 1), (12, 1), (19, 1), (26, 1)], [(6, 1), (13, 1), (20, 1), (27, 1)], [(28, 1)],
    [(1, 1), (8, 1), (15, 1), (22, 1), (29, 1)],
    [(2, 1), (9, 1), (16, 1), (23, 1), (30, 1)],
    [(3, 1), (10, 1), (17, 1), (24, 1), (31, 1)],
    [(4, 1), (11, 1), (18, 1), (25, 1), (32, 1)],
    [(5, 1), (12, 1), (19, 1), (26, 1), (33, 1)],
    [(6, 1), (13, 1), (20, 1), (27, 1), (34, 1)], [(35, 1)],
    [(1, -1), (8, -1), (15, -1), (22, -1), (29, -1), (36, -1)],
    [(2, -1), (9, -1), (16, -1), (23, -1), (30, -1), (37, -1)],
    [(3, -1), (10, -1), (17, -1), (24, -1), (31, -1), (38, -1)],
    [(4, -1), (11, -1), (18, -1), (25, -1), (32, -1), (39, -1)],
    [(5, -1), (12, -1), (19, -1), (26, -1), (33, -1), (40, -1)],
    [(6, -1), (13, -1), (20, -1), (27, -1), (34, -1), (41, -1)]]

private def HViAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)],
    [(1, -1), (8, 1)], [(2, -1), (9, 1)], [(3, -1), (10, 1)], [(4, -1), (11, 1)],
    [(5, -1), (12, 1)], [(6, -1), (13, 1)], [(14, 1)], [(8, -1), (15, 1)],
    [(9, -1), (16, 1)], [(10, -1), (17, 1)], [(11, -1), (18, 1)], [(12, -1), (19, 1)],
    [(13, -1), (20, 1)], [(21, 1)], [(15, -1), (22, 1)], [(16, -1), (23, 1)],
    [(17, -1), (24, 1)], [(18, -1), (25, 1)], [(19, -1), (26, 1)], [(20, -1), (27, 1)],
    [(28, 1)], [(22, -1), (29, 1)], [(23, -1), (30, 1)], [(24, -1), (31, 1)],
    [(25, -1), (32, 1)], [(26, -1), (33, 1)], [(27, -1), (34, 1)], [(35, 1)],
    [(29, -1), (36, -1)], [(30, -1), (37, -1)], [(31, -1), (38, -1)],
    [(32, -1), (39, -1)], [(33, -1), (40, -1)], [(34, -1), (41, -1)]]

private def HrightAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1), (36, 6)], [(2, 1), (37, 6)], [(3, 1), (38, 6)], [(4, 1), (39, 6)],
    [(5, 1), (40, 6)], [(6, 1), (41, 6)], [(7, 1)], [(1, -1), (8, 1)], [(2, -1), (9, 1)],
    [(3, -1), (10, 1)], [(4, -1), (11, 1)], [(5, -1), (12, 1)], [(6, -1), (13, 1)],
    [(14, 1)], [(8, -1), (15, 1)], [(9, -1), (16, 1)], [(10, -1), (17, 1)],
    [(11, -1), (18, 1)], [(12, -1), (19, 1)], [(13, -1), (20, 1)], [(21, 1)],
    [(15, -1), (22, 1)], [(16, -1), (23, 1)], [(17, -1), (24, 1)], [(18, -1), (25, 1)],
    [(19, -1), (26, 1)], [(20, -1), (27, 1)], [(28, 1)], [(22, -1), (29, 1)],
    [(23, -1), (30, 1)], [(24, -1), (31, 1)], [(25, -1), (32, 1)], [(26, -1), (33, 1)],
    [(27, -1), (34, 1)], [(35, 1)], [(29, -1), (36, -7)], [(30, -1), (37, -7)],
    [(31, -1), (38, -7)], [(32, -1), (39, -7)], [(33, -1), (40, -7)],
    [(34, -1), (41, -7)]]

private def HrInvAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 7), (8, 6), (15, 6), (22, 6), (29, 6), (36, 6)],
    [(2, 7), (9, 6), (16, 6), (23, 6), (30, 6), (37, 6)],
    [(3, 7), (10, 6), (17, 6), (24, 6), (31, 6), (38, 6)],
    [(4, 7), (11, 6), (18, 6), (25, 6), (32, 6), (39, 6)],
    [(5, 7), (12, 6), (19, 6), (26, 6), (33, 6), (40, 6)],
    [(6, 7), (13, 6), (20, 6), (27, 6), (34, 6), (41, 6)], [(7, 1)],
    [(1, 7), (8, 7), (15, 6), (22, 6), (29, 6), (36, 6)],
    [(2, 7), (9, 7), (16, 6), (23, 6), (30, 6), (37, 6)],
    [(3, 7), (10, 7), (17, 6), (24, 6), (31, 6), (38, 6)],
    [(4, 7), (11, 7), (18, 6), (25, 6), (32, 6), (39, 6)],
    [(5, 7), (12, 7), (19, 6), (26, 6), (33, 6), (40, 6)],
    [(6, 7), (13, 7), (20, 6), (27, 6), (34, 6), (41, 6)], [(14, 1)],
    [(1, 7), (8, 7), (15, 7), (22, 6), (29, 6), (36, 6)],
    [(2, 7), (9, 7), (16, 7), (23, 6), (30, 6), (37, 6)],
    [(3, 7), (10, 7), (17, 7), (24, 6), (31, 6), (38, 6)],
    [(4, 7), (11, 7), (18, 7), (25, 6), (32, 6), (39, 6)],
    [(5, 7), (12, 7), (19, 7), (26, 6), (33, 6), (40, 6)],
    [(6, 7), (13, 7), (20, 7), (27, 6), (34, 6), (41, 6)], [(21, 1)],
    [(1, 7), (8, 7), (15, 7), (22, 7), (29, 6), (36, 6)],
    [(2, 7), (9, 7), (16, 7), (23, 7), (30, 6), (37, 6)],
    [(3, 7), (10, 7), (17, 7), (24, 7), (31, 6), (38, 6)],
    [(4, 7), (11, 7), (18, 7), (25, 7), (32, 6), (39, 6)],
    [(5, 7), (12, 7), (19, 7), (26, 7), (33, 6), (40, 6)],
    [(6, 7), (13, 7), (20, 7), (27, 7), (34, 6), (41, 6)], [(28, 1)],
    [(1, 7), (8, 7), (15, 7), (22, 7), (29, 7), (36, 6)],
    [(2, 7), (9, 7), (16, 7), (23, 7), (30, 7), (37, 6)],
    [(3, 7), (10, 7), (17, 7), (24, 7), (31, 7), (38, 6)],
    [(4, 7), (11, 7), (18, 7), (25, 7), (32, 7), (39, 6)],
    [(5, 7), (12, 7), (19, 7), (26, 7), (33, 7), (40, 6)],
    [(6, 7), (13, 7), (20, 7), (27, 7), (34, 7), (41, 6)], [(35, 1)],
    [(1, -1), (8, -1), (15, -1), (22, -1), (29, -1), (36, -1)],
    [(2, -1), (9, -1), (16, -1), (23, -1), (30, -1), (37, -1)],
    [(3, -1), (10, -1), (17, -1), (24, -1), (31, -1), (38, -1)],
    [(4, -1), (11, -1), (18, -1), (25, -1), (32, -1), (39, -1)],
    [(5, -1), (12, -1), (19, -1), (26, -1), (33, -1), (40, -1)],
    [(6, -1), (13, -1), (20, -1), (27, -1), (34, -1), (41, -1)]]

private def HGAt5 : Array (List (ℕ × ℤ)) :=
  #[[(1, -42), (8, 7), (15, 7), (22, 7), (29, 7), (36, 7), (42, 7)],
    [(2, -42), (9, 7), (16, 7), (23, 7), (30, 7), (37, 7), (43, -1), (78, -8)],
    [(3, -42), (10, 7), (17, 7), (24, 7), (31, 7), (38, 7), (44, -1), (72, -8), (79, 8)],
    [(4, -42), (11, 7), (18, 7), (25, 7), (32, 7), (39, 7), (45, -1), (66, -8), (73, 8)],
    [(5, -42), (12, 7), (19, 7), (26, 7), (33, 7), (40, 7), (46, -1), (60, -8), (67, 8)],
    [(6, -42), (13, 7), (20, 7), (27, 7), (34, 7), (41, 7), (47, -1), (54, -8), (61, 8)],
    [(0, 7), (7, -42), (14, 7), (21, 7), (28, 7), (35, 7), (48, -9), (55, 8)],
    [(1, -35), (8, -35), (15, 14), (22, 14), (29, 14), (36, 14), (49, 7)],
    [(2, -35), (9, -35), (16, 14), (23, 14), (30, 14), (37, 14), (43, 8), (50, -1),
      (78, -8)],
    [(3, -35), (10, -35), (17, 14), (24, 14), (31, 14), (38, 14), (51, -1), (72, -8)],
    [(4, -35), (11, -35), (18, 14), (25, 14), (32, 14), (39, 14), (52, -1), (66, -8),
      (80, 8)],
    [(5, -35), (12, -35), (19, 14), (26, 14), (33, 14), (40, 14), (53, -1), (60, -8),
      (74, 8)],
    [(6, -35), (13, -35), (20, 14), (27, 14), (34, 14), (41, 14), (54, -9), (68, 8)],
    [(0, 14), (7, -35), (14, -35), (21, 14), (28, 14), (35, 14), (48, -8), (55, -1),
      (62, 8)],
    [(1, -28), (8, -28), (15, -28), (22, 21), (29, 21), (36, 21), (56, 7)],
    [(2, -28), (9, -28), (16, -28), (23, 21), (30, 21), (37, 21), (50, 8), (57, -1),
      (78, -8)],
    [(3, -28), (10, -28), (17, -28), (24, 21), (31, 21), (38, 21), (44, 8), (58, -1),
      (72, -8)],
    [(4, -28), (11, -28), (18, -28), (25, 21), (32, 21), (39, 21), (59, -1), (66, -8)],
    [(5, -28), (12, -28), (19, -28), (26, 21), (33, 21), (40, 21), (60, -9), (81, 8)],
    [(6, -28), (13, -28), (20, -28), (27, 21), (34, 21), (41, 21), (54, -8), (61, -1),
      (75, 8)],
    [(0, 21), (7, -28), (14, -28), (21, -28), (28, 21), (35, 21), (48, -8), (62, -1),
      (69, 8)],
    [(1, -21), (8, -21), (15, -21), (22, -21), (29, 28), (36, 28), (63, 7)],
    [(2, -21), (9, -21), (16, -21), (23, -21), (30, 28), (37, 28), (57, 8), (64, -1),
      (78, -8)],
    [(3, -21), (10, -21), (17, -21), (24, -21), (31, 28), (38, 28), (51, 8), (65, -1),
      (72, -8)],
    [(4, -21), (11, -21), (18, -21), (25, -21), (32, 28), (39, 28), (45, 8), (66, -9)],
    [(5, -21), (12, -21), (19, -21), (26, -21), (33, 28), (40, 28), (60, -8), (67, -1)],
    [(6, -21), (13, -21), (20, -21), (27, -21), (34, 28), (41, 28), (54, -8), (68, -1),
      (82, 8)],
    [(0, 28), (7, -21), (14, -21), (21, -21), (28, -21), (35, 28), (48, -8), (69, -1),
      (76, 8)],
    [(1, -14), (8, -14), (15, -14), (22, -14), (29, -14), (36, 35), (70, 7)],
    [(2, -14), (9, -14), (16, -14), (23, -14), (30, -14), (37, 35), (64, 8), (71, -1),
      (78, -8)],
    [(3, -14), (10, -14), (17, -14), (24, -14), (31, -14), (38, 35), (58, 8), (72, -9)],
    [(4, -14), (11, -14), (18, -14), (25, -14), (32, -14), (39, 35), (52, 8), (66, -8),
      (73, -1)],
    [(5, -14), (12, -14), (19, -14), (26, -14), (33, -14), (40, 35), (46, 8), (60, -8),
      (74, -1)],
    [(6, -14), (13, -14), (20, -14), (27, -14), (34, -14), (41, 35), (54, -8), (75, -1)],
    [(0, 35), (7, -14), (14, -14), (21, -14), (28, -14), (35, -14), (48, -8), (76, -1),
      (83, 8)],
    [(1, -7), (8, -7), (15, -7), (22, -7), (29, -7), (36, -7), (77, 7)],
    [(2, -7), (9, -7), (16, -7), (23, -7), (30, -7), (37, -7), (71, 8), (78, -9)],
    [(3, -7), (10, -7), (17, -7), (24, -7), (31, -7), (38, -7), (65, 8), (72, -8),
      (79, -1)],
    [(4, -7), (11, -7), (18, -7), (25, -7), (32, -7), (39, -7), (59, 8), (66, -8),
      (80, -1)],
    [(5, -7), (12, -7), (19, -7), (26, -7), (33, -7), (40, -7), (53, 8), (60, -8),
      (81, -1)],
    [(6, -7), (13, -7), (20, -7), (27, -7), (34, -7), (41, -7), (47, 8), (54, -8),
      (82, -1)],
    [(0, 42), (7, -7), (14, -7), (21, -7), (28, -7), (35, -7), (48, -8), (83, -1)]]

private def RCAt5 : Array (List (ℕ × ℤ)) :=
  #[]

private def RneedAt5 : Array (List (ℕ × ℤ)) :=
  #[]

private def RsectionAt5 : Array (List (ℕ × ℤ)) :=
  #[]

private def RVAt5 : Array (List (ℕ × ℤ)) :=
  #[]

private def RViAt5 : Array (List (ℕ × ℤ)) :=
  #[]

private def RrightAt5 : Array (List (ℕ × ℤ)) :=
  #[]

private def RrInvAt5 : Array (List (ℕ × ℤ)) :=
  #[]

private def RGAt5 : Array (List (ℕ × ℤ)) :=
  #[]

private def assets5 : Array (Array (List (ℕ × ℤ))) :=
  #[DAt5, annAt5, lowDAt5, TAt5, sigAt5, normAt5, P0At5, lowInvAt5, fixBAt5, fixUAt5,
    fixPAt5, fixQAt5, fixIAt5, normBAt5, normUAt5, normPAt5, normQAt5, normIAt5, oldBAt5,
    oldUAt5, oldPAt5, oldQAt5, oldIAt5, lowToAt5, lowFromAt5, FCAt5, FneedAt5,
    FsectionAt5, FVAt5, FViAt5, FrightAt5, FrInvAt5, FGAt5, HCAt5, HneedAt5, HsectionAt5,
    HVAt5, HViAt5, HrightAt5, HrInvAt5, HGAt5, RCAt5, RneedAt5, RsectionAt5, RVAt5,
    RViAt5, RrightAt5, RrInvAt5, RGAt5]

private def get (i : I) (t : ℕ) {a b : ℕ} [NeZero b] : Lin a b := fun r =>
  (((![assets0, assets1, assets2, assets3, assets4, assets5] i).getD t #[]).getD r.val
        []).map
    (fun z => (Fin.ofNat b z.1, z.2))

private instance instHigh (i : I) : NeZero (high i) :=
  ⟨Nat.succ_ne_zero _⟩

private instance instLow (i : I) : NeZero (low i) :=
  ⟨Nat.succ_ne_zero _⟩

private instance instMixed (i : I) : NeZero (high i + low i) :=
  ⟨by have z := Nat.pos_of_ne_zero (NeZero.ne (high i)); omega⟩

private instance instDouble (i : I) : NeZero (high i + high i) :=
  ⟨by have z := Nat.pos_of_ne_zero (NeZero.ne (high i)); omega⟩

private def mD (i : I) : Lin (high i) (high i) :=
  get i 0

private def mann (i : I) : Lin (high i) (high i) :=
  get i 1

private def mlowD (i : I) : Lin (low i) (low i) :=
  get i 2

private def mT (i : I) : Lin (high i) (high i) :=
  get i 3

private def msig (i : I) : Lin (high i) (high i) :=
  get i 4

private def mnorm (i : I) : Lin (high i) (high i) :=
  get i 5

private def mP0 (i : I) : Lin (high i) (low i) :=
  get i 6

private def mlowInv (i : I) : Lin (low i) (low i) :=
  get i 7

private def mfixB (i : I) : Lin (high i) (high i) :=
  get i 8

private def mfixU (i : I) : Lin (high i) (high i) :=
  get i 9

private def mfixP (i : I) : Lin (high i) (high i) :=
  get i 10

private def mfixQ (i : I) : Lin (high i) (high i) :=
  get i 11

private def mfixI (i : I) : Lin (high i) (high i) :=
  get i 12

private def mnormB (i : I) : Lin (high i) (high i) :=
  get i 13

private def mnormU (i : I) : Lin (high i) (high i) :=
  get i 14

private def mnormP (i : I) : Lin (high i) (high i) :=
  get i 15

private def mnormQ (i : I) : Lin (high i) (high i) :=
  get i 16

private def mnormI (i : I) : Lin (high i) (high i) :=
  get i 17

private def moldB (i : I) : Lin (low i) (low i) :=
  get i 18

private def moldU (i : I) : Lin (high i) (low i) :=
  get i 19

private def moldP (i : I) : Lin (low i) (low i) :=
  get i 20

private def moldQ (i : I) : Lin (low i) (high i) :=
  get i 21

private def moldI (i : I) : Lin (low i) (low i) :=
  get i 22

private def mlowTo (i : I) : Lin (low i) (low i) :=
  get i 23

private def mlowFrom (i : I) : Lin (low i) (low i) :=
  get i 24

private def mFC (i : I) : Lin (high i) (high i) :=
  get i 25

private def mFneed (i : I) : Lin (high i) (high i + low i) :=
  get i 26

private def mFsection (i : I) : Lin (high i + low i) (high i) :=
  get i 27

private def mFV (i : I) : Lin (high i) (high i) :=
  get i 28

private def mFVi (i : I) : Lin (high i) (high i) :=
  get i 29

private def mFright (i : I) : Lin (high i) (high i) :=
  get i 30

private def mFrInv (i : I) : Lin (high i) (high i) :=
  get i 31

private def mFG (i : I) : Lin (high i) (high i + low i) :=
  get i 32

private def mHC (i : I) : Lin (high i) (high i) :=
  get i 33

private def mHneed (i : I) : Lin (high i) (high i + high i) :=
  get i 34

private def mHsection (i : I) : Lin (high i + high i) (high i) :=
  get i 35

private def mHV (i : I) : Lin (high i) (high i) :=
  get i 36

private def mHVi (i : I) : Lin (high i) (high i) :=
  get i 37

private def mHright (i : I) : Lin (high i) (high i) :=
  get i 38

private def mHrInv (i : I) : Lin (high i) (high i) :=
  get i 39

private def mHG (i : I) : Lin (high i) (high i + high i) :=
  get i 40

private def mRC (i : I) : Lin (high i) (high i) :=
  get i 41

private def mRneed (i : I) : Lin (high i) (high i) :=
  get i 42

private def mRsection (i : I) : Lin (high i) (high i) :=
  get i 43

private def mRV (i : I) : Lin (high i) (high i) :=
  get i 44

private def mRVi (i : I) : Lin (high i) (high i) :=
  get i 45

private def mRright (i : I) : Lin (high i) (high i) :=
  get i 46

private def mRrInv (i : I) : Lin (high i) (high i) :=
  get i 47

private def mRG (i : I) : Lin (high i) (high i) :=
  get i 48

private def df (i : I) (j : Fin (high i)) : ℕ :=
  if j.val < high i - lower i then 1 else p i

private def dr (j : Fin (high 3)) : ℕ :=
  if j.val < 6 then 1 else if j.val < 12 then 3 else 9

private def fixSol (i : I) : Solver (high i) (high i) :=
  ⟨mfixB i, mfixU i, mfixP i, mfixQ i, mfixI i⟩

private def fixOK (i : I) : Prop :=
  validSolver (mT i) (mD i) (mann i) (N i) (fixSol i)

private instance instfixOK (i : I) : Decidable (fixOK i) := by
  unfold fixOK validSolver
  infer_instance

private lemma fixCheck0 : fixOK 0 := by decide +kernel

private lemma fixCheck1 : fixOK 1 := by decide +kernel

private lemma fixCheck2 : fixOK 2 := by decide +kernel

private lemma fixCheck3 : fixOK 3 := by decide +kernel

private lemma fixCheck4 : fixOK 4 := by decide +kernel

private lemma fixCheck5 : fixOK 5 := by decide +kernel

private lemma fixCheck (i : I) : fixOK i := by
  fin_cases i
  · exact fixCheck0
  · exact fixCheck1
  · exact fixCheck2
  · exact fixCheck3
  · exact fixCheck4
  · exact fixCheck5

private def normSol (i : I) : Solver (high i) (high i) :=
  ⟨mnormB i, mnormU i, mnormP i, mnormQ i, mnormI i⟩

private def normOK (i : I) : Prop :=
  validSolver (mnorm i) (mD i) (mann i) (N i) (normSol i)

private instance instnormOK (i : I) : Decidable (normOK i) := by
  unfold normOK validSolver; infer_instance

private lemma normCheck0 : normOK 0 := by decide +kernel

private lemma normCheck1 : normOK 1 := by decide +kernel

private lemma normCheck2 : normOK 2 := by decide +kernel

private lemma normCheck3 : normOK 3 := by decide +kernel

private lemma normCheck4 : normOK 4 := by decide +kernel

private lemma normCheck5 : normOK 5 := by decide +kernel

private lemma normCheck (i : I) : normOK i := by
  fin_cases i
  · exact normCheck0
  · exact normCheck1
  · exact normCheck2
  · exact normCheck3
  · exact normCheck4
  · exact normCheck5

private def oldSol (i : I) : Solver (high i) (low i) :=
  ⟨moldB i, moldU i, moldP i, moldQ i, moldI i⟩

private def oldOK (i : I) : Prop :=
  validSolver (mP0 i) (mD i) (mann i) (N i) (oldSol i)

private instance instoldOK (i : I) : Decidable (oldOK i) := by
  unfold oldOK validSolver
  infer_instance

private lemma oldCheck0 : oldOK 0 := by decide +kernel

private lemma oldCheck1 : oldOK 1 := by decide +kernel

private lemma oldCheck2 : oldOK 2 := by decide +kernel

private lemma oldCheck3 : oldOK 3 := by decide +kernel

private lemma oldCheck4 : oldOK 4 := by decide +kernel

private lemma oldCheck5 : oldOK 5 := by decide +kernel

private lemma oldCheck (i : I) : oldOK i := by
  fin_cases i
  · exact oldCheck0
  · exact oldCheck1
  · exact oldCheck2
  · exact oldCheck3
  · exact oldCheck4
  · exact oldCheck5

private def smithF (i : I) : Prop :=
  isSmith (high i + low i) (high i) (mfixB i) (mFG i) (mFC i) (mFneed i) (mFsection i)
    (mFV i) (mFVi i) (mFright i) (mFrInv i) (df i)

private instance instSmithF (i : I) : Decidable (smithF i) := by
  unfold smithF isSmith
  infer_instance

private lemma smithF0 : smithF 0 := by decide +kernel

private lemma smithF1 : smithF 1 := by decide +kernel

private lemma smithF2 : smithF 2 := by decide +kernel

private lemma smithF3 : smithF 3 := by decide +kernel

private lemma smithF4 : smithF 4 := by decide +kernel

private lemma smithF5 : smithF 5 := by decide +kernel

private lemma checkedF (i : I) : smithF i := by
  fin_cases i
  · exact smithF0
  · exact smithF1
  · exact smithF2
  · exact smithF3
  · exact smithF4
  · exact smithF5

private def smithH (i : I) : Prop :=
  isSmith (high i + high i) (high i) (mnormB i) (mHG i) (mHC i) (mHneed i) (mHsection i)
    (mHV i) (mHVi i) (mHright i) (mHrInv i) (df i)

private instance instSmithH (i : I) : Decidable (smithH i) := by
  unfold smithH isSmith
  infer_instance

private lemma smithH0 : smithH 0 := by decide +kernel

private lemma smithH1 : smithH 1 := by decide +kernel

private lemma smithH2 : smithH 2 := by decide +kernel

private lemma smithH3 : smithH 3 := by decide +kernel

private lemma smithH4 : smithH 4 := by decide +kernel

private lemma smithH5 : smithH 5 := by decide +kernel

private lemma checkedH (i : I) : smithH i := by
  fin_cases i
  · exact smithH0
  · exact smithH1
  · exact smithH2
  · exact smithH3
  · exact smithH4
  · exact smithH5

private lemma fixedProfile :
    isSmith (high 3) (high 3) (mfixB 3) (mRG 3) (mRC 3) (mRneed 3) (mRsection 3) (mRV 3)
      (mRVi 3) (mRright 3) (mRrInv 3) (dr) :=
  by unfold isSmith; decide +kernel

private def rels (i : I) : Prop :=
  moldB i = prod (mlowD i) (mlowTo i) ∧ mlowD i = prod (moldB i) (mlowFrom i)

private instance instOldRels (i : I) : Decidable (rels i) := by
  unfold rels
  infer_instance

private lemma oldRels : ∀ i : I, rels i := by decide +kernel

private def word (p m k r : ℕ) : ℤ :=
  let s := m / p
  let a := k % m
  if a < (p - 1) * s then if a = r then 1 else 0 else if r % s = a % s then -1 else 0

private def diff (p m r c : ℕ) : ℤ :=
  ∑ j : Fin (p - 1),
    ((m / p * (j.val + 1) : ℕ) : ℤ) * word p m (m / p * (j.val + 1) - 1 + c) r

private def auto (p n q r c : ℕ) : ℤ :=
  (((1 + n) ^ q : ℕ) : ℤ) * word p (p * n) ((1 + n) ^ q * c) r

private def cell (M : Lin m n) (r : Fin m) (c : Fin n) : ℤ :=
  value (fun j => if j = c then 1 else 0) (M r)

private def matAct (M : Lin m n) : Matrix (Fin m) (Fin n) ℤ :=
  cell M

private lemma matrixAct (M : Lin m n) (x : Vec n) : matAct M *ᵥ x = act M x := by
  funext j; exact (valueTotal x (M j)).symm

private def numeric (i : I) : Prop :=
  (∀ r c, cell (mD i) r c = diff (p i) (N i) r.val c.val) ∧
    (∀ r c, cell (mlowD i) r c = diff (p i) (lower i) r.val c.val) ∧
      (∀ r c, cell (mP0 i) r c = (p i : ℤ) * word (p i) (N i) (p i * c.val) r.val) ∧
        (∀ r c,
            cell (mT i) r c =
              auto (p i) (lower i) 1 r.val c.val - (if r = c then 1 else 0)) ∧
          (∀ r c,
            cell (mnorm i) r c = ∑ q : Fin (p i), auto (p i) (lower i) q.val r.val c.val)

private instance instNumeric (i : I) : Decidable (numeric i) := by
  unfold numeric
  infer_instance

private lemma model : ∀ i : I, numeric i := by decide +kernel

private def join {a b : ℕ} (u : Row a) (v : Row b) : Row (a + b) :=
  u.map (fun j => (Fin.castAdd b j.1, j.2)) ++ v.map (fun j => (Fin.natAdd a j.1, j.2))

private lemma valueJoin {a b : ℕ} (x : Vec a) (y : Vec b) (u : Row a) (v : Row b) :
    value (Fin.addCases x y) (join u v) = value x u + value y v := by
  induction u with
  | nil =>
    simp only [join, List.map_nil, List.nil_append, value, zero_add]
    induction v with
    | nil => rfl
    | cons z t ih =>
      obtain ⟨j, c⟩ := z
      simp only [List.map_cons, value, Fin.addCases_right, ih]
  | cons z u ih =>
    obtain ⟨j, c⟩ := z
    change
      c * Fin.addCases x y (Fin.castAdd b j) + value (Fin.addCases x y) (join u v) = _
    rw [Fin.addCases_left, ih, value]; ring

private lemma joined :
    ∀ i : I,
      (∀ r, mFG i r = join (mD i r) (mP0 i r)) ∧
        (∀ r, mHG i r = join (mD i r) (mT i r)) :=
  by decide +kernel

private lemma jointImage {a b₁ b₂ : ℕ} (G : Lin a (b₁ + b₂)) (D : Lin a b₁) (P : Lin a b₂)
    (eq : ∀ r, G r = join (D r) (P r)) (y : Vec a) :
    (∃ u, act G u = y) ↔ ∃ u v, act D u + act P v = y := by
  have ev (u : Vec b₁) (v : Vec b₂) : act G (Fin.addCases u v) = act D u + act P v := by
    funext r; change value _ (G r) = _; rw [eq, valueJoin]; rfl
  constructor
  · rintro ⟨u, rfl⟩; let x (j : Fin b₁) := u (Fin.castAdd b₂ j)
    let z (j : Fin b₂) := u (Fin.natAdd b₁ j)
    have e : Fin.addCases x z = u :=
      funext
        (Fin.addCases (fun _ => Fin.addCases_left ..) (fun _ => Fin.addCases_right ..))
    exact ⟨x, z, (ev x z).symm.trans (congrArg _ e)⟩
  · rintro ⟨u, v, rfl⟩; exact ⟨_, ev u v⟩

private lemma contained {a b c : ℕ} (D : Lin a b) (P : Lin a c)
    (G : Lin a (b + c)) (B : Lin a a) (J : Lin a (b + c))
    (h : G = prod B J) (rows : ∀ r, G r = join (D r) (P r)) (u : Vec b) (v : Vec c) :
    ∃ w, act B w = act D u + act P v := by
  obtain ⟨x, hx⟩ := (jointImage G D P rows _).mpr ⟨u, v, rfl⟩
  rw [h, actProd] at hx
  exact ⟨_, hx⟩

private def stepModel (i : I) : Prop :=
  let A := mD i
  let D := mlowD i
  let P := mP0 i
  let T := mT i
  let H := mnorm i
  let BF := toHom (mfixB i)
  let BH := toHom (mnormB i)
  let v := Vec (high i)
  (∀ x, (∃ y, act P x = act A y) ↔ ∃ y, act D y = x) ∧
    Function.Injective BF ∧
      Function.Injective BH ∧
        (∀ x, (∃ y, act T x = act A y) ↔ ∃ z, BF z = x) ∧
          (∀ x, (∃ y, act H x = act A y) ↔ ∃ z, BH z = x) ∧
            (∃ f g : v →+ (∀ j : Fin (high i), ZMod (df i j)),
                Function.Surjective f ∧
                  Function.Surjective g ∧
                    (∀ x, f x = 0 ↔ ∃ u v, act A u + act P v = BF x) ∧
                      (∀ x, g x = 0 ↔ ∃ u v, act A u + act T v = BH x)) ∧
              (i = 3 →
                ∃ f :
                  v →+
                    (∀ j : Fin (high i),
                      ZMod (if j.val < 6 then 1 else if j.val < 12 then 3 else 9)),
                  Function.Surjective f ∧ ∀ x, f x = 0 ↔ ∃ a, act A a = BF x)

private lemma classify (i : I) : stepModel i := by
  have h : 0 < N i := by fin_cases i <;> decide
  have z := preimage h (oldSol i) (oldCheck i)
  have f := preimage h (fixSol i) (fixCheck i)
  have g := preimage h (normSol i) (normCheck i); have ro := oldRels i
  have ff := smithExact _ _ _ _ _ _ _ _ _ _ f.1 (checkedF i)
  have gg := smithExact _ _ _ _ _ _ _ _ _ _ g.1 (checkedH i)
  refine
    ⟨?_, f.1, g.1, f.2, g.2,
      ⟨_, _, ff.1, gg.1, fun x => (ff.2 x).trans (jointImage _ _ _ (joined i).1 _),
        fun x => (gg.2 x).trans (jointImage _ _ _ (joined i).2 _)⟩,
      ?_⟩
  · intro x; rw [z.2]; change (∃ v, act (moldB i) v = x) ↔ ∃ v, act (mlowD i) v = x
    constructor
    · rintro ⟨v, rfl⟩; exact ⟨act (mlowTo i) v, by rw [ro.1, actProd]⟩
    · rintro ⟨v, rfl⟩; exact ⟨act (mlowFrom i) v, by rw [ro.2, actProd]⟩
  · rintro rfl; have e : mRG 3 = mD 3 := by decide +kernel
    have c := smithExact _ _ _ _ _ _ _ _ _ _ f.1 fixedProfile; rw [e] at c; exact ⟨_, c⟩

/-- **Descent defects of cyclotomic logarithmic differentials, as integer lattices.**
Take $(p,n)$ to be $(2,4)$, $(2,8)$, $(3,3)$, $(3,9)$, $(5,5)$ or $(7,7)$ and $N=pn$, so the
steps are $4\to8$, $8\to16$, $3\to9$, $9\to27$, $5\to25$ and $7\to49$. Let $e$ and $l$ be the
sizes of the power bases for $N$ and $n$. The statement builds integer matrices from the
reduction of $X^k$ modulo $X^m-1$ and $\Phi_m(X)=\sum_{j<p}X^{jm/p}$ in the basis
$1,X,\ldots,X^{\varphi(m)-1}$: $A$ ($e\times e$) and $D$ ($l\times l$) multiply by $\Phi'_N$ and
$\Phi'_n$; $P$ ($e\times l$) sends $f(X)$ to $pf(X^p)$; $S_a$ sends $X^c$ to
$(1+n)^aX^{(1+n)^ac}$; $T=S_1-1$ and $H=\sum_{a<p}S_a$. Then:
- $Px\in A\mathbf Z^e$ exactly when $x\in D\mathbf Z^l$;
- there are injective additive maps $B,C:\mathbf Z^e\to\mathbf Z^e$ with images
  $\{x : Tx\in A\mathbf Z^e\}$ and $\{x : Hx\in A\mathbf Z^e\}$, containing
  $A\mathbf Z^e+P\mathbf Z^l$ and $A\mathbf Z^e+T\mathbf Z^e$ respectively;
- the quotients of $\mathbf Z^e$ by the preimages of these two sums under $B$ and $C$ are both
  isomorphic to $(\mathbf Z/p)^n$;
- at $9\to27$, the quotient of $\mathbf Z^e$ by the preimage of $A\mathbf Z^e$ under $B$ is
  isomorphic to $(\mathbf Z/3)^6\oplus(\mathbf Z/9)^6$.

Reading, not proved here: with $O_m=\mathbf Z[\zeta_m]$ and
$M_m=O_m/(\Phi'_m(\zeta_m))\,d\log\zeta_m$, the matrices are meant as multiplication by
$\Phi'_m(\zeta_m)$, the inclusion and $\sigma-1$, for $\sigma:\zeta_{pn}\mapsto\zeta_{pn}^{1+n}$,
in the power basis. Read that way, $M_n$ injects into $M_{pn}^{\sigma}$, and
$M_{pn}^{\sigma}/M_n$ and $\ker(1+\sigma+\cdots+\sigma^{p-1})/(\sigma-1)M_{pn}$ are both
$(\mathbf Z/p)^n$. The link from these matrices to $\mathbf Z[\zeta_m]$ is not formalized.

Source: Bhargav Bhatt,
[The Hodge–Tate decomposition via perfectoid spaces](https://swc-math.github.io/aws/2017/2017BhattNotes.pdf#page=11),
Arizona Winter School 2017 lecture notes, March 9, 2017, §2.3, Theorem 2.3.1 and its
construction, printed p. 10; also Example 3.1.3, p. 16. The cyclotomic logarithmic differential
is the input. The finite injectivity and quotient calculations are derived here. -/
public theorem descent_defects_of_logarithmic_differentials_at_six_cyclotomic_steps
    (i : Fin 6) :
    let p := (![1, 1, 2, 2, 4, 6] : Fin 6 → ℕ) i + 1
    let n := (![3, 7, 2, 8, 4, 6] : Fin 6 → ℕ) i + 1
    let N := p * n
    let l := (![1, 3, 1, 5, 3, 5] : Fin 6 → ℕ) i + 1
    let e := (![3, 7, 5, 17, 19, 41] : Fin 6 → ℕ) i + 1
    let L := Fin l → ℤ
    let E := Fin e → ℤ
    let w (m k r : ℕ) : ℤ :=
      let s := m / p
      let a := k % m
      if a < (p - 1) * s then if a = r then 1 else 0 else if r % s = a % s then -1 else 0
    let d (m r c : ℕ) : ℤ :=
      ∑ j : Fin (p - 1),
        ((m / p * (j.val + 1) : ℕ) : ℤ) * w m (m / p * (j.val + 1) - 1 + c) r
    let s (a r c : ℕ) : ℤ := (((1 + n) ^ a : ℕ) : ℤ) * w N ((1 + n) ^ a * c) r
    let A : Matrix (Fin e) (Fin e) ℤ := fun r c => d N r.val c.val
    let D : Matrix (Fin l) (Fin l) ℤ := fun r c => d n r.val c.val
    let P : Matrix (Fin e) (Fin l) ℤ := fun r c => (p : ℤ) * w N (p * c.val) r.val
    let T : Matrix (Fin e) (Fin e) ℤ := fun r c =>
      s 1 r.val c.val - (if r = c then 1 else 0)
    let H : Matrix (Fin e) (Fin e) ℤ := fun r c => ∑ a : Fin p, s a.val r.val c.val
    let K := ∀ j : Fin e, ZMod (if j.val < e - n then 1 else p)
    (∀ x : L, (∃ y : E, P *ᵥ x = A *ᵥ y) ↔ ∃ v : L, D *ᵥ v = x) ∧
      ∃ B C : E →+ E,
        (∀ u v, ∃ w, B w = A *ᵥ u + P *ᵥ v) ∧
        (∀ u v, ∃ w, C w = A *ᵥ u + T *ᵥ v) ∧
        Function.Injective B ∧
          Function.Injective C ∧
            (∀ x : E, (∃ y, T *ᵥ x = A *ᵥ y) ↔ ∃ z, B z = x) ∧
              (∀ x : E, (∃ y, H *ᵥ x = A *ᵥ y) ↔ ∃ z, C z = x) ∧
                (∃ f g : E →+ K,
                    Function.Surjective f ∧
                      Function.Surjective g ∧
                        (∀ x, f x = 0 ↔ ∃ u v, A *ᵥ u + P *ᵥ v = B x) ∧
                          (∀ x, g x = 0 ↔ ∃ u v, A *ᵥ u + T *ᵥ v = C x)) ∧
                  (i = 3 →
                    ∃ f :
                      E →+
                        (∀ j : Fin e,
                          ZMod (if j.val < 6 then 1 else if j.val < 12 then 3 else 9)),
                      Function.Surjective f ∧ ∀ x, f x = 0 ↔ ∃ a, A *ᵥ a = B x) := by
  intro p n N l e L E w d s A D P T H K
  have a : A = matAct (mD i) := Matrix.ext fun r c => ((model i).1 r c).symm
  have d' : D = matAct (mlowD i) := Matrix.ext fun r c => ((model i).2.1 r c).symm
  have p' : P = matAct (mP0 i) := Matrix.ext fun r c => ((model i).2.2.1 r c).symm
  have t' : T = matAct (mT i) := Matrix.ext fun r c => ((model i).2.2.2.1 r c).symm
  have h' : H = matAct (mnorm i) := Matrix.ext fun r c => ((model i).2.2.2.2 r c).symm
  have pa (x : L) : P *ᵥ x = act (mP0 i) x :=
    (congrArg (fun M => M *ᵥ x) p').trans (matrixAct _ x)
  have la (x : L) : D *ᵥ x = act (mlowD i) x :=
    (congrArg (fun M => M *ᵥ x) d').trans (matrixAct _ x)
  have ua (x : E) : A *ᵥ x = act (mD i) x :=
    (congrArg (fun M => M *ᵥ x) a).trans (matrixAct _ x)
  have na (x : E) : H *ᵥ x = act (mnorm i) x :=
    (congrArg (fun M => M *ᵥ x) h').trans (matrixAct _ x)
  have ta (x : E) : T *ᵥ x = act (mT i) x :=
    (congrArg (fun M => M *ᵥ x) t').trans (matrixAct _ x)
  simp only [pa, la, ua, na, ta]; have z := classify i
  exact ⟨z.1, toHom (mfixB i), toHom (mnormB i),
    contained _ _ _ _ _ (checkedF i).1 (joined i).1,
    contained _ _ _ _ _ (checkedH i).1 (joined i).2, z.2⟩


end CyclotomicDifferentialDescent

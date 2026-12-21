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

/-
Matrix tables. Each table is an integer matrix stored by rows, as read by `get`: row `r` lists the
pairs `(c, M r c)` over its nonzero entries, in increasing column order. The tables `DAt<i>`,
`lowDAt<i>`, `P0At<i>`, `sigAt<i>`, `TAt<i>` and `normAt<i>` are the matrices of the statement
($A$, $D$, $P$, $S_1$, $T$, $H$), checked entry by entry in `numeric`; `annAt<i>` and
`lowInvAt<i>` are $N A^{-1}$ and $n D^{-1}$; `FGAt<i>`, `HGAt<i>` and `RGAt<i>` are the joined
matrices checked in `joined` (and $A$ itself at step 3). The other tables are certificates:
`fix`, `norm` and `old` are the `Solver`s for $T$, $H$ and $P$ checked by `validSolver` (`B` a
basis of the preimage lattice, `U` with $MB=AU$, `I`$=NB^{-1}$, and `P`, `Q` expressing $NB^{-1}$
through $N$ and `ann`); `lowTo` and `lowFrom` relate `oldB` and $D$ (`rels`); and the `F`, `H`, `R`
families are the Smith data checked by `isSmith` (the lattice basis `C`, the coefficients `need`
and `section`, and unimodular `V`, `Vi`, `right`, `rInv` with $V\,C\,W$ diagonal). The kernel
re-checks every table (`model`, `joined`, `fixCheck`, `normCheck`, `oldCheck`, `oldRels`,
`checkedF`, `checkedH`, `fixedProfile`), so correctness does not depend on how the tables were
made. The Python 3 program below, saved to a file and run with no arguments, prints exactly these
definitions; run with `--check <this file>` it compares them with the file and prints `OK`. It also
checks in Python the properties listed above.

#!/usr/bin/env python3
"""Regenerate the matrix tables of
DescentDefectsOfLogarithmicDifferentialsAtSixCyclotomicSteps.lean.

A table is an integer matrix stored by rows; row r is the list of pairs (c, M[r][c]) over the
nonzero entries, in increasing column order, as read by `get`. For step i the module uses
p, n = lower, N = p n, l = low (size of the power basis for n) and e = high (for N).

Model tables (fixed by the definitions checked in `numeric` and `joined`):
  D     e x e   cell (r, c) = diff p N r c          (multiplication by Phi'_N)
  lowD  l x l   cell (r, c) = diff p n r c          (multiplication by Phi'_n)
  P0    e x l   cell (r, c) = p word p N (p c) r    (f(X) to p f(X^p))
  sig   e x e   cell (r, c) = auto p n 1 r c        (S_1)
  T     e x e   S_1 - 1
  norm  e x e   sum over a < p of auto p n a r c    (H)
  ann   e x e   N D^-1;   lowInv  l x l   n lowD^-1
  FG = join(D, P0) (e x (e+l)),  HG = join(D, T) (e x 2e),  RG = D (step 3 only).
Certificate tables (any integer matrices with the checked properties; computed below):
  fix*, norm*, old*: a `Solver` for T, H and P0 against D, checked by `validSolver`:
      B is a basis (columns, Hermite form) of {x : M x = D y for some y}; U = D^-1 M B;
      I = N B^-1; P and Q satisfy N B P + B Q ann M = N.
  lowTo = lowD^-1 oldB and lowFrom = oldB^-1 lowD (checked by `rels`).
  F*, H*, R*: Smith data for G = FG, HG, RG relative to B = fixB, normB, fixB (`isSmith`):
      C is the Hermite basis of the column lattice of B^-1 G, `section` the first columns of the
      unimodular transform with B^-1 G section = C, `need` = C^-1 B^-1 G, and V C W is the
      diagonal of invariant factors in increasing order, with V^-1 = Vi and W^-1 = rInv
      (`right` is W).
Tables of step i other than 3 have empty R* tables.

Usage: python3 <this program> [--check FILE]
Without --check it prints the Lean definitions; with --check it compares them with FILE and
prints OK.
"""
import re
import sys
from fractions import Fraction
from math import gcd

PS = [2, 2, 3, 3, 5, 7]
LOWER = [4, 8, 3, 9, 5, 7]
LOW = [2, 4, 2, 6, 4, 6]
HIGH = [4, 8, 6, 18, 20, 42]
NAMES = ["D", "ann", "lowD", "T", "sig", "norm", "P0", "lowInv", "fixB", "fixU", "fixP",
         "fixQ", "fixI", "normB", "normU", "normP", "normQ", "normI", "oldB", "oldU", "oldP",
         "oldQ", "oldI", "lowTo", "lowFrom", "FC", "Fneed", "Fsection", "FV", "FVi", "Fright",
         "FrInv", "FG", "HC", "Hneed", "Hsection", "HV", "HVi", "Hright", "HrInv", "HG", "RC",
         "Rneed", "Rsection", "RV", "RVi", "Rright", "RrInv", "RG"]


def word(p, m, k, r):
    s = m // p
    a = k % m
    if a < (p - 1) * s:
        return 1 if a == r else 0
    return -1 if r % s == a % s else 0


def diff(p, m, r, c):
    return sum((m // p * (j + 1)) * word(p, m, m // p * (j + 1) - 1 + c, r) for j in range(p - 1))


def auto(p, n, q, r, c):
    return (1 + n) ** q * word(p, p * n, (1 + n) ** q * c, r)


def mat(rows, cols, f):
    return [[f(r, c) for c in range(cols)] for r in range(rows)]


def mul(a, b):
    return [[sum(x * b[k][j] for k, x in enumerate(row) if x) for j in range(len(b[0]))]
            for row in a]


def ident(n):
    return [[int(r == c) for c in range(n)] for r in range(n)]


def scal(t, a):
    return [[t * x for x in row] for row in a]


def inverse(a):
    """Exact inverse over the rationals."""
    n = len(a)
    m = [[Fraction(x) for x in row] + [Fraction(int(r == c)) for c in range(n)]
         for r, row in enumerate(a)]
    for c in range(n):
        piv = next(r for r in range(c, n) if m[r][c] != 0)
        m[c], m[piv] = m[piv], m[c]
        inv = 1 / m[c][c]
        m[c] = [x * inv for x in m[c]]
        for r in range(n):
            if r != c and m[r][c] != 0:
                f = m[r][c]
                m[r] = [x - f * y for x, y in zip(m[r], m[c])]
    return [row[n:] for row in m]


def integral(a):
    assert all(x.denominator == 1 for row in a for x in row)
    return [[int(x) for x in row] for row in a]


def transpose(a):
    return [list(r) for r in zip(*a)]


def col_hermite(k):
    """Column Hermite form: k U = [C | 0] with U unimodular, C lower triangular, positive
    diagonal and entries left of the diagonal reduced into [0, diagonal). Returns C, U."""
    rows, cols = len(k), len(k[0])
    a = [list(r) for r in k]
    u = ident(cols)

    def colop(i, j, t):  # column i += t * column j
        for r in range(rows):
            a[r][i] += t * a[r][j]
        for r in range(cols):
            u[r][i] += t * u[r][j]

    def swap(i, j):
        for r in range(rows):
            a[r][i], a[r][j] = a[r][j], a[r][i]
        for r in range(cols):
            u[r][i], u[r][j] = u[r][j], u[r][i]

    def neg(i):
        for r in range(rows):
            a[r][i] = -a[r][i]
        for r in range(cols):
            u[r][i] = -u[r][i]

    piv = 0
    for r in range(rows):
        if piv >= cols:
            break
        while True:
            nz = [c for c in range(piv, cols) if a[r][c] != 0]
            if not nz:
                break
            c0 = min(nz, key=lambda c: abs(a[r][c]))
            if c0 != piv:
                swap(c0, piv)
            done = True
            for c in range(piv + 1, cols):
                if a[r][c] != 0:
                    colop(c, piv, -(a[r][c] // a[r][piv]))
                    if a[r][c] != 0:
                        done = False
            if done:
                break
        if a[r][piv] == 0:
            continue
        if a[r][piv] < 0:
            neg(piv)
        for c in range(piv):
            colop(c, piv, -(a[r][c] // a[r][piv]))
        piv += 1
    assert piv == rows, "not full rank"
    return [row[:rows] for row in a], u


def smith(c):
    """V c W = diag(d) with d increasing under divisibility; returns d, V, V^-1, W, W^-1."""
    n = len(c)
    a = [list(r) for r in c]
    v, vi, w, wi = ident(n), ident(n), ident(n), ident(n)

    def rowop(i, j, t):  # row i += t row j
        a[i] = [x + t * y for x, y in zip(a[i], a[j])]
        v[i] = [x + t * y for x, y in zip(v[i], v[j])]
        for r in range(n):
            vi[r][j] -= t * vi[r][i]

    def colop(i, j, t):  # column i += t column j
        for r in range(n):
            a[r][i] += t * a[r][j]
            w[r][i] += t * w[r][j]
        wi[j] = [x - t * y for x, y in zip(wi[j], wi[i])]

    def rswap(i, j):
        a[i], a[j] = a[j], a[i]
        v[i], v[j] = v[j], v[i]
        for r in range(n):
            vi[r][i], vi[r][j] = vi[r][j], vi[r][i]

    def cswap(i, j):
        for r in range(n):
            a[r][i], a[r][j] = a[r][j], a[r][i]
            w[r][i], w[r][j] = w[r][j], w[r][i]
        wi[i], wi[j] = wi[j], wi[i]

    def rneg(i):
        a[i] = [-x for x in a[i]]
        v[i] = [-x for x in v[i]]
        for r in range(n):
            vi[r][i] = -vi[r][i]

    for t in range(n):
        while True:
            nz = [(abs(a[r][c]), r, c) for r in range(t, n) for c in range(t, n) if a[r][c]]
            if not nz:
                break
            _, r0, c0 = min(nz)
            rswap(t, r0)
            cswap(t, c0)
            clean = True
            for r in range(t + 1, n):
                if a[r][t]:
                    rowop(r, t, -(a[r][t] // a[t][t]))
                    clean &= a[r][t] == 0
            for c in range(t + 1, n):
                if a[t][c]:
                    colop(c, t, -(a[t][c] // a[t][t]))
                    clean &= a[t][c] == 0
            if not clean:
                continue
            bad = [(r, c) for r in range(t + 1, n) for c in range(t + 1, n)
                   if a[r][c] % a[t][t]]
            if bad:
                rowop(t, bad[0][0], 1)
                continue
            break
        if a[t][t] < 0:
            rneg(t)
    d = [a[t][t] for t in range(n)]
    nzd = [x for x in d if x]
    assert all(x != 0 for x in d[:len(nzd)])
    assert all(a[r][c] == 0 for r in range(n) for c in range(n) if r != c)
    return d, v, vi, w, wi


def solver(m, d, ann, big):
    """B, U, P, Q, I with M B = D U, I B = N, N B P + B Q ann M = N."""
    cols = len(m[0])
    mm = mul(ann, m)
    # L = {x : mm x = 0 mod N}: Hermite basis of the lattice spanned by N e_j and the
    # kernel directions, from the Smith form of mm completed to a square matrix.
    size = max(len(mm), cols)
    sq = [row + [0] * (size - cols) for row in mm] + [[0] * size] * (size - len(mm))
    dd, x, xi, y, yi = smith_rect(sq)
    gens = [[y[r][j] * (big // gcd(dd[j], big)) for j in range(cols)] for r in range(cols)]
    b, _ = col_hermite(gens)
    u = integral(mul(inverse(d), mul(m, b)))
    inv = integral(scal(big, inverse(b)))
    q = solve_q(mm, inv, big, cols)
    pq = [[inv[r][c] - sum(q[r][k] * mm[k][c] for k in range(len(mm))) for c in range(cols)]
          for r in range(cols)]
    assert all(z % big == 0 for row in pq for z in row)
    p = [[z // big for z in row] for row in pq]
    return b, u, p, q, inv


def smith_rect(sq):
    return smith(sq)


def solve_q(mm, inv, big, cols):
    """Q (cols x rows of mm) with Q mm = inv modulo N."""
    rows = len(mm)
    size = max(rows, cols)
    sq = [row + [0] * (size - cols) for row in mm] + [[0] * size] * (size - rows)
    dd, x, xi, y, yi = smith_rect(sq)
    # Q mm = inv  <=>  (Q x^-1) S = inv y  (restricted to the real columns)
    target = [row + [0] * (size - cols) for row in inv]
    r = mul(target, y)
    qp = [[0] * size for _ in range(cols)]
    for j in range(size):
        g = gcd(dd[j], big)
        for i in range(cols):
            assert r[i][j] % g == 0
            if dd[j]:
                qp[i][j] = (r[i][j] // g) * pow(dd[j] // g, -1, big // g) % (big // g)
    q = mul(qp, x)
    q = [[((z + big // 2) % big) - big // 2 for z in row[:rows]] for row in q]
    return q


def tables(i):
    p, n, l, e = PS[i], LOWER[i], LOW[i], HIGH[i]
    big = p * n
    t = {}
    t["D"] = mat(e, e, lambda r, c: diff(p, big, r, c))
    t["lowD"] = mat(l, l, lambda r, c: diff(p, n, r, c))
    t["P0"] = mat(e, l, lambda r, c: p * word(p, big, p * c, r))
    t["sig"] = mat(e, e, lambda r, c: auto(p, n, 1, r, c))
    t["T"] = mat(e, e, lambda r, c: auto(p, n, 1, r, c) - int(r == c))
    t["norm"] = mat(e, e, lambda r, c: sum(auto(p, n, q, r, c) for q in range(p)))
    t["ann"] = integral(scal(big, inverse(t["D"])))
    t["lowInv"] = integral(scal(n, inverse(t["lowD"])))
    for name, m in (("fix", t["T"]), ("norm", t["norm"]), ("old", t["P0"])):
        b, u, pp, q, inv = solver(m, t["D"], t["ann"], big)
        t[name + "B"], t[name + "U"], t[name + "P"], t[name + "Q"], t[name + "I"] = \
            b, u, pp, q, inv
    t["lowTo"] = integral(mul(inverse(t["lowD"]), t["oldB"]))
    t["lowFrom"] = integral(mul(inverse(t["oldB"]), t["lowD"]))
    t["FG"] = [a + b for a, b in zip(t["D"], t["P0"])]
    t["HG"] = [a + b for a, b in zip(t["D"], t["T"])]
    jobs = [("F", t["FG"], t["fixB"]), ("H", t["HG"], t["normB"])]
    if i == 3:
        t["RG"] = t["D"]
        jobs.append(("R", t["RG"], t["fixB"]))
    for name, g, b in jobs:
        k = integral(mul(inverse(b), g))
        c, u = col_hermite(k)
        t[name + "C"] = c
        t[name + "section"] = [row[:e] for row in u]
        t[name + "need"] = integral(mul(inverse(c), k))
        d, v, vi, w, wi = smith(c)
        t[name + "V"], t[name + "Vi"], t[name + "right"], t[name + "rInv"] = v, vi, w, wi
        t[name + "diag"] = d
    check(t, i)
    return t


def check(t, i):
    """The properties the kernel checks (`validSolver`, `rels`, `isSmith`)."""
    p, n, e = PS[i], LOWER[i], HIGH[i]
    big = p * n
    for name, m in (("fix", t["T"]), ("norm", t["norm"]), ("old", t["P0"])):
        b, u, pp, q, inv = (t[name + x] for x in "BUPQI")
        k = len(b)
        assert mul(m, b) == mul(t["D"], u)
        assert mul(inv, b) == scal(big, ident(k))
        assert mul(t["ann"], t["D"]) == scal(big, ident(e))
        lhs = mul(scal(big, b), pp)
        rhs = mul(mul(mul(b, q), t["ann"]), m)
        assert [[x + y for x, y in zip(r1, r2)] for r1, r2 in zip(lhs, rhs)] == scal(big, ident(k))
    assert t["oldB"] == mul(t["lowD"], t["lowTo"]) and t["lowD"] == mul(t["oldB"], t["lowFrom"])
    df = [1 if j < e - n else p for j in range(e)]
    dr = [1 if j < 6 else 3 if j < 12 else 9 for j in range(e)]
    jobs = [("F", "fixB", df), ("H", "normB", df)] + ([("R", "fixB", dr)] if i == 3 else [])
    for name, bname, ds in jobs:
        g, b, c = t[name + "G"], t[bname], t[name + "C"]
        h, sec = t[name + "need"], t[name + "section"]
        v, vi, w, wi = t[name + "V"], t[name + "Vi"], t[name + "right"], t[name + "rInv"]
        assert g == mul(b, mul(c, h)) and mul(g, sec) == mul(b, c)
        assert mul(v, vi) == ident(e) == mul(vi, v) and mul(w, wi) == ident(e) == mul(wi, w)
        assert mul(mul(v, c), w) == [[ds[r] if r == cc else 0 for cc in range(e)] for r in range(e)]


def rows(m):
    return [[(c, x) for c, x in enumerate(row) if x] for row in m]


def lean(name, m):
    toks = []
    rws = rows(m)
    for k, row in enumerate(rws):
        parts = [f"({c}, {x})" for c, x in row] or [""]
        parts[0] = "[" + parts[0]
        parts[-1] += "]"
        parts = [x + "," for x in parts[:-1]] + parts[-1:]
        if k + 1 < len(rws):
            parts[-1] += ","
        toks += parts
    out, line = [], "  #["
    for tok in toks:
        sep = "" if line.endswith("[") else " "
        if len(line) + len(sep) + len(tok) + (1 if tok is toks[-1] else 0) > 100:
            out.append(line)
            line, sep = "    ", ""
        line += sep + tok
    out.append(line + "]")
    return f"private def {name} : Array (List (ℕ × ℤ)) :=\n" + "\n".join(out)


def parse(path):
    text = open(path).read()
    got = {}
    pat = r"\nprivate def (\w+At\d) : Array \(List \(ℕ × ℤ\)\) :=\n(.*?)(?=\n\n)"
    for name, body in re.findall(pat, text, re.S):
        inner = body.strip()[2:-1]
        rws = re.findall(r"\[([^\[\]]*)\]", inner)
        got[name] = [[(int(c), int(x)) for c, x in re.findall(r"\((\d+), (-?\d+)\)", r)]
                     for r in rws]
    return got


def main():
    allt = [tables(i) for i in range(6)]
    if len(sys.argv) == 3 and sys.argv[1] == "--check":
        got = parse(sys.argv[2])
        bad = 0
        for i, t in enumerate(allt):
            for name in NAMES:
                want = rows(t[name]) if name in t else []
                if got.get(f"{name}At{i}") != want:
                    bad += 1
                    print("mismatch", f"{name}At{i}")
        print("OK" if bad == 0 else f"{bad} mismatches")
        sys.exit(1 if bad else 0)
    for i, t in enumerate(allt):
        for name in NAMES:
            print(lean(f"{name}At{i}", t.get(name, [])))
            print()


if __name__ == "__main__":
    main()
-/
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
  #[[(0, 1)], [(1, 2), (2, -1)], [(2, 1)], [(0, -1), (3, -1)]]

private def fixQAt0 : Array (List (ℕ × ℤ)) :=
  #[[], [(2, -1), (3, -1)], [], [(0, -1), (1, -1)]]

private def fixIAt0 : Array (List (ℕ × ℤ)) :=
  #[[(0, 8)], [(1, 4)], [(2, 8)], [(3, 4)]]

private def normBAt0 : Array (List (ℕ × ℤ)) :=
  #[[(0, 2)], [(1, 1)], [(2, 2)], [(3, 1)]]

private def normUAt0 : Array (List (ℕ × ℤ)) :=
  #[[(3, -1)], [(0, -3)], [(1, 1)], [(2, -3)]]

private def normPAt0 : Array (List (ℕ × ℤ)) :=
  #[[(0, -1), (3, -1)], [(1, 1)], [(1, -1), (2, 2)], [(3, 1)]]

private def normQAt0 : Array (List (ℕ × ℤ)) :=
  #[[(0, -1), (1, -1)], [], [(2, 1), (3, 1)], []]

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
  #[[(3, 2)], [(0, -1)], [(1, 1)], [(2, -1)], [], [(1, -1)], [], [(3, 1)]]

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
  #[[(0, 8)], [(1, -10)], [(2, 8)], [(3, -10)], [(4, 8)], [(5, -10)], [(6, 8)], [(7, -10)]]

private def sigAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 9)], [(1, -9)], [(2, 9)], [(3, -9)], [(4, 9)], [(5, -9)], [(6, 9)], [(7, -9)]]

private def normAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 10)], [(1, -8)], [(2, 10)], [(3, -8)], [(4, 10)], [(5, -8)], [(6, 10)], [(7, -8)]]

private def P0At1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 2)], [], [(1, 2)], [], [(2, 2)], [], [(3, 2)], []]

private def lowInvAt1 : Array (List (ℕ × ℤ)) :=
  #[[(3, 2)], [(0, -2)], [(1, -2)], [(2, -2)]]

private def fixBAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 4)], [(2, 1)], [(3, 4)], [(4, 1)], [(5, 4)], [(6, 1)], [(7, 4)]]

private def fixUAt1 : Array (List (ℕ × ℤ)) :=
  #[[(7, -5)], [(0, -1)], [(1, 5)], [(2, -1)], [(3, 5)], [(4, -1)], [(5, 5)], [(6, -1)]]

private def fixPAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 4), (2, -3)], [(2, 1)], [(3, 4), (4, -3)], [(4, 1)], [(5, 4), (6, -3)], [(6, 1)],
    [(0, -1), (7, -1)]]

private def fixQAt1 : Array (List (ℕ × ℤ)) :=
  #[[], [(2, -3), (3, -3)], [], [(4, -3), (5, -3)], [], [(6, -3), (7, -3)], [], [(0, -1), (1, -1)]]

private def fixIAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 16)], [(1, 4)], [(2, 16)], [(3, 4)], [(4, 16)], [(5, 4)], [(6, 16)], [(7, 4)]]

private def normBAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 4)], [(1, 1)], [(2, 4)], [(3, 1)], [(4, 4)], [(5, 1)], [(6, 4)], [(7, 1)]]

private def normUAt1 : Array (List (ℕ × ℤ)) :=
  #[[(7, -1)], [(0, -5)], [(1, 1)], [(2, -5)], [(3, 1)], [(4, -5)], [(5, 1)], [(6, -5)]]

private def normPAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, -1), (7, -1)], [(1, 1)], [(1, -3), (2, 4)], [(3, 1)], [(3, -3), (4, 4)], [(5, 1)],
    [(5, -3), (6, 4)], [(7, 1)]]

private def normQAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, -1), (1, -1)], [], [(2, 3), (3, 3)], [], [(4, 3), (5, 3)], [], [(6, 3), (7, 3)], []]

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
  #[[(1, -4), (8, 1)], [(2, -1)], [(3, -4), (9, 1)], [(4, -1)], [(5, -4), (10, 1)], [(6, -1)],
    [(7, -4), (11, 1)], [(0, 1)]]

private def FsectionAt1 : Array (List (ℕ × ℤ)) :=
  #[[(7, 1)], [], [(1, -1)], [], [(3, -1)], [], [(5, -1)], [], [(0, 1)], [(2, 1)], [(4, 1)],
    [(6, 1)]]

private def FVAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)]]

private def FViAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)]]

private def FrightAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)]]

private def FrInvAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)]]

private def FGAt1 : Array (List (ℕ × ℤ)) :=
  #[[(1, -8), (8, 2)], [(2, -8)], [(3, -8), (9, 2)], [(4, -8)], [(5, -8), (10, 2)], [(6, -8)],
    [(7, -8), (11, 2)], [(0, 8)]]

private def HCAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 2)], [(1, 2)], [(2, 2)], [(3, 2)], [(4, 2)], [(5, 2)], [(6, 2)], [(7, 2)]]

private def HneedAt1 : Array (List (ℕ × ℤ)) :=
  #[[(1, -1), (8, 1)], [(2, -4), (9, -5)], [(3, -1), (10, 1)], [(4, -4), (11, -5)], [(5, -1),
    (12, 1)], [(6, -4), (13, -5)], [(7, -1), (14, 1)], [(0, 4), (15, -5)]]

private def HsectionAt1 : Array (List (ℕ × ℤ)) :=
  #[[(7, -1)], [(0, -1)], [(1, 1)], [(2, -1)], [(3, 1)], [(4, -1)], [(5, 1)], [(6, -1)], [],
    [(1, -1)], [], [(3, -1)], [], [(5, -1)], [], [(7, -1)]]

private def HVAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)]]

private def HViAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)]]

private def HrightAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)]]

private def HrInvAt1 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)]]

private def HGAt1 : Array (List (ℕ × ℤ)) :=
  #[[(1, -8), (8, 8)], [(2, -8), (9, -10)], [(3, -8), (10, 8)], [(4, -8), (11, -10)], [(5, -8),
    (12, 8)], [(6, -8), (13, -10)], [(7, -8), (14, 8)], [(0, 8), (15, -10)]]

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
  #[[(1, -6), (4, 3)], [(2, -6), (5, 3)], [(0, 3), (3, -6)], [(1, -3), (4, -3)], [(2, -3), (5, -3)],
    [(0, 6), (3, -3)]]

private def annAt2 : Array (List (ℕ × ℤ)) :=
  #[[(2, -1), (5, 2)], [(0, -1), (3, -1)], [(1, -1), (4, -1)], [(2, -2), (5, 1)], [(0, 1), (3, -2)],
    [(1, 1), (4, -2)]]

private def lowDAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1), (1, -2)], [(0, 2), (1, -1)]]

private def TAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 3)], [(1, -1), (4, -4)], [(2, -5), (5, 4)], [(3, 3)], [(1, 4), (4, -5)], [(2, -4),
    (5, -1)]]

private def sigAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 4)], [(4, -4)], [(2, -4), (5, 4)], [(3, 4)], [(1, 4), (4, -4)], [(2, -4)]]

private def normAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 21)], [(1, -15), (4, 12)], [(2, -3), (5, -12)], [(3, 21)], [(1, -12), (4, -3)], [(2, 12),
    (5, -15)]]

private def P0At2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 3)], [], [], [(1, 3)], [], []]

private def lowInvAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, -1), (1, 2)], [(0, -2), (1, 1)]]

private def fixBAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 3)], [(2, 3)], [(0, 2), (3, 3)], [(4, 3)], [(5, 3)]]

private def fixUAt2 : Array (List (ℕ × ℤ)) :=
  #[[(2, -1), (5, -2)], [(0, -1), (3, -1)], [(1, -1), (4, 3)], [(2, 2), (5, -3)], [(0, -1),
    (3, -2)], [(1, -3), (4, 2)]]

private def fixPAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(4, 1)], [(3, -1), (5, -3)], [(0, -1)], [(4, -2)], [(3, -1), (5, -2)]]

private def fixQAt2 : Array (List (ℕ × ℤ)) :=
  #[[], [(2, -1)], [(0, -3), (1, -1), (3, -1), (4, -1)], [(1, -1)], [(2, 3), (5, -1)], [(0, -2),
    (1, -1), (3, -1), (4, -1)]]

private def fixIAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 9)], [(1, 3)], [(2, 3)], [(0, -6), (3, 3)], [(4, 3)], [(5, 3)]]

private def normBAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(0, 2), (3, 3)], [(4, 1)], [(5, 1)]]

private def normUAt2 : Array (List (ℕ × ℤ)) :=
  #[[(2, 3), (5, -2)], [(0, -7), (3, -7)], [(1, 3), (4, -1)], [(2, 2), (5, 1)], [(0, -7), (3, -14)],
    [(1, 1), (4, 2)]]

private def normPAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(0, -3), (1, 3), (3, -2), (4, -1)], [(4, 1)], [(5, 1)]]

private def normQAt2 : Array (List (ℕ × ℤ)) :=
  #[[], [], [], [(1, -1), (2, -1)], [], []]

private def normIAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 9)], [(1, 9)], [(2, 9)], [(0, -6), (3, 3)], [(4, 9)], [(5, 9)]]

private def oldBAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(0, 2), (1, 3)]]

private def oldUAt2 : Array (List (ℕ × ℤ)) :=
  #[[], [(0, -1), (1, -1)], [], [], [(0, -1), (1, -2)], []]

private def oldPAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(0, -1)]]

private def oldQAt2 : Array (List (ℕ × ℤ)) :=
  #[[], [(1, -1)]]

private def oldIAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 9)], [(0, -6), (1, 3)]]

private def lowToAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1), (1, 2)], [(1, 1)]]

private def lowFromAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1), (1, -2)], [(1, 1)]]

private def FCAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 3)], [(1, 1)], [(2, 1)], [(3, 1)], [(1, 2), (4, 3)], [(2, 2), (5, 3)]]

private def FneedAt2 : Array (List (ℕ × ℤ)) :=
  #[[(1, -2), (4, 1), (6, 1)], [(2, -2), (5, 1)], [(0, 1), (3, -2)], [(1, 3), (4, -3), (6, -2),
    (7, 1)], [(2, 1), (5, -1)], [(3, 1)]]

private def FsectionAt2 : Array (List (ℕ × ℤ)) :=
  #[[(2, 1), (5, 2)], [], [(1, -1), (4, -1)], [(5, 1)], [(0, -2), (3, -1)], [(1, -1), (4, -2)],
    [(0, 3), (3, 1)], []]

private def FVAt2 : Array (List (ℕ × ℤ)) :=
  #[[(1, 1)], [(2, 1)], [(3, 1)], [(0, 1)], [(1, -2), (4, 1)], [(2, -2), (5, 1)]]

private def FViAt2 : Array (List (ℕ × ℤ)) :=
  #[[(3, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(0, 2), (4, 1)], [(1, 2), (5, 1)]]

private def FrightAt2 : Array (List (ℕ × ℤ)) :=
  #[[(3, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(4, 1)], [(5, 1)]]

private def FrInvAt2 : Array (List (ℕ × ℤ)) :=
  #[[(1, 1)], [(2, 1)], [(3, 1)], [(0, 1)], [(4, 1)], [(5, 1)]]

private def FGAt2 : Array (List (ℕ × ℤ)) :=
  #[[(1, -6), (4, 3), (6, 3)], [(2, -6), (5, 3)], [(0, 3), (3, -6)], [(1, -3), (4, -3), (7, 3)],
    [(2, -3), (5, -3)], [(0, 6), (3, -3)]]

private def HCAt2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 3)], [(1, 1)], [(2, 1)], [(3, 1)], [(1, 2), (4, 3)], [(2, 2), (5, 3)]]

private def HneedAt2 : Array (List (ℕ × ℤ)) :=
  #[[(1, -2), (4, 1), (6, 1)], [(2, -6), (5, 3), (7, -1), (10, -4)], [(0, 3), (3, -6), (8, -5),
    (11, 4)], [(1, 3), (4, -3), (6, -2), (9, 1)], [(2, 3), (5, -3), (7, 2), (10, 1)], [(3, 3),
    (8, 2), (11, -3)]]

private def HsectionAt2 : Array (List (ℕ × ℤ)) :=
  #[[(5, 1)], [], [], [(2, -4), (5, 2)], [(0, -2), (3, -1)], [(1, -4), (4, -2)], [(0, 3), (3, 1)],
    [(1, -5), (4, -2)], [(2, 3), (5, -1)], [], [(1, -2), (4, -1)], [(2, -2), (5, 1)]]

private def HVAt2 : Array (List (ℕ × ℤ)) :=
  #[[(1, 1)], [(2, 1)], [(3, 1)], [(0, 1)], [(1, -2), (4, 1)], [(2, -2), (5, 1)]]

private def HViAt2 : Array (List (ℕ × ℤ)) :=
  #[[(3, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(0, 2), (4, 1)], [(1, 2), (5, 1)]]

private def HrightAt2 : Array (List (ℕ × ℤ)) :=
  #[[(3, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(4, 1)], [(5, 1)]]

private def HrInvAt2 : Array (List (ℕ × ℤ)) :=
  #[[(1, 1)], [(2, 1)], [(3, 1)], [(0, 1)], [(4, 1)], [(5, 1)]]

private def HGAt2 : Array (List (ℕ × ℤ)) :=
  #[[(1, -6), (4, 3), (6, 3)], [(2, -6), (5, 3), (7, -1), (10, -4)], [(0, 3), (3, -6), (8, -5),
    (11, 4)], [(1, -3), (4, -3), (9, 3)], [(2, -3), (5, -3), (7, 4), (10, -5)], [(0, 6), (3, -3),
    (8, -4), (11, -1)]]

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
  #[[(1, -18), (10, 9)], [(2, -18), (11, 9)], [(3, -18), (12, 9)], [(4, -18), (13, 9)], [(5, -18),
    (14, 9)], [(6, -18), (15, 9)], [(7, -18), (16, 9)], [(8, -18), (17, 9)], [(0, 9), (9, -18)],
    [(1, -9), (10, -9)], [(2, -9), (11, -9)], [(3, -9), (12, -9)], [(4, -9), (13, -9)], [(5, -9),
    (14, -9)], [(6, -9), (15, -9)], [(7, -9), (16, -9)], [(8, -9), (17, -9)], [(0, 18), (9, -9)]]

private def annAt3 : Array (List (ℕ × ℤ)) :=
  #[[(8, -1), (17, 2)], [(0, -1), (9, -1)], [(1, -1), (10, -1)], [(2, -1), (11, -1)], [(3, -1),
    (12, -1)], [(4, -1), (13, -1)], [(5, -1), (14, -1)], [(6, -1), (15, -1)], [(7, -1), (16, -1)],
    [(8, -2), (17, 1)], [(0, 1), (9, -2)], [(1, 1), (10, -2)], [(2, 1), (11, -2)], [(3, 1),
    (12, -2)], [(4, 1), (13, -2)], [(5, 1), (14, -2)], [(6, 1), (15, -2)], [(7, 1), (16, -2)]]

private def lowDAt3 : Array (List (ℕ × ℤ)) :=
  #[[(1, -6), (4, 3)], [(2, -6), (5, 3)], [(0, 3), (3, -6)], [(1, -3), (4, -3)], [(2, -3), (5, -3)],
    [(0, 6), (3, -3)]]

private def TAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 9)], [(1, -1), (10, -10)], [(2, -11), (11, 10)], [(3, 9)], [(4, -1), (13, -10)], [(5, -11),
    (14, 10)], [(6, 9)], [(7, -1), (16, -10)], [(8, -11), (17, 10)], [(9, 9)], [(1, 10), (10, -11)],
    [(2, -10), (11, -1)], [(12, 9)], [(4, 10), (13, -11)], [(5, -10), (14, -1)], [(15, 9)],
    [(7, 10), (16, -11)], [(8, -10), (17, -1)]]

private def sigAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 10)], [(10, -10)], [(2, -10), (11, 10)], [(3, 10)], [(13, -10)], [(5, -10), (14, 10)],
    [(6, 10)], [(16, -10)], [(8, -10), (17, 10)], [(9, 10)], [(1, 10), (10, -10)], [(2, -10)],
    [(12, 10)], [(4, 10), (13, -10)], [(5, -10)], [(15, 10)], [(7, 10), (16, -10)], [(8, -10)]]

private def normAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 111)], [(1, -99), (10, 90)], [(2, -9), (11, -90)], [(3, 111)], [(4, -99), (13, 90)],
    [(5, -9), (14, -90)], [(6, 111)], [(7, -99), (16, 90)], [(8, -9), (17, -90)], [(9, 111)],
    [(1, -90), (10, -9)], [(2, 90), (11, -99)], [(12, 111)], [(4, -90), (13, -9)], [(5, 90),
    (14, -99)], [(15, 111)], [(7, -90), (16, -9)], [(8, 90), (17, -99)]]

private def P0At3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 3)], [], [], [(1, 3)], [], [], [(2, 3)], [], [], [(3, 3)], [], [], [(4, 3)], [], [],
    [(5, 3)], [], []]

private def lowInvAt3 : Array (List (ℕ × ℤ)) :=
  #[[(2, -1), (5, 2)], [(0, -1), (3, -1)], [(1, -1), (4, -1)], [(2, -2), (5, 1)], [(0, 1), (3, -2)],
    [(1, 1), (4, -2)]]

private def fixBAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 9)], [(2, 9)], [(3, 1)], [(4, 9)], [(5, 9)], [(6, 1)], [(7, 9)], [(8, 9)],
    [(0, 2), (9, 3)], [(10, 9)], [(11, 9)], [(3, 2), (12, 3)], [(13, 9)], [(14, 9)], [(6, 2),
    (15, 3)], [(16, 9)], [(17, 9)]]

private def fixUAt3 : Array (List (ℕ × ℤ)) :=
  #[[(8, -3), (17, -4)], [(0, -1), (9, -1)], [(1, -3), (10, 7)], [(2, 7), (11, -3)], [(3, -1),
    (12, -1)], [(4, -3), (13, 7)], [(5, 7), (14, -3)], [(6, -1), (15, -1)], [(7, -3), (16, 7)],
    [(8, 4), (17, -7)], [(0, -1), (9, -2)], [(1, -7), (10, 4)], [(2, 3), (11, 4)], [(3, -1),
    (12, -2)], [(4, -7), (13, 4)], [(5, 3), (14, 4)], [(6, -1), (15, -2)], [(7, -7), (16, 4)]]

private def fixPAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(0, -4), (1, -1), (2, 10), (5, -10), (9, -4), (10, -7), (11, 1), (12, 11), (14, -1),
    (15, 7)], [(0, 2), (1, -10), (2, -1), (9, 2), (10, 11), (11, 4), (12, -6)], [(3, 1)], [(3, -1),
    (4, -1), (12, -1), (13, -7)], [(0, -2), (1, 10), (5, -1), (9, -2), (10, -11), (12, 6), (14, 4),
    (15, -6)], [(6, 1)], [(6, -1), (7, -1), (15, -1), (16, -7)], [(9, -5), (17, -7)], [(0, -4),
    (1, -7), (2, -10), (5, 10), (9, -3), (10, 4), (11, -1), (12, -8), (14, 1), (15, -10)], [(0, -3),
    (1, -6), (2, -10), (5, 10), (9, -3), (10, 10), (11, -1), (12, -8), (14, 1), (15, -10)],
    [(0, -3), (2, -1), (5, -10), (9, -3), (11, 7), (12, 9), (14, -1), (15, 7)], [(3, 2), (4, -7),
    (12, 3), (13, 4)], [(3, 3), (4, -6), (12, 3), (13, 10)], [(0, -4), (1, -10), (5, -1), (9, -4),
    (10, 11), (12, 12), (14, 7), (15, -12)], [(6, 2), (7, -7), (15, 3), (16, 4)], [(6, 3), (7, -6),
    (15, 3), (16, 10)], [(8, 3), (9, -3)]]

private def fixQAt3 : Array (List (ℕ × ℤ)) :=
  #[[], [(1, -12), (2, 13), (3, -9), (4, 11), (6, 9), (7, 7), (11, -7), (12, -9), (13, 11), (15, 9),
    (16, 7)], [(1, 6), (2, -9), (3, 4), (4, -6), (11, -9), (12, -6), (13, -6)], [], [(4, -3),
    (5, 13), (14, -7)], [(1, -6), (2, 9), (4, 6), (6, 4), (7, -6), (11, 9), (13, 6), (15, -6),
    (16, -6)], [], [(7, -3), (8, 13), (17, -7)], [(0, -7), (1, -5), (9, -5), (10, -5)], [(1, -10),
    (3, 9), (4, -8), (6, -9), (7, -10), (11, -9), (12, 9), (13, -8), (15, -9), (16, -10)], [(1, -9),
    (2, -11), (3, 9), (4, -8), (6, -9), (7, -10), (11, -3), (12, 9), (13, -8), (15, -9), (16, -10)],
    [(1, -9), (3, 6), (4, 9), (6, 9), (7, 7), (12, -11), (13, 9), (15, 9), (16, 7)], [(4, 8),
    (14, -9)], [(4, 9), (5, -11), (14, -3)], [(1, -12), (2, -9), (4, 12), (6, 6), (7, -12),
    (11, -9), (13, 12), (15, -11), (16, -12)], [(7, 8), (17, -9)], [(7, 9), (8, -11), (17, -3)],
    [(0, 5), (1, -3), (9, -3), (10, -3)]]

private def fixIAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 27)], [(1, 3)], [(2, 3)], [(3, 27)], [(4, 3)], [(5, 3)], [(6, 27)], [(7, 3)], [(8, 3)],
    [(0, -18), (9, 9)], [(10, 3)], [(11, 3)], [(3, -18), (12, 9)], [(13, 3)], [(14, 3)], [(6, -18),
    (15, 9)], [(16, 3)], [(17, 3)]]

private def normBAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 3)], [(1, 1)], [(2, 1)], [(3, 3)], [(4, 1)], [(5, 1)], [(6, 3)], [(7, 1)], [(8, 1)],
    [(0, 6), (9, 9)], [(10, 1)], [(11, 1)], [(3, 6), (12, 9)], [(13, 1)], [(14, 1)], [(6, 6),
    (15, 9)], [(16, 1)], [(17, 1)]]

private def normUAt3 : Array (List (ℕ × ℤ)) :=
  #[[(8, 7), (17, -4)], [(0, -37), (9, -37)], [(1, 7), (10, -3)], [(2, -3), (11, 7)], [(3, -37),
    (12, -37)], [(4, 7), (13, -3)], [(5, -3), (14, 7)], [(6, -37), (15, -37)], [(7, 7), (16, -3)],
    [(8, 4), (17, 3)], [(0, -37), (9, -74)], [(1, 3), (10, 4)], [(2, -7), (11, 4)], [(3, -37),
    (12, -74)], [(4, 3), (13, 4)], [(5, -7), (14, 4)], [(6, -37), (15, -74)], [(7, 3), (16, 4)]]

private def normPAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 62), (1, -91), (5, -2), (9, 37), (10, 39), (14, -20)], [(1, 1)], [(2, 1)], [(2, 4),
    (3, 25), (7, 14), (11, 40), (16, -6)], [(4, 1)], [(5, 1)], [(4, -49), (6, 25), (8, -4),
    (13, 21), (15, 37), (17, -3)], [(7, 1)], [(8, 1)], [(0, -29), (1, 56), (5, -1), (9, -41),
    (10, -24), (14, -10)], [(10, 1)], [(11, 1)], [(2, 91), (3, 45), (7, 7), (11, -89), (12, 33),
    (16, -3)], [(13, 1)], [(14, 1)], [(4, -91), (6, 45), (8, -8), (13, 39), (15, 70), (17, -6)],
    [(16, 1)], [(17, 1)]]

private def normQAt3 : Array (List (ℕ × ℤ)) :=
  #[[(1, 13), (2, 13), (6, 4), (10, -2), (15, -2)], [], [], [(3, -8), (4, 4), (8, -2), (12, 4),
    (13, -2)], [], [], [(5, 7), (7, 7), (9, 1), (16, 1)], [], [], [(1, -8), (2, -8), (6, 2),
    (10, -1), (15, -1)], [], [], [(3, 7), (4, 10), (8, -1), (12, 10), (13, -1)], [], [], [(5, 13),
    (7, 13), (9, 2), (16, 2)], [], []]

private def normIAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 9)], [(1, 27)], [(2, 27)], [(3, 9)], [(4, 27)], [(5, 27)], [(6, 9)], [(7, 27)], [(8, 27)],
    [(0, -6), (9, 3)], [(10, 27)], [(11, 27)], [(3, -6), (12, 3)], [(13, 27)], [(14, 27)], [(6, -6),
    (15, 3)], [(16, 27)], [(17, 27)]]

private def oldBAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 3)], [(1, 3)], [(2, 3)], [(0, 6), (3, 9)], [(1, 6), (4, 9)], [(2, 6), (5, 9)]]

private def oldUAt3 : Array (List (ℕ × ℤ)) :=
  #[[], [(0, -1), (3, -1)], [], [], [(1, -1), (4, -1)], [], [], [(2, -1), (5, -1)], [], [],
    [(0, -1), (3, -2)], [], [], [(1, -1), (4, -2)], [], [], [(2, -1), (5, -2)], []]

private def oldPAt3 : Array (List (ℕ × ℤ)) :=
  #[[(3, -1)], [(4, -1)], [(5, -1)], [(0, -1), (3, -1)], [(1, -1), (4, -1)], [(2, -1), (5, -1)]]

private def oldQAt3 : Array (List (ℕ × ℤ)) :=
  #[[(1, -5), (10, -2)], [(4, -5), (13, -2)], [(7, -5), (16, -2)], [(1, -8), (10, -1)], [(4, -8),
    (13, -1)], [(7, -8), (16, -1)]]

private def oldIAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 9)], [(1, 9)], [(2, 9)], [(0, -6), (3, 3)], [(1, -6), (4, 3)], [(2, -6), (5, 3)]]

private def lowToAt3 : Array (List (ℕ × ℤ)) :=
  #[[(2, 1), (5, 2)], [(0, -1), (3, -1)], [(1, -1), (4, -1)], [(5, 1)], [(0, -1), (3, -2)],
    [(1, -1), (4, -2)]]

private def lowFromAt3 : Array (List (ℕ × ℤ)) :=
  #[[(1, -2), (4, 1)], [(2, -2), (5, 1)], [(0, 1), (3, -2)], [(1, 1), (4, -1)], [(2, 1), (5, -1)],
    [(3, 1)]]

private def FCAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 3)], [(1, 1)], [(2, 1)], [(3, 3)], [(4, 1)], [(5, 1)], [(6, 3)], [(7, 1)], [(8, 1)],
    [(9, 1)], [(1, 2), (10, 3)], [(2, 2), (11, 3)], [(12, 1)], [(4, 2), (13, 3)], [(5, 2), (14, 3)],
    [(15, 1)], [(7, 2), (16, 3)], [(8, 2), (17, 3)]]

private def FneedAt3 : Array (List (ℕ × ℤ)) :=
  #[[(1, -6), (10, 3), (18, 1)], [(2, -2), (11, 1)], [(3, -2), (12, 1)], [(4, -6), (13, 3),
    (19, 1)], [(5, -2), (14, 1)], [(6, -2), (15, 1)], [(7, -6), (16, 3), (20, 1)], [(8, -2),
    (17, 1)], [(0, 1), (9, -2)], [(1, 9), (10, -9), (18, -2), (21, 1)], [(2, 1), (11, -1)], [(3, 1),
    (12, -1)], [(4, 9), (13, -9), (19, -2), (22, 1)], [(5, 1), (14, -1)], [(6, 1), (15, -1)],
    [(7, 9), (16, -9), (20, -2), (23, 1)], [(8, 1), (17, -1)], [(9, 1)]]

private def FsectionAt3 : Array (List (ℕ × ℤ)) :=
  #[[(8, 1), (17, 2)], [], [(1, -1), (10, -1)], [(2, -1), (11, -1)], [], [(4, -1), (13, -1)],
    [(5, -1), (14, -1)], [], [(7, -1), (16, -1)], [(17, 1)], [], [(1, -1), (10, -2)], [(2, -1),
    (11, -2)], [], [(4, -1), (13, -2)], [(5, -1), (14, -2)], [], [(7, -1), (16, -2)], [(0, 1)],
    [(3, 1)], [(6, 1)], [(0, 2), (9, 1)], [(3, 2), (12, 1)], [(6, 2), (15, 1)]]

private def FVAt3 : Array (List (ℕ × ℤ)) :=
  #[[(1, 1)], [(2, 1)], [(4, 1)], [(5, 1)], [(7, 1)], [(8, 1)], [(9, 1)], [(12, 1)], [(15, 1)],
    [(6, 1)], [(1, -2), (10, 1)], [(2, -2), (11, 1)], [(0, 1)], [(4, -2), (13, 1)], [(5, -2),
    (14, 1)], [(3, 1)], [(7, -2), (16, 1)], [(8, -2), (17, 1)]]

private def FViAt3 : Array (List (ℕ × ℤ)) :=
  #[[(12, 1)], [(0, 1)], [(1, 1)], [(15, 1)], [(2, 1)], [(3, 1)], [(9, 1)], [(4, 1)], [(5, 1)],
    [(6, 1)], [(0, 2), (10, 1)], [(1, 2), (11, 1)], [(7, 1)], [(2, 2), (13, 1)], [(3, 2), (14, 1)],
    [(8, 1)], [(4, 2), (16, 1)], [(5, 2), (17, 1)]]

private def FrightAt3 : Array (List (ℕ × ℤ)) :=
  #[[(12, 1)], [(0, 1)], [(1, 1)], [(15, 1)], [(2, 1)], [(3, 1)], [(9, 1)], [(4, 1)], [(5, 1)],
    [(6, 1)], [(10, 1)], [(11, 1)], [(7, 1)], [(13, 1)], [(14, 1)], [(8, 1)], [(16, 1)], [(17, 1)]]

private def FrInvAt3 : Array (List (ℕ × ℤ)) :=
  #[[(1, 1)], [(2, 1)], [(4, 1)], [(5, 1)], [(7, 1)], [(8, 1)], [(9, 1)], [(12, 1)], [(15, 1)],
    [(6, 1)], [(10, 1)], [(11, 1)], [(0, 1)], [(13, 1)], [(14, 1)], [(3, 1)], [(16, 1)], [(17, 1)]]

private def FGAt3 : Array (List (ℕ × ℤ)) :=
  #[[(1, -18), (10, 9), (18, 3)], [(2, -18), (11, 9)], [(3, -18), (12, 9)], [(4, -18), (13, 9),
    (19, 3)], [(5, -18), (14, 9)], [(6, -18), (15, 9)], [(7, -18), (16, 9), (20, 3)], [(8, -18),
    (17, 9)], [(0, 9), (9, -18)], [(1, -9), (10, -9), (21, 3)], [(2, -9), (11, -9)], [(3, -9),
    (12, -9)], [(4, -9), (13, -9), (22, 3)], [(5, -9), (14, -9)], [(6, -9), (15, -9)], [(7, -9),
    (16, -9), (23, 3)], [(8, -9), (17, -9)], [(0, 18), (9, -9)]]

private def HCAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 3)], [(1, 1)], [(2, 1)], [(3, 3)], [(4, 1)], [(5, 1)], [(6, 3)], [(7, 1)], [(8, 1)],
    [(9, 1)], [(1, 2), (10, 3)], [(2, 2), (11, 3)], [(12, 1)], [(4, 2), (13, 3)], [(5, 2), (14, 3)],
    [(15, 1)], [(7, 2), (16, 3)], [(8, 2), (17, 3)]]

private def HneedAt3 : Array (List (ℕ × ℤ)) :=
  #[[(1, -2), (10, 1), (18, 1)], [(2, -18), (11, 9), (19, -1), (28, -10)], [(3, -18), (12, 9),
    (20, -11), (29, 10)], [(4, -2), (13, 1), (21, 1)], [(5, -18), (14, 9), (22, -1), (31, -10)],
    [(6, -18), (15, 9), (23, -11), (32, 10)], [(7, -2), (16, 1), (24, 1)], [(8, -18), (17, 9),
    (25, -1), (34, -10)], [(0, 9), (9, -18), (26, -11), (35, 10)], [(1, 3), (10, -3), (18, -2),
    (27, 1)], [(2, 9), (11, -9), (19, 4), (28, 3)], [(3, 9), (12, -9), (20, 4), (29, -7)], [(4, 3),
    (13, -3), (21, -2), (30, 1)], [(5, 9), (14, -9), (22, 4), (31, 3)], [(6, 9), (15, -9), (23, 4),
    (32, -7)], [(7, 3), (16, -3), (24, -2), (33, 1)], [(8, 9), (17, -9), (25, 4), (34, 3)], [(9, 9),
    (26, 4), (35, -7)]]

private def HsectionAt3 : Array (List (ℕ × ℤ)) :=
  #[[(8, 20), (17, 3)], [], [(1, 4), (10, 1)], [(2, -6), (11, 3)], [], [(4, 4), (13, 1)], [(5, -6),
    (14, 3)], [], [(7, 4), (16, 1)], [(8, 42), (17, 6)], [(0, -2), (9, -1)], [(1, 4), (10, 1)],
    [(2, 5), (11, -3)], [(3, -2), (12, -1)], [(4, 4), (13, 1)], [(5, 5), (14, -3)], [(6, -2),
    (15, -1)], [(7, 4), (16, 1)], [(0, 3), (9, 1)], [(1, 3), (10, 1)], [(2, 2), (11, -1)], [(3, 3),
    (12, 1)], [(4, 3), (13, 1)], [(5, 2), (14, -1)], [(6, 3), (15, 1)], [(7, 3), (16, 1)], [(8, -7),
    (17, -1)], [], [(1, -4), (10, -1)], [(2, -13), (11, 7)], [], [(4, -4), (13, -1)], [(5, -13),
    (14, 7)], [], [(7, -4), (16, -1)], [(8, 50), (17, 7)]]

private def HVAt3 : Array (List (ℕ × ℤ)) :=
  #[[(1, 1)], [(2, 1)], [(4, 1)], [(5, 1)], [(7, 1)], [(8, 1)], [(9, 1)], [(12, 1)], [(15, 1)],
    [(6, 1)], [(1, -2), (10, 1)], [(2, -2), (11, 1)], [(0, 1)], [(4, -2), (13, 1)], [(5, -2),
    (14, 1)], [(3, 1)], [(7, -2), (16, 1)], [(8, -2), (17, 1)]]

private def HViAt3 : Array (List (ℕ × ℤ)) :=
  #[[(12, 1)], [(0, 1)], [(1, 1)], [(15, 1)], [(2, 1)], [(3, 1)], [(9, 1)], [(4, 1)], [(5, 1)],
    [(6, 1)], [(0, 2), (10, 1)], [(1, 2), (11, 1)], [(7, 1)], [(2, 2), (13, 1)], [(3, 2), (14, 1)],
    [(8, 1)], [(4, 2), (16, 1)], [(5, 2), (17, 1)]]

private def HrightAt3 : Array (List (ℕ × ℤ)) :=
  #[[(12, 1)], [(0, 1)], [(1, 1)], [(15, 1)], [(2, 1)], [(3, 1)], [(9, 1)], [(4, 1)], [(5, 1)],
    [(6, 1)], [(10, 1)], [(11, 1)], [(7, 1)], [(13, 1)], [(14, 1)], [(8, 1)], [(16, 1)], [(17, 1)]]

private def HrInvAt3 : Array (List (ℕ × ℤ)) :=
  #[[(1, 1)], [(2, 1)], [(4, 1)], [(5, 1)], [(7, 1)], [(8, 1)], [(9, 1)], [(12, 1)], [(15, 1)],
    [(6, 1)], [(10, 1)], [(11, 1)], [(0, 1)], [(13, 1)], [(14, 1)], [(3, 1)], [(16, 1)], [(17, 1)]]

private def HGAt3 : Array (List (ℕ × ℤ)) :=
  #[[(1, -18), (10, 9), (18, 9)], [(2, -18), (11, 9), (19, -1), (28, -10)], [(3, -18), (12, 9),
    (20, -11), (29, 10)], [(4, -18), (13, 9), (21, 9)], [(5, -18), (14, 9), (22, -1), (31, -10)],
    [(6, -18), (15, 9), (23, -11), (32, 10)], [(7, -18), (16, 9), (24, 9)], [(8, -18), (17, 9),
    (25, -1), (34, -10)], [(0, 9), (9, -18), (26, -11), (35, 10)], [(1, -9), (10, -9), (27, 9)],
    [(2, -9), (11, -9), (19, 10), (28, -11)], [(3, -9), (12, -9), (20, -10), (29, -1)], [(4, -9),
    (13, -9), (30, 9)], [(5, -9), (14, -9), (22, 10), (31, -11)], [(6, -9), (15, -9), (23, -10),
    (32, -1)], [(7, -9), (16, -9), (33, 9)], [(8, -9), (17, -9), (25, 10), (34, -11)], [(0, 18),
    (9, -9), (26, -10), (35, -1)]]

private def RCAt3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 9)], [(1, 1)], [(2, 1)], [(3, 9)], [(4, 1)], [(5, 1)], [(6, 9)], [(7, 1)], [(8, 1)],
    [(9, 9)], [(1, 2), (10, 3)], [(2, 2), (11, 3)], [(12, 9)], [(4, 2), (13, 3)], [(5, 2), (14, 3)],
    [(15, 9)], [(7, 2), (16, 3)], [(8, 2), (17, 3)]]

private def RneedAt3 : Array (List (ℕ × ℤ)) :=
  #[[(1, -2), (10, 1)], [(2, -2), (11, 1)], [(3, -2), (12, 1)], [(4, -2), (13, 1)], [(5, -2),
    (14, 1)], [(6, -2), (15, 1)], [(7, -2), (16, 1)], [(8, -2), (17, 1)], [(0, 1), (9, -2)],
    [(1, 1), (10, -1)], [(2, 1), (11, -1)], [(3, 1), (12, -1)], [(4, 1), (13, -1)], [(5, 1),
    (14, -1)], [(6, 1), (15, -1)], [(7, 1), (16, -1)], [(8, 1), (17, -1)], [(9, 1)]]

private def RsectionAt3 : Array (List (ℕ × ℤ)) :=
  #[[(8, 1), (17, 2)], [(0, -1), (9, -1)], [(1, -1), (10, -1)], [(2, -1), (11, -1)], [(3, -1),
    (12, -1)], [(4, -1), (13, -1)], [(5, -1), (14, -1)], [(6, -1), (15, -1)], [(7, -1), (16, -1)],
    [(17, 1)], [(0, -1), (9, -2)], [(1, -1), (10, -2)], [(2, -1), (11, -2)], [(3, -1), (12, -2)],
    [(4, -1), (13, -2)], [(5, -1), (14, -2)], [(6, -1), (15, -2)], [(7, -1), (16, -2)]]

private def RVAt3 : Array (List (ℕ × ℤ)) :=
  #[[(1, 1)], [(2, 1)], [(4, 1)], [(5, 1)], [(7, 1)], [(8, 1)], [(1, -2), (10, 1)], [(2, -2),
    (11, 1)], [(4, -2), (13, 1)], [(5, -2), (14, 1)], [(7, -2), (16, 1)], [(8, -2), (17, 1)],
    [(12, 1)], [(3, 1)], [(9, 1)], [(15, 1)], [(6, 1)], [(0, 1)]]

private def RViAt3 : Array (List (ℕ × ℤ)) :=
  #[[(17, 1)], [(0, 1)], [(1, 1)], [(13, 1)], [(2, 1)], [(3, 1)], [(16, 1)], [(4, 1)], [(5, 1)],
    [(14, 1)], [(0, 2), (6, 1)], [(1, 2), (7, 1)], [(12, 1)], [(2, 2), (8, 1)], [(3, 2), (9, 1)],
    [(15, 1)], [(4, 2), (10, 1)], [(5, 2), (11, 1)]]

private def RrightAt3 : Array (List (ℕ × ℤ)) :=
  #[[(17, 1)], [(0, 1)], [(1, 1)], [(13, 1)], [(2, 1)], [(3, 1)], [(16, 1)], [(4, 1)], [(5, 1)],
    [(14, 1)], [(6, 1)], [(7, 1)], [(12, 1)], [(8, 1)], [(9, 1)], [(15, 1)], [(10, 1)], [(11, 1)]]

private def RrInvAt3 : Array (List (ℕ × ℤ)) :=
  #[[(1, 1)], [(2, 1)], [(4, 1)], [(5, 1)], [(7, 1)], [(8, 1)], [(10, 1)], [(11, 1)], [(13, 1)],
    [(14, 1)], [(16, 1)], [(17, 1)], [(12, 1)], [(3, 1)], [(9, 1)], [(15, 1)], [(6, 1)], [(0, 1)]]

private def RGAt3 : Array (List (ℕ × ℤ)) :=
  #[[(1, -18), (10, 9)], [(2, -18), (11, 9)], [(3, -18), (12, 9)], [(4, -18), (13, 9)], [(5, -18),
    (14, 9)], [(6, -18), (15, 9)], [(7, -18), (16, 9)], [(8, -18), (17, 9)], [(0, 9), (9, -18)],
    [(1, -9), (10, -9)], [(2, -9), (11, -9)], [(3, -9), (12, -9)], [(4, -9), (13, -9)], [(5, -9),
    (14, -9)], [(6, -9), (15, -9)], [(7, -9), (16, -9)], [(8, -9), (17, -9)], [(0, 18), (9, -9)]]

private def assets3 : Array (Array (List (ℕ × ℤ))) :=
  #[DAt3, annAt3, lowDAt3, TAt3, sigAt3, normAt3, P0At3, lowInvAt3, fixBAt3, fixUAt3,
    fixPAt3, fixQAt3, fixIAt3, normBAt3, normUAt3, normPAt3, normQAt3, normIAt3, oldBAt3,
    oldUAt3, oldPAt3, oldQAt3, oldIAt3, lowToAt3, lowFromAt3, FCAt3, FneedAt3,
    FsectionAt3, FVAt3, FViAt3, FrightAt3, FrInvAt3, FGAt3, HCAt3, HneedAt3, HsectionAt3,
    HVAt3, HViAt3, HrightAt3, HrInvAt3, HGAt3, RCAt3, RneedAt3, RsectionAt3, RVAt3,
    RViAt3, RrightAt3, RrInvAt3, RGAt3]

private def DAt4 : Array (List (ℕ × ℤ)) :=
  #[[(1, -20), (6, 5), (11, 5), (16, 5)], [(2, -20), (7, 5), (12, 5), (17, 5)], [(3, -20), (8, 5),
    (13, 5), (18, 5)], [(4, -20), (9, 5), (14, 5), (19, 5)], [(0, 5), (5, -20), (10, 5), (15, 5)],
    [(1, -15), (6, -15), (11, 10), (16, 10)], [(2, -15), (7, -15), (12, 10), (17, 10)], [(3, -15),
    (8, -15), (13, 10), (18, 10)], [(4, -15), (9, -15), (14, 10), (19, 10)], [(0, 10), (5, -15),
    (10, -15), (15, 10)], [(1, -10), (6, -10), (11, -10), (16, 15)], [(2, -10), (7, -10), (12, -10),
    (17, 15)], [(3, -10), (8, -10), (13, -10), (18, 15)], [(4, -10), (9, -10), (14, -10), (19, 15)],
    [(0, 15), (5, -10), (10, -10), (15, -10)], [(1, -5), (6, -5), (11, -5), (16, -5)], [(2, -5),
    (7, -5), (12, -5), (17, -5)], [(3, -5), (8, -5), (13, -5), (18, -5)], [(4, -5), (9, -5),
    (14, -5), (19, -5)], [(0, 20), (5, -5), (10, -5), (15, -5)]]

private def annAt4 : Array (List (ℕ × ℤ)) :=
  #[[(14, -1), (19, 2)], [(0, -1), (15, -1)], [(1, -1), (16, -1)], [(2, -1), (17, -1)], [(3, -1),
    (18, -1)], [(4, -1), (14, -1), (19, 1)], [(0, 1), (5, -1), (15, -1)], [(1, 1), (6, -1),
    (16, -1)], [(2, 1), (7, -1), (17, -1)], [(3, 1), (8, -1), (18, -1)], [(4, 1), (9, -1), (14, -1),
    (19, 1)], [(5, 1), (10, -1), (15, -1)], [(6, 1), (11, -1), (16, -1)], [(7, 1), (12, -1),
    (17, -1)], [(8, 1), (13, -1), (18, -1)], [(9, 1), (14, -2), (19, 1)], [(10, 1), (15, -2)],
    [(11, 1), (16, -2)], [(12, 1), (17, -2)], [(13, 1), (18, -2)]]

private def lowDAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1), (1, -4), (2, 1), (3, 1)], [(0, 2), (1, -3), (2, -3), (3, 2)], [(0, 3), (1, -2),
    (2, -2), (3, -2)], [(0, 4), (1, -1), (2, -1), (3, -1)]]

private def TAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 5)], [(1, -1), (16, -6)], [(2, -1), (12, -6), (17, 6)], [(3, -1), (8, -6), (13, 6)],
    [(4, -7), (9, 6)], [(5, 5)], [(1, 6), (6, -1), (16, -6)], [(7, -1), (12, -6)], [(8, -7),
    (18, 6)], [(4, -6), (9, -1), (14, 6)], [(10, 5)], [(6, 6), (11, -1), (16, -6)], [(2, 6),
    (12, -7)], [(8, -6), (13, -1)], [(4, -6), (14, -1), (19, 6)], [(15, 5)], [(11, 6), (16, -7)],
    [(7, 6), (12, -6), (17, -1)], [(3, 6), (8, -6), (18, -1)], [(4, -6), (19, -1)]]

private def sigAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 6)], [(16, -6)], [(12, -6), (17, 6)], [(8, -6), (13, 6)], [(4, -6), (9, 6)], [(5, 6)],
    [(1, 6), (16, -6)], [(12, -6)], [(8, -6), (18, 6)], [(4, -6), (14, 6)], [(10, 6)], [(6, 6),
    (16, -6)], [(2, 6), (12, -6)], [(8, -6)], [(4, -6), (19, 6)], [(15, 6)], [(11, 6), (16, -6)],
    [(7, 6), (12, -6)], [(3, 6), (8, -6)], [(4, -6)]]

private def normAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1555)], [(1, -1295), (6, 1080), (11, 180), (16, 30)], [(2, -35), (7, -1260), (12, 1290),
    (17, -210)], [(3, -215), (8, 210), (13, -1290), (18, 1260)], [(4, -5), (9, -30), (14, -180),
    (19, -1080)], [(5, 1555)], [(1, -1290), (6, -215), (11, 1260), (16, 210)], [(2, 180),
    (7, -1295), (12, 30), (17, 1080)], [(3, -180), (8, -5), (13, -1080), (18, -30)], [(4, 1290),
    (9, -35), (14, -210), (19, -1260)], [(10, 1555)], [(1, -1260), (6, -210), (11, -35),
    (16, 1290)], [(2, -30), (7, -1080), (12, -5), (17, -180)], [(3, 1080), (8, 30), (13, -1295),
    (18, 180)], [(4, 210), (9, 1260), (14, -215), (19, -1290)], [(15, 1555)], [(1, -1080),
    (6, -180), (11, -30), (16, -5)], [(2, 1260), (7, -1290), (12, 210), (17, -215)], [(3, -210),
    (8, 1290), (13, -1260), (18, -35)], [(4, 30), (9, 180), (14, 1080), (19, -1295)]]

private def P0At4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 5)], [], [], [], [], [(1, 5)], [], [], [], [], [(2, 5)], [], [], [], [], [(3, 5)], [], [],
    [], []]

private def lowInvAt4 : Array (List (ℕ × ℤ)) :=
  #[[(2, -1), (3, 2)], [(0, -1), (2, -1), (3, 1)], [(0, 1), (1, -1), (2, -1), (3, 1)], [(1, 1),
    (2, -2), (3, 1)]]

private def fixBAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 5)], [(2, 5)], [(3, 5)], [(4, 5)], [(0, 2), (5, 5)], [(6, 5)], [(7, 5)],
    [(8, 5)], [(9, 5)], [(0, 3), (10, 5)], [(1, 10), (6, 15), (11, 25)], [(2, 10), (7, 15),
    (12, 25)], [(3, 10), (8, 15), (13, 25)], [(4, 10), (9, 15), (14, 25)], [(0, 4), (15, 5)],
    [(1, 10), (6, 5), (16, 25)], [(2, 10), (7, 5), (17, 25)], [(3, 10), (8, 5), (18, 25)], [(4, 10),
    (9, 5), (19, 25)]]

private def fixUAt4 : Array (List (ℕ × ℤ)) :=
  #[[(4, -4), (9, -1), (14, 1), (19, -8)], [(0, -1), (15, -1)], [(1, 3), (6, -1), (11, -6),
    (16, 13)], [(2, 3), (7, 5), (12, 12), (17, -5)], [(3, -3), (8, -1), (13, -6), (18, 1)],
    [(4, -1), (9, -2), (14, 1), (19, -7)], [(0, -1), (5, -1), (15, -1)], [(1, -1), (6, -2),
    (11, -6), (16, 7)], [(2, 5), (7, 4), (12, 6), (17, 7)], [(3, -1), (8, 4), (13, 6), (18, -5)],
    [(4, -5), (9, -3), (14, -5), (19, -7)], [(0, -1), (5, 1), (10, -1), (15, -1)], [(1, 2), (6, -3),
    (11, -5), (16, 7)], [(2, 2), (7, 3), (12, 7), (17, 1)], [(3, 2), (8, 3), (13, 1), (18, 7)],
    [(4, -2), (9, 2), (14, 8), (19, -13)], [(0, -1), (10, 1), (15, -2)], [(1, -2), (6, -5),
    (11, -13), (16, 8)], [(2, 4), (7, 1), (12, 5), (17, 2)], [(3, -2), (8, 1), (13, -1), (18, 2)]]

private def fixPAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, -2), (11, 1), (15, -1), (16, -4)], [(2, 3), (7, 3), (12, -6)], [(3, 1), (8, -1),
    (18, 3)], [(4, 2), (9, -2), (14, -1)], [(0, -1), (15, 3)], [(1, -4), (6, 4), (11, -7), (15, -4),
    (16, 9)], [(7, 3), (12, -5), (17, -2)], [(8, -3), (13, 1), (18, -1)], [(4, -1), (9, 2), (14, 1),
    (19, -12)], [(0, -1), (15, 2)], [(1, -2), (6, 3), (11, 1), (15, -5), (16, -6)], [(2, 3),
    (7, -1), (12, 1), (17, -1)], [(3, 6), (8, -3), (18, -1)], [(4, 2), (9, -1), (19, -3)], [(0, -1),
    (15, 1)], [(1, -5), (6, 1), (11, 5), (15, 3), (16, -2)], [(2, -1), (7, -7), (12, 10), (17, 1)],
    [(3, 3), (8, 1), (13, -2), (18, 2)], [(4, -2), (14, -2), (19, 12)]]

private def fixQAt4 : Array (List (ℕ × ℤ)) :=
  #[[], [(1, -1), (2, 12), (6, -1), (7, -7), (11, -1), (12, -1), (16, -1)], [(3, 7), (8, 5),
    (13, 8), (18, -4)], [(4, 2), (9, 4), (14, -9), (19, 3)], [(0, -2), (5, -8), (10, 1), (15, 5)],
    [(6, 3), (11, 4), (16, 4)], [(1, -4), (2, -12), (6, -4), (7, -10), (11, -4), (12, 7), (16, -4),
    (17, -6)], [(3, 6), (8, 12), (13, -2), (18, -1)], [(4, 7), (9, 1), (14, 5), (19, -6)], [(0, -8),
    (5, -5), (10, -12), (15, -9)], [(6, 2), (11, 2), (16, 3)], [(1, -5), (2, 12), (6, -5), (11, -5),
    (12, 6), (16, -5), (17, -6)], [(3, -5), (13, 8), (18, -4)], [(4, -1), (9, 1), (14, 1),
    (19, 12)], [(0, 1), (5, -7), (10, -3), (15, -1)], [(6, 1), (11, 1), (16, 1)], [(1, 3), (2, -5),
    (6, 3), (7, -8), (11, 3), (12, 12), (16, 3), (17, 11)], [(3, -12), (8, -11), (13, -5),
    (18, -1)], [(4, -7), (9, 4), (14, -6), (19, 10)], [(0, 2), (5, 10), (10, 10), (15, 11)]]

private def fixIAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 25)], [(1, 5)], [(2, 5)], [(3, 5)], [(4, 5)], [(0, -10), (5, 5)], [(6, 5)], [(7, 5)],
    [(8, 5)], [(9, 5)], [(0, -15), (10, 5)], [(1, -2), (6, -3), (11, 1)], [(2, -2), (7, -3),
    (12, 1)], [(3, -2), (8, -3), (13, 1)], [(4, -2), (9, -3), (14, 1)], [(0, -20), (15, 5)],
    [(1, -2), (6, -1), (16, 1)], [(2, -2), (7, -1), (17, 1)], [(3, -2), (8, -1), (18, 1)], [(4, -2),
    (9, -1), (19, 1)]]

private def normBAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(0, 2), (5, 5)], [(6, 1)], [(7, 1)],
    [(8, 1)], [(9, 1)], [(0, 3), (10, 5)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)], [(0, 4),
    (15, 5)], [(16, 1)], [(17, 1)], [(18, 1)], [(19, 1)]]

private def normUAt4 : Array (List (ℕ × ℤ)) :=
  #[[(4, -6), (9, -36), (14, 95), (19, -52)], [(0, -311), (15, -311)], [(1, 95), (6, -36), (11, -6),
    (16, -1)], [(2, -49), (7, 102), (12, -60), (17, 17)], [(3, 17), (8, -60), (13, 102), (18, -49)],
    [(4, -7), (9, -42), (14, 59), (19, 43)], [(0, -311), (5, -311), (15, -311)], [(1, 43), (6, 59),
    (11, -42), (16, -7)], [(2, -59), (7, 53), (12, 42), (17, -43)], [(3, 7), (8, -43), (13, 42),
    (18, 53)], [(4, -59), (9, -43), (14, 53), (19, 7)], [(0, -311), (5, 311), (10, -311),
    (15, -311)], [(1, 42), (6, 7), (11, 53), (16, -43)], [(2, -42), (7, 43), (12, -7), (17, 59)],
    [(3, -42), (8, -53), (13, 59), (18, -7)], [(4, 36), (9, -95), (14, 52), (19, 1)], [(0, -311),
    (10, 311), (15, -622)], [(1, 36), (6, 6), (11, 1), (16, 52)], [(2, -102), (7, 60), (12, -17),
    (17, 10)], [(3, 60), (8, -102), (13, 49), (18, 10)]]

private def normPAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(0, 124), (1, -570), (4, -144), (5, 249),
    (6, 216), (9, 380), (11, 36), (14, -208), (15, 622), (16, 6), (19, -4)], [(6, 1)], [(7, 1)],
    [(8, 1)], [(9, 1)], [(0, 808), (1, -190), (3, -12), (4, 396), (5, -933), (6, 72), (8, -104),
    (9, -1045), (10, 249), (11, 12), (13, -72), (14, 572), (15, -311), (16, 2), (18, 620),
    (19, 11)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)], [(0, -63), (1, 95), (6, -36), (11, -6),
    (15, -62), (16, -1)], [(16, 1)], [(17, 1)], [(18, 1)], [(19, 1)]]

private def normQAt4 : Array (List (ℕ × ℤ)) :=
  #[[], [], [], [], [], [(1, 6), (2, 6), (6, 4), (15, 4)], [], [], [], [], [(1, 2), (2, 2), (4, 4),
    (6, -11), (9, -8), (11, 4), (15, -11)], [], [], [], [], [(1, -1), (2, -1)], [], [], [], []]

private def normIAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 25)], [(1, 25)], [(2, 25)], [(3, 25)], [(4, 25)], [(0, -10), (5, 5)], [(6, 25)], [(7, 25)],
    [(8, 25)], [(9, 25)], [(0, -15), (10, 5)], [(11, 25)], [(12, 25)], [(13, 25)], [(14, 25)],
    [(0, -20), (15, 5)], [(16, 25)], [(17, 25)], [(18, 25)], [(19, 25)]]

private def oldBAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(0, 2), (1, 5)], [(0, 3), (2, 5)], [(0, 4), (3, 5)]]

private def oldUAt4 : Array (List (ℕ × ℤ)) :=
  #[[], [(0, -1), (3, -1)], [], [], [], [], [(0, -1), (1, -1), (3, -1)], [], [], [], [], [(0, -1),
    (1, 1), (2, -1), (3, -1)], [], [], [], [], [(0, -1), (2, 1), (3, -2)], [], [], []]

private def oldPAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(0, -1), (3, -1)], [(0, -1), (3, -1)], [(0, -1)]]

private def oldQAt4 : Array (List (ℕ × ℤ)) :=
  #[[], [(1, -4), (6, -1)], [(1, -3), (6, -1), (11, -1)], [(1, -1)]]

private def oldIAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 25)], [(0, -10), (1, 5)], [(0, -15), (2, 5)], [(0, -20), (3, 5)]]

private def lowToAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1), (2, -1), (3, 2)], [(2, -1), (3, 1)], [(1, -1), (2, -1), (3, 1)], [(1, 1), (2, -2),
    (3, 1)]]

private def lowFromAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1), (1, -4), (2, 1), (3, 1)], [(1, 1), (2, -1)], [(1, 2), (2, -1), (3, -1)], [(1, 3),
    (2, -1), (3, -1)]]

private def FCAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 5)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(1, 2), (6, 5)], [(2, 2), (7, 5)],
    [(3, 2), (8, 5)], [(4, 2), (9, 5)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)],
    [(15, 1)], [(16, 1)], [(17, 1)], [(18, 1)], [(19, 1)]]

private def FneedAt4 : Array (List (ℕ × ℤ)) :=
  #[[(1, -4), (6, 1), (11, 1), (16, 1), (20, 1)], [(2, -4), (7, 1), (12, 1), (17, 1)], [(3, -4),
    (8, 1), (13, 1), (18, 1)], [(4, -4), (9, 1), (14, 1), (19, 1)], [(0, 1), (5, -4), (10, 1),
    (15, 1)], [(1, 5), (6, -5), (20, -2), (21, 1)], [(2, 1), (7, -1)], [(3, 1), (8, -1)], [(4, 1),
    (9, -1)], [(5, 1), (10, -1)], [(1, 10), (6, -5), (11, -5), (20, -3), (22, 1)], [(2, 3), (7, 1),
    (12, -2), (17, -1)], [(3, 3), (8, 1), (13, -2), (18, -1)], [(4, 3), (9, 1), (14, -2), (19, -1)],
    [(0, -1), (5, 3), (10, 1), (15, -2)], [(1, 15), (6, -5), (11, -5), (16, -5), (20, -4), (23, 1)],
    [(2, 2), (12, -1), (17, -1)], [(3, 2), (13, -1), (18, -1)], [(4, 2), (14, -1), (19, -1)],
    [(5, 2), (15, -1)]]

private def FsectionAt4 : Array (List (ℕ × ℤ)) :=
  #[[(9, -1), (14, -1), (19, 2)], [], [(1, -1), (6, -1), (16, -1)], [(2, -1), (7, -1), (17, -1)],
    [(3, -1), (8, -1), (18, -1)], [(4, -1), (9, -2), (14, -1), (19, 1)], [(0, -4), (15, -1)],
    [(1, -1), (6, -2), (16, -1)], [(2, -1), (7, -2), (17, -1)], [(3, -1), (8, -2), (18, -1)],
    [(4, -1), (9, -3), (14, -1), (19, 1)], [], [(1, -2), (6, -3), (11, -1), (16, -1)], [(2, -2),
    (7, -3), (12, -1), (17, -1)], [(3, -2), (8, -3), (13, -1), (18, -1)], [(4, -2), (9, -4),
    (14, -2), (19, 1)], [], [(6, 1), (11, 1), (16, -2)], [(7, 1), (12, 1), (17, -2)], [(8, 1),
    (13, 1), (18, -2)], [(0, 5), (15, 1)], [(0, -10), (5, 1), (15, -3)], [(0, -5), (10, 1),
    (15, -2)], []]

private def FVAt4 : Array (List (ℕ × ℤ)) :=
  #[[(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)],
    [(14, 1)], [(15, 1)], [(16, 1)], [(17, 1)], [(18, 1)], [(19, 1)], [(0, 1)], [(1, -2), (6, 1)],
    [(2, -2), (7, 1)], [(3, -2), (8, 1)], [(4, -2), (9, 1)]]

private def FViAt4 : Array (List (ℕ × ℤ)) :=
  #[[(15, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(0, 2), (16, 1)], [(1, 2),
    (17, 1)], [(2, 2), (18, 1)], [(3, 2), (19, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8, 1)],
    [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)]]

private def FrightAt4 : Array (List (ℕ × ℤ)) :=
  #[[(15, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(16, 1)], [(17, 1)], [(18, 1)],
    [(19, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)],
    [(13, 1)], [(14, 1)]]

private def FrInvAt4 : Array (List (ℕ × ℤ)) :=
  #[[(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)],
    [(14, 1)], [(15, 1)], [(16, 1)], [(17, 1)], [(18, 1)], [(19, 1)], [(0, 1)], [(6, 1)], [(7, 1)],
    [(8, 1)], [(9, 1)]]

private def FGAt4 : Array (List (ℕ × ℤ)) :=
  #[[(1, -20), (6, 5), (11, 5), (16, 5), (20, 5)], [(2, -20), (7, 5), (12, 5), (17, 5)], [(3, -20),
    (8, 5), (13, 5), (18, 5)], [(4, -20), (9, 5), (14, 5), (19, 5)], [(0, 5), (5, -20), (10, 5),
    (15, 5)], [(1, -15), (6, -15), (11, 10), (16, 10), (21, 5)], [(2, -15), (7, -15), (12, 10),
    (17, 10)], [(3, -15), (8, -15), (13, 10), (18, 10)], [(4, -15), (9, -15), (14, 10), (19, 10)],
    [(0, 10), (5, -15), (10, -15), (15, 10)], [(1, -10), (6, -10), (11, -10), (16, 15), (22, 5)],
    [(2, -10), (7, -10), (12, -10), (17, 15)], [(3, -10), (8, -10), (13, -10), (18, 15)], [(4, -10),
    (9, -10), (14, -10), (19, 15)], [(0, 15), (5, -10), (10, -10), (15, -10)], [(1, -5), (6, -5),
    (11, -5), (16, -5), (23, 5)], [(2, -5), (7, -5), (12, -5), (17, -5)], [(3, -5), (8, -5),
    (13, -5), (18, -5)], [(4, -5), (9, -5), (14, -5), (19, -5)], [(0, 20), (5, -5), (10, -5),
    (15, -5)]]

private def HCAt4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 5)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8, 1)],
    [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)], [(15, 1)], [(1, 4), (6, 4),
    (11, 4), (16, 5)], [(2, 4), (7, 4), (12, 4), (17, 5)], [(3, 4), (8, 4), (13, 4), (18, 5)],
    [(4, 4), (9, 4), (14, 4), (19, 5)]]

private def HneedAt4 : Array (List (ℕ × ℤ)) :=
  #[[(1, -4), (6, 1), (11, 1), (16, 1), (20, 1)], [(2, -20), (7, 5), (12, 5), (17, 5), (21, -1),
    (36, -6)], [(3, -20), (8, 5), (13, 5), (18, 5), (22, -1), (32, -6), (37, 6)], [(4, -20), (9, 5),
    (14, 5), (19, 5), (23, -1), (28, -6), (33, 6)], [(0, 5), (5, -20), (10, 5), (15, 5), (24, -7),
    (29, 6)], [(1, 5), (6, -5), (20, -2), (25, 1)], [(2, -15), (7, -15), (12, 10), (17, 10),
    (21, 6), (26, -1), (36, -6)], [(3, -15), (8, -15), (13, 10), (18, 10), (27, -1), (32, -6)],
    [(4, -15), (9, -15), (14, 10), (19, 10), (28, -7), (38, 6)], [(0, 10), (5, -15), (10, -15),
    (15, 10), (24, -6), (29, -1), (34, 6)], [(1, 10), (6, -5), (11, -5), (20, -3), (30, 1)],
    [(2, -10), (7, -10), (12, -10), (17, 15), (26, 6), (31, -1), (36, -6)], [(3, -10), (8, -10),
    (13, -10), (18, 15), (22, 6), (32, -7)], [(4, -10), (9, -10), (14, -10), (19, 15), (28, -6),
    (33, -1)], [(0, 15), (5, -10), (10, -10), (15, -10), (24, -6), (34, -1), (39, 6)], [(1, 15),
    (6, -5), (11, -5), (16, -5), (20, -4), (35, 1)], [(2, 35), (7, 15), (12, -5), (17, -25),
    (21, -4), (26, -4), (31, 2), (36, 13)], [(3, 35), (8, 15), (13, -5), (18, -25), (22, -4),
    (27, 2), (32, 14), (37, -5)], [(4, 35), (9, 15), (14, -5), (19, -25), (23, 2), (28, 14),
    (33, -4), (38, -5)], [(0, -20), (5, 35), (10, 15), (15, -5), (24, 14), (29, -4), (34, -4),
    (39, -5)]]

private def HsectionAt4 : Array (List (ℕ × ℤ)) :=
  #[[(4, -237152), (9, -22123), (14, 406), (19, -7)], [], [], [], [], [(4, -199246), (9, -18587),
    (14, 341), (19, -6)], [(0, -4), (15, -1)], [(1, 308), (6, 56), (11, 14), (16, 7)], [],
    [(3, -28), (8, -1), (13, -112), (18, -14)], [], [], [(1, 88), (6, 16), (11, 4), (16, 2)],
    [(2, -10890), (7, 168), (12, -1759), (17, 84)], [(3, 60), (8, 1), (13, 240), (18, 30)],
    [(4, -33306), (9, -3107), (14, 57), (19, -1)], [], [(1, -220), (6, -40), (11, -10), (16, -5)],
    [(2, 12852), (7, -198), (12, 2076), (17, -99)], [(3, 4), (13, 16), (18, 2)], [(0, 5), (15, 1)],
    [(1, 1143), (6, 208), (11, 52), (16, 26)], [(2, -47095), (7, 726), (12, -7607), (17, 363)],
    [(3, -37), (13, -150), (18, -18)], [(4, -523053), (9, -48794), (14, 895), (19, -16)], [(0, -10),
    (5, 1), (15, -3)], [(1, 1182), (6, 215), (11, 54), (16, 27)], [(2, 3240), (7, -49), (12, 524),
    (17, -24)], [(3, -32), (13, -128), (18, -16)], [(4, -1049000), (9, -97858), (14, 1795),
    (19, -32)], [(0, -5), (10, 1), (15, -2)], [(1, 96), (6, 18), (11, 5), (16, 3)], [(2, 2730),
    (7, -42), (12, 441), (17, -21)], [(3, -68), (13, -273), (18, -34)], [(4, -745238), (9, -69521),
    (14, 1275), (19, -23)], [], [(1, -44), (6, -8), (11, -2), (16, -1)], [(2, -6754), (7, 104),
    (12, -1091), (17, 52)], [(3, -214), (8, -4), (13, -856), (18, -107)], [(4, -441966),
    (9, -41230), (14, 756), (19, -14)]]

private def HVAt4 : Array (List (ℕ × ℤ)) :=
  #[[(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8, 1)], [(9, 1)],
    [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)], [(15, 1)], [(0, 1)], [(1, -4), (6, -4),
    (11, -4), (16, 1)], [(2, -4), (7, -4), (12, -4), (17, 1)], [(3, -4), (8, -4), (13, -4),
    (18, 1)], [(4, -4), (9, -4), (14, -4), (19, 1)]]

private def HViAt4 : Array (List (ℕ × ℤ)) :=
  #[[(15, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)],
    [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)], [(0, 4), (5, 4),
    (10, 4), (16, 1)], [(1, 4), (6, 4), (11, 4), (17, 1)], [(2, 4), (7, 4), (12, 4), (18, 1)],
    [(3, 4), (8, 4), (13, 4), (19, 1)]]

private def HrightAt4 : Array (List (ℕ × ℤ)) :=
  #[[(15, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)],
    [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)], [(16, 1)], [(17, 1)],
    [(18, 1)], [(19, 1)]]

private def HrInvAt4 : Array (List (ℕ × ℤ)) :=
  #[[(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8, 1)], [(9, 1)],
    [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)], [(15, 1)], [(0, 1)], [(16, 1)],
    [(17, 1)], [(18, 1)], [(19, 1)]]

private def HGAt4 : Array (List (ℕ × ℤ)) :=
  #[[(1, -20), (6, 5), (11, 5), (16, 5), (20, 5)], [(2, -20), (7, 5), (12, 5), (17, 5), (21, -1),
    (36, -6)], [(3, -20), (8, 5), (13, 5), (18, 5), (22, -1), (32, -6), (37, 6)], [(4, -20), (9, 5),
    (14, 5), (19, 5), (23, -1), (28, -6), (33, 6)], [(0, 5), (5, -20), (10, 5), (15, 5), (24, -7),
    (29, 6)], [(1, -15), (6, -15), (11, 10), (16, 10), (25, 5)], [(2, -15), (7, -15), (12, 10),
    (17, 10), (21, 6), (26, -1), (36, -6)], [(3, -15), (8, -15), (13, 10), (18, 10), (27, -1),
    (32, -6)], [(4, -15), (9, -15), (14, 10), (19, 10), (28, -7), (38, 6)], [(0, 10), (5, -15),
    (10, -15), (15, 10), (24, -6), (29, -1), (34, 6)], [(1, -10), (6, -10), (11, -10), (16, 15),
    (30, 5)], [(2, -10), (7, -10), (12, -10), (17, 15), (26, 6), (31, -1), (36, -6)], [(3, -10),
    (8, -10), (13, -10), (18, 15), (22, 6), (32, -7)], [(4, -10), (9, -10), (14, -10), (19, 15),
    (28, -6), (33, -1)], [(0, 15), (5, -10), (10, -10), (15, -10), (24, -6), (34, -1), (39, 6)],
    [(1, -5), (6, -5), (11, -5), (16, -5), (35, 5)], [(2, -5), (7, -5), (12, -5), (17, -5), (31, 6),
    (36, -7)], [(3, -5), (8, -5), (13, -5), (18, -5), (27, 6), (32, -6), (37, -1)], [(4, -5),
    (9, -5), (14, -5), (19, -5), (23, 6), (28, -6), (38, -1)], [(0, 20), (5, -5), (10, -5),
    (15, -5), (24, -6), (39, -1)]]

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
  #[[(1, -42), (8, 7), (15, 7), (22, 7), (29, 7), (36, 7)], [(2, -42), (9, 7), (16, 7), (23, 7),
    (30, 7), (37, 7)], [(3, -42), (10, 7), (17, 7), (24, 7), (31, 7), (38, 7)], [(4, -42), (11, 7),
    (18, 7), (25, 7), (32, 7), (39, 7)], [(5, -42), (12, 7), (19, 7), (26, 7), (33, 7), (40, 7)],
    [(6, -42), (13, 7), (20, 7), (27, 7), (34, 7), (41, 7)], [(0, 7), (7, -42), (14, 7), (21, 7),
    (28, 7), (35, 7)], [(1, -35), (8, -35), (15, 14), (22, 14), (29, 14), (36, 14)], [(2, -35),
    (9, -35), (16, 14), (23, 14), (30, 14), (37, 14)], [(3, -35), (10, -35), (17, 14), (24, 14),
    (31, 14), (38, 14)], [(4, -35), (11, -35), (18, 14), (25, 14), (32, 14), (39, 14)], [(5, -35),
    (12, -35), (19, 14), (26, 14), (33, 14), (40, 14)], [(6, -35), (13, -35), (20, 14), (27, 14),
    (34, 14), (41, 14)], [(0, 14), (7, -35), (14, -35), (21, 14), (28, 14), (35, 14)], [(1, -28),
    (8, -28), (15, -28), (22, 21), (29, 21), (36, 21)], [(2, -28), (9, -28), (16, -28), (23, 21),
    (30, 21), (37, 21)], [(3, -28), (10, -28), (17, -28), (24, 21), (31, 21), (38, 21)], [(4, -28),
    (11, -28), (18, -28), (25, 21), (32, 21), (39, 21)], [(5, -28), (12, -28), (19, -28), (26, 21),
    (33, 21), (40, 21)], [(6, -28), (13, -28), (20, -28), (27, 21), (34, 21), (41, 21)], [(0, 21),
    (7, -28), (14, -28), (21, -28), (28, 21), (35, 21)], [(1, -21), (8, -21), (15, -21), (22, -21),
    (29, 28), (36, 28)], [(2, -21), (9, -21), (16, -21), (23, -21), (30, 28), (37, 28)], [(3, -21),
    (10, -21), (17, -21), (24, -21), (31, 28), (38, 28)], [(4, -21), (11, -21), (18, -21),
    (25, -21), (32, 28), (39, 28)], [(5, -21), (12, -21), (19, -21), (26, -21), (33, 28), (40, 28)],
    [(6, -21), (13, -21), (20, -21), (27, -21), (34, 28), (41, 28)], [(0, 28), (7, -21), (14, -21),
    (21, -21), (28, -21), (35, 28)], [(1, -14), (8, -14), (15, -14), (22, -14), (29, -14),
    (36, 35)], [(2, -14), (9, -14), (16, -14), (23, -14), (30, -14), (37, 35)], [(3, -14),
    (10, -14), (17, -14), (24, -14), (31, -14), (38, 35)], [(4, -14), (11, -14), (18, -14),
    (25, -14), (32, -14), (39, 35)], [(5, -14), (12, -14), (19, -14), (26, -14), (33, -14),
    (40, 35)], [(6, -14), (13, -14), (20, -14), (27, -14), (34, -14), (41, 35)], [(0, 35), (7, -14),
    (14, -14), (21, -14), (28, -14), (35, -14)], [(1, -7), (8, -7), (15, -7), (22, -7), (29, -7),
    (36, -7)], [(2, -7), (9, -7), (16, -7), (23, -7), (30, -7), (37, -7)], [(3, -7), (10, -7),
    (17, -7), (24, -7), (31, -7), (38, -7)], [(4, -7), (11, -7), (18, -7), (25, -7), (32, -7),
    (39, -7)], [(5, -7), (12, -7), (19, -7), (26, -7), (33, -7), (40, -7)], [(6, -7), (13, -7),
    (20, -7), (27, -7), (34, -7), (41, -7)], [(0, 42), (7, -7), (14, -7), (21, -7), (28, -7),
    (35, -7)]]

private def annAt5 : Array (List (ℕ × ℤ)) :=
  #[[(34, -1), (41, 2)], [(0, -1), (35, -1)], [(1, -1), (36, -1)], [(2, -1), (37, -1)], [(3, -1),
    (38, -1)], [(4, -1), (39, -1)], [(5, -1), (40, -1)], [(6, -1), (34, -1), (41, 1)], [(0, 1),
    (7, -1), (35, -1)], [(1, 1), (8, -1), (36, -1)], [(2, 1), (9, -1), (37, -1)], [(3, 1), (10, -1),
    (38, -1)], [(4, 1), (11, -1), (39, -1)], [(5, 1), (12, -1), (40, -1)], [(6, 1), (13, -1),
    (34, -1), (41, 1)], [(7, 1), (14, -1), (35, -1)], [(8, 1), (15, -1), (36, -1)], [(9, 1),
    (16, -1), (37, -1)], [(10, 1), (17, -1), (38, -1)], [(11, 1), (18, -1), (39, -1)], [(12, 1),
    (19, -1), (40, -1)], [(13, 1), (20, -1), (34, -1), (41, 1)], [(14, 1), (21, -1), (35, -1)],
    [(15, 1), (22, -1), (36, -1)], [(16, 1), (23, -1), (37, -1)], [(17, 1), (24, -1), (38, -1)],
    [(18, 1), (25, -1), (39, -1)], [(19, 1), (26, -1), (40, -1)], [(20, 1), (27, -1), (34, -1),
    (41, 1)], [(21, 1), (28, -1), (35, -1)], [(22, 1), (29, -1), (36, -1)], [(23, 1), (30, -1),
    (37, -1)], [(24, 1), (31, -1), (38, -1)], [(25, 1), (32, -1), (39, -1)], [(26, 1), (33, -1),
    (40, -1)], [(27, 1), (34, -2), (41, 1)], [(28, 1), (35, -2)], [(29, 1), (36, -2)], [(30, 1),
    (37, -2)], [(31, 1), (38, -2)], [(32, 1), (39, -2)], [(33, 1), (40, -2)]]

private def lowDAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1), (1, -6), (2, 1), (3, 1), (4, 1), (5, 1)], [(0, 2), (1, -5), (2, -5), (3, 2), (4, 2),
    (5, 2)], [(0, 3), (1, -4), (2, -4), (3, -4), (4, 3), (5, 3)], [(0, 4), (1, -3), (2, -3),
    (3, -3), (4, -3), (5, 4)], [(0, 5), (1, -2), (2, -2), (3, -2), (4, -2), (5, -2)], [(0, 6),
    (1, -1), (2, -1), (3, -1), (4, -1), (5, -1)]]

private def TAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 7)], [(1, -1), (36, -8)], [(2, -1), (30, -8), (37, 8)], [(3, -1), (24, -8), (31, 8)],
    [(4, -1), (18, -8), (25, 8)], [(5, -1), (12, -8), (19, 8)], [(6, -9), (13, 8)], [(7, 7)],
    [(1, 8), (8, -1), (36, -8)], [(9, -1), (30, -8)], [(10, -1), (24, -8), (38, 8)], [(11, -1),
    (18, -8), (32, 8)], [(12, -9), (26, 8)], [(6, -8), (13, -1), (20, 8)], [(14, 7)], [(8, 8),
    (15, -1), (36, -8)], [(2, 8), (16, -1), (30, -8)], [(17, -1), (24, -8)], [(18, -9), (39, 8)],
    [(12, -8), (19, -1), (33, 8)], [(6, -8), (20, -1), (27, 8)], [(21, 7)], [(15, 8), (22, -1),
    (36, -8)], [(9, 8), (23, -1), (30, -8)], [(3, 8), (24, -9)], [(18, -8), (25, -1)], [(12, -8),
    (26, -1), (40, 8)], [(6, -8), (27, -1), (34, 8)], [(28, 7)], [(22, 8), (29, -1), (36, -8)],
    [(16, 8), (30, -9)], [(10, 8), (24, -8), (31, -1)], [(4, 8), (18, -8), (32, -1)], [(12, -8),
    (33, -1)], [(6, -8), (34, -1), (41, 8)], [(35, 7)], [(29, 8), (36, -9)], [(23, 8), (30, -8),
    (37, -1)], [(17, 8), (24, -8), (38, -1)], [(11, 8), (18, -8), (39, -1)], [(5, 8), (12, -8),
    (40, -1)], [(6, -8), (41, -1)]]

private def sigAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 8)], [(36, -8)], [(30, -8), (37, 8)], [(24, -8), (31, 8)], [(18, -8), (25, 8)], [(12, -8),
    (19, 8)], [(6, -8), (13, 8)], [(7, 8)], [(1, 8), (36, -8)], [(30, -8)], [(24, -8), (38, 8)],
    [(18, -8), (32, 8)], [(12, -8), (26, 8)], [(6, -8), (20, 8)], [(14, 8)], [(8, 8), (36, -8)],
    [(2, 8), (30, -8)], [(24, -8)], [(18, -8), (39, 8)], [(12, -8), (33, 8)], [(6, -8), (27, 8)],
    [(21, 8)], [(15, 8), (36, -8)], [(9, 8), (30, -8)], [(3, 8), (24, -8)], [(18, -8)], [(12, -8),
    (40, 8)], [(6, -8), (34, 8)], [(28, 8)], [(22, 8), (36, -8)], [(16, 8), (30, -8)], [(10, 8),
    (24, -8)], [(4, 8), (18, -8)], [(12, -8)], [(6, -8), (41, 8)], [(35, 8)], [(29, 8), (36, -8)],
    [(23, 8), (30, -8)], [(17, 8), (24, -8)], [(11, 8), (18, -8)], [(5, 8), (12, -8)], [(6, -8)]]

private def normAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 299593)], [(1, -262143), (8, 229376), (15, 28672), (22, 3584), (29, 448), (36, 56)],
    [(2, -511), (9, -261632), (16, 262080), (23, -32704), (30, 32760), (37, -4088)], [(3, -63),
    (10, -4032), (17, -258048), (24, 262136), (31, -504), (38, -32256)], [(4, -32767), (11, 32256),
    (18, 504), (25, -262136), (32, 258048), (39, 4032)], [(5, -4095), (12, 4088), (19, -32760),
    (26, 32704), (33, -262080), (40, 261632)], [(6, -7), (13, -56), (20, -448), (27, -3584),
    (34, -28672), (41, -229376)], [(7, 299593)], [(1, -262136), (8, -32767), (15, 258048),
    (22, 32256), (29, 4032), (36, 504)], [(2, 3584), (9, -262143), (16, 448), (23, 229376),
    (30, 56), (37, 28672)], [(3, 32704), (10, -4095), (17, -262080), (24, 4088), (31, 261632),
    (38, -32760)], [(4, -32704), (11, -511), (18, 32760), (25, -261632), (32, -4088), (39, 262080)],
    [(5, -3584), (12, -7), (19, -28672), (26, -56), (33, -229376), (40, -448)], [(6, 262136),
    (13, -63), (20, -504), (27, -4032), (34, -32256), (41, -258048)], [(14, 299593)], [(1, -262080),
    (8, -32760), (15, -4095), (22, 261632), (29, 32704), (36, 4088)], [(2, -504), (9, -258048),
    (16, -63), (23, -32256), (30, 262136), (37, -4032)], [(3, 448), (10, 28672), (17, -262143),
    (24, 56), (31, 3584), (38, 229376)], [(4, -28672), (11, -448), (18, -7), (25, -229376),
    (32, -3584), (39, -56)], [(5, 258048), (12, 504), (19, -32767), (26, 4032), (33, -262136),
    (40, 32256)], [(6, 32760), (13, 262080), (20, -511), (27, -4088), (34, -32704), (41, -261632)],
    [(21, 299593)], [(1, -261632), (8, -32704), (15, -4088), (22, -511), (29, 262080), (36, 32760)],
    [(2, 32256), (9, -262136), (16, 4032), (23, -32767), (30, 504), (37, 258048)], [(3, -56),
    (10, -3584), (17, -229376), (24, -7), (31, -448), (38, -28672)], [(4, 229376), (11, 3584),
    (18, 56), (25, -262143), (32, 28672), (39, 448)], [(5, -4032), (12, 262136), (19, -32256),
    (26, -63), (33, -258048), (40, -504)], [(6, 4088), (13, 32704), (20, 261632), (27, -4095),
    (34, -32760), (41, -262080)], [(28, 299593)], [(1, -258048), (8, -32256), (15, -4032),
    (22, -504), (29, -63), (36, 262136)], [(2, -448), (9, -229376), (16, -56), (23, -28672),
    (30, -7), (37, -3584)], [(3, 262080), (10, -4088), (17, -261632), (24, 32760), (31, -511),
    (38, -32704)], [(4, -32760), (11, 261632), (18, 4088), (25, -262080), (32, -4095), (39, 32704)],
    [(5, 28672), (12, 56), (19, 229376), (26, 448), (33, -262143), (40, 3584)], [(6, 504),
    (13, 4032), (20, 32256), (27, 258048), (34, -32767), (41, -262136)], [(35, 299593)],
    [(1, -229376), (8, -28672), (15, -3584), (22, -448), (29, -56), (36, -7)], [(2, 261632),
    (9, -262080), (16, 32704), (23, -32760), (30, 4088), (37, -4095)], [(3, 4032), (10, 258048),
    (17, -262136), (24, 504), (31, 32256), (38, -32767)], [(4, -32256), (11, -504), (18, 262136),
    (25, -258048), (32, -4032), (39, -63)], [(5, -4088), (12, 32760), (19, -32704), (26, 262080),
    (33, -261632), (40, -511)], [(6, 56), (13, 448), (20, 3584), (27, 28672), (34, 229376),
    (41, -262143)]]

private def P0At5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 7)], [], [], [], [], [], [], [(1, 7)], [], [], [], [], [], [], [(2, 7)], [], [], [], [],
    [], [], [(3, 7)], [], [], [], [], [], [], [(4, 7)], [], [], [], [], [], [], [(5, 7)], [], [],
    [], [], [], []]

private def lowInvAt5 : Array (List (ℕ × ℤ)) :=
  #[[(4, -1), (5, 2)], [(0, -1), (4, -1), (5, 1)], [(0, 1), (1, -1), (4, -1), (5, 1)], [(1, 1),
    (2, -1), (4, -1), (5, 1)], [(2, 1), (3, -1), (4, -1), (5, 1)], [(3, 1), (4, -2), (5, 1)]]

private def fixBAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 7)], [(2, 7)], [(3, 7)], [(4, 7)], [(5, 7)], [(6, 7)], [(0, 2), (7, 7)],
    [(8, 7)], [(9, 7)], [(10, 7)], [(11, 7)], [(12, 7)], [(13, 7)], [(0, 3), (14, 7)], [(1, 28),
    (8, 21), (15, 49)], [(2, 28), (9, 21), (16, 49)], [(3, 28), (10, 21), (17, 49)], [(4, 28),
    (11, 21), (18, 49)], [(5, 28), (12, 21), (19, 49)], [(6, 28), (13, 21), (20, 49)], [(0, 4),
    (21, 7)], [(1, 42), (8, 42), (22, 49)], [(2, 42), (9, 42), (23, 49)], [(3, 42), (10, 42),
    (24, 49)], [(4, 42), (11, 42), (25, 49)], [(5, 42), (12, 42), (26, 49)], [(6, 42), (13, 42),
    (27, 49)], [(0, 5), (28, 7)], [(1, 42), (8, 21), (29, 49)], [(2, 42), (9, 21), (30, 49)],
    [(3, 42), (10, 21), (31, 49)], [(4, 42), (11, 21), (32, 49)], [(5, 42), (12, 21), (33, 49)],
    [(6, 42), (13, 21), (34, 49)], [(0, 6), (35, 7)], [(1, 28), (8, 7), (36, 49)], [(2, 28), (9, 7),
    (37, 49)], [(3, 28), (10, 7), (38, 49)], [(4, 28), (11, 7), (39, 49)], [(5, 28), (12, 7),
    (40, 49)], [(6, 28), (13, 7), (41, 49)]]

private def fixUAt5 : Array (List (ℕ × ℤ)) :=
  #[[(6, -6), (13, -1), (34, 1), (41, -10)], [(0, -1), (35, -1)], [(1, 3), (8, -1), (29, -8),
    (36, 17)], [(2, 3), (9, -1), (23, -8), (30, 16), (37, -7)], [(3, 3), (10, 7), (17, -8),
    (24, 16), (31, -8), (38, 1)], [(4, 3), (11, -1), (18, 16), (25, -8), (39, 1)], [(5, -5),
    (12, -1), (19, -8), (40, 1)], [(6, -3), (13, -2), (34, 1), (41, -9)], [(0, -1), (7, -1),
    (35, -1)], [(1, -3), (8, -2), (29, -8), (36, 9)], [(2, 5), (9, -2), (23, -8), (30, 8), (37, 9)],
    [(3, 5), (10, 6), (17, -8), (24, 8), (31, 8), (38, -7)], [(4, 5), (11, 6), (18, 8), (25, 8),
    (32, -8), (39, 1)], [(5, -3), (12, -2), (19, 8), (26, -8), (40, 1)], [(6, -9), (13, -3),
    (20, -8), (34, 1), (41, -9)], [(0, -1), (7, 1), (14, -1), (35, -1)], [(8, -3), (15, 1),
    (29, -8), (36, 9)], [(9, -3), (16, 1), (23, -8), (30, 8), (37, 1)], [(3, 8), (10, 5), (17, -7),
    (24, 8), (38, 9)], [(4, 8), (11, 5), (18, 9), (32, 8), (39, -7)], [(12, 5), (19, 1), (26, 8),
    (33, -8), (40, 1)], [(6, -6), (13, -4), (20, 9), (27, -8), (34, 1), (41, -9)], [(0, -1),
    (14, 1), (21, -1), (35, -1)], [(1, -6), (8, -4), (15, -9), (22, 1), (29, -8), (36, 9)], [(2, 2),
    (9, -4), (16, -1), (23, -7), (30, 8), (37, 1)], [(3, 2), (10, 4), (17, -9), (24, 9), (38, 1)],
    [(4, 10), (11, 4), (18, 7), (25, 1), (39, 9)], [(5, 2), (12, 4), (19, -1), (26, 1), (33, 8),
    (40, -7)], [(6, -4), (13, 3), (20, -1), (27, 9), (34, -7), (41, -9)], [(0, -1), (21, 1),
    (28, -1), (35, -1)], [(1, -4), (8, -6), (15, 8), (22, -9), (29, -7), (36, 9)], [(2, -4),
    (9, -6), (16, -8), (23, -9), (30, 9), (37, 1)], [(3, 4), (10, 2), (17, -8), (24, 7), (31, 1),
    (38, 1)], [(4, 4), (11, 2), (18, 8), (25, -1), (32, 1), (39, 1)], [(5, 4), (12, 2), (26, -1),
    (33, 1), (40, 9)], [(6, -2), (13, 1), (27, -1), (34, 10), (41, -17)], [(0, -1), (28, 1),
    (35, -2)], [(1, -2), (8, 1), (22, 8), (29, -17), (36, 10)], [(2, -2), (9, -7), (16, 8),
    (23, -16), (30, 7), (37, 2)], [(3, -2), (10, 1), (17, -16), (24, 8), (31, -1), (38, 2)],
    [(4, 6), (11, 1), (18, 8), (32, -1), (39, 2)], [(5, -2), (12, 1), (33, -1), (40, 2)]]

private def fixPAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, -4), (8, 6), (15, -2), (29, 1), (36, -6)], [(2, -3), (7, 2), (16, 2), (21, -2),
    (23, 5), (30, -10), (35, -4), (37, 1)], [(3, -5), (17, 5), (24, 1), (31, -2), (38, 2)], [(4, 5),
    (11, 2), (14, 1), (18, -9), (21, -1), (25, 4), (32, -1), (35, 8), (39, -4)], [(5, 2), (12, -4),
    (19, -1), (26, 1), (33, 4), (40, -3)], [(6, -4), (13, -2), (20, -1), (41, 11)], [(0, -1),
    (2, -3), (9, 4), (16, -3), (23, 4), (30, -3), (35, -1), (37, -4)], [(1, 2), (8, -5), (15, 6),
    (22, -1), (29, -14), (36, 14)], [(2, -2), (7, -1), (9, 2), (16, -1), (21, 1), (23, 11),
    (30, -8), (35, 2), (37, -5)], [(3, 2), (10, 3), (17, -2), (24, 5), (31, -2), (38, 1)], [(4, -5),
    (11, 3), (14, -4), (18, 4), (21, 4), (25, -2), (35, -20), (39, -1)], [(5, 12), (12, -9),
    (19, -3), (26, 1), (33, -2), (40, 1)], [(6, 2), (13, -4), (20, -1), (27, 1), (34, 5),
    (41, -11)], [(0, -1), (35, -2)], [(1, 3), (8, 1), (22, -1), (29, -10), (36, 6)], [(9, 1),
    (16, -2), (23, 10), (30, -12), (37, 2)], [(3, -5), (10, -2), (17, 3), (24, -1), (31, -1),
    (38, 6)], [(4, 1), (11, -2), (18, 1), (32, 1), (35, -7), (39, -5)], [(5, 7), (12, -8), (26, 4),
    (33, -3), (40, 5)], [(6, 2), (13, -1), (20, -1), (27, 6), (34, -5), (41, 13)], [(0, -1),
    (35, -1)], [(1, -1), (8, -3), (15, 2), (22, -1), (29, -11), (36, 12)], [(2, -7), (7, 2), (9, 1),
    (16, 6), (21, -2), (23, -5), (35, -4), (37, 6)], [(3, 2), (10, -6), (17, 13), (24, -13),
    (31, 2), (38, 1)], [(11, 4), (18, 1), (25, -2), (32, 1), (35, -6), (39, -2)], [(5, 9), (12, -9),
    (19, 3), (26, -3), (33, -1), (40, 6)], [(6, -5), (13, 5), (27, -4), (34, 1), (41, -2)],
    [(0, -1), (35, -1)], [(1, -2), (8, 4), (15, 1), (22, -1), (29, -2), (36, 5)], [(2, -3), (7, 2),
    (9, 4), (16, 1), (21, -2), (23, 6), (30, -11), (35, -4)], [(3, 3), (10, -1), (17, 11),
    (24, -11), (38, -3)], [(4, -3), (11, -6), (14, -6), (18, 10), (21, 6), (25, -3), (32, -3),
    (35, -15), (39, 7)], [(5, 9), (12, -2), (19, -6), (26, 4), (33, -3), (40, -3)], [(13, -1),
    (20, -1), (27, 6), (34, -7), (41, 19)], [(0, -1)], [(1, 2), (8, 1), (22, -1), (29, -10),
    (36, 7)], [(2, -4), (7, 2), (9, 2), (16, 2), (21, -2), (23, -5), (30, 7), (35, -4), (37, -2)],
    [(3, -4), (10, 5), (17, -6), (24, 1), (31, -2), (38, 5)], [(4, 7), (11, -4), (14, 1), (18, 1),
    (21, -1), (32, -3), (35, 19), (39, 3)], [(5, -8), (12, 4), (19, 2), (26, -2), (33, -1)],
    [(6, -4), (27, -2), (34, 6), (41, -4)]]

private def fixQAt5 : Array (List (ℕ × ℤ)) :=
  #[[], [(2, 24), (9, -3), (16, 19), (23, -15), (30, -7), (37, -6)], [(3, 24), (10, 14), (15, -14),
    (17, -10), (22, -14), (24, 8), (31, 5), (38, -5)], [(4, -11), (11, 1), (18, -15), (25, -10),
    (32, 23), (39, 21)], [(1, 9), (5, 24), (8, 9), (12, -2), (15, 9), (22, 2), (26, 23), (29, 9),
    (33, 11), (36, 9), (40, -22)], [(6, 10), (13, 13), (20, 9), (27, -16), (34, 1), (41, -3)],
    [(0, -24), (7, 3), (14, 16), (21, 22), (28, 21), (35, 13)], [(1, -6), (8, -1), (10, 21),
    (17, -7), (24, 14), (31, -14), (38, 7)], [(2, -9), (9, -7), (16, -19), (23, 11), (30, -22),
    (37, -20)], [(3, -5), (10, 17), (15, 7), (17, 4), (22, 7), (24, 19), (31, 6), (38, 14)],
    [(4, -20), (11, -10), (18, -14), (25, 24), (32, 13), (39, -5)], [(1, -24), (5, -17), (8, -24),
    (12, -6), (15, -24), (19, -2), (22, 4), (26, 2), (29, -24), (33, -8), (36, -24), (40, 24)],
    [(6, -4), (13, 16), (20, 8), (27, 21), (34, 6), (41, 12)], [(0, -12), (7, -21), (14, 5),
    (21, 10), (28, 1), (35, -22)], [(1, -6), (8, -2), (15, -2), (22, -1), (29, -1), (36, -1)],
    [(2, 17), (9, 8), (16, -12), (23, -21), (30, -22), (37, -16)], [(3, 24), (10, 4), (17, 8),
    (24, 5), (31, -1), (38, 11)], [(4, 8), (11, 15), (18, -24), (25, -22), (32, 9), (39, 16)],
    [(1, -7), (8, -7), (12, -3), (15, -7), (19, -10), (22, -7), (26, 22), (29, -7), (33, -2),
    (36, -7), (40, -9)], [(6, 16), (13, 19), (20, -10), (27, 13), (34, -23), (41, 14)], [(0, 23),
    (7, 11), (14, 17), (21, 19), (28, -15), (35, 7)], [(1, -4), (8, -1), (15, -1), (22, -1)],
    [(2, -3), (9, -22), (16, -19), (23, -1), (30, -11), (37, -6)], [(3, 9), (10, -24), (15, -14),
    (17, -17), (22, -14), (24, 21), (31, 15), (38, -17)], [(4, 23), (11, 15), (18, -1), (25, 4),
    (32, -10), (39, 24)], [(1, -6), (5, -15), (8, -6), (12, -1), (15, -6), (19, -7), (22, -6),
    (26, 2), (29, -6), (33, 15), (36, -6), (40, 16)], [(6, 15), (13, -2), (20, 11), (27, 22),
    (34, -22), (41, 17)], [(0, -12), (7, 14), (14, -17), (21, -14), (28, 10), (35, 5)], [(1, -3),
    (8, -1), (15, -1), (22, -1), (29, -1)], [(2, -21), (9, 7), (16, 22), (23, -1), (30, -10),
    (37, -5)], [(3, 19), (10, 14), (15, -14), (17, 5), (22, -14), (24, 22), (31, -4), (38, -8)],
    [(4, 6), (11, 7), (18, 17), (25, 20), (32, 1), (39, 8)], [(1, -21), (5, -23), (8, -21),
    (12, -4), (15, -21), (19, 17), (22, 21), (26, -21), (29, -21), (33, -16), (36, -21), (40, 4)],
    [(6, -24), (13, 15), (20, -8), (27, 10), (34, 22), (41, 18)], [(0, 15), (7, 15), (14, 21),
    (21, 23), (28, -10), (35, 20)], [(1, -1)], [(2, 13), (9, 3), (16, -11), (23, -19), (30, -20),
    (37, -14)], [(3, -21), (10, -5), (15, -14), (17, -10), (22, -14), (24, 16), (31, 3), (38, -6)],
    [(4, 9), (11, 17), (18, -9), (25, -15), (32, 10), (39, -24)], [(1, 20), (5, -5), (8, 20),
    (12, -2), (15, 20), (19, 11), (22, 13), (26, -4), (29, 20), (33, 20), (36, 20), (40, -23)],
    [(13, -12), (20, 1), (27, 3), (34, 9), (41, -24)], [(0, -18), (7, 6), (14, 6), (21, 7),
    (28, 15), (35, -19)]]

private def fixIAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 49)], [(1, 7)], [(2, 7)], [(3, 7)], [(4, 7)], [(5, 7)], [(6, 7)], [(0, -14), (7, 7)],
    [(8, 7)], [(9, 7)], [(10, 7)], [(11, 7)], [(12, 7)], [(13, 7)], [(0, -21), (14, 7)], [(1, -4),
    (8, -3), (15, 1)], [(2, -4), (9, -3), (16, 1)], [(3, -4), (10, -3), (17, 1)], [(4, -4),
    (11, -3), (18, 1)], [(5, -4), (12, -3), (19, 1)], [(6, -4), (13, -3), (20, 1)], [(0, -28),
    (21, 7)], [(1, -6), (8, -6), (22, 1)], [(2, -6), (9, -6), (23, 1)], [(3, -6), (10, -6),
    (24, 1)], [(4, -6), (11, -6), (25, 1)], [(5, -6), (12, -6), (26, 1)], [(6, -6), (13, -6),
    (27, 1)], [(0, -35), (28, 7)], [(1, -6), (8, -3), (29, 1)], [(2, -6), (9, -3), (30, 1)],
    [(3, -6), (10, -3), (31, 1)], [(4, -6), (11, -3), (32, 1)], [(5, -6), (12, -3), (33, 1)],
    [(6, -6), (13, -3), (34, 1)], [(0, -42), (35, 7)], [(1, -4), (8, -1), (36, 1)], [(2, -4),
    (9, -1), (37, 1)], [(3, -4), (10, -1), (38, 1)], [(4, -4), (11, -1), (39, 1)], [(5, -4),
    (12, -1), (40, 1)], [(6, -4), (13, -1), (41, 1)]]

private def normBAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(0, 2), (7, 7)],
    [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(0, 3), (14, 7)], [(15, 1)],
    [(16, 1)], [(17, 1)], [(18, 1)], [(19, 1)], [(20, 1)], [(0, 4), (21, 7)], [(22, 1)], [(23, 1)],
    [(24, 1)], [(25, 1)], [(26, 1)], [(27, 1)], [(0, 5), (28, 7)], [(29, 1)], [(30, 1)], [(31, 1)],
    [(32, 1)], [(33, 1)], [(34, 1)], [(0, 6), (35, 7)], [(36, 1)], [(37, 1)], [(38, 1)], [(39, 1)],
    [(40, 1)], [(41, 1)]]

private def normUAt5 : Array (List (ℕ × ℤ)) :=
  #[[(6, -8), (13, -64), (20, -512), (27, -4096), (34, 10031), (41, -5350)], [(0, -42799),
    (35, -42799)], [(1, 10031), (8, -4096), (15, -512), (22, -64), (29, -8), (36, -1)], [(2, -5329),
    (9, 10688), (16, -6016), (23, 1336), (30, -752), (37, 167)], [(3, -81), (10, -5184),
    (17, 10616), (24, -5360), (31, -648), (38, 1327)], [(4, 1327), (11, -648), (18, -5360),
    (25, 10616), (32, -5184), (39, -81)], [(5, 167), (12, -752), (19, 1336), (26, -6016),
    (33, 10688), (40, -5329)], [(6, -9), (13, -72), (20, -576), (27, -4608), (34, 5935),
    (41, 4681)], [(0, -42799), (7, -42799), (35, -42799)], [(1, 4681), (8, 5935), (15, -4608),
    (22, -576), (29, -72), (36, -9)], [(2, -5423), (9, 5359), (16, 4672), (23, -4680), (30, 584),
    (37, -585)], [(3, -751), (10, -5265), (17, 5432), (24, 5256), (31, -6008), (38, 679)],
    [(4, 657), (11, 679), (18, -6008), (25, 5256), (32, 5432), (39, -5265)], [(5, 73), (12, -585),
    (19, 584), (26, -4680), (33, 4672), (40, 5359)], [(6, -5359), (13, -73), (20, -584),
    (27, -4672), (34, 5423), (41, 585)], [(0, -42799), (7, 42799), (14, -42799), (35, -42799)],
    [(1, 4680), (8, 585), (15, 5423), (22, -4672), (29, -584), (36, -73)], [(2, -5256), (9, 5265),
    (16, -657), (23, 6008), (30, -5432), (37, 751)], [(3, 576), (10, -5935), (17, 5351), (24, 72),
    (31, 4608), (38, -4681)], [(4, 576), (11, 9), (18, -4681), (25, 4608), (32, 72), (39, 5351)],
    [(5, -5256), (12, -679), (19, 751), (26, -5432), (33, 6008), (40, -657)], [(6, 4672),
    (13, -5423), (20, -585), (27, -4680), (34, 5359), (41, 73)], [(0, -42799), (14, 42799),
    (21, -42799), (35, -42799)], [(1, 4672), (8, 584), (15, 73), (22, 5359), (29, -4680),
    (36, -585)], [(2, -6008), (9, 5432), (16, -751), (23, 679), (30, 5256), (37, -5265)], [(3, -72),
    (10, -4608), (17, 4681), (24, -9), (31, -576), (38, 5935)], [(4, -4608), (11, -72), (18, -5351),
    (25, 5935), (32, -576), (39, -9)], [(5, 5432), (12, -6008), (19, 657), (26, -5265), (33, 5256),
    (40, 679)], [(6, 576), (13, 4608), (20, -5935), (27, -4681), (34, 5351), (41, 9)], [(0, -42799),
    (21, 42799), (28, -42799), (35, -42799)], [(1, 4608), (8, 576), (15, 72), (22, 9), (29, 5351),
    (36, -4681)], [(2, -4672), (9, 4680), (16, -584), (23, 585), (30, -73), (37, 5423)],
    [(3, -5432), (10, -5256), (17, 6008), (24, -679), (31, -657), (38, 751)], [(4, 6008),
    (11, -5256), (18, -5432), (25, 5265), (32, 751), (39, -657)], [(5, -584), (12, 4680),
    (19, -4672), (26, -5359), (33, 5423), (40, -73)], [(6, 64), (13, 512), (20, 4096), (27, -10031),
    (34, 5350), (41, 1)], [(0, -42799), (28, 42799), (35, -85598)], [(1, 4096), (8, 512), (15, 64),
    (22, 8), (29, 1), (36, 5350)], [(2, -10688), (9, 6016), (16, -1336), (23, 752), (30, -167),
    (37, 94)], [(3, 5184), (10, -10616), (17, 5360), (24, 648), (31, -1327), (38, 670)], [(4, 648),
    (11, 5360), (18, -10616), (25, 5184), (32, 81), (39, 670)], [(5, 752), (12, -1336), (19, 6016),
    (26, -10688), (33, 5329), (40, 94)]]

private def normPAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(0, 55027), (1, -150465),
    (6, -384), (7, 36685), (8, 61440), (13, -3072), (15, 7680), (20, -24576), (22, 960),
    (27, 60186), (29, 120), (34, -32100), (35, 128397), (36, 15), (41, -6)], [(8, 1)], [(9, 1)],
    [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(0, -152854), (1, 190589), (4, 1242), (6, -384),
    (8, -77824), (11, -3993), (13, -3072), (14, 36685), (15, -9728), (18, -6081), (20, -24576),
    (22, -1216), (25, 9936), (27, 60186), (29, -152), (32, -31944), (34, -32100), (35, -42799),
    (36, -19), (39, 79749), (41, -6)], [(15, 1)], [(16, 1)], [(17, 1)], [(18, 1)], [(19, 1)],
    [(20, 1)], [(0, 152853), (1, -240744), (3, -7088), (4, -1656), (6, 64), (7, 42799), (8, 98304),
    (10, -111240), (11, 5324), (13, 512), (14, -42799), (15, 12288), (17, 113671), (18, 8108),
    (20, 4096), (21, -6114), (22, 1536), (24, -886), (25, -13248), (27, -10031), (29, 192),
    (31, -13905), (32, 42592), (34, 5350), (35, 85598), (36, 24), (38, 137256), (39, -106332),
    (41, 1)], [(22, 1)], [(23, 1)], [(24, 1)], [(25, 1)], [(26, 1)], [(27, 1)], [(0, 244565),
    (1, -180558), (3, -81624), (4, 13905), (5, -3583), (6, 1408), (7, -128397), (8, 73728),
    (10, -88056), (11, 886), (12, 4089), (13, 11264), (14, 85598), (15, 9216), (17, 99482),
    (18, -113671), (19, -28664), (20, 90112), (21, -128397), (22, 1152), (24, -10203), (25, 111240),
    (26, 32712), (27, -220682), (28, 36685), (29, 144), (31, -11007), (32, 7088), (33, 27482),
    (34, 117700), (35, -85598), (36, 18), (38, 23135), (39, 117808), (40, -37897), (41, 22)],
    [(29, 1)], [(30, 1)], [(31, 1)], [(32, 1)], [(33, 1)], [(34, 1)], [(0, -6115), (1, 10031),
    (8, -4096), (15, -512), (22, -64), (29, -8), (35, -6114), (36, -1)], [(36, 1)], [(37, 1)],
    [(38, 1)], [(39, 1)], [(40, 1)], [(41, 1)]]

private def normQAt5 : Array (List (ℕ × ℤ)) :=
  #[[], [], [], [], [], [], [], [(1, 15), (2, 15), (8, 6), (35, 6)], [], [], [], [], [], [],
    [(1, -19), (2, -19), (8, 6), (12, 6), (15, 6), (19, -9), (35, 6)], [], [], [], [], [], [],
    [(1, 24), (2, 24), (8, -1), (12, -8), (15, -8), (19, 12), (22, -1), (25, -23), (32, -1),
    (35, -1)], [], [], [], [], [], [], [(1, 18), (2, 18), (6, -6), (8, -22), (12, -1), (13, 1),
    (15, -1), (19, -23), (22, -15), (25, -2), (29, 6), (32, -15), (35, -22), (41, 6)], [], [], [],
    [], [], [], [(1, -1), (2, -1)], [], [], [], [], [], []]

private def normIAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 49)], [(1, 49)], [(2, 49)], [(3, 49)], [(4, 49)], [(5, 49)], [(6, 49)], [(0, -14), (7, 7)],
    [(8, 49)], [(9, 49)], [(10, 49)], [(11, 49)], [(12, 49)], [(13, 49)], [(0, -21), (14, 7)],
    [(15, 49)], [(16, 49)], [(17, 49)], [(18, 49)], [(19, 49)], [(20, 49)], [(0, -28), (21, 7)],
    [(22, 49)], [(23, 49)], [(24, 49)], [(25, 49)], [(26, 49)], [(27, 49)], [(0, -35), (28, 7)],
    [(29, 49)], [(30, 49)], [(31, 49)], [(32, 49)], [(33, 49)], [(34, 49)], [(0, -42), (35, 7)],
    [(36, 49)], [(37, 49)], [(38, 49)], [(39, 49)], [(40, 49)], [(41, 49)]]

private def oldBAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(0, 2), (1, 7)], [(0, 3), (2, 7)], [(0, 4), (3, 7)], [(0, 5), (4, 7)], [(0, 6),
    (5, 7)]]

private def oldUAt5 : Array (List (ℕ × ℤ)) :=
  #[[], [(0, -1), (5, -1)], [], [], [], [], [], [], [(0, -1), (1, -1), (5, -1)], [], [], [], [], [],
    [], [(0, -1), (1, 1), (2, -1), (5, -1)], [], [], [], [], [], [], [(0, -1), (2, 1), (3, -1),
    (5, -1)], [], [], [], [], [], [], [(0, -1), (3, 1), (4, -1), (5, -1)], [], [], [], [], [], [],
    [(0, -1), (4, 1), (5, -2)], [], [], [], [], []]

private def oldPAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(0, -1), (5, -1)], [(0, -1), (5, -1)], [(0, -1), (5, -1)], [(0, -1), (5, -1)],
    [(0, -1)]]

private def oldQAt5 : Array (List (ℕ × ℤ)) :=
  #[[], [(1, -6), (8, -1)], [(1, -5), (8, -1), (15, -1)], [(1, -4), (8, -1), (15, -1), (22, -1)],
    [(1, -3), (8, -1), (15, -1), (22, -1), (29, -1)], [(1, -1)]]

private def oldIAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 49)], [(0, -14), (1, 7)], [(0, -21), (2, 7)], [(0, -28), (3, 7)], [(0, -35), (4, 7)],
    [(0, -42), (5, 7)]]

private def lowToAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1), (4, -1), (5, 2)], [(4, -1), (5, 1)], [(1, -1), (4, -1), (5, 1)], [(1, 1), (2, -1),
    (4, -1), (5, 1)], [(2, 1), (3, -1), (4, -1), (5, 1)], [(3, 1), (4, -2), (5, 1)]]

private def lowFromAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1), (1, -6), (2, 1), (3, 1), (4, 1), (5, 1)], [(1, 1), (2, -1)], [(1, 2), (2, -1),
    (3, -1)], [(1, 3), (2, -1), (3, -1), (4, -1)], [(1, 4), (2, -1), (3, -1), (4, -1), (5, -1)],
    [(1, 5), (2, -1), (3, -1), (4, -1), (5, -1)]]

private def FCAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 7)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(1, 2),
    (8, 7)], [(2, 2), (9, 7)], [(3, 2), (10, 7)], [(4, 2), (11, 7)], [(5, 2), (12, 7)], [(6, 2),
    (13, 7)], [(14, 1)], [(15, 1)], [(16, 1)], [(17, 1)], [(18, 1)], [(19, 1)], [(20, 1)],
    [(21, 1)], [(22, 1)], [(23, 1)], [(24, 1)], [(25, 1)], [(26, 1)], [(27, 1)], [(28, 1)],
    [(29, 1)], [(30, 1)], [(31, 1)], [(32, 1)], [(33, 1)], [(34, 1)], [(35, 1)], [(36, 1)],
    [(37, 1)], [(38, 1)], [(39, 1)], [(40, 1)], [(41, 1)]]

private def FneedAt5 : Array (List (ℕ × ℤ)) :=
  #[[(1, -6), (8, 1), (15, 1), (22, 1), (29, 1), (36, 1), (42, 1)], [(2, -6), (9, 1), (16, 1),
    (23, 1), (30, 1), (37, 1)], [(3, -6), (10, 1), (17, 1), (24, 1), (31, 1), (38, 1)], [(4, -6),
    (11, 1), (18, 1), (25, 1), (32, 1), (39, 1)], [(5, -6), (12, 1), (19, 1), (26, 1), (33, 1),
    (40, 1)], [(6, -6), (13, 1), (20, 1), (27, 1), (34, 1), (41, 1)], [(0, 1), (7, -6), (14, 1),
    (21, 1), (28, 1), (35, 1)], [(1, 7), (8, -7), (42, -2), (43, 1)], [(2, 1), (9, -1)], [(3, 1),
    (10, -1)], [(4, 1), (11, -1)], [(5, 1), (12, -1)], [(6, 1), (13, -1)], [(7, 1), (14, -1)],
    [(1, 14), (8, -7), (15, -7), (42, -3), (44, 1)], [(2, 5), (9, 1), (16, -2), (23, -1), (30, -1),
    (37, -1)], [(3, 5), (10, 1), (17, -2), (24, -1), (31, -1), (38, -1)], [(4, 5), (11, 1),
    (18, -2), (25, -1), (32, -1), (39, -1)], [(5, 5), (12, 1), (19, -2), (26, -1), (33, -1),
    (40, -1)], [(6, 5), (13, 1), (20, -2), (27, -1), (34, -1), (41, -1)], [(0, -1), (7, 5), (14, 1),
    (21, -2), (28, -1), (35, -1)], [(1, 21), (8, -7), (15, -7), (22, -7), (42, -4), (45, 1)],
    [(2, 9), (9, 3), (16, -3), (23, -3), (30, -2), (37, -2)], [(3, 9), (10, 3), (17, -3), (24, -3),
    (31, -2), (38, -2)], [(4, 9), (11, 3), (18, -3), (25, -3), (32, -2), (39, -2)], [(5, 9),
    (12, 3), (19, -3), (26, -3), (33, -2), (40, -2)], [(6, 9), (13, 3), (20, -3), (27, -3),
    (34, -2), (41, -2)], [(0, -2), (7, 9), (14, 3), (21, -3), (28, -3), (35, -2)], [(1, 28),
    (8, -7), (15, -7), (22, -7), (29, -7), (42, -5), (46, 1)], [(2, 7), (9, 1), (16, -2), (23, -2),
    (30, -2), (37, -1)], [(3, 7), (10, 1), (17, -2), (24, -2), (31, -2), (38, -1)], [(4, 7),
    (11, 1), (18, -2), (25, -2), (32, -2), (39, -1)], [(5, 7), (12, 1), (19, -2), (26, -2),
    (33, -2), (40, -1)], [(6, 7), (13, 1), (20, -2), (27, -2), (34, -2), (41, -1)], [(0, -1),
    (7, 7), (14, 1), (21, -2), (28, -2), (35, -2)], [(1, 35), (8, -7), (15, -7), (22, -7), (29, -7),
    (36, -7), (42, -6), (47, 1)], [(2, 4), (16, -1), (23, -1), (30, -1), (37, -1)], [(3, 4),
    (17, -1), (24, -1), (31, -1), (38, -1)], [(4, 4), (18, -1), (25, -1), (32, -1), (39, -1)],
    [(5, 4), (19, -1), (26, -1), (33, -1), (40, -1)], [(6, 4), (20, -1), (27, -1), (34, -1),
    (41, -1)], [(7, 4), (21, -1), (28, -1), (35, -1)]]

private def FsectionAt5 : Array (List (ℕ × ℤ)) :=
  #[[(13, -1), (34, -1), (41, 2)], [], [(1, -1), (8, -1), (36, -1)], [(2, -1), (9, -1), (37, -1)],
    [(3, -1), (10, -1), (38, -1)], [(4, -1), (11, -1), (39, -1)], [(5, -1), (12, -1), (40, -1)],
    [(6, -1), (13, -2), (34, -1), (41, 1)], [(0, -6), (35, -1)], [(1, -1), (8, -2), (36, -1)],
    [(2, -1), (9, -2), (37, -1)], [(3, -1), (10, -2), (38, -1)], [(4, -1), (11, -2), (39, -1)],
    [(5, -1), (12, -2), (40, -1)], [(6, -1), (13, -3), (34, -1), (41, 1)], [], [(1, -2), (8, -3),
    (15, -1), (36, -1)], [(2, -2), (9, -3), (16, -1), (37, -1)], [(3, -2), (10, -3), (17, -1),
    (38, -1)], [(4, -2), (11, -3), (18, -1), (39, -1)], [(5, -2), (12, -3), (19, -1), (40, -1)],
    [(6, -2), (13, -4), (20, -1), (34, -1), (41, 1)], [], [(1, -2), (8, -4), (15, 1), (22, -1),
    (36, -1)], [(2, -2), (9, -4), (16, 1), (23, -1), (37, -1)], [(3, -2), (10, -4), (17, 1),
    (24, -1), (38, -1)], [(4, -2), (11, -4), (18, 1), (25, -1), (39, -1)], [(5, -2), (12, -4),
    (19, 1), (26, -1), (40, -1)], [(6, -2), (13, -5), (20, 1), (27, -1), (34, -1), (41, 1)], [],
    [(8, 2), (22, 1), (29, -1), (36, -1)], [(9, 2), (23, 1), (30, -1), (37, -1)], [(10, 2), (24, 1),
    (31, -1), (38, -1)], [(11, 2), (25, 1), (32, -1), (39, -1)], [(12, 2), (26, 1), (33, -1),
    (40, -1)], [(13, 1), (27, 1), (34, -2), (41, 1)], [], [(8, 1), (29, 1), (36, -2)], [(9, 1),
    (30, 1), (37, -2)], [(10, 1), (31, 1), (38, -2)], [(11, 1), (32, 1), (39, -2)], [(12, 1),
    (33, 1), (40, -2)], [(0, 7), (35, 1)], [(0, -28), (7, 1), (35, -5)], [(0, -21), (14, 1),
    (35, -4)], [(0, -14), (21, 1), (35, -3)], [(0, -7), (28, 1), (35, -2)], []]

private def FVAt5 : Array (List (ℕ × ℤ)) :=
  #[[(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(14, 1)], [(15, 1)],
    [(16, 1)], [(17, 1)], [(18, 1)], [(19, 1)], [(20, 1)], [(21, 1)], [(22, 1)], [(23, 1)],
    [(24, 1)], [(25, 1)], [(26, 1)], [(27, 1)], [(28, 1)], [(29, 1)], [(30, 1)], [(31, 1)],
    [(32, 1)], [(33, 1)], [(34, 1)], [(35, 1)], [(36, 1)], [(37, 1)], [(38, 1)], [(39, 1)],
    [(40, 1)], [(41, 1)], [(0, 1)], [(1, -2), (8, 1)], [(2, -2), (9, 1)], [(3, -2), (10, 1)],
    [(4, -2), (11, 1)], [(5, -2), (12, 1)], [(6, -2), (13, 1)]]

private def FViAt5 : Array (List (ℕ × ℤ)) :=
  #[[(35, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(0, 2),
    (36, 1)], [(1, 2), (37, 1)], [(2, 2), (38, 1)], [(3, 2), (39, 1)], [(4, 2), (40, 1)], [(5, 2),
    (41, 1)], [(7, 1)], [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)],
    [(15, 1)], [(16, 1)], [(17, 1)], [(18, 1)], [(19, 1)], [(20, 1)], [(21, 1)], [(22, 1)],
    [(23, 1)], [(24, 1)], [(25, 1)], [(26, 1)], [(27, 1)], [(28, 1)], [(29, 1)], [(30, 1)],
    [(31, 1)], [(32, 1)], [(33, 1)], [(34, 1)]]

private def FrightAt5 : Array (List (ℕ × ℤ)) :=
  #[[(35, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(36, 1)],
    [(37, 1)], [(38, 1)], [(39, 1)], [(40, 1)], [(41, 1)], [(7, 1)], [(8, 1)], [(9, 1)], [(10, 1)],
    [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)], [(15, 1)], [(16, 1)], [(17, 1)], [(18, 1)],
    [(19, 1)], [(20, 1)], [(21, 1)], [(22, 1)], [(23, 1)], [(24, 1)], [(25, 1)], [(26, 1)],
    [(27, 1)], [(28, 1)], [(29, 1)], [(30, 1)], [(31, 1)], [(32, 1)], [(33, 1)], [(34, 1)]]

private def FrInvAt5 : Array (List (ℕ × ℤ)) :=
  #[[(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(14, 1)], [(15, 1)],
    [(16, 1)], [(17, 1)], [(18, 1)], [(19, 1)], [(20, 1)], [(21, 1)], [(22, 1)], [(23, 1)],
    [(24, 1)], [(25, 1)], [(26, 1)], [(27, 1)], [(28, 1)], [(29, 1)], [(30, 1)], [(31, 1)],
    [(32, 1)], [(33, 1)], [(34, 1)], [(35, 1)], [(36, 1)], [(37, 1)], [(38, 1)], [(39, 1)],
    [(40, 1)], [(41, 1)], [(0, 1)], [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)]]

private def FGAt5 : Array (List (ℕ × ℤ)) :=
  #[[(1, -42), (8, 7), (15, 7), (22, 7), (29, 7), (36, 7), (42, 7)], [(2, -42), (9, 7), (16, 7),
    (23, 7), (30, 7), (37, 7)], [(3, -42), (10, 7), (17, 7), (24, 7), (31, 7), (38, 7)], [(4, -42),
    (11, 7), (18, 7), (25, 7), (32, 7), (39, 7)], [(5, -42), (12, 7), (19, 7), (26, 7), (33, 7),
    (40, 7)], [(6, -42), (13, 7), (20, 7), (27, 7), (34, 7), (41, 7)], [(0, 7), (7, -42), (14, 7),
    (21, 7), (28, 7), (35, 7)], [(1, -35), (8, -35), (15, 14), (22, 14), (29, 14), (36, 14),
    (43, 7)], [(2, -35), (9, -35), (16, 14), (23, 14), (30, 14), (37, 14)], [(3, -35), (10, -35),
    (17, 14), (24, 14), (31, 14), (38, 14)], [(4, -35), (11, -35), (18, 14), (25, 14), (32, 14),
    (39, 14)], [(5, -35), (12, -35), (19, 14), (26, 14), (33, 14), (40, 14)], [(6, -35), (13, -35),
    (20, 14), (27, 14), (34, 14), (41, 14)], [(0, 14), (7, -35), (14, -35), (21, 14), (28, 14),
    (35, 14)], [(1, -28), (8, -28), (15, -28), (22, 21), (29, 21), (36, 21), (44, 7)], [(2, -28),
    (9, -28), (16, -28), (23, 21), (30, 21), (37, 21)], [(3, -28), (10, -28), (17, -28), (24, 21),
    (31, 21), (38, 21)], [(4, -28), (11, -28), (18, -28), (25, 21), (32, 21), (39, 21)], [(5, -28),
    (12, -28), (19, -28), (26, 21), (33, 21), (40, 21)], [(6, -28), (13, -28), (20, -28), (27, 21),
    (34, 21), (41, 21)], [(0, 21), (7, -28), (14, -28), (21, -28), (28, 21), (35, 21)], [(1, -21),
    (8, -21), (15, -21), (22, -21), (29, 28), (36, 28), (45, 7)], [(2, -21), (9, -21), (16, -21),
    (23, -21), (30, 28), (37, 28)], [(3, -21), (10, -21), (17, -21), (24, -21), (31, 28), (38, 28)],
    [(4, -21), (11, -21), (18, -21), (25, -21), (32, 28), (39, 28)], [(5, -21), (12, -21),
    (19, -21), (26, -21), (33, 28), (40, 28)], [(6, -21), (13, -21), (20, -21), (27, -21), (34, 28),
    (41, 28)], [(0, 28), (7, -21), (14, -21), (21, -21), (28, -21), (35, 28)], [(1, -14), (8, -14),
    (15, -14), (22, -14), (29, -14), (36, 35), (46, 7)], [(2, -14), (9, -14), (16, -14), (23, -14),
    (30, -14), (37, 35)], [(3, -14), (10, -14), (17, -14), (24, -14), (31, -14), (38, 35)],
    [(4, -14), (11, -14), (18, -14), (25, -14), (32, -14), (39, 35)], [(5, -14), (12, -14),
    (19, -14), (26, -14), (33, -14), (40, 35)], [(6, -14), (13, -14), (20, -14), (27, -14),
    (34, -14), (41, 35)], [(0, 35), (7, -14), (14, -14), (21, -14), (28, -14), (35, -14)], [(1, -7),
    (8, -7), (15, -7), (22, -7), (29, -7), (36, -7), (47, 7)], [(2, -7), (9, -7), (16, -7),
    (23, -7), (30, -7), (37, -7)], [(3, -7), (10, -7), (17, -7), (24, -7), (31, -7), (38, -7)],
    [(4, -7), (11, -7), (18, -7), (25, -7), (32, -7), (39, -7)], [(5, -7), (12, -7), (19, -7),
    (26, -7), (33, -7), (40, -7)], [(6, -7), (13, -7), (20, -7), (27, -7), (34, -7), (41, -7)],
    [(0, 42), (7, -7), (14, -7), (21, -7), (28, -7), (35, -7)]]

private def HCAt5 : Array (List (ℕ × ℤ)) :=
  #[[(0, 7)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8, 1)],
    [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)], [(15, 1)], [(16, 1)],
    [(17, 1)], [(18, 1)], [(19, 1)], [(20, 1)], [(21, 1)], [(22, 1)], [(23, 1)], [(24, 1)],
    [(25, 1)], [(26, 1)], [(27, 1)], [(28, 1)], [(29, 1)], [(30, 1)], [(31, 1)], [(32, 1)],
    [(33, 1)], [(34, 1)], [(35, 1)], [(1, 6), (8, 6), (15, 6), (22, 6), (29, 6), (36, 7)], [(2, 6),
    (9, 6), (16, 6), (23, 6), (30, 6), (37, 7)], [(3, 6), (10, 6), (17, 6), (24, 6), (31, 6),
    (38, 7)], [(4, 6), (11, 6), (18, 6), (25, 6), (32, 6), (39, 7)], [(5, 6), (12, 6), (19, 6),
    (26, 6), (33, 6), (40, 7)], [(6, 6), (13, 6), (20, 6), (27, 6), (34, 6), (41, 7)]]

private def HneedAt5 : Array (List (ℕ × ℤ)) :=
  #[[(1, -6), (8, 1), (15, 1), (22, 1), (29, 1), (36, 1), (42, 1)], [(2, -42), (9, 7), (16, 7),
    (23, 7), (30, 7), (37, 7), (43, -1), (78, -8)], [(3, -42), (10, 7), (17, 7), (24, 7), (31, 7),
    (38, 7), (44, -1), (72, -8), (79, 8)], [(4, -42), (11, 7), (18, 7), (25, 7), (32, 7), (39, 7),
    (45, -1), (66, -8), (73, 8)], [(5, -42), (12, 7), (19, 7), (26, 7), (33, 7), (40, 7), (46, -1),
    (60, -8), (67, 8)], [(6, -42), (13, 7), (20, 7), (27, 7), (34, 7), (41, 7), (47, -1), (54, -8),
    (61, 8)], [(0, 7), (7, -42), (14, 7), (21, 7), (28, 7), (35, 7), (48, -9), (55, 8)], [(1, 7),
    (8, -7), (42, -2), (49, 1)], [(2, -35), (9, -35), (16, 14), (23, 14), (30, 14), (37, 14),
    (43, 8), (50, -1), (78, -8)], [(3, -35), (10, -35), (17, 14), (24, 14), (31, 14), (38, 14),
    (51, -1), (72, -8)], [(4, -35), (11, -35), (18, 14), (25, 14), (32, 14), (39, 14), (52, -1),
    (66, -8), (80, 8)], [(5, -35), (12, -35), (19, 14), (26, 14), (33, 14), (40, 14), (53, -1),
    (60, -8), (74, 8)], [(6, -35), (13, -35), (20, 14), (27, 14), (34, 14), (41, 14), (54, -9),
    (68, 8)], [(0, 14), (7, -35), (14, -35), (21, 14), (28, 14), (35, 14), (48, -8), (55, -1),
    (62, 8)], [(1, 14), (8, -7), (15, -7), (42, -3), (56, 1)], [(2, -28), (9, -28), (16, -28),
    (23, 21), (30, 21), (37, 21), (50, 8), (57, -1), (78, -8)], [(3, -28), (10, -28), (17, -28),
    (24, 21), (31, 21), (38, 21), (44, 8), (58, -1), (72, -8)], [(4, -28), (11, -28), (18, -28),
    (25, 21), (32, 21), (39, 21), (59, -1), (66, -8)], [(5, -28), (12, -28), (19, -28), (26, 21),
    (33, 21), (40, 21), (60, -9), (81, 8)], [(6, -28), (13, -28), (20, -28), (27, 21), (34, 21),
    (41, 21), (54, -8), (61, -1), (75, 8)], [(0, 21), (7, -28), (14, -28), (21, -28), (28, 21),
    (35, 21), (48, -8), (62, -1), (69, 8)], [(1, 21), (8, -7), (15, -7), (22, -7), (42, -4),
    (63, 1)], [(2, -21), (9, -21), (16, -21), (23, -21), (30, 28), (37, 28), (57, 8), (64, -1),
    (78, -8)], [(3, -21), (10, -21), (17, -21), (24, -21), (31, 28), (38, 28), (51, 8), (65, -1),
    (72, -8)], [(4, -21), (11, -21), (18, -21), (25, -21), (32, 28), (39, 28), (45, 8), (66, -9)],
    [(5, -21), (12, -21), (19, -21), (26, -21), (33, 28), (40, 28), (60, -8), (67, -1)], [(6, -21),
    (13, -21), (20, -21), (27, -21), (34, 28), (41, 28), (54, -8), (68, -1), (82, 8)], [(0, 28),
    (7, -21), (14, -21), (21, -21), (28, -21), (35, 28), (48, -8), (69, -1), (76, 8)], [(1, 28),
    (8, -7), (15, -7), (22, -7), (29, -7), (42, -5), (70, 1)], [(2, -14), (9, -14), (16, -14),
    (23, -14), (30, -14), (37, 35), (64, 8), (71, -1), (78, -8)], [(3, -14), (10, -14), (17, -14),
    (24, -14), (31, -14), (38, 35), (58, 8), (72, -9)], [(4, -14), (11, -14), (18, -14), (25, -14),
    (32, -14), (39, 35), (52, 8), (66, -8), (73, -1)], [(5, -14), (12, -14), (19, -14), (26, -14),
    (33, -14), (40, 35), (46, 8), (60, -8), (74, -1)], [(6, -14), (13, -14), (20, -14), (27, -14),
    (34, -14), (41, 35), (54, -8), (75, -1)], [(0, 35), (7, -14), (14, -14), (21, -14), (28, -14),
    (35, -14), (48, -8), (76, -1), (83, 8)], [(1, 35), (8, -7), (15, -7), (22, -7), (29, -7),
    (36, -7), (42, -6), (77, 1)], [(2, 119), (9, 77), (16, 35), (23, -7), (30, -49), (37, -91),
    (43, -6), (50, -6), (57, -6), (64, -6), (71, 2), (78, 33)], [(3, 119), (10, 77), (17, 35),
    (24, -7), (31, -49), (38, -91), (44, -6), (51, -6), (58, -6), (65, 2), (72, 34), (79, -7)],
    [(4, 119), (11, 77), (18, 35), (25, -7), (32, -49), (39, -91), (45, -6), (52, -6), (59, 2),
    (66, 34), (73, -6), (80, -7)], [(5, 119), (12, 77), (19, 35), (26, -7), (33, -49), (40, -91),
    (46, -6), (53, 2), (60, 34), (67, -6), (74, -6), (81, -7)], [(6, 119), (13, 77), (20, 35),
    (27, -7), (34, -49), (41, -91), (47, 2), (54, 34), (61, -6), (68, -6), (75, -6), (82, -7)],
    [(0, -84), (7, 119), (14, 77), (21, 35), (28, -7), (35, -49), (48, 34), (55, -6), (62, -6),
    (69, -6), (76, -6), (83, -7)]]

private def HsectionAt5 : Array (List (ℕ × ℤ)) :=
  #[[(6, -818481471105311279), (13, -55310059545573489), (20, 532705066845898), (27, -620899596551),
    (34, 24668849), (41, 2296)], [], [(1, -9364), (8, -1172), (15, -148), (22, -20), (29, -4),
    (36, -2)], [(2, -646391380), (9, -4500), (16, -80799260), (23, -900), (30, -10100245),
    (37, -450)], [(3, -76530), (10, 790), (17, -2), (24, -9567), (31, 98), (38, -1)], [],
    [(5, 14042), (12, -286667430), (19, 70210), (26, 47784926), (33, 519554), (40, 7021)],
    [(6, -855958626798794938), (13, -57842632103637667), (20, 557096908852939), (27, -649329746373),
    (34, 25798402), (41, 2401)], [(0, -6), (35, -1)], [(1, -224736), (8, -28128), (15, -3552),
    (22, -480), (29, -96), (36, -48)], [(2, -1712215888), (9, -11920), (16, -214027880),
    (23, -2384), (30, -26754379), (37, -1192)], [], [(4, -116254), (11, -3142), (25, -920606),
    (32, -15710), (39, -1571)], [(5, -12658), (12, 258413141), (19, -63290), (26, -43075186),
    (33, -468346), (40, -6329)], [], [], [], [(2, -8500769068), (9, -59180), (16, -1062600572),
    (23, -11836), (30, -132829510), (37, -5918)], [], [(4, 116180), (11, 3140), (18, -1),
    (25, 920020), (32, 15700), (39, 1570)], [(5, -2656), (12, 54222103), (19, -13280),
    (26, -9038345), (33, -98272), (40, -1328)], [(6, -104811260424342459), (13, -7082771277996464),
    (20, 68215948022809), (27, -79509764862), (34, 3158988), (41, 294)], [], [], [], [(3, 6881810),
    (10, -71038), (17, 178), (24, 860293), (31, -8813), (38, 89)], [(4, 888), (11, 24), (18, 1),
    (25, 7032), (32, 120), (39, 12)], [], [(6, -4991012400970765), (13, -337274822749005),
    (20, 3248378477154), (27, -3786179279), (34, 150428), (41, 14)], [], [], [], [(3, -7272988),
    (10, 75076), (17, -188), (24, -909194), (31, 9314), (38, -94)], [], [(5, -112), (12, 2286474),
    (19, -560), (26, -381135), (33, -4144), (40, -56)], [(6, -356505626003973),
    (13, -24091379094976), (20, 232030119234), (27, -270444973), (34, 10745), (41, 1)], [], [],
    [(2, 393580788), (9, 2740), (16, 49197804), (23, 548), (30, 6149931), (37, 274)], [], [], [],
    [(0, 7), (35, 1)], [(1, -1142409), (8, -142984), (15, -18056), (22, -2440), (29, -488),
    (36, -244)], [(2, -41621864417), (9, -289760), (16, -5202754784), (23, -57952),
    (30, -650366080), (37, -28976)], [(3, 42617453), (10, -439922), (17, 1102), (24, 5327595),
    (31, -54577), (38, 551)], [(4, -88431), (11, -2390), (25, -700278), (32, -11950), (39, -1195)],
    [(5, 173), (12, -3516474), (19, 862), (26, 586166), (33, 6374), (40, 87)],
    [(6, -3228873080608946921), (13, -218195730335111876), (20, 2101497848106323),
    (27, -2449421353861), (34, 97317514), (41, 9057)], [(0, -28), (7, 1), (35, -5)], [(1, -908316),
    (8, -113685), (15, -14356), (22, -1940), (29, -388), (36, -194)], [(2, -31018328964),
    (9, -215941), (16, -3877307316), (23, -43188), (30, -484679610), (37, -21594)], [(3, -861894),
    (10, 8897), (17, -22), (24, -107745), (31, 1104), (38, -11)], [(4, -286), (11, -7), (25, -2270),
    (32, -38), (39, -3)], [(5, 1384), (12, -28254288), (19, 6920), (26, 4709740), (33, 51208),
    (40, 692)], [(6, -7313704788016688794), (13, -494234092773861420), (20, 4760092605065585),
    (27, -5548172454095), (34, 220433430), (41, 20515)], [(0, -21), (14, 1), (35, -4)],
    [(1, -674272), (8, -84392), (15, -10657), (22, -1440), (29, -288), (36, -144)],
    [(2, -20716128804), (9, -144220), (16, -2589526917), (23, -28844), (30, -323701681),
    (37, -14422)], [(3, -1080858), (10, 11158), (17, -27), (24, -135117), (31, 1385), (38, -13)],
    [(4, -592), (11, -16), (25, -4688), (32, -80), (39, -8)], [(5, 88624), (12, -1809254358),
    (19, 443119), (26, 301586705), (33, 3279080), (40, 44312)], [(6, -6262784734631661041),
    (13, -423216662590784962), (20, 4076105908907213), (27, -4750945076091), (34, 188758934),
    (41, 17567)], [(0, -14), (21, 1), (35, -3)], [(1, -440620), (8, -55148), (15, -6964),
    (22, -941), (29, -188), (36, -94)], [(2, -9148414016), (9, -63688), (16, -1143556528),
    (23, -12737), (30, -142949342), (37, -6368)], [(3, -623880), (10, 6440), (17, -16),
    (24, -77991), (31, 799), (38, -8)], [(4, -12358), (11, -334), (25, -97863), (32, -1670),
    (39, -167)], [(5, 12456), (12, -254288598), (19, 62280), (26, 42387660), (33, 460872),
    (40, 6228)], [(6, -5211864681246634646), (13, -352199232407708596), (20, 3392119212748842),
    (27, -3953717698087), (34, 157084438), (41, 14619)], [(0, -7), (28, 1), (35, -2)],
    [(1, -210104), (8, -26296), (15, -3320), (22, -448), (29, -89), (36, -44)], [(2, 8618428),
    (9, 60), (16, 1077308), (23, 12), (30, 134668), (37, 6)], [(3, 4643800), (10, -47936),
    (17, 120), (24, 580520), (31, -5947), (38, 60)], [(4, -714108), (11, -19300), (25, -5654964),
    (32, -96501), (39, -9650)], [(5, 8304), (12, -169525728), (19, 41520), (26, 28258440),
    (33, 307247), (40, 4152)], [(6, -3549545608718456795), (13, -239865636436241555),
    (20, 2310206153123334), (27, -2692683358387), (34, 106982512), (41, 9956)], [], [(1, -4682),
    (8, -586), (15, -74), (22, -10), (29, -2), (36, -1)], [(2, 4309278), (9, 30), (16, 538662),
    (23, 6), (30, 67335), (37, 3)], [(3, -381874), (10, 3942), (17, -10), (24, -47738), (31, 489),
    (38, -5)], [(4, -3256), (11, -88), (18, -6), (25, -25784), (32, -440), (39, -44)], [(5, -6),
    (12, 122490), (19, -30), (26, -20418), (33, -222), (40, -3)], [(6, -1782415304800713411),
    (13, -120449271148844752), (20, 1160077164372174), (27, -1352139275851), (34, 53721599),
    (41, 4999)]]

private def HVAt5 : Array (List (ℕ × ℤ)) :=
  #[[(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8, 1)], [(9, 1)],
    [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)], [(15, 1)], [(16, 1)], [(17, 1)],
    [(18, 1)], [(19, 1)], [(20, 1)], [(21, 1)], [(22, 1)], [(23, 1)], [(24, 1)], [(25, 1)],
    [(26, 1)], [(27, 1)], [(28, 1)], [(29, 1)], [(30, 1)], [(31, 1)], [(32, 1)], [(33, 1)],
    [(34, 1)], [(35, 1)], [(0, 1)], [(1, -6), (8, -6), (15, -6), (22, -6), (29, -6), (36, 1)],
    [(2, -6), (9, -6), (16, -6), (23, -6), (30, -6), (37, 1)], [(3, -6), (10, -6), (17, -6),
    (24, -6), (31, -6), (38, 1)], [(4, -6), (11, -6), (18, -6), (25, -6), (32, -6), (39, 1)],
    [(5, -6), (12, -6), (19, -6), (26, -6), (33, -6), (40, 1)], [(6, -6), (13, -6), (20, -6),
    (27, -6), (34, -6), (41, 1)]]

private def HViAt5 : Array (List (ℕ × ℤ)) :=
  #[[(35, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)],
    [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)], [(15, 1)], [(16, 1)],
    [(17, 1)], [(18, 1)], [(19, 1)], [(20, 1)], [(21, 1)], [(22, 1)], [(23, 1)], [(24, 1)],
    [(25, 1)], [(26, 1)], [(27, 1)], [(28, 1)], [(29, 1)], [(30, 1)], [(31, 1)], [(32, 1)],
    [(33, 1)], [(34, 1)], [(0, 6), (7, 6), (14, 6), (21, 6), (28, 6), (36, 1)], [(1, 6), (8, 6),
    (15, 6), (22, 6), (29, 6), (37, 1)], [(2, 6), (9, 6), (16, 6), (23, 6), (30, 6), (38, 1)],
    [(3, 6), (10, 6), (17, 6), (24, 6), (31, 6), (39, 1)], [(4, 6), (11, 6), (18, 6), (25, 6),
    (32, 6), (40, 1)], [(5, 6), (12, 6), (19, 6), (26, 6), (33, 6), (41, 1)]]

private def HrightAt5 : Array (List (ℕ × ℤ)) :=
  #[[(35, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)],
    [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)], [(15, 1)], [(16, 1)],
    [(17, 1)], [(18, 1)], [(19, 1)], [(20, 1)], [(21, 1)], [(22, 1)], [(23, 1)], [(24, 1)],
    [(25, 1)], [(26, 1)], [(27, 1)], [(28, 1)], [(29, 1)], [(30, 1)], [(31, 1)], [(32, 1)],
    [(33, 1)], [(34, 1)], [(36, 1)], [(37, 1)], [(38, 1)], [(39, 1)], [(40, 1)], [(41, 1)]]

private def HrInvAt5 : Array (List (ℕ × ℤ)) :=
  #[[(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8, 1)], [(9, 1)],
    [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)], [(15, 1)], [(16, 1)], [(17, 1)],
    [(18, 1)], [(19, 1)], [(20, 1)], [(21, 1)], [(22, 1)], [(23, 1)], [(24, 1)], [(25, 1)],
    [(26, 1)], [(27, 1)], [(28, 1)], [(29, 1)], [(30, 1)], [(31, 1)], [(32, 1)], [(33, 1)],
    [(34, 1)], [(35, 1)], [(0, 1)], [(36, 1)], [(37, 1)], [(38, 1)], [(39, 1)], [(40, 1)],
    [(41, 1)]]

private def HGAt5 : Array (List (ℕ × ℤ)) :=
  #[[(1, -42), (8, 7), (15, 7), (22, 7), (29, 7), (36, 7), (42, 7)], [(2, -42), (9, 7), (16, 7),
    (23, 7), (30, 7), (37, 7), (43, -1), (78, -8)], [(3, -42), (10, 7), (17, 7), (24, 7), (31, 7),
    (38, 7), (44, -1), (72, -8), (79, 8)], [(4, -42), (11, 7), (18, 7), (25, 7), (32, 7), (39, 7),
    (45, -1), (66, -8), (73, 8)], [(5, -42), (12, 7), (19, 7), (26, 7), (33, 7), (40, 7), (46, -1),
    (60, -8), (67, 8)], [(6, -42), (13, 7), (20, 7), (27, 7), (34, 7), (41, 7), (47, -1), (54, -8),
    (61, 8)], [(0, 7), (7, -42), (14, 7), (21, 7), (28, 7), (35, 7), (48, -9), (55, 8)], [(1, -35),
    (8, -35), (15, 14), (22, 14), (29, 14), (36, 14), (49, 7)], [(2, -35), (9, -35), (16, 14),
    (23, 14), (30, 14), (37, 14), (43, 8), (50, -1), (78, -8)], [(3, -35), (10, -35), (17, 14),
    (24, 14), (31, 14), (38, 14), (51, -1), (72, -8)], [(4, -35), (11, -35), (18, 14), (25, 14),
    (32, 14), (39, 14), (52, -1), (66, -8), (80, 8)], [(5, -35), (12, -35), (19, 14), (26, 14),
    (33, 14), (40, 14), (53, -1), (60, -8), (74, 8)], [(6, -35), (13, -35), (20, 14), (27, 14),
    (34, 14), (41, 14), (54, -9), (68, 8)], [(0, 14), (7, -35), (14, -35), (21, 14), (28, 14),
    (35, 14), (48, -8), (55, -1), (62, 8)], [(1, -28), (8, -28), (15, -28), (22, 21), (29, 21),
    (36, 21), (56, 7)], [(2, -28), (9, -28), (16, -28), (23, 21), (30, 21), (37, 21), (50, 8),
    (57, -1), (78, -8)], [(3, -28), (10, -28), (17, -28), (24, 21), (31, 21), (38, 21), (44, 8),
    (58, -1), (72, -8)], [(4, -28), (11, -28), (18, -28), (25, 21), (32, 21), (39, 21), (59, -1),
    (66, -8)], [(5, -28), (12, -28), (19, -28), (26, 21), (33, 21), (40, 21), (60, -9), (81, 8)],
    [(6, -28), (13, -28), (20, -28), (27, 21), (34, 21), (41, 21), (54, -8), (61, -1), (75, 8)],
    [(0, 21), (7, -28), (14, -28), (21, -28), (28, 21), (35, 21), (48, -8), (62, -1), (69, 8)],
    [(1, -21), (8, -21), (15, -21), (22, -21), (29, 28), (36, 28), (63, 7)], [(2, -21), (9, -21),
    (16, -21), (23, -21), (30, 28), (37, 28), (57, 8), (64, -1), (78, -8)], [(3, -21), (10, -21),
    (17, -21), (24, -21), (31, 28), (38, 28), (51, 8), (65, -1), (72, -8)], [(4, -21), (11, -21),
    (18, -21), (25, -21), (32, 28), (39, 28), (45, 8), (66, -9)], [(5, -21), (12, -21), (19, -21),
    (26, -21), (33, 28), (40, 28), (60, -8), (67, -1)], [(6, -21), (13, -21), (20, -21), (27, -21),
    (34, 28), (41, 28), (54, -8), (68, -1), (82, 8)], [(0, 28), (7, -21), (14, -21), (21, -21),
    (28, -21), (35, 28), (48, -8), (69, -1), (76, 8)], [(1, -14), (8, -14), (15, -14), (22, -14),
    (29, -14), (36, 35), (70, 7)], [(2, -14), (9, -14), (16, -14), (23, -14), (30, -14), (37, 35),
    (64, 8), (71, -1), (78, -8)], [(3, -14), (10, -14), (17, -14), (24, -14), (31, -14), (38, 35),
    (58, 8), (72, -9)], [(4, -14), (11, -14), (18, -14), (25, -14), (32, -14), (39, 35), (52, 8),
    (66, -8), (73, -1)], [(5, -14), (12, -14), (19, -14), (26, -14), (33, -14), (40, 35), (46, 8),
    (60, -8), (74, -1)], [(6, -14), (13, -14), (20, -14), (27, -14), (34, -14), (41, 35), (54, -8),
    (75, -1)], [(0, 35), (7, -14), (14, -14), (21, -14), (28, -14), (35, -14), (48, -8), (76, -1),
    (83, 8)], [(1, -7), (8, -7), (15, -7), (22, -7), (29, -7), (36, -7), (77, 7)], [(2, -7),
    (9, -7), (16, -7), (23, -7), (30, -7), (37, -7), (71, 8), (78, -9)], [(3, -7), (10, -7),
    (17, -7), (24, -7), (31, -7), (38, -7), (65, 8), (72, -8), (79, -1)], [(4, -7), (11, -7),
    (18, -7), (25, -7), (32, -7), (39, -7), (59, 8), (66, -8), (80, -1)], [(5, -7), (12, -7),
    (19, -7), (26, -7), (33, -7), (40, -7), (53, 8), (60, -8), (81, -1)], [(6, -7), (13, -7),
    (20, -7), (27, -7), (34, -7), (41, -7), (47, 8), (54, -8), (82, -1)], [(0, 42), (7, -7),
    (14, -7), (21, -7), (28, -7), (35, -7), (48, -8), (83, -1)]]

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

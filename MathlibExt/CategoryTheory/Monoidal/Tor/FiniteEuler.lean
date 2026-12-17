/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Length

/-!
# Finite-length Euler characteristics of Tor

This file packages explicit data asserting that the Tor modules of two
modules have finite length below a chosen cutoff and vanish from that cutoff
onward.  Their Euler characteristic is the finite alternating integer sum of
the guarded natural-number lengths.

The value is independent of the chosen valid cutoff.  All finiteness and
eventual-vanishing information remains explicit input data; no such facts are
inferred from properties of the ring or modules.

## Main declarations

* `CategoryTheory.FiniteTorData`
* `CategoryTheory.torEulerCharacteristic`
* `CategoryTheory.torEulerCharacteristic_eq_of_data`
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory.Limits

universe u

namespace CategoryTheory

variable (R : Type u) [CommRing R]

/--
**Finite native Tor data.**

Explicit finite-length and eventual-vanishing data for the Tor modules of `M` and `N`.  The
cutoff is allowed to be zero.

For original modules $M,N$, the data records a cutoff $c$, finite lengths for $q<c$, and actual
$\operatorname{Tor}_q^R(M,N) = 0$ for $q\ge c$.

Write $\lambda_R(A) = ((\operatorname{length}_R A).\mathrm{toNat}:\mathbb Z)$, $T_j(A) =
\operatorname{Tor}_j^R(M,A)$ and $E_c(A,B) =
\sum_{j<c}(-1)^j\lambda_R(\operatorname{Tor}_j^R(A,B))$. All subtraction in the Euler identities
is in $\mathbb Z$, not in $\mathbb N\cup\{\infty\}$.

Source: derived here.
-/
structure FiniteTorData (M N : ModuleCat.{u} R) where
  /--
**An arbitrary valid vanishing cutoff.**

An arbitrary valid cutoff from which all native Tor modules vanish.

A natural number $c\in\mathbb N$ is supplied as an arbitrary valid eventual-zero cutoff; $c = 0$
is allowed.

Write $\lambda_R(A) = ((\operatorname{length}_R A).\mathrm{toNat}:\mathbb Z)$, $T_j(A) =
\operatorname{Tor}_j^R(M,A)$ and $E_c(A,B) =
\sum_{j<c}(-1)^j\lambda_R(\operatorname{Tor}_j^R(A,B))$. All subtraction in the Euler identities
is in $\mathbb Z$, not in $\mathbb N\cup\{\infty\}$.

Source: derived here.
-/
  cutoff : ℕ
  /--
**Finite lengths below the cutoff.**

Every Tor module strictly below the cutoff has finite length.

For each $q<c$, $\ell_R(\operatorname{Tor}_q^R(M,N))\ne\infty$.

Write $\lambda_R(A) = ((\operatorname{length}_R A).\mathrm{toNat}:\mathbb Z)$, $T_j(A) =
\operatorname{Tor}_j^R(M,A)$ and $E_c(A,B) =
\sum_{j<c}(-1)^j\lambda_R(\operatorname{Tor}_j^R(A,B))$. All subtraction in the Euler identities
is in $\mathbb Z$, not in $\mathbb N\cup\{\infty\}$.

Source: derived here.
-/
  length_ne_top : ∀ j < cutoff,
    Module.length R (((Tor (ModuleCat.{u} R) j).obj M).obj N) ≠ ⊤
  /--
**Actual vanishing from the cutoff.**

Every Tor module at or above the cutoff is zero.

For every $q\ge c$, $\operatorname{Tor}_q^R(M,N) = 0$.

Write $\lambda_R(A) = ((\operatorname{length}_R A).\mathrm{toNat}:\mathbb Z)$, $T_j(A) =
\operatorname{Tor}_j^R(M,A)$ and $E_c(A,B) =
\sum_{j<c}(-1)^j\lambda_R(\operatorname{Tor}_j^R(A,B))$. All subtraction in the Euler identities
is in $\mathbb Z$, not in $\mathbb N\cup\{\infty\}$.

Source: derived here.
-/
  vanishes : ∀ j, cutoff ≤ j →
    IsZero (((Tor (ModuleCat.{u} R) j).obj M).obj N)

/--
**The finite Tor Euler characteristic.**

The alternating integer sum of Tor lengths below the supplied cutoff.

For the actual finite data $h$, put $c = h.\mathrm{cutoff}$. Then $\chi_R(h) = E_c(M,N)$, with
the integer length convention below.

Write $\lambda_R(A) = ((\operatorname{length}_R A).\mathrm{toNat}:\mathbb Z)$, $T_j(A) =
\operatorname{Tor}_j^R(M,A)$ and $E_c(A,B) =
\sum_{j<c}(-1)^j\lambda_R(\operatorname{Tor}_j^R(A,B))$. All subtraction in the Euler identities
is in $\mathbb Z$, not in $\mathbb N\cup\{\infty\}$.

Source: derived here.
-/
noncomputable def torEulerCharacteristic
    {M N : ModuleCat.{u} R} (h : FiniteTorData R M N) : ℤ :=
  ∑ j ∈ Finset.range h.cutoff,
    (-1 : ℤ) ^ j *
      (Module.length R (((Tor (ModuleCat.{u} R) j).obj M).obj N)).toNat

/--
**Independence of finite Tor data.**

Any two explicit finite-length/eventual-vanishing data values for the same pair of modules give
the same alternating Tor Euler characteristic.

For two actual finite-length and eventual-vanishing data values $h,h\prime$ for the same $M,N$,
$\chi_R(h) = \chi_R(h\prime)$.

Write $\lambda_R(A) = ((\operatorname{length}_R A).\mathrm{toNat}:\mathbb Z)$, $T_j(A) =
\operatorname{Tor}_j^R(M,A)$ and $E_c(A,B) =
\sum_{j<c}(-1)^j\lambda_R(\operatorname{Tor}_j^R(A,B))$. All subtraction in the Euler identities
is in $\mathbb Z$, not in $\mathbb N\cup\{\infty\}$.

Source: derived here.
-/
theorem torEulerCharacteristic_eq_of_data
    {M N : ModuleCat.{u} R} (h h' : FiniteTorData R M N) :
    torEulerCharacteristic R h = torEulerCharacteristic R h' := by
  wlog hle : h.cutoff ≤ h'.cutoff generalizing h h'
  · exact (this h' h (le_of_not_ge hle)).symm
  unfold torEulerCharacteristic
  apply Finset.sum_subset (Finset.range_mono hle)
  intro j _ hj
  have hjge : h.cutoff ≤ j := by
    simpa only [Finset.mem_range, not_lt] using hj
  have hzero := h.vanishes j hjge
  have hlength :
      Module.length R (((Tor (ModuleCat.{u} R) j).obj M).obj N) = 0 := by
    rw [Module.length_eq_zero_iff]
    exact ModuleCat.isZero_iff_subsingleton.mp hzero
  rw [hlength]
  simp

end CategoryTheory

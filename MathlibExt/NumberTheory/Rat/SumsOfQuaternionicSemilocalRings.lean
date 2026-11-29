/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Rat.QuaternionicSemilocalRings

/-!
# Koenigsmann's Definition 7: sums of quaternionic semilocal rings

For $a, b \in \mathbb{Q}^\times$ let $S_{a,b}$ = `QuaternionAlgebra.reducedTraceSet ℚ a b` and
$T_{a,b} = S_{a,b} + S_{a,b}$ (`Rat.reducedTraceSumSet a b`), which is the semilocal ring
$\bigcap_{\ell \in \Delta_{a,b}} \mathbb{Z}_{(\ell)}$ by Proposition 6
(`Rat.reducedTraceSet_add_reducedTraceSet`). J. Koenigsmann's Definition 7 introduces, for
$p, q \in \mathbb{Q}^\times$, the sets

* $R^{[3]}_p = T_{-1,-p} + T_{2,-p}$ (`Rat.koenigsmannR3`),
* $R^{[5]}_p = T_{-2,-p} + T_{2,-p}$ (`Rat.koenigsmannR5`),
* $R^{[7]}_p = T_{-1,-p} + T_{-2,p}$ (`Rat.koenigsmannR7`),
* $R^{[1]}_{p,q} = T_{-2p,q} + T_{2p,q}$ (`Rat.koenigsmannR1`).

Reference: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Definition 7 and Remark 8,
pp. 8–9.
-/

set_option autoImplicit false

@[expose] public section

open scoped Pointwise

namespace Rat

open QuaternionAlgebra

/-- **Koenigsmann's $T_{a,b}$.** For $a, b \in \mathbb{Q}$, the set
$T_{a,b} = S_{a,b} + S_{a,b}$ of sums of two reduced traces of elements of reduced norm $1$ of
the quaternion algebra $H_{a,b}$, with $S_{a,b}$ = `QuaternionAlgebra.reducedTraceSet ℚ a b`.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Definition 4, p. 4, which sets
$T_{a,b} := S_{a,b} + S_{a,b}$; the sets $R$ of Definition 7, p. 8, are sums of two of them. -/
def reducedTraceSumSet (a b : ℚ) : Set ℚ :=
  reducedTraceSet ℚ a b + reducedTraceSet ℚ a b

/-- **Proposition 6 for $T_{a,b}$.** For $a, b \in \mathbb{Q}^\times$,
$T_{a,b} = \bigcap_{\ell \in \Delta_{a,b}} \mathbb{Z}_{(\ell)}$, written with the primes of
$\Delta_{a,b}$ and the condition $t \in [-4, 4]$ when $a < 0$ and $b < 0$, that is, when
$\infty \in \Delta_{a,b}$ (`Rat.reducedTraceSet_add_reducedTraceSet`).

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Proposition 6, p. 5: "For any
$a, b \in \mathbb{Q}^\times$, $T_{a,b} = \bigcap_{p \in \Delta_{a,b}} \mathbb{Z}_{(p)}$". -/
theorem reducedTraceSumSet_eq {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    reducedTraceSumSet a b =
      integralAtPrimes (quaternionRamifiedPrimes a b) ∩ {t | a < 0 ∧ b < 0 → t ∈ Set.Icc (-4) 4} :=
  reducedTraceSet_add_reducedTraceSet ha hb

/-- **Koenigsmann's $R^{[3]}_p$.** For $p \in \mathbb{Q}$,
$R^{[3]}_p = T_{-1,-p} + T_{2,-p}$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Definition 7, p. 8: "For
$p, q \in \mathbb{Q}^\times$, let $R^{[3]}_p := T_{-1,-p} + T_{2,-p}$". -/
def koenigsmannR3 (p : ℚ) : Set ℚ :=
  reducedTraceSumSet (-1) (-p) + reducedTraceSumSet 2 (-p)

/-- **Koenigsmann's $R^{[5]}_p$.** For $p \in \mathbb{Q}$,
$R^{[5]}_p = T_{-2,-p} + T_{2,-p}$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Definition 7, p. 8: "For
$p, q \in \mathbb{Q}^\times$, let […] $R^{[5]}_p := T_{-2,-p} + T_{2,-p}$". -/
def koenigsmannR5 (p : ℚ) : Set ℚ :=
  reducedTraceSumSet (-2) (-p) + reducedTraceSumSet 2 (-p)

/-- **Koenigsmann's $R^{[7]}_p$.** For $p \in \mathbb{Q}$,
$R^{[7]}_p = T_{-1,-p} + T_{-2,p}$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Definition 7, p. 8: "For
$p, q \in \mathbb{Q}^\times$, let […] $R^{[7]}_p := T_{-1,-p} + T_{-2,p}$". -/
def koenigsmannR7 (p : ℚ) : Set ℚ :=
  reducedTraceSumSet (-1) (-p) + reducedTraceSumSet (-2) p

/-- **Koenigsmann's $R^{[1]}_{p,q}$.** For $p, q \in \mathbb{Q}$,
$R^{[1]}_{p,q} = T_{-2p,q} + T_{2p,q}$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Definition 7, p. 8: "For
$p, q \in \mathbb{Q}^\times$, let […] $R^{[1]}_{p,q} := T_{-2p,q} + T_{2p,q}$". -/
def koenigsmannR1 (p q : ℚ) : Set ℚ :=
  reducedTraceSumSet (-2 * p) q + reducedTraceSumSet (2 * p) q

end Rat

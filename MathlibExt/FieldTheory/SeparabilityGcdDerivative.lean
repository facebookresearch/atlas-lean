/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.SplittingField.Construction

/-!
# Separability and the formal derivative

A nonzero polynomial over a field has only simple roots in a splitting field exactly when the monic
greatest common divisor of the polynomial and its formal derivative is `1`. The roots are simple
exactly when the polynomial is separable (`Polynomial.nodup_aroots_iff_of_splits`), separability is
coprimality with the derivative, and coprimality is a unit, that is monic `1`, greatest common
divisor.

Source: J. S. Milne, *Fields and Galois Theory*, version 5.10 (September 2022), Proposition 2.21.
-/

namespace MetaMathlibExt

open Polynomial

@[expose] public section

/-- **Separability and the formal derivative.** Let $f \ne 0$ be a polynomial over a field $F$,
and let $L$ be a splitting field of $f$ over $F$. Each root of $f$ in $L$ has multiplicity one if
and only if the monic greatest common divisor of $f$ and its formal derivative $f'$ in $F[X]$ is
$1$.

Here the multiset of roots of $f$ in $L$, counted with multiplicity, has no repeated element, and
the monic greatest common divisor is the normalization of the Euclidean greatest common divisor.

Source: J. S. Milne, *Fields and Galois Theory*, version 5.10 (September 2022),
<https://www.jmilne.org/math/CourseNotes/FT.pdf>, Chapter 2, Proposition 2.21, pp. 32–33. -/
public theorem nodup_aroots_iff_normalize_gcd_derivative_eq_one (F L : Type*) [Field F]
    [DecidableEq F] [Field L] [Algebra F L] (f : F[X]) (hf : f ≠ 0) [IsSplittingField F L f] :
    (f.aroots L).Nodup ↔ normalize (EuclideanDomain.gcd f (derivative f)) = 1 := by
  rw [nodup_aroots_iff_of_splits hf (IsSplittingField.splits L f), normalize_eq_one,
    EuclideanDomain.gcd_isUnit_iff]
  rfl

end

end MetaMathlibExt

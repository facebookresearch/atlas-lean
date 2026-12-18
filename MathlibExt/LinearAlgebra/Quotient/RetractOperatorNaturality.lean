/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.LinearAlgebra.Quotient.RetractOperatorCompatibility

/-!
# Naturality of original kernel-quotient readers

Let $R$ be a ring, and let $r:Y\to X$ and $r':Y'\to X'$ be linear readers.
An original square $r'\circ u=v\circ r$ induces the native map
$Y/\ker r\to Y'/\ker r'$. Under the native first-isomorphism maps this is
the restriction of $v$ to the original images, and is $v$ itself when both
readers are surjective. No new quotient equivalence or comparison square is assumed.

For actual splittings $r\circ i=1_X$ and $r'\circ i'=1_{X'}$, original
intertwining maps transport the literal compressed operators. All comments use
ordinary function composition, and all four module universes are independent.

Source: derived here.
-/

@[expose] public noncomputable section

namespace LinearMap

universe uR uX uY uX' uY'

variable {R : Type uR} [Ring R]
variable {X : Type uX} [AddCommGroup X] [Module R X]
variable {Y : Type uY} [AddCommGroup Y] [Module R Y]
variable {X' : Type uX'} [AddCommGroup X'] [Module R X']
variable {Y' : Type uY'} [AddCommGroup Y'] [Module R Y']

/-- **An original reader square maps its source kernel into its target kernel.**
Let $R$ be a ring, and let $X,Y,X',Y'$ be left $R$-modules in independent universes.
For $r:Y\to X$, $r':Y'\to X'$, $u:Y\to Y'$ and $v:X\to X'$, the
actual equality $r'\circ u=v\circ r$ implies $u(\ker r)\subseteq\ker r'$.
This is the native submodule condition for the induced quotient map.

Source: derived here.
-/
theorem ker_le_comap_of_reader_square (r : Y →ₗ[R] X) (r' : Y' →ₗ[R] X')
    (u : Y →ₗ[R] Y') (v : X →ₗ[R] X') (huv : r'.comp u = v.comp r) :
    ker r ≤ (ker r').comap u := by
  intro y hy
  change r' (u y) = 0
  have h := DFunLike.congr_fun huv y
  change r' (u y) = v (r y) at h
  rw [h, mem_ker.mp hy, map_zero]

/-- **An original reader square maps its source image into its target image.**
Let $R$ be a ring, and let $X,Y,X',Y'$ be left $R$-modules in independent universes.
Use linear maps $r:Y\to X$, $r':Y'\to X'$, $u:Y\to Y'$ and $v:X\to X'$.
For $r'\circ u=v\circ r$, every original image element $r(y)$ is sent to
$r'(u(y))$. Hence $v(\operatorname{im}r)\subseteq\operatorname{im}r'$,
with the actual source witness retained.

Source: derived here.
-/
theorem map_mem_range_of_reader_square (r : Y →ₗ[R] X) (r' : Y' →ₗ[R] X')
    (u : Y →ₗ[R] Y') (v : X →ₗ[R] X') (huv : r'.comp u = v.comp r)
    (x : X) (hx : x ∈ range r) : v x ∈ range r' := by
  rcases mem_range.mp hx with ⟨y, rfl⟩
  exact mem_range.mpr ⟨u y, DFunLike.congr_fun huv y⟩

/-- **The native kernel-quotient image chart is natural in an original reader square.**
Let $R$ be a ring, and let $X,Y,X',Y'$ be left $R$-modules in independent universes.
Use linear maps $r:Y\to X$, $r':Y'\to X'$, $u:Y\to Y'$ and $v:X\to X'$.
For $r'\circ u=v\circ r$, let $\bar u:Y/\ker r\to Y'/\ker r'$ be
the native quotient map and let $v_{r,r'}$ be the native restriction of $v$
from $\operatorname{im}r$ to $\operatorname{im}r'$. The native charts satisfy
$\chi_{r'}\circ\bar u=v_{r,r'}\circ\chi_r$.

Source: derived here.
-/
theorem quotKerEquivRange_mapQ_naturality (r : Y →ₗ[R] X) (r' : Y' →ₗ[R] X')
    (u : Y →ₗ[R] Y') (v : X →ₗ[R] X') (huv : r'.comp u = v.comp r) :
    r'.quotKerEquivRange.toLinearMap.comp
        ((ker r).mapQ (ker r') u (ker_le_comap_of_reader_square r r' u v huv)) =
      (v.restrict (map_mem_range_of_reader_square r r' u v huv)).comp
        r.quotKerEquivRange.toLinearMap := by
  apply (ker r).quot_hom_ext
  intro y
  apply Subtype.ext
  change r' (u y) = v (r y)
  exact DFunLike.congr_fun huv y

/-- **The native surjective kernel-quotient chart is natural in an original reader square.**
Let $R$ be a ring, and let $X,Y,X',Y'$ be left $R$-modules in independent universes.
Use linear maps $r:Y\to X$, $r':Y'\to X'$, $u:Y\to Y'$ and $v:X\to X'$.
If $r,r'$ are surjective and $r'\circ u=v\circ r$, their native charts
$\chi_r:Y/\ker r\simeq_R X$ and $\chi_{r'}:Y'/\ker r'\simeq_R X'$
satisfy $\chi_{r'}\circ\bar u=v\circ\chi_r$. The induced map and equality
are earned from the original square.

Source: derived here.
-/
theorem quotKerEquivOfSurjective_mapQ_naturality
    (r : Y →ₗ[R] X) (r' : Y' →ₗ[R] X')
    (hr : Function.Surjective r) (hr' : Function.Surjective r')
    (u : Y →ₗ[R] Y') (v : X →ₗ[R] X') (huv : r'.comp u = v.comp r) :
    (r'.quotKerEquivOfSurjective hr').toLinearMap.comp
        ((ker r).mapQ (ker r') u (ker_le_comap_of_reader_square r r' u v huv)) =
      v.comp (r.quotKerEquivOfSurjective hr).toLinearMap := by
  apply (ker r).quot_hom_ext
  intro y
  change r' (u y) = v (r y)
  exact DFunLike.congr_fun huv y

/-- **Original split-module squares transport literal compressed operators.**
Let $R$ be a ring, and let $X,Y,X',Y'$ be left $R$-modules in independent universes.
Use linear maps $u:Y\to Y'$, $v:X\to X'$, $a:Y\to Y$ and $a':Y'\to Y'$.
Let $i:X\to Y$, $r:Y\to X$, $i':X'\to Y'$ and $r':Y'\to X'$ be
linear maps. Suppose $u\circ i=i'\circ v$, $r'\circ u=v\circ r$, and
$u\circ a=a'\circ u$. For the literal operators $c=r\circ a\circ i$ and
$c'=r'\circ a'\circ i'$ one has $v\circ c=c'\circ v$.
The equality requires only these original squares, even before splitting or
projector commutation is invoked.

Source: derived here.
-/
theorem split_compression_naturality (i : X →ₗ[R] Y) (r : Y →ₗ[R] X)
    (i' : X' →ₗ[R] Y') (r' : Y' →ₗ[R] X')
    (u : Y →ₗ[R] Y') (v : X →ₗ[R] X')
    (hi : u.comp i = i'.comp v) (hr : r'.comp u = v.comp r)
    (a : Y →ₗ[R] Y) (a' : Y' →ₗ[R] Y') (ha : u.comp a = a'.comp u) :
    v.comp (r.comp (a.comp i)) = (r'.comp (a'.comp i')).comp v := by
  calc
    v.comp (r.comp (a.comp i)) = (v.comp r).comp (a.comp i) :=
      (LinearMap.comp_assoc (a.comp i) r v).symm
    _ = (r'.comp u).comp (a.comp i) := by rw [← hr]
    _ = r'.comp ((u.comp a).comp i) := by simp only [LinearMap.comp_assoc]
    _ = r'.comp ((a'.comp u).comp i) := by rw [ha]
    _ = r'.comp (a'.comp (u.comp i)) := by rw [LinearMap.comp_assoc]
    _ = r'.comp (a'.comp (i'.comp v)) := by rw [hi]
    _ = (r'.comp (a'.comp i')).comp v := by simp only [LinearMap.comp_assoc]

/-- **The native quotient map transports compressed operators through actual split charts.**
Let $R$ be a ring, and let $X,Y,X',Y'$ be left $R$-modules in independent universes.
Use linear maps $i:X\to Y$, $r:Y\to X$, $i':X'\to Y'$ and $r':Y'\to X'$.
The original comparison maps are $u:Y\to Y'$ and $v:X\to X'$.
For actual splittings $r\circ i=1_X$, $r'\circ i'=1_{X'}$ and the
original square $r'\circ u=v\circ r$, the native quotient map $\bar u$
satisfies $\chi_{r'}\circ\bar u=v\circ\chi_r$. Surjectivity is supplied
by the original splitting maps, and no chart is supplied as a premise.

Source: derived here.
-/
theorem quotKerEquivOfSurjective_split_naturality
    (i : X →ₗ[R] Y) (r : Y →ₗ[R] X) (hri : r.comp i = LinearMap.id)
    (i' : X' →ₗ[R] Y') (r' : Y' →ₗ[R] X') (hri' : r'.comp i' = LinearMap.id)
    (u : Y →ₗ[R] Y') (v : X →ₗ[R] X') (huv : r'.comp u = v.comp r) :
    (r'.quotKerEquivOfSurjective (surjective_of_comp_eq_id i' r' hri')).toLinearMap.comp
        ((ker r).mapQ (ker r') u (ker_le_comap_of_reader_square r r' u v huv)) =
      v.comp
        (r.quotKerEquivOfSurjective (surjective_of_comp_eq_id i r hri)).toLinearMap :=
  quotKerEquivOfSurjective_mapQ_naturality r r'
    (surjective_of_comp_eq_id i r hri) (surjective_of_comp_eq_id i' r' hri') u v huv

end LinearMap

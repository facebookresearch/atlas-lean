/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Transport of centralizer coefficient rings

For arbitrary rings \(R,S\), a ring homomorphism \(f:R\to S\), and \(a\in R\),
the restriction of \(f\) sends \(C_R(a)\) into \(C_S(f(a))\). Here
\(C_R(a)=\{x\in R:ax=xa\}\), with its existing subring structure. These maps
compose literally with ring homomorphisms. An injective \(f\) also reflects
membership in the centralizer; an arbitrary \(f\) need only preserve it.

The coefficient rings and their universes are independent. This construction
uses the existing restriction of a ring homomorphism to subrings.

Source: derived here.
-/

@[expose] public section

set_option autoImplicit false

universe uR uS uT

namespace RingHom

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S]
  {T : Type uT} [Ring T]

/-- **A ring map restricts to the centralizer of an element.**
For a ring homomorphism \(f:R\to S\) and \(a\in R\), the map
\(C_R(a)\to C_S(f(a))\) sends a coefficient \(x\) to \(f(x)\).

Source: derived here. -/
def centralizerTransport (f : R →+* S) (a : R) :
    Subring.centralizer ({a} : Set R) →+*
      Subring.centralizer ({f a} : Set S) :=
  f.restrict _ _ (by
    intro x hx
    rw [Subring.mem_centralizer_iff]
    intro y hy
    obtain rfl : y = f a := Set.mem_singleton_iff.mp hy
    have h := (Subring.mem_centralizer_iff.mp hx) a (by simp)
    simpa only [map_mul] using congrArg f h)

/-- **The centralizer restriction keeps the original ring map.**
For \(x\in C_R(a)\), the ambient value of its transported coefficient is
exactly \(f(x)\).

Source: derived here. -/
@[simp]
theorem centralizerTransport_coe (f : R →+* S) (a : R)
    (x : Subring.centralizer ({a} : Set R)) :
    (centralizerTransport f a x : S) = f (x : R) := rfl

/-- **Identity transport is the identity on the original centralizer.**
For a ring \(R\) and \(a\in R\), restricting \(1_R\) changes no coefficient.

Source: derived here. -/
theorem centralizerTransport_id (a : R) :
    centralizerTransport (RingHom.id R) a =
      RingHom.id (Subring.centralizer ({a} : Set R)) := by
  ext x : 1
  apply Subtype.ext
  rfl

/-- **Centralizer transport respects an ordered pair of ring maps.**
For \(R\xrightarrow{f}S\xrightarrow{g}T\), the restriction of \(g\circ f\)
equals the composite of the restrictions at \(a\) and \(f(a)\).

Source: derived here. -/
theorem centralizerTransport_comp (f : R →+* S) (g : S →+* T) (a : R) :
    centralizerTransport (g.comp f) a =
      (centralizerTransport g (f a)).comp (centralizerTransport f a) := by
  ext x : 1
  apply Subtype.ext
  rfl

/-- **An injective ring map has injective centralizer restriction.**
If \(f:R\to S\) is injective, equal transported coefficients already have
equal original ambient values.

Source: derived here. -/
theorem centralizerTransport_injective (f : R →+* S) (a : R)
    (hf : Function.Injective f) : Function.Injective (centralizerTransport f a) := by
  intro x y h
  apply Subtype.ext
  apply hf
  exact congrArg (fun z : Subring.centralizer ({f a} : Set S) => (z : S)) h

/-- **An injective ring map reflects commutation with a chosen element.**
For injective \(f:R\to S\), a coefficient \(x\in R\) commutes with \(a\)
if and only if \(f(x)\) commutes with \(f(a)\).

Source: derived here. -/
theorem mem_centralizer_transport_iff (f : R →+* S) (a x : R)
    (hf : Function.Injective f) :
    f x ∈ Subring.centralizer ({f a} : Set S) ↔
      x ∈ Subring.centralizer ({a} : Set R) := by
  constructor
  · intro hx
    rw [Subring.mem_centralizer_iff]
    intro y hy
    obtain rfl : y = a := Set.mem_singleton_iff.mp hy
    apply hf
    simpa only [map_mul] using
      (Subring.mem_centralizer_iff.mp hx) (f a) (by simp)
  · intro hx
    exact (centralizerTransport f a ⟨x, hx⟩).property

/-- **Transported coefficients belong to the image of the original centralizer.**
For \(y\in C_S(f(a))\), lying in the range of the restriction is equivalent
to an original \(x\in C_R(a)\) with \(f(x)=y\).

Source: derived here. -/
theorem mem_range_centralizerTransport (f : R →+* S) (a : R)
    (y : Subring.centralizer ({f a} : Set S)) :
    y ∈ Set.range (centralizerTransport f a) ↔
      ∃ x : R, x ∈ Subring.centralizer ({a} : Set R) ∧ f x = (y : S) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, x.property, rfl⟩
  · rintro ⟨x, hx, hxy⟩
    refine ⟨⟨x, hx⟩, ?_⟩
    exact Subtype.ext hxy

end RingHom

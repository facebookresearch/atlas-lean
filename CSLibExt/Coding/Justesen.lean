/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedSolomon
public import CSLibExt.Coding.Wozencraft
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.Module.ZMod

public section

/-!
# Binary Justesen codes

Over a finite field of size $q$ with an additive identification with $b$ binary coordinates,
concatenate the Reed–Solomon code on the nonzero field elements with the Wozencraft encoders
indexed by those same elements. For outer dimension $K \le q-1$ the binary length is $2b(q-1)$
and the code has $q^K = 2^{bK}$ words. The inner encoder is fixed by each evaluation point.

## References

* Venkatesan Guruswami, Atri Rudra, and Madhu Sudan, *Essential Coding Theory*, August 26, 2025
  draft, §10.3.1, using the Wozencraft ensemble in Theorem 10.3.1 and specializing to binary.
* J. Justesen, “Class of Constructive Asymptotically Good Algebraic Codes”, *IEEE Transactions on
  Information Theory* 18 (1972), no. 5, 652–656.
-/

namespace Cslib.CodingTheory.Justesen

open Polynomial

variable {F : Type*} [Field F] {b : ℕ}

private noncomputable def evalPoints (F : Type*) [Field F] [Finite F] : Fin (Nat.card Fˣ) → F :=
  fun i ↦ ↑((Finite.equivFin Fˣ).symm i)

private noncomputable def concat [Finite F] (φ : F ≃+ (Fin b → ZMod 2)) :
    (Fin (Nat.card Fˣ) → F) →+ (Fˣ × Fin (b + b) → ZMod 2) where
  toFun c i := wozencraftEncode φ i.1 (c (Finite.equivFin Fˣ i.1)) i.2
  map_zero' := funext fun i ↦ congrFun ((wozencraftEncode φ i.1).map_zero) i.2
  map_add' c d := funext fun i ↦
    congrFun ((wozencraftEncode φ i.1).map_add (c (Finite.equivFin Fˣ i.1))
      (d (Finite.equivFin Fˣ i.1))) i.2

private theorem concat_injective [Finite F] (φ : F ≃+ (Fin b → ZMod 2)) :
    Function.Injective (concat φ) := by
  intro c d h
  funext i
  let u := (Finite.equivFin Fˣ).symm i
  apply φ.injective
  funext j
  have hj := congrFun h (u, Fin.castAdd b j)
  simpa only [concat, AddMonoidHom.coe_mk, ZeroHom.coe_mk, wozencraftEncode_left,
    u, Equiv.apply_symm_apply] using hj

/-- **Binary Justesen code.** Given a finite field $F$, an additive bijection
$\varphi : F \simeq \mathbb{F}_2^b$, and an outer dimension $K \le |F|-1$, the code consists
of the concatenations, over $u \in F^\times$, of the Wozencraft blocks
$(\varphi(p(u)),\varphi(up(u)))$ for polynomials $p$ of degree strictly less than $K$.
The outer code is `ReedSolomon.code` evaluated at all nonzero field elements. The bit indices
are a nonzero field element and a position in its $2b$-bit block. The inner map at $u$ is fixed
by $u$, rather than selected by a search. At $K=0$, only the zero polynomial contributes.

See *Essential Coding Theory*, §10.3.1, specialized to binary; this includes both endpoint
dimensions $K=0$ and $K=|F|-1$. -/
noncomputable def code [Finite F] (φ : F ≃+ (Fin b → ZMod 2)) (K : ℕ)
    (_hK : K ≤ Nat.card F - 1) : LinearCode (ZMod 2) (Fˣ × Fin (b + b)) :=
  AddSubgroup.toZModSubmodule 2 ((ReedSolomon.code (evalPoints F) K).toAddSubgroup.map (concat φ))

/-- **Membership in the binary Justesen code.** For a finite field $F$ additively identified
with $b$ binary coordinates and an outer dimension $K \le |F|-1$, a binary word belongs to the
code exactly when some polynomial of degree less than $K$ gives each of its blocks by
Wozencraft encoding its value at that nonzero evaluation point. -/
theorem mem_code_iff [Finite F] (φ : F ≃+ (Fin b → ZMod 2)) {K : ℕ}
    (hK : K ≤ Nat.card F - 1) {w : Fˣ × Fin (b + b) → ZMod 2} :
    w ∈ code φ K hK ↔ ∃ p : F[X], p.degree < K ∧
      ∀ u j, w (u, j) = wozencraftEncode φ u (p.eval (u : F)) j := by
  simp only [code, AddSubgroup.mem_toZModSubmodule, AddSubgroup.mem_map,
    Submodule.mem_toAddSubgroup, ReedSolomon.mem_code]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨p, hp, fun u j ↦ ?_⟩
    simp [concat, ReedSolomon.encode, evalPoints]
  · rintro ⟨p, hp, hw⟩
    refine ⟨ReedSolomon.encode (evalPoints F) p, ⟨p, hp, rfl⟩, ?_⟩
    funext ⟨u, j⟩
    simpa [concat, ReedSolomon.encode, evalPoints] using (hw u j).symm

/-- **Binary length of the Justesen construction.** For a finite field of size $q$, indexing
$b+b$ bits by each nonzero element gives $2b(q-1)$ coordinates, for any natural $b$. -/
theorem length (F : Type*) [Field F] [Finite F] (b : ℕ) :
    Nat.card (Fˣ × Fin (b + b)) = 2 * b * (Nat.card F - 1) := by
  rw [Nat.card_prod, Nat.card_units, Nat.card_fin, two_mul, Nat.mul_comm]

/-- **Size of the binary Justesen code over a field of size $q$.** Given a finite field of
size $q$, an additive identification with $b$ binary coordinates, and $K \le q-1$, the code has
$q^K$ words. -/
theorem card_code [Finite F] (φ : F ≃+ (Fin b → ZMod 2)) {K : ℕ}
    (hK : K ≤ Nat.card F - 1) : Nat.card (code φ K hK) = Nat.card F ^ K := by
  let C := ReedSolomon.code (evalPoints F) K
  have heval : Function.Injective (evalPoints F) :=
    Units.val_injective.comp (Finite.equivFin Fˣ).symm.injective
  have hdim : Module.finrank F C = K :=
    ReedSolomon.finrank_code heval (Nat.card_units (α := F) ▸ hK)
  calc
    Nat.card (code φ K hK) = Nat.card C :=
      (Nat.card_congr
        (C.toAddSubgroup.equivMapOfInjective (concat φ) (concat_injective φ)).toEquiv).symm
    _ = Nat.card F ^ K := by rw [Module.natCard_eq_pow_finrank (K := F), hdim]

/-- **Size of the binary Justesen code in bits.** For a finite field $F$ additively identified
with $b$ binary coordinates and $K \le |F|-1$, there are $2^{bK}$ codewords. -/
theorem card_code_binary [Finite F] (φ : F ≃+ (Fin b → ZMod 2)) {K : ℕ}
    (hK : K ≤ Nat.card F - 1) : Nat.card (code φ K hK) = 2 ^ (b * K) := by
  rw [card_code φ hK, Nat.card_congr φ.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_mul]

end Cslib.CodingTheory.Justesen

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

public import MathlibExt.CategoryTheory.StrictThreeCategory.ToTricategory.Struct

/-!
# Equality-induced `TricategoryData` for the strict wrapper (X4 Data)

For a strict 3-category `C`, this layer installs the associator and unitor
adjoint equivalences on `StrictThreeCategory.AsTricategory C`:

* associator between `compL` and `compR`, with object components
  equality-induced from `C.oneAssoc`;
* left unitor between `unitL` and the identity, from `C.oneIdLeft`;
* right unitor between `unitR` and the identity, from `C.oneIdRight`.

One-sided `eqToHom`/`castThree` bridges turn `castThree` equalities into
`eqToHom` naturality squares. One forward and one inverse
transported-identity lemma, proved by casing only variable-side boundary
equalities, instantiate `C.threeZeroAssoc`, `C.threeZeroIdLeft`, and
`C.threeZeroIdRight` for the six associator/unitor `naturality_naturality`
auxiliaries. The six `StrongTrans` values and three equivalences live as public
explicit construction components with typeclass-facing `AsTricategory` binders,
necessarily exported with the public `TricategoryData` instance that uses them
and useful for inspecting its coherence; they follow the narrow `backward`
wrapper pattern. `AsTricategory` itself stays
a plain `def` with only a local reducible fallback. Equivalences use
`Bicategory.Equivalence.mkOfAdjointifyCounit`. No `TricategoryCells`,
pentagonator and unit modifications, final `Tricategory` instance,
strict-functor conversion, or counterexample claim appears here.

Nonclaims: pentagon and unit axioms and any strict-functor conversion are
left to later layers.
-/

@[expose] public section

namespace CategoryTheory
namespace StrictThreeCategory

open Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans
open TricategoryStruct TricategoryData

universe u v w x

variable (C : StrictThreeCategory.{u, v, w, x})

/-- Composing with a transported identity on the right transports the target. -/
private theorem compTwoOne_castTwo_id_right {a b : C.Obj}
    {L L' R' : C.One a b} {X : C.Two L L'} {h' : L' = R'} :
    C.compTwoOne X (C.castTwo rfl h' (C.idTwo L'))
      = C.castTwo rfl h' X := by
  cases h'
  exact C.twoOneIdRight X

/-- Composing with a transported identity on the left transports the source. -/
private theorem compTwoOne_castTwo_id_left {a b : C.Obj}
    {L R R' : C.One a b} {Y : C.Two R R'} {h : L = R} :
    C.compTwoOne (C.castTwo rfl h (C.idTwo L)) Y
      = C.castTwo h.symm rfl Y := by
  cases h
  exact C.twoOneIdLeft Y

/-- General transport equality for forward naturality squares. -/
private theorem transport_eq_of_cast {a b : C.Obj}
    {L R L' R' : C.One a b}
    {Left : C.Two L L'} {Right : C.Two R R'}
    {h : L = R} {h' : L' = R'}
    (hAssoc : C.castTwo h h' Left = Right) :
    C.castTwo rfl h' Left = C.castTwo h.symm rfl Right := by
  cases h
  cases h'
  simp only [C.castTwo_rfl] at hAssoc ⊢
  rw [hAssoc]

/-- General transport equality for inverse naturality squares. -/
private theorem transport_eq_of_cast_inv {a b : C.Obj}
    {L R L' R' : C.One a b}
    {Left : C.Two L L'} {Right : C.Two R R'}
    {h : L = R} {h' : L' = R'}
    (hAssoc : C.castTwo h h' Left = Right) :
    C.castTwo h rfl Left = C.castTwo rfl h'.symm Right := by
  cases h
  cases h'
  simp only [C.castTwo_rfl] at hAssoc ⊢
  rw [hAssoc]

/-- Forward transported identities compose to the identity. -/
public theorem castTwo_id_comp_left {a b : C.Obj}
    {X Y : C.One a b} (h : X = Y) :
    C.compTwoOne (C.castTwo rfl h (C.idTwo X))
      (C.castTwo rfl h.symm (C.idTwo Y)) = C.idTwo X := by
  cases h
  exact C.twoOneIdLeft (C.idTwo _)

/-- Backward transported identities compose to the identity. -/
public theorem castTwo_id_comp_right {a b : C.Obj}
    {X Y : C.One a b} (h : X = Y) :
    C.compTwoOne (C.castTwo rfl h.symm (C.idTwo Y))
      (C.castTwo rfl h (C.idTwo X)) = C.idTwo Y := by
  cases h
  exact C.twoOneIdLeft (C.idTwo _)

/-- Associator naturality equality from `twoZeroAssoc` plus transport. -/
public theorem assoc_naturality_eq {a b c d : C.Obj}
    {f f' : C.One a b} {g g' : C.One b c} {h h' : C.One c d}
    (α : C.Two f f') (β : C.Two g g') (γ : C.Two h h') :
    C.compTwoOne (C.compTwoZero (C.compTwoZero α β) γ)
        (C.castTwo rfl (C.oneAssoc f' g' h') (C.idTwo _))
      = C.compTwoOne
          (C.castTwo rfl (C.oneAssoc f g h) (C.idTwo _))
          (C.compTwoZero α (C.compTwoZero β γ)) := by
  rw [compTwoOne_castTwo_id_right C, compTwoOne_castTwo_id_left C]
  exact transport_eq_of_cast C (C.twoZeroAssoc α β γ)

/-- Left-unitor naturality equality from `twoZeroIdLeft`. -/
public theorem lUnit_naturality_eq {a b : C.Obj}
    {f f' : C.One a b} (α : C.Two f f') :
    C.compTwoOne (C.compTwoZero (C.idTwo (C.idOne a)) α)
        (C.castTwo rfl (C.oneIdLeft f') (C.idTwo _))
      = C.compTwoOne
          (C.castTwo rfl (C.oneIdLeft f) (C.idTwo _)) α := by
  rw [compTwoOne_castTwo_id_right C, compTwoOne_castTwo_id_left C]
  exact transport_eq_of_cast C (C.twoZeroIdLeft α)

/-- Right-unitor naturality equality from `twoZeroIdRight`. -/
public theorem rUnit_naturality_eq {a b : C.Obj}
    {f f' : C.One a b} (α : C.Two f f') :
    C.compTwoOne (C.compTwoZero α (C.idTwo (C.idOne b)))
        (C.castTwo rfl (C.oneIdRight f') (C.idTwo _))
      = C.compTwoOne
          (C.castTwo rfl (C.oneIdRight f) (C.idTwo _)) α := by
  rw [compTwoOne_castTwo_id_right C, compTwoOne_castTwo_id_left C]
  exact transport_eq_of_cast C (C.twoZeroIdRight α)

/-- Inverse associator naturality equality. -/
public theorem assocInv_naturality_eq {a b c d : C.Obj}
    {f f' : C.One a b} {g g' : C.One b c} {h h' : C.One c d}
    (α : C.Two f f') (β : C.Two g g') (γ : C.Two h h') :
    C.compTwoOne
        (C.castTwo rfl (C.oneAssoc f g h).symm (C.idTwo _))
        (C.compTwoZero (C.compTwoZero α β) γ)
      = C.compTwoOne
          (C.compTwoZero α (C.compTwoZero β γ))
          (C.castTwo rfl (C.oneAssoc f' g' h').symm (C.idTwo _)) := by
  have hL : C.compTwoOne
      (C.castTwo rfl (C.oneAssoc f g h).symm (C.idTwo _))
      (C.compTwoZero (C.compTwoZero α β) γ)
    = C.castTwo (C.oneAssoc f g h) rfl
        (C.compTwoZero (C.compTwoZero α β) γ) := by
    rw [compTwoOne_castTwo_id_left C]
  have hR : C.compTwoOne
      (C.compTwoZero α (C.compTwoZero β γ))
      (C.castTwo rfl (C.oneAssoc f' g' h').symm (C.idTwo _))
    = C.castTwo rfl (C.oneAssoc f' g' h').symm
        (C.compTwoZero α (C.compTwoZero β γ)) := by
    rw [compTwoOne_castTwo_id_right C]
  rw [hL, hR]
  exact transport_eq_of_cast_inv C (C.twoZeroAssoc α β γ)

/-- Inverse left-unitor naturality equality. -/
public theorem lUnitInv_naturality_eq {a b : C.Obj}
    {f f' : C.One a b} (α : C.Two f f') :
    C.compTwoOne
        (C.castTwo rfl (C.oneIdLeft f).symm (C.idTwo _))
        (C.compTwoZero (C.idTwo (C.idOne a)) α)
      = C.compTwoOne α
          (C.castTwo rfl (C.oneIdLeft f').symm (C.idTwo _)) := by
  have hL : C.compTwoOne
      (C.castTwo rfl (C.oneIdLeft f).symm (C.idTwo _))
      (C.compTwoZero (C.idTwo (C.idOne a)) α)
    = C.castTwo (C.oneIdLeft f) rfl
        (C.compTwoZero (C.idTwo (C.idOne a)) α) := by
    rw [compTwoOne_castTwo_id_left C]
  have hR : C.compTwoOne α
      (C.castTwo rfl (C.oneIdLeft f').symm (C.idTwo _))
    = C.castTwo rfl (C.oneIdLeft f').symm α := by
    rw [compTwoOne_castTwo_id_right C]
  rw [hL, hR]
  exact transport_eq_of_cast_inv C (C.twoZeroIdLeft α)

/-- Inverse right-unitor naturality equality. -/
public theorem rUnitInv_naturality_eq {a b : C.Obj}
    {f f' : C.One a b} (α : C.Two f f') :
    C.compTwoOne
        (C.castTwo rfl (C.oneIdRight f).symm (C.idTwo _))
        (C.compTwoZero α (C.idTwo (C.idOne b)))
      = C.compTwoOne α
          (C.castTwo rfl (C.oneIdRight f').symm (C.idTwo _)) := by
  have hL : C.compTwoOne
      (C.castTwo rfl (C.oneIdRight f).symm (C.idTwo _))
      (C.compTwoZero α (C.idTwo (C.idOne b)))
    = C.castTwo (C.oneIdRight f) rfl
        (C.compTwoZero α (C.idTwo (C.idOne b))) := by
    rw [compTwoOne_castTwo_id_left C]
  have hR : C.compTwoOne α
      (C.castTwo rfl (C.oneIdRight f').symm (C.idTwo _))
    = C.castTwo rfl (C.oneIdRight f').symm α := by
    rw [compTwoOne_castTwo_id_right C]
  rw [hL, hR]
  exact transport_eq_of_cast_inv C (C.twoZeroIdRight α)

/-- Forward transported-identity naturality: whiskering a `threeZero` coherence
with transported identities on the outer sides yields the corresponding
`castThree` equality. Proved by casing only the variable-side boundary
equalities `hf`, `hg`, `hs0`, `ht0` and the coherence `hstrict`; the fixed
`C.oneAssoc`/`C.oneId*` witnesses are never destructed. Follows the private
`castThreeOver` casing pattern. -/
private theorem forward_whisker_castThree_aux {a b : C.Obj}
    {F F' G G' : C.One a b} (hf : F = F') (hg : G = G')
    {A B : C.Two F G} {A' B' : C.Two F' G'}
    (Γ0 : C.Three A B) (Δ0 : C.Three A' B')
    (hs0 : C.castTwo hf hg A = A') (ht0 : C.castTwo hf hg B = B')
    (hstrict : C.castThree hs0 ht0 (C.castThreeOver hf hg Γ0) = Δ0)
    (hs : C.compTwoOne A (C.castTwo rfl hg (C.idTwo G)) =
      C.compTwoOne (C.castTwo rfl hf (C.idTwo F)) A')
    (ht : C.compTwoOne B (C.castTwo rfl hg (C.idTwo G)) =
      C.compTwoOne (C.castTwo rfl hf (C.idTwo F)) B') :
    C.castThree hs ht
      (C.compThreeOne Γ0 (C.idThree (C.castTwo rfl hg (C.idTwo G)))) =
      C.compThreeOne (C.idThree (C.castTwo rfl hf (C.idTwo F))) Δ0 := by
  subst hf
  subst hg
  simp only [C.castTwo_rfl, C.castThreeOver_rfl] at hs0 ht0 hstrict hs ht ⊢
  subst hs0
  subst ht0
  subst hstrict
  have hL := C.threeOneIdRight Γ0
  have hR := C.threeOneIdLeft Γ0
  have htrans : C.castThree (C.twoOneIdLeft A) (C.twoOneIdLeft B)
      (C.castThree hs ht
        (C.compThreeOne Γ0 (C.idThree (C.idTwo G)))) = Γ0 := by
    rw [C.castThree_castThree]
    exact hL
  have heq : C.castThree (C.twoOneIdLeft A) (C.twoOneIdLeft B)
      (C.castThree hs ht
        (C.compThreeOne Γ0 (C.idThree (C.idTwo G)))) =
      C.castThree (C.twoOneIdLeft A) (C.twoOneIdLeft B)
        (C.compThreeOne (C.idThree (C.idTwo F)) Γ0) := by
    rw [htrans, hR]
  have hinvZ : C.castThree (C.twoOneIdLeft A).symm (C.twoOneIdLeft B).symm
      (C.castThree (C.twoOneIdLeft A) (C.twoOneIdLeft B)
        (C.castThree hs ht
          (C.compThreeOne Γ0 (C.idThree (C.idTwo G))))) =
      C.castThree hs ht
        (C.compThreeOne Γ0 (C.idThree (C.idTwo G))) := by
    simp only [C.castThree_castThree]
  have hinvR : C.castThree (C.twoOneIdLeft A).symm (C.twoOneIdLeft B).symm
      (C.castThree (C.twoOneIdLeft A) (C.twoOneIdLeft B)
        (C.compThreeOne (C.idThree (C.idTwo F)) Γ0)) =
      C.compThreeOne (C.idThree (C.idTwo F)) Γ0 := by
    simp only [C.castThree_castThree, C.castThree_rfl]
  rw [heq] at hinvZ
  rw [hinvR] at hinvZ
  exact hinvZ.symm

/-- Inverse transported-identity naturality: the same whiskering pattern with
symmetric transported identities. Proved by casing only variable-side
equalities, never `C.oneAssoc`/`C.oneId*` directly. -/
private theorem inverse_whisker_castThree_aux {a b : C.Obj}
    {F F' G G' : C.One a b} (hf : F = F') (hg : G = G')
    {A B : C.Two F G} {A' B' : C.Two F' G'}
    (Γ0 : C.Three A B) (Δ0 : C.Three A' B')
    (hs0 : C.castTwo hf hg A = A') (ht0 : C.castTwo hf hg B = B')
    (hstrict : C.castThree hs0 ht0 (C.castThreeOver hf hg Γ0) = Δ0)
    (hs_inv : C.compTwoOne A' (C.castTwo rfl hg.symm (C.idTwo G')) =
      C.compTwoOne (C.castTwo rfl hf.symm (C.idTwo F')) A)
    (ht_inv : C.compTwoOne B' (C.castTwo rfl hg.symm (C.idTwo G')) =
      C.compTwoOne (C.castTwo rfl hf.symm (C.idTwo F')) B) :
    C.castThree hs_inv ht_inv
      (C.compThreeOne Δ0 (C.idThree (C.castTwo rfl hg.symm (C.idTwo G')))) =
      C.compThreeOne (C.idThree (C.castTwo rfl hf.symm (C.idTwo F'))) Γ0 := by
  subst hf
  subst hg
  simp only [C.castTwo_rfl, C.castThreeOver_rfl] at hs0 ht0 hstrict hs_inv ht_inv ⊢
  subst hs0
  subst ht0
  subst hstrict
  have hL := C.threeOneIdRight Γ0
  have hR := C.threeOneIdLeft Γ0
  have htrans : C.castThree (C.twoOneIdLeft A) (C.twoOneIdLeft B)
      (C.castThree hs_inv ht_inv
        (C.compThreeOne Γ0 (C.idThree (C.idTwo G)))) =
      Γ0 := by
    rw [C.castThree_castThree]
    exact hL
  have heq : C.castThree (C.twoOneIdLeft A) (C.twoOneIdLeft B)
      (C.castThree hs_inv ht_inv
        (C.compThreeOne Γ0 (C.idThree (C.idTwo G)))) =
      C.castThree (C.twoOneIdLeft A) (C.twoOneIdLeft B)
        (C.compThreeOne (C.idThree (C.idTwo F)) Γ0) := by
    rw [htrans, hR]
  have hinvZ : C.castThree (C.twoOneIdLeft A).symm (C.twoOneIdLeft B).symm
      (C.castThree (C.twoOneIdLeft A) (C.twoOneIdLeft B)
        (C.castThree hs_inv ht_inv
          (C.compThreeOne Γ0 (C.idThree (C.idTwo G))))) =
      C.castThree hs_inv ht_inv
        (C.compThreeOne Γ0 (C.idThree (C.idTwo G))) := by
    simp only [C.castThree_castThree]
  have hinvR : C.castThree (C.twoOneIdLeft A).symm (C.twoOneIdLeft B).symm
      (C.castThree (C.twoOneIdLeft A) (C.twoOneIdLeft B)
        (C.compThreeOne (C.idThree (C.idTwo F)) Γ0)) =
      C.compThreeOne (C.idThree (C.idTwo F)) Γ0 := by
    simp only [C.castThree_castThree, C.castThree_rfl]
  rw [heq] at hinvZ
  rw [hinvR] at hinvZ
  exact hinvZ.symm

/-! ## Auxiliary coherences over `C.Obj` -/

/-- Associator forward `naturality_naturality` over `C.Obj`. -/
private theorem assoc_hom_naturality_naturality_aux {a b c d : C.Obj}
    {X1 Y1 : C.One a b} {X2 Y2 : C.One b c} {X3 Y3 : C.One c d}
    {f1 g1 : C.Two X1 Y1} {f2 g2 : C.Two X2 Y2} {f3 g3 : C.Two X3 Y3}
    (η1 : C.Three f1 g1) (η2 : C.Three f2 g2) (η3 : C.Three f3 g3) :
    C.compThreeTwo
        (C.compThreeOne (C.compThreeZero (C.compThreeZero η1 η2) η3)
          (C.idThree (C.castTwo rfl (C.oneAssoc Y1 Y2 Y3) (C.idTwo _))))
        (eqToHom (assoc_naturality_eq C g1 g2 g3))
      = C.compThreeTwo (eqToHom (assoc_naturality_eq C f1 f2 f3))
          (C.compThreeOne (C.idThree (C.castTwo rfl (C.oneAssoc X1 X2 X3) (C.idTwo _)))
            (C.compThreeZero η1 (C.compThreeZero η2 η3))) := by
  have hcast := forward_whisker_castThree_aux C
    (C.oneAssoc X1 X2 X3) (C.oneAssoc Y1 Y2 Y3)
    (C.compThreeZero (C.compThreeZero η1 η2) η3)
    (C.compThreeZero η1 (C.compThreeZero η2 η3))
    (C.twoZeroAssoc f1 f2 f3) (C.twoZeroAssoc g1 g2 g3)
    (C.threeZeroAssoc η1 η2 η3)
    (assoc_naturality_eq C f1 f2 f3) (assoc_naturality_eq C g1 g2 g3)
  exact C.eqToHom_naturality_of_castThree hcast

/-- Associator inverse `naturality_naturality` over `C.Obj`. -/
private theorem assoc_inv_naturality_naturality_aux {a b c d : C.Obj}
    {X1 Y1 : C.One a b} {X2 Y2 : C.One b c} {X3 Y3 : C.One c d}
    {f1 g1 : C.Two X1 Y1} {f2 g2 : C.Two X2 Y2} {f3 g3 : C.Two X3 Y3}
    (η1 : C.Three f1 g1) (η2 : C.Three f2 g2) (η3 : C.Three f3 g3) :
    C.compThreeTwo
        (C.compThreeOne (C.compThreeZero η1 (C.compThreeZero η2 η3))
          (C.idThree (C.castTwo rfl (C.oneAssoc Y1 Y2 Y3).symm (C.idTwo _))))
        (eqToHom (assocInv_naturality_eq C g1 g2 g3).symm)
      = C.compThreeTwo (eqToHom (assocInv_naturality_eq C f1 f2 f3).symm)
          (C.compThreeOne (C.idThree (C.castTwo rfl (C.oneAssoc X1 X2 X3).symm (C.idTwo _)))
            (C.compThreeZero (C.compThreeZero η1 η2) η3)) := by
  have hcast := inverse_whisker_castThree_aux C
    (C.oneAssoc X1 X2 X3) (C.oneAssoc Y1 Y2 Y3)
    (C.compThreeZero (C.compThreeZero η1 η2) η3)
    (C.compThreeZero η1 (C.compThreeZero η2 η3))
    (C.twoZeroAssoc f1 f2 f3) (C.twoZeroAssoc g1 g2 g3)
    (C.threeZeroAssoc η1 η2 η3)
    (assocInv_naturality_eq C f1 f2 f3).symm
    (assocInv_naturality_eq C g1 g2 g3).symm
  exact C.eqToHom_naturality_of_castThree hcast

/-- Left-unitor forward `naturality_naturality` over `C.Obj`. -/
private theorem lUnit_hom_naturality_naturality_aux {a b : C.Obj}
    {X Y : C.One a b} {f g : C.Two X Y} (η : C.Three f g) :
    C.compThreeTwo (C.compThreeOne (C.compThreeZero (C.idThree (C.idTwo (C.idOne a))) η)
        (C.idThree (C.castTwo rfl (C.oneIdLeft Y) (C.idTwo _))))
        (eqToHom (lUnit_naturality_eq C g))
      = C.compThreeTwo (eqToHom (lUnit_naturality_eq C f))
          (C.compThreeOne (C.idThree (C.castTwo rfl (C.oneIdLeft X) (C.idTwo _))) η) := by
  have hcast := forward_whisker_castThree_aux C
    (C.oneIdLeft X) (C.oneIdLeft Y)
    (C.compThreeZero (C.idThree (C.idTwo (C.idOne a))) η) η
    (C.twoZeroIdLeft f) (C.twoZeroIdLeft g)
    (C.threeZeroIdLeft η)
    (lUnit_naturality_eq C f) (lUnit_naturality_eq C g)
  exact C.eqToHom_naturality_of_castThree hcast

/-- Left-unitor inverse `naturality_naturality` over `C.Obj`. Here the forward
functor is the identity, so left whiskering is by `η` itself. -/
private theorem lUnit_inv_naturality_naturality_aux {a b : C.Obj}
    {X Y : C.One a b} {f g : C.Two X Y} (η : C.Three f g) :
    C.compThreeTwo
        (C.compThreeOne η
          (C.idThree (C.castTwo rfl (C.oneIdLeft Y).symm (C.idTwo _))))
        (eqToHom (lUnitInv_naturality_eq C g).symm)
      = C.compThreeTwo (eqToHom (lUnitInv_naturality_eq C f).symm)
          (C.compThreeOne
            (C.idThree (C.castTwo rfl (C.oneIdLeft X).symm (C.idTwo _)))
            (C.compThreeZero (C.idThree (C.idTwo (C.idOne a))) η)) := by
  have hcast := inverse_whisker_castThree_aux C
    (C.oneIdLeft X) (C.oneIdLeft Y)
    (C.compThreeZero (C.idThree (C.idTwo (C.idOne a))) η) η
    (C.twoZeroIdLeft f) (C.twoZeroIdLeft g)
    (C.threeZeroIdLeft η)
    (lUnitInv_naturality_eq C f).symm (lUnitInv_naturality_eq C g).symm
  exact C.eqToHom_naturality_of_castThree hcast

/-- Right-unitor forward `naturality_naturality` over `C.Obj`. -/
private theorem rUnit_hom_naturality_naturality_aux {a b : C.Obj}
    {X Y : C.One a b} {f g : C.Two X Y} (η : C.Three f g) :
    C.compThreeTwo (C.compThreeOne (C.compThreeZero η (C.idThree (C.idTwo (C.idOne b))))
        (C.idThree (C.castTwo rfl (C.oneIdRight Y) (C.idTwo _))))
        (eqToHom (rUnit_naturality_eq C g))
      = C.compThreeTwo (eqToHom (rUnit_naturality_eq C f))
          (C.compThreeOne (C.idThree (C.castTwo rfl (C.oneIdRight X) (C.idTwo _))) η) := by
  have hcast := forward_whisker_castThree_aux C
    (C.oneIdRight X) (C.oneIdRight Y)
    (C.compThreeZero η (C.idThree (C.idTwo (C.idOne b)))) η
    (C.twoZeroIdRight f) (C.twoZeroIdRight g)
    (C.threeZeroIdRight η)
    (rUnit_naturality_eq C f) (rUnit_naturality_eq C g)
  exact C.eqToHom_naturality_of_castThree hcast

/-- Right-unitor inverse `naturality_naturality` over `C.Obj`. Here the forward
functor is the identity, so left whiskering is by `η` itself. -/
private theorem rUnit_inv_naturality_naturality_aux {a b : C.Obj}
    {X Y : C.One a b} {f g : C.Two X Y} (η : C.Three f g) :
    C.compThreeTwo
        (C.compThreeOne η
          (C.idThree (C.castTwo rfl (C.oneIdRight Y).symm (C.idTwo _))))
        (eqToHom (rUnitInv_naturality_eq C g).symm)
      = C.compThreeTwo (eqToHom (rUnitInv_naturality_eq C f).symm)
          (C.compThreeOne
            (C.idThree (C.castTwo rfl (C.oneIdRight X).symm (C.idTwo _)))
            (C.compThreeZero η (C.idThree (C.idTwo (C.idOne b))))) := by
  have hcast := inverse_whisker_castThree_aux C
    (C.oneIdRight X) (C.oneIdRight Y)
    (C.compThreeZero η (C.idThree (C.idTwo (C.idOne b)))) η
    (C.twoZeroIdRight f) (C.twoZeroIdRight g)
    (C.threeZeroIdRight η)
    (rUnitInv_naturality_eq C f).symm (rUnitInv_naturality_eq C g).symm
  exact C.eqToHom_naturality_of_castThree hcast

/-! ## Pure-`C` identity/compatibility equalities and associator id/comp coherences

The associator `naturality_id`
and `naturality_comp` coherences below are stated as pure 3-cell equations over
`C.Obj`; each wrapper field below closes with a bare `exact ... C X.1 X.2.1
X.2.2` (or `f`/`g` projections) at default transparency. -/

/-- Identity 3-cell as `eqToHom`, over `C.Obj`. Proved by `rfl` via
`eqToHom_refl` and the `homTwoCategory` identity definition. -/
private theorem idThree_eqToHom_rfl {a b : C.Obj} {f g : C.One a b}
    {α : C.Two f g} : C.idThree α = eqToHom (rfl : α = α) := by
  rfl

/-- Vertical composite of `eqToHom` 3-cells is `eqToHom`, with explicit
`C.compThreeTwo` pattern (rather than `≫` notation) so `simp` matches. -/
private theorem compThreeTwo_eqToHom_trans {a b : C.Obj} {f g : C.One a b}
    {α β γ : C.Two f g} (h1 : α = β) (h2 : β = γ) :
    C.compThreeTwo (eqToHom h1) (eqToHom h2) = eqToHom (h1.trans h2) := by
  exact eqToHom_trans h1 h2

/-- Associator forward `naturality_id` coherence, over `C.Obj`.

The wrapper `naturality_id` goal unfolds (at default transparency) to this
equation: `naturality (𝟙 X)` to `eqToHom (assoc_naturality_eq ... idTwo
...)`, `app` to `castTwo`-transported identities, `mapId` homs to their
definitional `compThreeZero`/`compThreeTwo` composites of transported
identities and `eqToHom (twoZeroId ...)`, whiskering to `compThreeOne` with
`idThree`, `≫` to `compThreeTwo`, and unitors to `eqToHom` of
`twoOneIdLeft/Right`. No fixed `oneAssoc`/`oneId` witness is destructed. -/
private theorem assoc_hom_id_aux {a b c d : C.Obj}
    (X1 : C.One a b) (X2 : C.One b c) (X3 : C.One c d) :
    C.compThreeTwo
      (eqToHom (assoc_naturality_eq C (C.idTwo X1) (C.idTwo X2) (C.idTwo X3)))
      (C.compThreeOne
        (C.idThree (C.castTwo rfl (C.oneAssoc X1 X2 X3) (C.idTwo _)))
        (C.compThreeTwo
          (C.compThreeZero (C.idThree (C.idTwo X1))
            (eqToHom (C.twoZeroId (f := X2) (h := X3))))
          (eqToHom (C.twoZeroId (f := X1) (h := C.compOne X2 X3)))))
    = C.compThreeTwo
        (C.compThreeOne
          (C.compThreeTwo
            (C.compThreeZero
              (C.compThreeZero (C.idThree (C.idTwo X1)) (C.idThree (C.idTwo X2)))
              (C.idThree (C.idTwo X3)))
            (C.compThreeTwo
              (C.compThreeZero (eqToHom (C.twoZeroId (f := X1) (h := X2)))
                (C.idThree (C.idTwo X3)))
              (eqToHom (C.twoZeroId (f := C.compOne X1 X2) (h := X3)))))
          (C.idThree (C.castTwo rfl (C.oneAssoc X1 X2 X3) (C.idTwo _))))
        (C.compThreeTwo
          (eqToHom (C.twoOneIdLeft _))
          (eqToHom (C.twoOneIdRight _).symm)) := by
  simp only [idThree_eqToHom_rfl, compThreeTwo_eqToHom_trans,
    compThreeOne_eqToHom, compThreeZero_eqToHom C]

/-- Associator forward `naturality_comp` coherence, over `C.Obj`.

The wrapper `naturality_comp` goal unfolds (at default transparency) to this
equation: `naturality (f ≫ g)` to `eqToHom (assoc_naturality_eq ... (f≫g)
...)`, `app`s to `castTwo`-transported identities, `mapComp` homs to their
definitional `compThreeZero`/`compThreeTwo` composites of `eqToHom
(interchangeTwo ...)` and transported identities (with the `compL` leading
`D.map₂ (𝟙)` triple), whiskering to `compThreeOne` with `idThree`, `≫` to
`compThreeTwo` (right-nested, matching diagrammatic `≫`), and associators to
`eqToHom` of `twoOneAssoc`. No fixed `oneAssoc`/`interchangeTwo`/`twoOneAssoc`
witness is destructed. -/
private theorem assoc_hom_comp_aux {a b c d : C.Obj}
    (X1 : C.One a b) (X2 : C.One b c) (X3 : C.One c d)
    (Y1 : C.One a b) (Y2 : C.One b c) (Y3 : C.One c d)
    (Z1 : C.One a b) (Z2 : C.One b c) (Z3 : C.One c d)
    (f1 : C.Two X1 Y1) (f2 : C.Two X2 Y2) (f3 : C.Two X3 Y3)
    (g1 : C.Two Y1 Z1) (g2 : C.Two Y2 Z2) (g3 : C.Two Y3 Z3) :
    C.compThreeTwo
      (eqToHom (assoc_naturality_eq C (C.compTwoOne f1 g1) (C.compTwoOne f2 g2)
        (C.compTwoOne f3 g3)))
      (C.compThreeOne
        (C.idThree (C.castTwo rfl (C.oneAssoc X1 X2 X3) (C.idTwo _)))
        (C.compThreeTwo
          (C.compThreeZero (C.idThree (C.compTwoOne f1 g1))
            (eqToHom ((C.interchangeTwo f2 f3 g2 g3).symm)))
          (eqToHom ((C.interchangeTwo f1 (C.compTwoZero f2 f3)
            g1 (C.compTwoZero g2 g3)).symm))))
    = C.compThreeTwo
        (C.compThreeOne
          (C.compThreeTwo
            (C.compThreeZero
              (C.compThreeZero (C.idThree (C.compTwoOne f1 g1))
                (C.idThree (C.compTwoOne f2 g2)))
              (C.idThree (C.compTwoOne f3 g3)))
            (C.compThreeTwo
              (C.compThreeZero
                (eqToHom ((C.interchangeTwo f1 f2 g1 g2).symm))
                (C.idThree (C.compTwoOne f3 g3)))
              (eqToHom ((C.interchangeTwo (C.compTwoZero f1 f2) f3
                (C.compTwoZero g1 g2) g3).symm))))
          (C.idThree (C.castTwo rfl (C.oneAssoc Z1 Z2 Z3) (C.idTwo _))))
        (C.compThreeTwo
          (eqToHom (C.twoOneAssoc (C.compTwoZero (C.compTwoZero f1 f2) f3)
            (C.compTwoZero (C.compTwoZero g1 g2) g3)
            (C.castTwo rfl (C.oneAssoc Z1 Z2 Z3) (C.idTwo _))))
          (C.compThreeTwo
            (C.compThreeOne
              (C.idThree (C.compTwoZero (C.compTwoZero f1 f2) f3))
              (eqToHom (assoc_naturality_eq C g1 g2 g3)))
            (C.compThreeTwo
              (eqToHom (C.twoOneAssoc (C.compTwoZero (C.compTwoZero f1 f2) f3)
                (C.castTwo rfl (C.oneAssoc Y1 Y2 Y3) (C.idTwo _))
                (C.compTwoZero g1 (C.compTwoZero g2 g3))).symm)
              (C.compThreeTwo
                (C.compThreeOne
                  (eqToHom (assoc_naturality_eq C f1 f2 f3))
                  (C.idThree (C.compTwoZero g1 (C.compTwoZero g2 g3))))
                (eqToHom (C.twoOneAssoc
                  (C.castTwo rfl (C.oneAssoc X1 X2 X3) (C.idTwo _))
                  (C.compTwoZero f1 (C.compTwoZero f2 f3))
                  (C.compTwoZero g1 (C.compTwoZero g2 g3)))))))) := by
  simp only [idThree_eqToHom_rfl, compThreeTwo_eqToHom_trans,
    compThreeOne_eqToHom, compThreeZero_eqToHom C]

/-- Associator inverse `naturality_id` coherence, over `C.Obj`.

Mirrors `assoc_hom_id_aux` with `F = compR`, `G = compL`, transported
identities along `(oneAssoc ...).symm`, and inverse naturality equalities.
The `compL` `mapId` composite (with leading `D.map₂ (𝟙)` triple) appears on
the left whiskering side; the `compR` composite on the right. No fixed
witness is destructed. -/
private theorem assoc_inv_id_aux {a b c d : C.Obj}
    (X1 : C.One a b) (X2 : C.One b c) (X3 : C.One c d) :
    C.compThreeTwo
      (eqToHom ((assocInv_naturality_eq C (C.idTwo X1) (C.idTwo X2)
        (C.idTwo X3)).symm))
      (C.compThreeOne
        (C.idThree (C.castTwo rfl (C.oneAssoc X1 X2 X3).symm (C.idTwo _)))
        (C.compThreeTwo
          (C.compThreeZero
            (C.compThreeZero (C.idThree (C.idTwo X1)) (C.idThree (C.idTwo X2)))
            (C.idThree (C.idTwo X3)))
          (C.compThreeTwo
            (C.compThreeZero (eqToHom (C.twoZeroId (f := X1) (h := X2)))
              (C.idThree (C.idTwo X3)))
            (eqToHom (C.twoZeroId (f := C.compOne X1 X2) (h := X3))))))
    = C.compThreeTwo
        (C.compThreeOne
          (C.compThreeTwo
            (C.compThreeZero (C.idThree (C.idTwo X1))
              (eqToHom (C.twoZeroId (f := X2) (h := X3))))
            (eqToHom (C.twoZeroId (f := X1) (h := C.compOne X2 X3))))
          (C.idThree (C.castTwo rfl (C.oneAssoc X1 X2 X3).symm (C.idTwo _))))
        (C.compThreeTwo
          (eqToHom (C.twoOneIdLeft _))
          (eqToHom (C.twoOneIdRight _).symm)) := by
  simp only [idThree_eqToHom_rfl, compThreeTwo_eqToHom_trans,
    compThreeOne_eqToHom, compThreeZero_eqToHom C]

/-- Associator inverse `naturality_comp` coherence, over `C.Obj`.

Mirrors `assoc_hom_comp_aux` with `F = compR`, `G = compL`, inverse
naturality equalities, symm transported identities, and swapped
`mapComp`/associator arguments. Right-nested diagrammatic `≫` chain. No
fixed witness is destructed. -/
private theorem assoc_inv_comp_aux {a b c d : C.Obj}
    (X1 : C.One a b) (X2 : C.One b c) (X3 : C.One c d)
    (Y1 : C.One a b) (Y2 : C.One b c) (Y3 : C.One c d)
    (Z1 : C.One a b) (Z2 : C.One b c) (Z3 : C.One c d)
    (f1 : C.Two X1 Y1) (f2 : C.Two X2 Y2) (f3 : C.Two X3 Y3)
    (g1 : C.Two Y1 Z1) (g2 : C.Two Y2 Z2) (g3 : C.Two Y3 Z3) :
    C.compThreeTwo
      (eqToHom ((assocInv_naturality_eq C (C.compTwoOne f1 g1)
        (C.compTwoOne f2 g2) (C.compTwoOne f3 g3)).symm))
      (C.compThreeOne
        (C.idThree (C.castTwo rfl (C.oneAssoc X1 X2 X3).symm (C.idTwo _)))
        (C.compThreeTwo
          (C.compThreeZero
            (C.compThreeZero (C.idThree (C.compTwoOne f1 g1))
              (C.idThree (C.compTwoOne f2 g2)))
            (C.idThree (C.compTwoOne f3 g3)))
          (C.compThreeTwo
            (C.compThreeZero
              (eqToHom ((C.interchangeTwo f1 f2 g1 g2).symm))
              (C.idThree (C.compTwoOne f3 g3)))
            (eqToHom ((C.interchangeTwo (C.compTwoZero f1 f2) f3
              (C.compTwoZero g1 g2) g3).symm)))))
    = C.compThreeTwo
        (C.compThreeOne
          (C.compThreeTwo
            (C.compThreeZero (C.idThree (C.compTwoOne f1 g1))
              (eqToHom ((C.interchangeTwo f2 f3 g2 g3).symm)))
            (eqToHom ((C.interchangeTwo f1 (C.compTwoZero f2 f3)
              g1 (C.compTwoZero g2 g3)).symm)))
          (C.idThree (C.castTwo rfl (C.oneAssoc Z1 Z2 Z3).symm (C.idTwo _))))
        (C.compThreeTwo
          (eqToHom (C.twoOneAssoc (C.compTwoZero f1 (C.compTwoZero f2 f3))
            (C.compTwoZero g1 (C.compTwoZero g2 g3))
            (C.castTwo rfl (C.oneAssoc Z1 Z2 Z3).symm (C.idTwo _))))
          (C.compThreeTwo
            (C.compThreeOne
              (C.idThree (C.compTwoZero f1 (C.compTwoZero f2 f3)))
              (eqToHom ((assocInv_naturality_eq C g1 g2 g3).symm)))
            (C.compThreeTwo
              (eqToHom (C.twoOneAssoc (C.compTwoZero f1 (C.compTwoZero f2 f3))
                (C.castTwo rfl (C.oneAssoc Y1 Y2 Y3).symm (C.idTwo _))
                (C.compTwoZero (C.compTwoZero g1 g2) g3)).symm)
              (C.compThreeTwo
                (C.compThreeOne
                  (eqToHom ((assocInv_naturality_eq C f1 f2 f3).symm))
                  (C.idThree (C.compTwoZero (C.compTwoZero g1 g2) g3)))
                (eqToHom (C.twoOneAssoc
                  (C.castTwo rfl (C.oneAssoc X1 X2 X3).symm (C.idTwo _))
                  (C.compTwoZero (C.compTwoZero f1 f2) f3)
                  (C.compTwoZero (C.compTwoZero g1 g2) g3))))))) := by
  simp only [idThree_eqToHom_rfl, compThreeTwo_eqToHom_trans,
    compThreeOne_eqToHom, compThreeZero_eqToHom C]

/-- Left-unitor forward `naturality_id` coherence, over `C.Obj`.

Mirrors `assoc_hom_id_aux`: pure `C.*`/`eqToHom` with `C.Obj`, right-nested
`compThreeTwo` chain; `unitL.mapId` unfolds to `compThreeTwo
(compThreeZero (idThree _) (idThree _)) (eqToHom (twoZeroId ...))`,
`id.mapId` to `idThree`, unitors to `eqToHom` of `twoOneIdLeft/Right`.
No fixed `oneIdLeft` witness is destructed. -/
private theorem lUnit_hom_id_aux {a b : C.Obj} (X : C.One a b) :
    C.compThreeTwo (eqToHom (lUnit_naturality_eq C (C.idTwo X)))
      (C.compThreeOne (C.idThree (C.castTwo rfl (C.oneIdLeft X) (C.idTwo _)))
        (C.idThree (C.idTwo X))) =
    C.compThreeTwo
      (C.compThreeOne
        (C.compThreeTwo
          (C.compThreeZero (C.idThree (C.idTwo (C.idOne a)))
            (C.idThree (C.idTwo X)))
          (eqToHom (C.twoZeroId (f := C.idOne a) (h := X))))
        (C.idThree (C.castTwo rfl (C.oneIdLeft X) (C.idTwo _))))
      (C.compThreeTwo (eqToHom (C.twoOneIdLeft _))
        (eqToHom (C.twoOneIdRight _).symm)) := by
  simp only [idThree_eqToHom_rfl, compThreeTwo_eqToHom_trans,
    compThreeOne_eqToHom, compThreeZero_eqToHom C]

/-- Left-unitor forward `naturality_comp` coherence, over `C.Obj`.

Mirrors `assoc_hom_comp_aux`: pure `C.*`/`eqToHom`, right-nested
diagrammatic `≫` chain; `unitL.mapComp` unfolds to `compThreeTwo
(compThreeZero (eqToHom (twoOneIdRight ...).symm) _) (eqToHom
(interchangeTwo ...).symm)`, `id.mapComp` to `idThree`, associators in
`(a ⟶ b)` to `eqToHom (twoOneAssoc ...)`. No fixed `oneIdLeft`/
`interchangeTwo`/`twoOneAssoc` witness is destructed. -/
private theorem lUnit_hom_comp_aux {a b : C.Obj} (X Y Z : C.One a b)
    (f : C.Two X Y) (g : C.Two Y Z) :
    C.compThreeTwo
      (eqToHom (lUnit_naturality_eq C (C.compTwoOne f g)))
      (C.compThreeOne
        (C.idThree (C.castTwo rfl (C.oneIdLeft X) (C.idTwo _)))
        (C.idThree (C.compTwoOne f g)))
    = C.compThreeTwo
        (C.compThreeOne
          (C.compThreeTwo
            (C.compThreeZero
              (eqToHom ((C.twoOneIdRight (C.idTwo (C.idOne a))).symm))
              (C.idThree (C.compTwoOne f g)))
            (eqToHom ((C.interchangeTwo (C.idTwo (C.idOne a)) f
              (C.idTwo (C.idOne a)) g).symm)))
          (C.idThree (C.castTwo rfl (C.oneIdLeft Z) (C.idTwo _))))
        (C.compThreeTwo
          (eqToHom (C.twoOneAssoc
            (C.compTwoZero (C.idTwo (C.idOne a)) f)
            (C.compTwoZero (C.idTwo (C.idOne a)) g)
            (C.castTwo rfl (C.oneIdLeft Z) (C.idTwo _))))
          (C.compThreeTwo
            (C.compThreeOne
              (C.idThree (C.compTwoZero (C.idTwo (C.idOne a)) f))
              (eqToHom (lUnit_naturality_eq C g)))
            (C.compThreeTwo
              (eqToHom (C.twoOneAssoc
                (C.compTwoZero (C.idTwo (C.idOne a)) f)
                (C.castTwo rfl (C.oneIdLeft Y) (C.idTwo _)) g).symm)
              (C.compThreeTwo
                (C.compThreeOne (eqToHom (lUnit_naturality_eq C f))
                  (C.idThree g))
                (eqToHom (C.twoOneAssoc
                  (C.castTwo rfl (C.oneIdLeft X) (C.idTwo _)) f g)))))) := by
  simp only [idThree_eqToHom_rfl, compThreeTwo_eqToHom_trans,
    compThreeOne_eqToHom, compThreeZero_eqToHom C]

/-- Left-unitor inverse `naturality_id` coherence, over `C.Obj`.

Mirrors `lUnit_hom_id_aux` with `F = id`, `G = unitL`: left side carries the
complex `G.mapId` (`compThreeTwo (compThreeZero _ _) (eqToHom ...)`), right
side the simple `F.mapId` (`idThree`). -/
private theorem lUnit_inv_id_aux {a b : C.Obj} (X : C.One a b) :
    C.compThreeTwo (eqToHom ((lUnitInv_naturality_eq C (C.idTwo X)).symm))
      (C.compThreeOne (C.idThree (C.castTwo rfl (C.oneIdLeft X).symm (C.idTwo _)))
        (C.compThreeTwo
          (C.compThreeZero (C.idThree (C.idTwo (C.idOne a)))
            (C.idThree (C.idTwo X)))
          (eqToHom (C.twoZeroId (f := C.idOne a) (h := X))))) =
    C.compThreeTwo
      (C.compThreeOne (C.idThree (C.idTwo X))
        (C.idThree (C.castTwo rfl (C.oneIdLeft X).symm (C.idTwo _))))
      (C.compThreeTwo (eqToHom (C.twoOneIdLeft _))
        (eqToHom (C.twoOneIdRight _).symm)) := by
  simp only [idThree_eqToHom_rfl, compThreeTwo_eqToHom_trans,
    compThreeOne_eqToHom, compThreeZero_eqToHom C]

/-- Left-unitor inverse `naturality_comp` coherence, over `C.Obj`.

Mirrors `lUnit_hom_comp_aux` with `F = id` (simple `idThree`/`twoOneAssoc`)
and `G = unitL` (complex `mapComp` with `twoOneIdRight`/`interchangeTwo`). -/
private theorem lUnit_inv_comp_aux {a b : C.Obj} (X Y Z : C.One a b)
    (f : C.Two X Y) (g : C.Two Y Z) :
    C.compThreeTwo
      (eqToHom ((lUnitInv_naturality_eq C (C.compTwoOne f g)).symm))
      (C.compThreeOne
        (C.idThree (C.castTwo rfl (C.oneIdLeft X).symm (C.idTwo _)))
        (C.compThreeTwo
          (C.compThreeZero
            (eqToHom ((C.twoOneIdRight (C.idTwo (C.idOne a))).symm))
            (C.idThree (C.compTwoOne f g)))
          (eqToHom ((C.interchangeTwo (C.idTwo (C.idOne a)) f
            (C.idTwo (C.idOne a)) g).symm))))
    = C.compThreeTwo
        (C.compThreeOne (C.idThree (C.compTwoOne f g))
          (C.idThree (C.castTwo rfl (C.oneIdLeft Z).symm (C.idTwo _))))
        (C.compThreeTwo
          (eqToHom (C.twoOneAssoc _ _ _))
          (C.compThreeTwo
            (C.compThreeOne (C.idThree f)
              (eqToHom ((lUnitInv_naturality_eq C g).symm)))
            (C.compThreeTwo
              (eqToHom (C.twoOneAssoc _ _ _).symm)
              (C.compThreeTwo
                (C.compThreeOne (eqToHom ((lUnitInv_naturality_eq C f).symm))
                  (C.idThree (C.compTwoZero (C.idTwo (C.idOne a)) g)))
                (eqToHom (C.twoOneAssoc _ _ _)))))) := by
  simp only [idThree_eqToHom_rfl, compThreeTwo_eqToHom_trans,
    compThreeOne_eqToHom, compThreeZero_eqToHom C]

/-- Right-unitor forward `naturality_id` coherence, over `C.Obj`.

Mirrors `lUnit_hom_id_aux` with `oneIdRight`, `twoZeroId (f := X)
(h := idOne _)`, and `compThreeZero` with identity on the right. -/
private theorem rUnit_hom_id_aux {a b : C.Obj} (X : C.One a b) :
    C.compThreeTwo (eqToHom (rUnit_naturality_eq C (C.idTwo X)))
      (C.compThreeOne (C.idThree (C.castTwo rfl (C.oneIdRight X) (C.idTwo _)))
        (C.idThree (C.idTwo X))) =
    C.compThreeTwo
      (C.compThreeOne
        (C.compThreeTwo
          (C.compThreeZero (C.idThree (C.idTwo X))
            (C.idThree (C.idTwo (C.idOne b))))
          (eqToHom (C.twoZeroId (f := X) (h := C.idOne b))))
        (C.idThree (C.castTwo rfl (C.oneIdRight X) (C.idTwo _))))
      (C.compThreeTwo (eqToHom (C.twoOneIdLeft _))
        (eqToHom (C.twoOneIdRight _).symm)) := by
  simp only [idThree_eqToHom_rfl, compThreeTwo_eqToHom_trans,
    compThreeOne_eqToHom, compThreeZero_eqToHom C]

/-- Right-unitor forward `naturality_comp` coherence, over `C.Obj`.

Mirrors `lUnit_hom_comp_aux` with identity on the right: `unitR.mapComp`
unfolds to `compThreeTwo (compThreeZero _ (eqToHom (twoOneIdLeft ...).symm))
(eqToHom (interchangeTwo ...).symm)`. -/
private theorem rUnit_hom_comp_aux {a b : C.Obj} (X Y Z : C.One a b)
    (f : C.Two X Y) (g : C.Two Y Z) :
    C.compThreeTwo
      (eqToHom (rUnit_naturality_eq C (C.compTwoOne f g)))
      (C.compThreeOne
        (C.idThree (C.castTwo rfl (C.oneIdRight X) (C.idTwo _)))
        (C.idThree (C.compTwoOne f g)))
    = C.compThreeTwo
        (C.compThreeOne
          (C.compThreeTwo
            (C.compThreeZero (C.idThree (C.compTwoOne f g))
              (eqToHom ((C.twoOneIdLeft (C.idTwo (C.idOne b))).symm)))
            (eqToHom ((C.interchangeTwo f (C.idTwo (C.idOne b))
              g (C.idTwo (C.idOne b))).symm)))
          (C.idThree (C.castTwo rfl (C.oneIdRight Z) (C.idTwo _))))
        (C.compThreeTwo
          (eqToHom (C.twoOneAssoc (C.compTwoZero f (C.idTwo (C.idOne b)))
            (C.compTwoZero g (C.idTwo (C.idOne b)))
            (C.castTwo rfl (C.oneIdRight Z) (C.idTwo _))))
          (C.compThreeTwo
            (C.compThreeOne
              (C.idThree (C.compTwoZero f (C.idTwo (C.idOne b))))
              (eqToHom (rUnit_naturality_eq C g)))
            (C.compThreeTwo
              (eqToHom (C.twoOneAssoc (C.compTwoZero f (C.idTwo (C.idOne b)))
                (C.castTwo rfl (C.oneIdRight Y) (C.idTwo _)) g).symm)
              (C.compThreeTwo
                (C.compThreeOne (eqToHom (rUnit_naturality_eq C f))
                  (C.idThree g))
                (eqToHom (C.twoOneAssoc
                  (C.castTwo rfl (C.oneIdRight X) (C.idTwo _)) f g)))))) := by
  simp only [idThree_eqToHom_rfl, compThreeTwo_eqToHom_trans,
    compThreeOne_eqToHom, compThreeZero_eqToHom C]

/-- Right-unitor inverse `naturality_id` coherence, over `C.Obj`. -/
private theorem rUnit_inv_id_aux {a b : C.Obj} (X : C.One a b) :
    C.compThreeTwo (eqToHom ((rUnitInv_naturality_eq C (C.idTwo X)).symm))
      (C.compThreeOne (C.idThree (C.castTwo rfl (C.oneIdRight X).symm (C.idTwo _)))
        (C.compThreeTwo
          (C.compThreeZero (C.idThree (C.idTwo X))
            (C.idThree (C.idTwo (C.idOne b))))
          (eqToHom (C.twoZeroId (f := X) (h := C.idOne b))))) =
    C.compThreeTwo
      (C.compThreeOne (C.idThree (C.idTwo X))
        (C.idThree (C.castTwo rfl (C.oneIdRight X).symm (C.idTwo _))))
      (C.compThreeTwo (eqToHom (C.twoOneIdLeft _))
        (eqToHom (C.twoOneIdRight _).symm)) := by
  simp only [idThree_eqToHom_rfl, compThreeTwo_eqToHom_trans,
    compThreeOne_eqToHom, compThreeZero_eqToHom C]

/-- Right-unitor inverse `naturality_comp` coherence, over `C.Obj`. -/
private theorem rUnit_inv_comp_aux {a b : C.Obj} (X Y Z : C.One a b)
    (f : C.Two X Y) (g : C.Two Y Z) :
    C.compThreeTwo
      (eqToHom ((rUnitInv_naturality_eq C (C.compTwoOne f g)).symm))
      (C.compThreeOne
        (C.idThree (C.castTwo rfl (C.oneIdRight X).symm (C.idTwo _)))
        (C.compThreeTwo
          (C.compThreeZero (C.idThree (C.compTwoOne f g))
            (eqToHom ((C.twoOneIdLeft (C.idTwo (C.idOne b))).symm)))
          (eqToHom ((C.interchangeTwo f (C.idTwo (C.idOne b))
            g (C.idTwo (C.idOne b))).symm))))
    = C.compThreeTwo
        (C.compThreeOne (C.idThree (C.compTwoOne f g))
          (C.idThree (C.castTwo rfl (C.oneIdRight Z).symm (C.idTwo _))))
        (C.compThreeTwo
          (eqToHom (C.twoOneAssoc _ _ _))
          (C.compThreeTwo
            (C.compThreeOne (C.idThree f)
              (eqToHom ((rUnitInv_naturality_eq C g).symm)))
            (C.compThreeTwo
              (eqToHom (C.twoOneAssoc _ _ _).symm)
              (C.compThreeTwo
                (C.compThreeOne (eqToHom ((rUnitInv_naturality_eq C f).symm))
                  (C.idThree (C.compTwoZero g (C.idTwo (C.idOne b)))))
                (eqToHom (C.twoOneAssoc _ _ _)))))) := by
  simp only [idThree_eqToHom_rfl, compThreeTwo_eqToHom_trans,
    compThreeOne_eqToHom, compThreeZero_eqToHom C]

/-- Associator unit (`𝟙 compL ≅ assocHom ≫ assocInv`) naturality, over `C.Obj`.

Pure `C.*`/`eqToHom`, right-nested `compThreeTwo` chain; `compL.map` unfolds
to `compTwoZero (compTwoZero _ _) _`, `id` naturality to `eqToHom
(twoOneIdRight/Left)`, `vcomp` naturality to the 5-part `twoOneAssoc`/
`assoc_naturality_eq`/`assocInv_naturality_eq` chain, `app` to `eqToHom
((castTwo_id_comp_left ...).symm)`. No fixed `oneAssoc` witness is
destructed. -/
private theorem assoc_equiv_unit_aux {a b c d : C.Obj}
    (X1 : C.One a b) (X2 : C.One b c) (X3 : C.One c d)
    (Y1 : C.One a b) (Y2 : C.One b c) (Y3 : C.One c d)
    (f1 : C.Two X1 Y1) (f2 : C.Two X2 Y2) (f3 : C.Two X3 Y3) :
    C.compThreeTwo
      (C.compThreeOne
        (C.idThree (C.compTwoZero (C.compTwoZero f1 f2) f3))
        (eqToHom ((castTwo_id_comp_left C (C.oneAssoc Y1 Y2 Y3)).symm)))
      (C.compThreeTwo
        (eqToHom ((C.twoOneAssoc _ _ _).symm))
        (C.compThreeTwo
          (C.compThreeOne (eqToHom (assoc_naturality_eq C f1 f2 f3))
            (C.idThree (C.castTwo rfl (C.oneAssoc Y1 Y2 Y3).symm (C.idTwo _))))
          (C.compThreeTwo (eqToHom (C.twoOneAssoc _ _ _))
            (C.compThreeTwo
              (C.compThreeOne
                (C.idThree (C.castTwo rfl (C.oneAssoc X1 X2 X3) (C.idTwo _)))
                (eqToHom ((assocInv_naturality_eq C f1 f2 f3).symm)))
              (eqToHom ((C.twoOneAssoc _ _ _).symm))))))
    = C.compThreeTwo
        (C.compThreeTwo (eqToHom (C.twoOneIdRight _))
          (eqToHom (C.twoOneIdLeft _).symm))
        (C.compThreeOne
          (eqToHom ((castTwo_id_comp_left C (C.oneAssoc X1 X2 X3)).symm))
          (C.idThree (C.compTwoZero (C.compTwoZero f1 f2) f3))) := by
  simp only [idThree_eqToHom_rfl, compThreeTwo_eqToHom_trans,
    compThreeOne_eqToHom]

/-- Associator counit (`assocInv ≫ assocHom ≅ 𝟙 compR`) naturality, over `C.Obj`.

Mirrors `assoc_equiv_unit_aux` with `F = G = compR`, `η = vcomp
(assocInv, assocHom)` (5-part), `θ = id` (2-part), `app = eqToHom
(castTwo_id_comp_right ...)`. -/
private theorem assoc_equiv_counit_aux {a b c d : C.Obj}
    (X1 : C.One a b) (X2 : C.One b c) (X3 : C.One c d)
    (Y1 : C.One a b) (Y2 : C.One b c) (Y3 : C.One c d)
    (f1 : C.Two X1 Y1) (f2 : C.Two X2 Y2) (f3 : C.Two X3 Y3) :
    C.compThreeTwo
      (C.compThreeOne
        (C.idThree (C.compTwoZero f1 (C.compTwoZero f2 f3)))
        (eqToHom (castTwo_id_comp_right C (C.oneAssoc Y1 Y2 Y3))))
      (C.compThreeTwo (eqToHom (C.twoOneIdRight _))
        (eqToHom (C.twoOneIdLeft _).symm))
    = C.compThreeTwo
        (C.compThreeTwo
          (eqToHom ((C.twoOneAssoc _ _ _).symm))
          (C.compThreeTwo
            (C.compThreeOne
              (eqToHom ((assocInv_naturality_eq C f1 f2 f3).symm))
              (C.idThree (C.castTwo rfl (C.oneAssoc Y1 Y2 Y3) (C.idTwo _))))
            (C.compThreeTwo (eqToHom (C.twoOneAssoc _ _ _))
              (C.compThreeTwo
                (C.compThreeOne
                  (C.idThree (C.castTwo rfl (C.oneAssoc X1 X2 X3).symm (C.idTwo _)))
                  (eqToHom (assoc_naturality_eq C f1 f2 f3)))
                (eqToHom ((C.twoOneAssoc _ _ _).symm))))))
        (C.compThreeOne
          (eqToHom (castTwo_id_comp_right C (C.oneAssoc X1 X2 X3)))
          (C.idThree (C.compTwoZero f1 (C.compTwoZero f2 f3)))) := by
  simp only [idThree_eqToHom_rfl, compThreeTwo_eqToHom_trans,
    compThreeOne_eqToHom]

/-- Left-unit unit (`𝟙 unitL ≅ lUnitHom ≫ lUnitInv`) naturality, over `C.Obj`.

`F = G = unitL`, `η = id` (2-part `twoOneId`), `θ = vcomp` (5-part with
`lUnit_naturality_eq`/`lUnitInv_naturality_eq`), `app = eqToHom
((castTwo_id_comp_left ...).symm)`. -/
private theorem left_equiv_unit_aux {a b : C.Obj} (X Y : C.One a b)
    (f : C.Two X Y) :
    C.compThreeTwo
      (C.compThreeOne (C.idThree (C.compTwoZero (C.idTwo (C.idOne a)) f))
        (eqToHom ((castTwo_id_comp_left C (C.oneIdLeft Y)).symm)))
      (C.compThreeTwo
        (eqToHom ((C.twoOneAssoc _ _ _).symm))
        (C.compThreeTwo
          (C.compThreeOne (eqToHom (lUnit_naturality_eq C f))
            (C.idThree (C.castTwo rfl (C.oneIdLeft Y).symm (C.idTwo _))))
          (C.compThreeTwo (eqToHom (C.twoOneAssoc _ _ _))
            (C.compThreeTwo
              (C.compThreeOne
                (C.idThree (C.castTwo rfl (C.oneIdLeft X) (C.idTwo _)))
                (eqToHom ((lUnitInv_naturality_eq C f).symm)))
              (eqToHom ((C.twoOneAssoc _ _ _).symm))))))
    = C.compThreeTwo
        (C.compThreeTwo (eqToHom (C.twoOneIdRight _))
          (eqToHom (C.twoOneIdLeft _).symm))
        (C.compThreeOne
          (eqToHom ((castTwo_id_comp_left C (C.oneIdLeft X)).symm))
          (C.idThree (C.compTwoZero (C.idTwo (C.idOne a)) f))) := by
  simp only [idThree_eqToHom_rfl, compThreeTwo_eqToHom_trans,
    compThreeOne_eqToHom]

/-- Left-unit counit (`lUnitInv ≫ lUnitHom ≅ 𝟙 id`) naturality, over `C.Obj`.

`F = G = id`, `η = vcomp (lUnitInv, lUnitHom)` (5-part), `θ = id` (2-part). -/
private theorem left_equiv_counit_aux {a b : C.Obj} (X Y : C.One a b)
    (f : C.Two X Y) :
    C.compThreeTwo
      (C.compThreeOne (C.idThree f)
        (eqToHom (castTwo_id_comp_right C (C.oneIdLeft Y))))
      (C.compThreeTwo (eqToHom (C.twoOneIdRight _))
        (eqToHom (C.twoOneIdLeft _).symm))
    = C.compThreeTwo
        (C.compThreeTwo
          (eqToHom ((C.twoOneAssoc _ _ _).symm))
          (C.compThreeTwo
            (C.compThreeOne (eqToHom ((lUnitInv_naturality_eq C f).symm))
              (C.idThree (C.castTwo rfl (C.oneIdLeft Y) (C.idTwo _))))
            (C.compThreeTwo (eqToHom (C.twoOneAssoc _ _ _))
              (C.compThreeTwo
                (C.compThreeOne
                  (C.idThree (C.castTwo rfl (C.oneIdLeft X).symm (C.idTwo _)))
                  (eqToHom (lUnit_naturality_eq C f)))
                (eqToHom ((C.twoOneAssoc _ _ _).symm))))))
        (C.compThreeOne
          (eqToHom (castTwo_id_comp_right C (C.oneIdLeft X)))
          (C.idThree f)) := by
  simp only [idThree_eqToHom_rfl, compThreeTwo_eqToHom_trans,
    compThreeOne_eqToHom]

/-- Right-unit unit (`𝟙 unitR ≅ rUnitHom ≫ rUnitInv`) naturality, over `C.Obj`. -/
private theorem right_equiv_unit_aux {a b : C.Obj} (X Y : C.One a b)
    (f : C.Two X Y) :
    C.compThreeTwo
      (C.compThreeOne (C.idThree (C.compTwoZero f (C.idTwo (C.idOne b))))
        (eqToHom ((castTwo_id_comp_left C (C.oneIdRight Y)).symm)))
      (C.compThreeTwo
        (eqToHom ((C.twoOneAssoc _ _ _).symm))
        (C.compThreeTwo
          (C.compThreeOne (eqToHom (rUnit_naturality_eq C f))
            (C.idThree (C.castTwo rfl (C.oneIdRight Y).symm (C.idTwo _))))
          (C.compThreeTwo (eqToHom (C.twoOneAssoc _ _ _))
            (C.compThreeTwo
              (C.compThreeOne
                (C.idThree (C.castTwo rfl (C.oneIdRight X) (C.idTwo _)))
                (eqToHom ((rUnitInv_naturality_eq C f).symm)))
              (eqToHom ((C.twoOneAssoc _ _ _).symm))))))
    = C.compThreeTwo
        (C.compThreeTwo (eqToHom (C.twoOneIdRight _))
          (eqToHom (C.twoOneIdLeft _).symm))
        (C.compThreeOne
          (eqToHom ((castTwo_id_comp_left C (C.oneIdRight X)).symm))
          (C.idThree (C.compTwoZero f (C.idTwo (C.idOne b))))) := by
  simp only [idThree_eqToHom_rfl, compThreeTwo_eqToHom_trans,
    compThreeOne_eqToHom]

/-- Right-unit counit (`rUnitInv ≫ rUnitHom ≅ 𝟙 id`) naturality, over `C.Obj`.

`F = G = id`, `η = vcomp (rUnitInv, rUnitHom)` (5-part), `θ = id` (2-part). -/
private theorem right_equiv_counit_aux {a b : C.Obj} (X Y : C.One a b)
    (f : C.Two X Y) :
    C.compThreeTwo
      (C.compThreeOne (C.idThree f)
        (eqToHom (castTwo_id_comp_right C (C.oneIdRight Y))))
      (C.compThreeTwo (eqToHom (C.twoOneIdRight _))
        (eqToHom (C.twoOneIdLeft _).symm))
    = C.compThreeTwo
        (C.compThreeTwo
          (eqToHom ((C.twoOneAssoc _ _ _).symm))
          (C.compThreeTwo
            (C.compThreeOne (eqToHom ((rUnitInv_naturality_eq C f).symm))
              (C.idThree (C.castTwo rfl (C.oneIdRight Y) (C.idTwo _))))
            (C.compThreeTwo (eqToHom (C.twoOneAssoc _ _ _))
              (C.compThreeTwo
                (C.compThreeOne
                  (C.idThree (C.castTwo rfl (C.oneIdRight X).symm (C.idTwo _)))
                  (eqToHom (rUnit_naturality_eq C f)))
                (eqToHom ((C.twoOneAssoc _ _ _).symm))))))
        (C.compThreeOne
          (eqToHom (castTwo_id_comp_right C (C.oneIdRight X)))
          (C.idThree f)) := by
  simp only [idThree_eqToHom_rfl, compThreeTwo_eqToHom_trans,
    compThreeOne_eqToHom]

/-! ## Top-level `StrongTrans` values and equivalences

The six `StrongTrans` values and three equivalences below are the explicit
construction components of the public `TricategoryData` instance; they keep
typeclass-facing binders on `AsTricategory C` and are necessarily exported with
that instance, and remain useful for inspecting its coherence. Raw `C.Obj`
appears only in the proof auxiliaries above.
They follow the narrow wrapper pattern with `backward` options only around
these declarations. -/

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Associator forward strong transformation. -/
public def assocHom {a b c d : AsTricategory C} :
    compL a b c d ⟶ compR a b c d :=
  { app := fun X => C.castTwo rfl (C.oneAssoc X.1 X.2.1 X.2.2) (C.idTwo _)
    naturality := fun {X Y} f => eqToIso (assoc_naturality_eq C f.1 f.2.1 f.2.2)
    naturality_naturality := fun {X Y} {f g} η => by
      exact assoc_hom_naturality_naturality_aux C η.1 η.2.1 η.2.2
    naturality_id := fun X => by
      exact assoc_hom_id_aux C X.1 X.2.1 X.2.2
    naturality_comp := fun {X Y Z} f g => by
      exact assoc_hom_comp_aux C X.1 X.2.1 X.2.2 Y.1 Y.2.1 Y.2.2 Z.1 Z.2.1 Z.2.2
        f.1 f.2.1 f.2.2 g.1 g.2.1 g.2.2 }

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Associator inverse strong transformation. -/
public def assocInv {a b c d : AsTricategory C} :
    compR a b c d ⟶ compL a b c d :=
  { app := fun X => C.castTwo rfl (C.oneAssoc X.1 X.2.1 X.2.2).symm (C.idTwo _)
    naturality := fun {X Y} f => eqToIso ((assocInv_naturality_eq C f.1 f.2.1 f.2.2).symm)
    naturality_naturality := fun {X Y} {f g} η => by
      exact assoc_inv_naturality_naturality_aux C η.1 η.2.1 η.2.2
    naturality_id := fun X => by
      exact assoc_inv_id_aux C X.1 X.2.1 X.2.2
    naturality_comp := fun {X Y Z} f g => by
      exact assoc_inv_comp_aux C X.1 X.2.1 X.2.2 Y.1 Y.2.1 Y.2.2 Z.1 Z.2.1 Z.2.2
        f.1 f.2.1 f.2.2 g.1 g.2.1 g.2.2 }

/-- Associator adjoint equivalence from the two directions above. -/
public def assocEquiv {a b c d : AsTricategory C} :
    Bicategory.Equivalence (compL a b c d) (compR a b c d) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (show 𝟙 (compL a b c d) ≅ assocHom (C := C) ≫ assocInv (C := C) from
      Pseudofunctor.StrongTrans.isoMk
        (fun X => eqToIso ((castTwo_id_comp_left C (C.oneAssoc X.1 X.2.1 X.2.2)).symm))
        (fun {X Y} f => by
          exact assoc_equiv_unit_aux C X.1 X.2.1 X.2.2 Y.1 Y.2.1 Y.2.2
            f.1 f.2.1 f.2.2))
    (show assocInv (C := C) ≫ assocHom (C := C) ≅ 𝟙 (compR a b c d) from
      Pseudofunctor.StrongTrans.isoMk
        (fun X => eqToIso (castTwo_id_comp_right C (C.oneAssoc X.1 X.2.1 X.2.2)))
        (fun {X Y} f => by
          exact assoc_equiv_counit_aux C X.1 X.2.1 X.2.2 Y.1 Y.2.1 Y.2.2
            f.1 f.2.1 f.2.2))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Left-unitor forward strong transformation. -/
public def lUnitHom {a b : AsTricategory C} :
    unitL a b ⟶ Pseudofunctor.id (a ⟶ b) :=
  { app := fun f => C.castTwo rfl (C.oneIdLeft f) (C.idTwo _)
    naturality := fun {f g} α => eqToIso (lUnit_naturality_eq C α)
    naturality_naturality := fun {f g} {α β} Γ => by
      exact lUnit_hom_naturality_naturality_aux C Γ
    naturality_id := fun f => by
      exact lUnit_hom_id_aux C f
    naturality_comp := fun {f g h} α β => by
      exact lUnit_hom_comp_aux C f g h α β }

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Left-unitor inverse strong transformation. -/
public def lUnitInv {a b : AsTricategory C} :
    Pseudofunctor.id (a ⟶ b) ⟶ unitL a b :=
  { app := fun f => C.castTwo rfl (C.oneIdLeft f).symm (C.idTwo _)
    naturality := fun {f g} α => eqToIso ((lUnitInv_naturality_eq C α).symm)
    naturality_naturality := fun {f g} {α β} Γ => by
      exact lUnit_inv_naturality_naturality_aux C Γ
    naturality_id := fun f => by
      exact lUnit_inv_id_aux C f
    naturality_comp := fun {f g h} α β => by
      exact lUnit_inv_comp_aux C f g h α β }

/-- Left-unitor adjoint equivalence. -/
public def leftUnitorEquiv {a b : AsTricategory C} :
    Bicategory.Equivalence (unitL a b) (Pseudofunctor.id (a ⟶ b)) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (show 𝟙 (unitL a b) ≅ lUnitHom (C := C) ≫ lUnitInv (C := C) from
      Pseudofunctor.StrongTrans.isoMk
        (fun f => eqToIso ((castTwo_id_comp_left C (C.oneIdLeft f)).symm))
        (fun {f g} α => by
          exact left_equiv_unit_aux C f g α))
    (show lUnitInv (C := C) ≫ lUnitHom (C := C) ≅ 𝟙 (Pseudofunctor.id (a ⟶ b)) from
      Pseudofunctor.StrongTrans.isoMk
        (fun f => eqToIso (castTwo_id_comp_right C (C.oneIdLeft f)))
        (fun {f g} α => by
          exact left_equiv_counit_aux C f g α))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Right-unitor forward strong transformation. -/
public def rUnitHom {a b : AsTricategory C} :
    unitR a b ⟶ Pseudofunctor.id (a ⟶ b) :=
  { app := fun f => C.castTwo rfl (C.oneIdRight f) (C.idTwo _)
    naturality := fun {f g} α => eqToIso (rUnit_naturality_eq C α)
    naturality_naturality := fun {f g} {α β} Γ => by
      exact rUnit_hom_naturality_naturality_aux C Γ
    naturality_id := fun f => by
      exact rUnit_hom_id_aux C f
    naturality_comp := fun {f g h} α β => by
      exact rUnit_hom_comp_aux C f g h α β }

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Right-unitor inverse strong transformation. -/
public def rUnitInv {a b : AsTricategory C} :
    Pseudofunctor.id (a ⟶ b) ⟶ unitR a b :=
  { app := fun f => C.castTwo rfl (C.oneIdRight f).symm (C.idTwo _)
    naturality := fun {f g} α => eqToIso ((rUnitInv_naturality_eq C α).symm)
    naturality_naturality := fun {f g} {α β} Γ => by
      exact rUnit_inv_naturality_naturality_aux C Γ
    naturality_id := fun f => by
      exact rUnit_inv_id_aux C f
    naturality_comp := fun {f g h} α β => by
      exact rUnit_inv_comp_aux C f g h α β }

/-- Right-unitor adjoint equivalence. -/
public def rightUnitorEquiv {a b : AsTricategory C} :
    Bicategory.Equivalence (unitR a b) (Pseudofunctor.id (a ⟶ b)) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (show 𝟙 (unitR a b) ≅ rUnitHom (C := C) ≫ rUnitInv (C := C) from
      Pseudofunctor.StrongTrans.isoMk
        (fun f => eqToIso ((castTwo_id_comp_left C (C.oneIdRight f)).symm))
        (fun {f g} α => by
          exact right_equiv_unit_aux C f g α))
    (show rUnitInv (C := C) ≫ rUnitHom (C := C) ≅ 𝟙 (Pseudofunctor.id (a ⟶ b)) from
      Pseudofunctor.StrongTrans.isoMk
        (fun f => eqToIso (castTwo_id_comp_right C (C.oneIdRight f)))
        (fun {f g} α => by
          exact right_equiv_counit_aux C f g α))

/-- `TricategoryData` on the weak wrapper with equality-induced associator
and unitors. Each coherence applies its `C.Obj` auxiliary with `exact`;
equivalences are the finished public `assocEquiv`, `leftUnitorEquiv`, and
`rightUnitorEquiv`. -/
public instance dataTricategoryData : TricategoryData (AsTricategory C) where
  associator := assocEquiv (C := C)
  leftUnitor := leftUnitorEquiv (C := C)
  rightUnitor := rightUnitorEquiv (C := C)

/-- Orientation of the associator component: it is the `castTwo`-transport of
the identity two-cell along `C.oneAssoc`. -/
public theorem assoc_two_eq {a b c d : AsTricategory C}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    TricategoryData.assoc₂ (B := AsTricategory C) f g h
      = C.castTwo rfl (C.oneAssoc f g h) (C.idTwo _) := by
  rfl

/-- Orientation of the left-unitor component. -/
public theorem lUnit_two_eq {a b : AsTricategory C} (f : a ⟶ b) :
    TricategoryData.lUnit₂ (B := AsTricategory C) f
      = C.castTwo rfl (C.oneIdLeft f) (C.idTwo _) := by
  rfl

/-- Orientation of the inverse left-unitor component. -/
public theorem lUnit_inv_two_eq {a b : AsTricategory C} (f : a ⟶ b) :
    TricategoryData.lUnit₂Inv (B := AsTricategory C) f
      = C.castTwo rfl (C.oneIdLeft f).symm (C.idTwo _) := by
  rfl

/-- Orientation of the right-unitor component. -/
public theorem rUnit_two_eq {a b : AsTricategory C} (f : a ⟶ b) :
    TricategoryData.rUnit₂ (B := AsTricategory C) f
      = C.castTwo rfl (C.oneIdRight f) (C.idTwo _) := by
  rfl

/-- Orientation of the inverse right-unitor component. -/
public theorem rUnit_inv_two_eq {a b : AsTricategory C} (f : a ⟶ b) :
    TricategoryData.rUnit₂Inv (B := AsTricategory C) f
      = C.castTwo rfl (C.oneIdRight f).symm (C.idTwo _) := by
  rfl

end StrictThreeCategory
end CategoryTheory

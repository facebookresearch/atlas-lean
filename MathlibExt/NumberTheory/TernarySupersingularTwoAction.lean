/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.VariableChangeStabilizer
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

namespace MetaMathlibExt
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

/-- The ternary cubic with abscissas zero, one and minus one at its nonzero two-torsion. -/
@[expose] public def ternaryActionCubic (k : Type*) [Field k] : WeierstrassCurve k :=
  ⟨0,0,0,-1,0⟩
private abbrev W (k : Type*) [Field k] := ternaryActionCubic k
private abbrev G (k : Type*) [Field k] := MulAction.stabilizer (VariableChange k) (W k)
private abbrev T (k : Type*) [Field k] [DecidableEq k] :=
  {P : (W k).toAffine.Point // P ≠ 0 ∧ (2:ℕ) • P = 0}
variable {k : Type*} [Field k] [CharP k 3] [DecidableEq k]
omit [DecidableEq k] in
private lemma thr : (3 : k) = 0 := by exact_mod_cast (CharP.cast_eq_zero k 3)
omit [DecidableEq k] in
private lemma two : (2 : k) ≠ 0 := by
  change ((2:ℕ):k) ≠ 0; rw [ne_eq,CharP.cast_eq_zero_iff k 3]; decide
omit [DecidableEq k] in
private lemma conditions (C : VariableChange k) : C ∈ G k ↔
    (C.u : k) ^ 4 = 1 ∧ C.r ^ 3 = C.r ∧ C.s = 0 ∧ C.t = 0 := by
  rw [MulAction.mem_stabilizer_iff]; have n : (↑C.u⁻¹ : k) ≠ 0 := Units.ne_zero _
  constructor
  · intro e; have a := congrArg a₁ e; have b := congrArg a₃ e
    have c := congrArg a₄ e; have d := congrArg a₆ e
    simp only [variableChange_a₁,variableChange_a₃,variableChange_a₄,variableChange_a₆,
      W,ternaryActionCubic] at a b c d
    have s : C.s=0 := by simpa [n,two] using a
    have t : C.t=0 := by simpa [n,two] using b
    have u : (C.u:k)^4=1 := by simpa [s,t,thr] using c
    have v : -C.r+C.r^3=0 := by simpa [s,t,thr] using d
    exact ⟨u,by linear_combination v,s,t⟩
  · rintro ⟨u,r,s,t⟩
    ext <;> simp [variableChange_a₁,variableChange_a₂,variableChange_a₃,variableChange_a₄,
      variableChange_a₆,W,ternaryActionCubic,s,t,thr,r,Units.val_inv_eq_inv_val,inv_pow,u]

omit [DecidableEq k] [CharP k 3] in
private lemma trich {r : k} (h : r ^ 3 = r) : r = 0 ∨ r = 1 ∨ r = -1 := by
  have e : r*(r-1)*(r+1)=0 := by linear_combination h
  grind [mul_eq_zero]
private abbrev R₃ := {x : k // x^3=x}
private def rootLabels : Fin 3 ≃ R₃ (k := k) := Equiv.ofBijective
  (fun i ↦ ⟨(![0,1,-1] i : k),by fin_cases i <;> norm_num⟩) (by
    constructor
    · intro i j h; have e := congrArg Subtype.val h
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; solve
        | simp at e
        | (apply two (k := k); dsimp at e; linear_combination e)
        | (apply two (k := k); dsimp at e; linear_combination -e))
    · rintro ⟨r,hr⟩; rcases trich hr with rfl|rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩)

omit [DecidableEq k] in
private lemma nonsing (r : R₃ (k := k)) : (W k).toAffine.Nonsingular r 0 := by
  rw [nonsingular_iff]; simp [ternaryActionCubic,equation_iff,r.2,thr]
private def torPoint (r : R₃ (k := k)) : T k :=
  ⟨some r 0 (nonsing r),some_ne_zero _,by
    rw [two_nsmul,add_eq_zero_iff_eq_neg,neg_some,some.injEq]; simp [W,ternaryActionCubic,negY]⟩
private def torEquiv : R₃ (k := k) ≃ T k := Equiv.ofBijective torPoint (by
  constructor
  · intro x y h; apply Subtype.ext; exact (some.inj (congrArg Subtype.val h)).1
  · rintro ⟨P,hn,ht⟩; cases P with
    | zero => exact (hn rfl).elim
    | some x y ns =>
      rw [two_nsmul,add_eq_zero_iff_eq_neg,neg_some,some.injEq] at ht
      have yy : y= -y := by simpa [W,ternaryActionCubic,negY] using ht.2
      have z : y=0 := (mul_eq_zero.mp (show 2*y=0 by linear_combination yy)).resolve_left two
      subst y; have e := (equation_iff ..).mp ns.1
      have ec : 0=x^3 + -x := by simpa [W,ternaryActionCubic] using e
      exact ⟨⟨x,by linear_combination -ec⟩,rfl⟩)

omit [DecidableEq k] in
private lemma cardG [IsAlgClosed k] : Nat.card (G k) = 12 := by
  let neFourTernary : NeZero (4:k) := ⟨by rw [show (4:k)=3+1 by norm_num,thr]; simp⟩
  let make (z : rootsOfUnity 4 k × R₃ (k := k)) : G k :=
    ⟨⟨z.1.1,z.2.1,0,0⟩,(conditions _).mpr ⟨(mem_rootsOfUnity' 4 _).mp z.1.2,z.2.2,rfl,rfl⟩⟩
  have bij : Function.Bijective make := by
    constructor
    · rintro ⟨a,r⟩ ⟨b,s⟩ e
      exact Prod.ext (Subtype.ext (congrArg (fun x : G k ↦ x.1.u) e))
        (Subtype.ext (congrArg (fun x : G k ↦ x.1.r) e))
    · rintro ⟨C,h⟩; obtain ⟨u,r,s,t⟩ := (conditions C).mp h
      refine ⟨(⟨C.u,(mem_rootsOfUnity' 4 _).mpr u⟩,⟨C.r,r⟩),Subtype.ext ?_⟩
      apply VariableChange.ext <;> first | rfl | exact s.symm | exact t.symm
  rw [← Nat.card_congr (Equiv.ofBijective make bij),Nat.card_prod,
    HasEnoughRootsOfUnity.natCard_rootsOfUnity,
    ← Nat.card_congr (rootLabels (k := k)),Nat.card_fin]

private def turn (C : G k) : Equiv.Perm (T k) :=
  (stabilizerAddEquiv (W k) C).toEquiv.subtypeEquiv (fun P ↦ by
    let f := stabilizerAddEquiv (W k) C
    change (_ ∧ _) ↔ f P ≠ 0 ∧ (2:ℕ) • f P=0
    constructor
    · rintro ⟨hn,h⟩; exact ⟨fun x ↦ hn (f.injective (x.trans (map_zero f).symm)),
        (map_nsmul f 2 P).symm.trans ((congrArg f h).trans (map_zero f))⟩
    · rintro ⟨hn,h⟩; exact ⟨fun x ↦ hn ((congrArg f x).trans (map_zero f)),
        f.injective ((map_nsmul f 2 P).trans (h.trans (map_zero f).symm))⟩)
omit [CharP k 3] in
private lemma thenTurn (A B : G k) (p : T k) : turn (A * B) p = turn B (turn A p) := by
  apply Subtype.ext; rcases p with ⟨P,h,-⟩; cases P with
  | zero => exact (h rfl).elim
  | some x y ns =>
    change stabilizerAddEquiv _ _ (some _ _ _) = stabilizerAddEquiv _ _ (stabilizerAddEquiv _ _ _)
    have ha : (W k).toAffine.Nonsingular ((A.1.u:k)^2*x+A.1.r)
        ((A.1.u:k)^3*y+(A.1.u:k)^2*A.1.s*x+A.1.t) :=
      (A.1.nonsingular_mapAffineCoordinates_iff (W k) (x,y)).mp
        ((MulAction.mem_stabilizer_iff.mp A.2).symm ▸ ns)
    refine (stabilizerAddEquiv_some (W k) (A*B) ns).trans (Eq.trans ?_
      ((stabilizerAddEquiv_some (W k) B ha).symm.trans
        (congrArg (stabilizerAddEquiv (W k) B) (stabilizerAddEquiv_some (W k) A ns).symm)))
    apply (Point.some.injEq ..).mpr; dsimp [VariableChange.mul_def]; constructor <;> ring

omit [CharP k 3] in
private lemma idTurn : turn (1 : G k) = 1 := by
  apply Equiv.ext; intro p; change turn 1 p = p
  exact (turn 1).injective (by simpa only [one_mul] using (thenTurn (1:G k) 1 p).symm)
private def action : G k →* Equiv.Perm (T k) where
  toFun C := turn C⁻¹
  map_one' := by rw [inv_one,idTurn]
  map_mul' A B := by apply Equiv.ext; intro p; rw [mul_inv_rev]; exact thenTurn B⁻¹ A⁻¹ p
private lemma turnKer (C : G k) : turn C = 1 ↔ C.1.r = 0 ∧ (C.1.u : k) ^ 2 = 1 := by
  have cs := ((conditions C.1).mp C.2).2.2
  constructor
  · intro e
    have fix (x : R₃ (k := k)) : (C.1.u:k)^2*x.1+C.1.r=x.1 := by
      have E := congrArg (fun f : Equiv.Perm (T k) ↦ (f (torPoint x)).1) e
      change stabilizerAddEquiv _ _ (some _ _ _) = some _ _ _ at E
      rw [stabilizerAddEquiv_some] at E; exact (Point.some.inj E).1
    have r : C.1.r=0 := by simpa using fix ⟨0,by simp⟩
    exact ⟨r,by simpa [r] using fix ⟨1,by simp⟩⟩
  · rintro ⟨r,u⟩; apply Equiv.ext; intro p; obtain ⟨x,rfl⟩ := torEquiv.surjective p
    apply Subtype.ext; change stabilizerAddEquiv _ _ (some _ _ _) = some _ _ _
    rw [stabilizerAddEquiv_some]; apply (Point.some.injEq ..).mpr; simp [r,u,cs.1,cs.2]
private lemma kerTest (C : G k) : action C = 1 ↔ C.1.r = 0 ∧ (C.1.u : k) ^ 2 = 1 := by
  rw [← turnKer]; have e : action C⁻¹=turn C := by change turn C⁻¹⁻¹ = _; rw [inv_inv]
  rw [← e,map_inv,inv_eq_one]
private def minusC : G k := ⟨negVariableChange (W k),negVariableChange_mem_stabilizer _⟩
private lemma kerTwo (C : G k) : action C = 1 ↔ C = 1 ∨ C = minusC := by
  rw [kerTest]; constructor
  · rintro ⟨r,u⟩; have st := ((conditions C.1).mp C.2).2.2
    rcases sq_eq_one_iff.mp u with h|h
    · left; apply Subtype.ext; apply VariableChange.ext
      · exact Units.ext h
      · exact r
      · exact st.1
      · exact st.2
    · right; apply Subtype.ext; apply VariableChange.ext
      · exact Units.ext h
      · exact r
      · simpa [minusC,negVariableChange,W,ternaryActionCubic] using st.1
      · simpa [minusC,negVariableChange,W,ternaryActionCubic] using st.2
  · rintro (rfl|rfl) <;> simp [minusC,negVariableChange,VariableChange.one_def]
omit [DecidableEq k] in
private lemma minusNe : minusC (k := k) ≠ 1 := by
  intro h; have e := congrArg (fun C : G k ↦ (C.1.u:k)) h
  change (-1:k)=1 at e; exact two (by linear_combination -e)

/-- **Twelve pointed automorphisms act on the nonzero two-torsion of the ternary cubic.**
For y²=x³−x over an algebraically closed field of characteristic three, all permutations of
the three nonzero points of order two occur. The kernel consists of the identity and negation.
Every lift of a transposition has order four, so the extension is not split. The contrasting
characteristic-two example and its action on three-torsion are taken as known.

Source: J. S. Milne, *Elliptic Curves*, second edition, IV, Remark 7.14(b), second example,
p. 140, <https://www.jmilne.org/math/Books/EC2.pdf#page=145>. The lift orders are derived here. -/
public theorem ternary_supersingular_cubic_two_torsion_action (k : Type*) [Field k]
    [CharP k 3] [IsAlgClosed k] [DecidableEq k] :
    let W := ternaryActionCubic k; let G := MulAction.stabilizer (VariableChange k) W
    let T := {P : W.toAffine.Point // P ≠ 0 ∧ (2:ℕ) • P = 0}
    (∀ C : VariableChange k, C ∈ G ↔ (C.u:k)^4=1 ∧ C.r^3=C.r ∧ C.s=0 ∧ C.t=0) ∧
    Nat.card G=12 ∧ Nat.card T=3 ∧ ∃ f : G →* Equiv.Perm T, Function.Surjective f ∧
      (∀ C t, (f C t).1 = stabilizerAddEquiv W C⁻¹ t.1) ∧
      (∀ C, f C=1 ↔ C.1=1 ∨ C.1=negVariableChange W) ∧
      ∀ C, orderOf (f C)=2 → orderOf C=4 := by
  dsimp only
  let e := (rootLabels (k := k)).trans torEquiv
  have cardT : Nat.card (T k)=3 := (Nat.card_congr e.symm).trans (Nat.card_fin 3)
  refine ⟨conditions,cardG,cardT,action,?_,fun _ _ ↦ rfl,fun C ↦ by
    rw [kerTwo]; exact or_congr Subtype.ext_iff Subtype.ext_iff,?_⟩
  · have kc : Nat.card (action (k := k)).ker=2 := by
      let b : Bool → (action (k := k)).ker := fun t ↦
        if t then ⟨minusC,(kerTwo _).mpr (Or.inr rfl)⟩ else ⟨1,map_one _⟩
      have bij : Function.Bijective b := by
        constructor
        · rintro (_|_) (_|_) h <;> first
            | rfl
            | exact (minusNe (congrArg Subtype.val h)).elim
            | exact (minusNe (congrArg Subtype.val h).symm).elim
        · rintro ⟨x,h⟩; rcases (kerTwo x).mp h with rfl|rfl <;>
            first | exact ⟨true,rfl⟩ | exact ⟨false,rfl⟩
      rw [← Nat.card_congr (Equiv.ofBijective b bij),Nat.card_eq_fintype_card]; decide
    have n := Subgroup.card_eq_card_quotient_mul_card_subgroup (action (k := k)).ker
    rw [cardG,kc,Nat.card_congr (QuotientGroup.quotientKerEquivRange action).toEquiv] at n
    let finT := Fintype.ofEquiv _ e
    have sz : Nat.card (Equiv.Perm (T k))=6 := by
      rw [Nat.card_eq_fintype_card,Fintype.card_perm,← Nat.card_eq_fintype_card,cardT]; decide
    have : Finite (action (k := k)).range := Finite.of_injective _ Subtype.val_injective
    have onto := ((Nat.bijective_iff_injective_and_card
      (Subtype.val : (action (k := k)).range → _)).mpr
        ⟨Subtype.val_injective,by omega⟩).surjective
    intro s; obtain ⟨⟨_,⟨x,rfl⟩⟩,rfl⟩ := onto s; exact ⟨x,rfl⟩
  · intro C ho
    have nc : action C≠1 := fun h ↦ by simp [h] at ho
    have square := (kerTwo (C^2)).mp (by rw [map_pow,← ho,pow_orderOf_eq_one])
    have no : C^2≠1 := by
      intro h; rw [pow_two] at h
      have u := congrArg (fun D : G k ↦ (D.1.u:k)) h
      have r := congrArg (fun D : G k ↦ D.1.r) h
      change (C.1.u:k)*(C.1.u:k)=1 at u; change C.1.r*(C.1.u:k)^2+C.1.r=0 at r
      rw [← sq] at u; rw [u,mul_one,← two_mul] at r
      exact nc ((kerTest _).mpr ⟨(mul_eq_zero.mp r).resolve_left two,u⟩)
    apply orderOf_eq_prime_pow (p := 2) (n := 1) (by exact no)
    change C^(2*2)=1; rw [pow_mul,square.resolve_left no]
    rw [pow_two]; apply Subtype.ext
    change (W k).negVariableChange * (W k).negVariableChange = 1
    rw [VariableChange.mul_def,VariableChange.one_def]
    simp [negVariableChange,W,ternaryActionCubic]

end
end MetaMathlibExt

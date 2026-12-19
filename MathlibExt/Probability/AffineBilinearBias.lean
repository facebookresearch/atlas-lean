/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.GroupTheory.Coset.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed one-bit bias of a bilinear form on two independent affine sources

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.12 and Proposition 5.13, p. 139; §6.1.1, Definition 6.1, p. 168. Vadhan gives
the balance of nonzero binary linear Hadamard words and defines deterministic extraction. The
rank-dependent signed bias of two independent affine sources is proved here.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.Probability.AffineBilinearBias

open Finset Module LinearMap

local notation "F" => ZMod 2

/-- **Character sign.** Encode the zero bit as $+1$ and the one bit as $-1$ in the reals.
Its average is probability of zero minus probability of one, not half that difference.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 5.13, p. 139, uses equal agreement and disagreement for nonzero linear differences.
This sign convention records the direction of a bias as well. -/
def sign (t : F) : ℝ := if t = 0 then 1 else -1

private lemma cases_bit (t : F) : t = 0 ∨ t = 1 := by decide +revert

/-- **The character sign turns sums into products.** For bits $a,b$ in the two-element field,
`sign (a + b) = sign a * sign b`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 5.13, p. 139, uses equal agreement and disagreement for nonzero linear differences.
This identity for the sign convention is checked here. -/
lemma sign_add (a b : F) : sign (a+b) = sign a * sign b := by
  rcases cases_bit a with rfl|rfl <;> rcases cases_bit b with rfl|rfl <;> norm_num [sign]; decide

private lemma char_two (a b : F) : a+b = 0 ↔ a = b := by decide +revert

/-- **Signed bias on a uniform product.** A finite nonempty pair of independently uniform
inputs gives each ordered pair the same weight. Average the sign of the actual output bit over
this product. The formula allows singleton input types, including zero-dimensional spaces.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Definition 6.1, pp. 167–168, uses uniform target bits. This finite signed product average
measures the exact discrepancy for the source families here. -/
noncomputable def bias {U V : Type*} [Fintype U] [Fintype V] (f : U → V → F) : ℝ :=
  (∑ x, ∑ y, sign (f x y)) / (Fintype.card U * (Fintype.card V : ℝ))

variable {U V : Type*} [AddCommGroup U] [AddCommGroup V] [Module F U] [Module F V]

/-- **The character sign as an additive character.** The map `sign` from the two-element field
to the reals, sending $0$ to $1$ and $1$ to $-1$, as an additive character: it sends $0$ to $1$ and
sums to products.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 5.13, p. 139, uses equal agreement and disagreement for nonzero linear differences.
Packaging the sign as a character is done here. -/
noncomputable def signChar : AddChar F ℝ where
  toFun := sign
  map_zero_eq_one' := by simp [sign]
  map_add_eq_mul' := sign_add

open scoped Classical in
private lemma character [Fintype V] (h : Dual F V) :
    (∑ y, sign (h y)) = if h = 0 then (Fintype.card V : ℝ) else 0 := by
  classical
  let ψ := signChar.compAddMonoidHom h.toAddMonoidHom
  -- `sign` is `1` only at zero, so the composite character is trivial exactly when `h = 0`.
  have hψ : ψ = 0 ↔ h = 0 := by
    rw [AddChar.eq_zero_iff]; constructor
    · intro H; ext y
      have := H y; change sign (h y) = 1 at this
      unfold sign at this; split_ifs at this with hy
      · simpa using hy
      · norm_num at this
    · rintro rfl y; simp [ψ, signChar]
  change (∑ y, ψ y) = _
  rw [ψ.sum_eq_ite]; simp only [hψ]

/-- **Coordinate expression.** On two binary vector spaces take a bilinear map into the field,
a linear functional on each input, and a binary constant. No rank or nondegeneracy assumption
is made; the two linear terms are essential for translated input subspaces.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Construction 5.12, p. 139, uses binary linear words. The bilinear part and offset terms in this
coordinate expression are for the affine-source analysis here. -/
def form (B : U →ₗ[F] Dual F V) (l : Dual F U) (r : Dual F V) (c : F) (x : U) (y : V) : F :=
  B x y + l x + r y + c

open scoped Classical in
private lemma fiber [Fintype V] (B : U →ₗ[F] Dual F V) (l : Dual F U) (r : Dual F V) (c : F)
    (x : U) : (∑ y, sign (form B l r c x y)) =
      (if B x = r then sign (l x+c) else 0) * Fintype.card V := by
  classical
  have he (y : V) : form B l r c x y = (B x+r) y + (l x+c) := by simp [form]; abel
  have zero : B x+r = 0 ↔ B x = r := by
    constructor
    · intro h; exact LinearMap.ext (fun y ↦ (char_two ..).mp (LinearMap.congr_fun h y))
    · intro h; apply LinearMap.ext; intro y; exact (char_two ..).mpr (LinearMap.congr_fun h y)
  simp_rw [he,sign_add (_ : F) (l x+c)]; rw [← sum_mul, character]
  split_ifs <;> simp_all [mul_comm]

open scoped Classical in
/-- **Signed rank law, including both ways cancellation occurs.** On independently uniform
finite binary vector spaces $U,V$, let $B:U\to V^*$ have rank $k$. If the right functional
is outside its range, the bias vanishes. Given *any* preimage $x_0$, the bias also vanishes
if the left functional is nonzero anywhere on $\ker B$; otherwise it equals the sign of
$l(x_0)+c$ divided by $2^k$. Thus the nonzero answer does not depend on the preimage choice.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 5.13, p. 139, uses balance of nonzero binary linear words. This two-stage
cancellation and its signed affine rank formula are derived here. -/
theorem rank_law [Fintype U] [Fintype V] (B : U →ₗ[F] Dual F V) (l : Dual F U) (r : Dual F V)
    (c : F) : let d := bias (form B l r c)
              (r ∉ B.range → d = 0) ∧ ∀ x₀, B x₀ = r → d = if B.ker ≤ l.ker then
                sign (l x₀+c) / (2 : ℝ)^finrank F B.range else 0 := by
  classical
  intro d
  have reduce : d = (∑ x, if B x = r then sign (l x+c) else 0)/(Fintype.card U : ℝ) := by
    dsimp [d,bias]; simp_rw [fiber]; rw [← sum_mul]; field_simp
  rw [reduce]; constructor
  · intro hr; have hne x : B x ≠ r := fun h ↦ hr ⟨x,h⟩; simp [hne]
  · intro x₀ hx; rw [← Equiv.sum_comp (Equiv.addRight x₀) (fun x ↦ if B x = r then _ else 0)]
    change (∑ x, if B (x+x₀) = r then sign (l (x+x₀)+c) else 0) / _ = _
    have key x : B (x+x₀) = r ↔ x ∈ B.ker := by rw [map_add,hx]; simp
    have phase x : sign (l (x+x₀)+c) = sign (l x) * sign (l x₀+c) := by
      rw [map_add,add_assoc,sign_add]
    simp_rw [key,phase]; rw [← sum_filter,← sum_mul,
      sum_subtype (p := fun x ↦ x ∈ B.ker) _ (by simp) (fun x ↦ sign (l x))]
    change (∑ x : B.ker, sign ((l.domRestrict B.ker) x)) * _ / _ = _
    rw [character]; have hz : l.domRestrict B.ker = 0 ↔ B.ker ≤ l.ker := by
      exact ⟨fun h x hx ↦ LinearMap.congr_fun h ⟨x,hx⟩,fun h ↦ LinearMap.ext fun x ↦ h x.property⟩
    have hc : Fintype.card U = 2^finrank F B.range * Fintype.card B.ker := by
      rw [Module.card_eq_pow_finrank (K := F) (V := U), Module.card_eq_pow_finrank (K := F)
        (V := B.ker), ZMod.card, ← pow_add, B.finrank_range_add_finrank_ker]
    simp only [hz]
    split_ifs
    · let K : ℝ := Fintype.card B.ker; let Q : ℝ := 2^finrank F B.range
      have hk : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
      have hq : 0 < Q := pow_pos (by norm_num) _
      rw [hc,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      change K*_/(Q*K) = _/Q; apply (div_eq_div_iff (mul_pos hq hk).ne' hq.ne').mpr; ring
    · simp

section Counts

variable {A D : Type*} [Fintype A] [Nonempty A] [Fintype D] [Nonempty D]

/-- **Both bit counts and probabilities.** For two independent uniform finite nonempty
alphabets, let $N$ be the product of their sizes, $d$ the signed bias of a bit-valued map.
Then the count for bit $t$ is $N(1+(-1)^t d)/2$, and its probability is the same expression
without $N$. These formulas refer to pairs, not to the number of distinct output symbols.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Definition 6.1, p. 168, compares a deterministic output with uniform. These exact probabilities
recover the two atoms from the signed bias on a product source. -/
theorem counts (f : A → D → F) (t : F) :
    let C := #{z : A × D | f z.1 z.2 = t}
    let N := (Fintype.card A : ℝ) * Fintype.card D
    (C : ℝ) = N * (1 + sign t * bias f) / 2 ∧ C/N = (1 + sign t * bias f)/2 := by
  intro C N
  let S := ∑ x, ∑ y, sign (f x y)
  have hn : 0 < N := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have iden (v : F) : (if v = t then (1 : ℝ) else 0) = (1 + sign t * sign v)/2 := by
    rcases cases_bit t with h|h <;> rcases cases_bit v with rfl|rfl <;> norm_num [h,sign]
  have hsum : (C : ℝ) = (N + sign t * S)/2 := by
    change ((univ.filter _).card : ℝ) = _
    rw [← sum_boole (R := ℝ)]; simp_rw [iden]; rw [← sum_div,sum_add_distrib,← mul_sum]
    simp [N,S,Fintype.sum_prod_type,Fintype.card_prod]
  change _ = N * (1+sign t*(S/N))/2 ∧ _ = (1+sign t*(S/N))/2
  rw [hsum]; constructor <;> field_simp

end Counts

/-- **Perfect fairness and the obstruction.** For independent uniform inputs on finite
binary vector spaces and arbitrary affine terms, the two output bits have equal counts iff
the right functional misses the restricted image or the left one does not vanish on the
restricted kernel. This includes rank zero, zero-dimensional directions and singleton cosets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 5.13, p. 139, uses balance for binary linear words. The iff for translated bilinear
sources follows here from their exact signed bias. -/
theorem fair_iff [Fintype U] [Fintype V] (B : U →ₗ[F] Dual F V) (l : Dual F U) (r : Dual F V)
    (c : F) : let f := form B l r c
              (#{z : U × V | f z.1 z.2 = 0} = #{z : U × V | f z.1 z.2 = 1}) ↔
                r ∉ B.range ∨ ¬ B.ker ≤ l.ker := by
  classical
  intro f
  have he : (#{z : U × V | f z.1 z.2 = 0} = #{z : U × V | f z.1 z.2 = 1}) ↔ bias f = 0 := by
    have hn : 0 < (Fintype.card U : ℝ)*Fintype.card V :=
      mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
    have a := (counts f 0).1; have b := (counts f 1).1; simp only [sign,ite_true,one_mul,
      one_ne_zero,ite_false,neg_one_mul] at a b
    rw [← Nat.cast_inj (R := ℝ),a,b]; constructor
    · intro h; have h' : (Fintype.card U : ℝ)*Fintype.card V * bias f = 0 := by linarith
      exact (mul_eq_zero.mp h').resolve_left hn.ne'
    · intro h; rw [h]; ring
  rw [he]; obtain ⟨hz,hx⟩ := rank_law B l r c
  by_cases hr : r ∈ B.range
  · have ⟨x₀,h₀⟩ := hr; have H : bias f = _ := hx x₀ h₀
    rw [H]; by_cases h : B.ker ≤ l.ker <;> simp [h,hr,sign]; split_ifs <;> norm_num
  · exact iff_of_true (hz hr) (.inl hr)

variable {A D : Type*} [AddCommGroup A] [AddCommGroup D] [Module F A] [Module F D]

open scoped Classical in
/-- **Actual affine translates of two subspaces.** Let $P,Q$ be binary subspaces with finite
underlying sets and $a,b$ arbitrary ambient shifts. Evaluate the ambient bilinear form at
$a+x,b+y$ for independently uniform $x\in P,y\in Q$. The restricted map and the two offset
functionals below give its bias, including the constant $M(a,b)$; different choices of affine
origins do not change the product experiment. No finiteness of the ambient spaces is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Construction 5.12 and Proposition 5.13, p. 139, treat binary linear words. The geometric affine
reduction and exact signed formula are derived here. -/
theorem translates (M : A →ₗ[F] Dual F D) (P : Submodule F A) (Q : Submodule F D)
    [Fintype P] [Fintype Q] (a : A) (b : D) :
    let B := (M.domRestrict P).compl₂ Q.subtype
    let l := (M.flip b).domRestrict P
    let r := (M a).domRestrict Q
    let f := fun (x : P) (y : Q) ↦ M (a+x) (b+y)
    (r ∉ B.range → bias f = 0) ∧ ∀ x₀ : P, B x₀ = r → bias f =
      if B.ker ≤ l.ker then sign (l x₀ + M a b) / (2 : ℝ)^finrank F B.range else 0 := by
  intro B l r f
  have eqv : f = form B l r (M a b) := by
    funext x y; dsimp [f,form,B,l,r]; simp only [map_add,LinearMap.add_apply]; abel
  rw [eqv]; exact rank_law B l r (M a b)

/-- **Changing from direction vectors to coset points.** Translation by $a$ gives a bijection
from any binary subspace $P$ onto its coset, described by the membership test $z-a\in P$.
Thus sampling direction vectors uniformly and adding $a$ has no multiplicity distortion.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Definition 6.1, p. 168, concerns classes of input distributions. This parametrization identifies
the actual uniform affine sources used here. -/
def cosetEquiv (P : Submodule F A) (a : A) : P ≃ {z : A // z-a ∈ P} :=
  (AddSubgroup.leftCosetEquivAddSubgroup (s := P.toAddSubgroup) a).symm.trans
    (Equiv.subtypeEquivRight fun z ↦ by
      rw [mem_leftAddCoset_iff, neg_add_eq_sub]; exact Iff.rfl)

/-- **Independent uniform sampling of the cosets themselves.** For a binary bilinear form
on ambient spaces and two finite direction subspaces, give every point in each translated
subspace its uniform mass. The signed bias of the actual ambient form equals the coordinate
average in the rank law. Both translations may be nonzero, and the ambient spaces need not
be finite; the subtype cardinalities of the cosets agree with the direction cardinalities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Construction 5.12, p. 139, describes binary linear words on full vector spaces. This product-law
change of variables for two affine subspaces is local. -/
theorem coset_bias (M : A →ₗ[F] Dual F D) (P : Submodule F A) (Q : Submodule F D)
    [Fintype P] [Fintype Q] (a : A) (b : D) :
    let e := cosetEquiv P a
    let g := cosetEquiv Q b
    letI := Fintype.ofEquiv P e
    letI := Fintype.ofEquiv Q g
    bias (fun (z : {x : A // x-a ∈ P}) (w : {y : D // y-b ∈ Q}) ↦ M z.val w.val) =
      bias (fun (u : P) (v : Q) ↦ M (a+u) (b+v)) := by
  intro e g; let _ := Fintype.ofEquiv P e; let _ := Fintype.ofEquiv Q g
  unfold bias; rw [← Fintype.card_congr e, ← Fintype.card_congr g]; congr 1
  refine (Fintype.sum_equiv e (fun u ↦ ∑ v : Q, sign (M (a+u) (b+v)))
    (fun z ↦ ∑ w : {y : D // y-b ∈ Q}, sign (M z.val w.val)) fun u ↦ ?_).symm
  exact Fintype.sum_equiv g _ (fun w ↦ sign (M (e u).val w.val)) fun v ↦ rfl

open scoped Classical in
/-- **Nonzero magnitude and the choice of preimage.** For independent uniform vectors in two
finite binary spaces, the absolute signed bias is $2^{-\mathrm{rank}(B)}$ exactly on the two
compatible offsets, and is zero otherwise. When the left offset annihilates the kernel, it
has equal value on any two points mapping to the right offset; hence the sign is unambiguous.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 5.13, p. 139, gives linear-word balance. This magnitude and preimage statement
concern affine perturbations of a bilinear form. -/
theorem magnitude [Fintype U] [Fintype V] (B : U →ₗ[F] Dual F V) (l : Dual F U) (r : Dual F V)
    (c : F) : |bias (form B l r c)| = (if r ∈ B.range ∧ B.ker ≤ l.ker then
      ((2 : ℝ)^finrank F B.range)⁻¹ else 0) ∧
      (B.ker ≤ l.ker → ∀ x y, B x = r → B y = r → l x = l y) := by
  classical
  constructor
  · obtain ⟨hn,hy⟩ := rank_law B l r c; by_cases hr : r ∈ B.range
    · have ⟨x,hx⟩ := hr; rw [hy x hx]; by_cases h : B.ker ≤ l.ker
      · simp [hr,h,sign,abs_div]; split_ifs <;> norm_num
      · simp [hr,h]
    · simp [hr,hn hr]
  · intro h x y hx hy
    have hk : x-y ∈ B.ker := by rw [mem_ker,map_sub,hx,hy,sub_self]
    exact sub_eq_zero.mp (by simpa only [mem_ker,map_sub] using h hk)

end MathlibExt.Probability.AffineBilinearBias

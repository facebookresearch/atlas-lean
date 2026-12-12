/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Sampling affine permutations rather than affine functions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5, Construction 3.23 and Proposition 3.24, p. 65. The book allows zero slopes and obtains
independent uniform outputs at two distinct inputs. Here the slope is required to be nonzero: pair
sampling without replacement, bucket differences and triple compatibility are separate conclusions
proved here.
-/

open Finset Equiv

namespace MathlibExt.InformationTheory.AffinePermutationSampling

variable {F : Type*} [Field F]

/-- **Permutation from a unit slope and an offset.** Over a field $F$, the seed $(a,b)$ with
$a∈F^×$ sends $x$ to $ax+b$; division by the unit slope gives an inverse on the entire field.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23, p. 65, uses all $a,b∈F$. Only the nonzero-slope part is used here; in
particular no two distinct inputs collide. -/
@[expose] public def perm (s : Fˣ × F) : Equiv.Perm F :=
  (Equiv.mulLeft₀ (s.1 : F) s.1.ne_zero).trans (Equiv.addRight s.2)

private theorem act (s : Fˣ × F) (x : F) : perm s x = (s.1 : F) * x + s.2 := rfl

/-- **Sharp two-transitivity.** For fixed distinct field elements $x,y$, evaluating the
permutation at these two inputs bijects seeds with all ordered pairs of distinct field
elements. Thus each possible ordered pair has exactly one seed, even in the two-element field.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Proposition 3.24, p. 65, uses the unique affine interpolant for *all* targets. The
bijection here excludes equal targets and zero slopes together. -/
@[expose] public def pairEquiv (x y : F) (hxy : x ≠ y) :
    Fˣ × F ≃ {p : F × F // p.1 ≠ p.2} where
  toFun s := ⟨(perm s x, perm s y), (perm s).injective.ne hxy⟩
  invFun p :=
    let a := (p.val.2 - p.val.1) / (y - x)
    (Units.mk0 a (div_ne_zero (sub_ne_zero.mpr p.2.symm) (sub_ne_zero.mpr hxy.symm)),
      p.val.1 - a * x)
  left_inv s := by
    have ha : (perm s y - perm s x) / (y - x) = (s.1 : F) := by
      rw [div_eq_iff (sub_ne_zero.mpr hxy.symm)]; simp only [act]; ring
    apply Prod.ext
    · apply Units.ext; exact ha
    · dsimp only; rw [ha, act]; ring
  right_inv p := by
    apply Subtype.ext; apply Prod.ext
    · dsimp [act]; ring
    · dsimp [act]; field_simp [sub_ne_zero.mpr hxy.symm]; ring

/-- **Third image is forced by the affine ratio.** At distinct $x,y$ in any field and a
third input $z$, its value under any seed is the first output plus the output difference
multiplied by $(z-x)/(y-x)$. This also gives the right value when $z=x$ or $z=y$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23, p. 65, gives the affine formula; its nonzero-slope three-input
constraint, not a three-wise independence claim, is derived here. -/
public theorem third_image (s : Fˣ × F) {x y : F} (hxy : x ≠ y) (z : F) :
    perm s z = perm s x + (perm s y - perm s x) * ((z - x) / (y - x)) := by
  simp only [act]; field_simp [sub_ne_zero.mpr hxy.symm]; ring

variable [Fintype F] [DecidableEq F]

private theorem one_fiber {A B : Type*} [Fintype A] [DecidableEq B]
    (e : A ≃ B) (b : B) : (univ.filter fun s ↦ e s = b).card = 1 := by
  classical
  have hh : (univ.filter fun s ↦ e s = b) = {e.symm b} := by ext; simp [e.eq_symm_apply]
  rw [hh, card_singleton]

/-- **Point probabilities via exact seed counts.** In a field of order $q$, fix distinct
inputs $x,y$ and targets $u,v$. There are $q(q-1)$ seeds; exactly one gives $(u,v)$ if
$u≠v$, and none does otherwise. With the uniform seed this is the ordered noncollision law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Proposition 3.24, p. 65, gives mass $1/q^2$ for all affine seeds; here conditioning on a
nonzero slope removes the diagonal outcomes. -/
public theorem pair_counts {x y : F} (hxy : x ≠ y) (u v : F) :
    Fintype.card (Fˣ × F) = Fintype.card F * (Fintype.card F - 1) ∧
    (univ.filter fun s ↦ perm s x = u ∧ perm s y = v).card = if u = v then 0 else 1 := by
  refine ⟨by simp [Fintype.card_prod, Fintype.card_units, mul_comm], ?_⟩
  by_cases he : u = v
  · subst v; simp only [ite_true]; apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr
    intro s _ hs; exact (perm s).injective.ne hxy (hs.1.trans hs.2.symm)
  · let p := (⟨(u, v), he⟩ : {p : F × F // p.1 ≠ p.2})
    have hh (s) : pairEquiv x y hxy s = p ↔ perm s x = u ∧ perm s y = v :=
      ⟨fun h ↦ Prod.mk.inj (congrArg Subtype.val h), fun h ↦ Subtype.ext (Prod.ext h.1 h.2)⟩
    simpa only [he, ite_false, hh] using one_fiber (pairEquiv x y hxy) p

/-- **Triple fiber of the affine family.** With distinct field inputs $x,y$, arbitrary $z$
and prescribed outputs $u,v,w$, the number of nonzero-slope seeds is zero or one. It is one
precisely when $u≠v$ and $w=u+(v-u)(z-x)/(y-x)$, equivalently when the two affine ratios
agree. For three distinct inputs this condition forces all output entries distinct as well.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Proposition 3.24, p. 65, only prescribes two values. The three-output orbit and its exact
multiplicity for affine permutations are established here. -/
public theorem triple_count {x y : F} (hxy : x ≠ y) (z u v w : F) :
    (univ.filter fun s ↦ perm s x = u ∧ perm s y = v ∧ perm s z = w).card =
      if u ≠ v ∧ u + (v - u) * ((z - x) / (y - x)) = w then 1 else 0 := by
  have H (s : Fˣ × F) : (perm s x = u ∧ perm s y = v ∧ perm s z = w) ↔
      (perm s x = u ∧ perm s y = v) ∧ (u ≠ v ∧ u + (v - u) * ((z - x) / (y - x)) = w) := by
    rw [third_image s hxy z]; constructor
    · rintro ⟨rfl, rfl, he⟩; exact ⟨⟨rfl, rfl⟩, (perm s).injective.ne hxy, he⟩
    · rintro ⟨⟨rfl, rfl⟩, _, he⟩; exact ⟨rfl, rfl, he⟩
  simp_rw [H]; split_ifs with hh
  · simp only [hh, and_true]; simpa [hh.1] using (pair_counts hxy u v).2
  · simp [hh]

/-- **Ordered bucket counts without replacement.** Let $g$ be any deterministic map from
the finite field to a decidable output type. Write $s_u,s_v$ for its fiber sizes at bucket
labels $u,v$, possibly zero. The number of affine seeds sending two distinct given inputs
to these ordered buckets is $s_u(s_v-1)$ when $u=v$, and $s_us_v$ otherwise.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Proposition 3.24, p. 65, concerns independent unbucketed values with all slopes. This
finite bucket count uses the conditional noncollision law. -/
public theorem buckets {B : Type*} [DecidableEq B] (g : F → B) {x y : F} (hxy : x ≠ y) (u v : B) :
    let U := univ.filter fun a ↦ g a = u
    let V := univ.filter fun a ↦ g a = v
    (univ.filter fun s ↦ g (perm s x) = u ∧ g (perm s y) = v).card =
      U.card * (V.card - if u = v then 1 else 0) := by
  intro U V
  let P := (U ×ˢ V).filter fun p ↦ p.1 ≠ p.2
  have bij : (univ.filter fun s ↦ g (perm s x) = u ∧ g (perm s y) = v).card = P.card := by
    apply card_bij (fun s _ ↦ (perm s x, perm s y))
    · intro s hs; obtain ⟨hu, hv⟩ := (mem_filter.mp hs).2
      exact mem_filter.mpr ⟨mem_product.mpr ⟨by simpa [U] using hu, by simpa [V] using hv⟩,
        (perm s).injective.ne hxy⟩
    · intro a _ b _ he; exact (pairEquiv x y hxy).injective (Subtype.ext he)
    · rintro ⟨a, b⟩ hp; obtain ⟨hab, hn⟩ := mem_filter.mp hp
      let t := (⟨(a, b), hn⟩ : {p : F × F // p.1 ≠ p.2})
      let s := (pairEquiv x y hxy).symm t
      have he : (perm s x, perm s y) = (a, b) :=
        congrArg Subtype.val ((pairEquiv x y hxy).apply_symm_apply t)
      refine ⟨s, mem_filter.mpr ⟨mem_univ _, ?_⟩, he⟩
      simpa [U, V, ← (Prod.mk.inj he).1, ← (Prod.mk.inj he).2] using mem_product.mp hab
  rw [bij, show P.card = ∑ a ∈ U, (V.erase a).card by
    simp only [P, card_filter, sum_product]; apply sum_congr rfl; intro a _
    rw [← filter_ne' V a, card_filter]; simp [ne_comm]]
  have size (a) (ha : a ∈ U) : (V.erase a).card = V.card - if u = v then 1 else 0 := by
    have hu : g a = u := (mem_filter.mp ha).2
    by_cases h : u = v
    · exact (card_erase_of_mem (show a ∈ V from mem_filter.mpr ⟨mem_univ _, hu.trans h⟩)).trans
        (by simp [h])
    · have hn : a ∉ V := fun hv ↦ h (hu.symm.trans (mem_filter.mp hv).2)
      simp [h, erase_eq_of_notMem hn]
  rw [sum_congr rfl size]; simp

/-- **Correction relative to independent uniform draws.**
Over a finite field $F$, put $q=|F|$ and let $s_u,s_v$ be bucket sizes for $g$. At two distinct
inputs, the probability of the ordered bucket event minus the with-replacement probability
$s_us_v/q^2$ is $s_u(s_v-q\,\mathbf1_{u=v})/(q^2(q-1))$. This is signed; no balanced-bucket
assumption is used.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Proposition 3.24, p. 65, gives independence when constant maps are included. The
correction here measures what changes after excluding those maps. -/
public theorem bucket_difference {B : Type*} [DecidableEq B] (g : F → B) {x y : F}
    (hxy : x ≠ y) (u v : B) :
    let s (b : B) : ℚ := (univ.filter fun z ↦ g z = b).card
    let q : ℚ := Fintype.card F
    ((univ.filter fun a ↦ g (perm a x) = u ∧ g (perm a y) = v).card : ℚ) /
        Fintype.card (Fˣ × F) - (s u / q) * (s v / q) =
      s u * (s v - if u = v then q else 0) / (q ^ 2 * (q - 1)) := by
  intro s q
  have hq : (1 : ℚ) < q := by dsimp [q]; exact_mod_cast Fintype.one_lt_card (α := F)
  have q0 : q ≠ 0 := ne_of_gt (by linarith)
  rw [buckets g hxy, (pair_counts hxy x y).1]
  simp only [Nat.cast_mul, Nat.cast_sub (Fintype.card_pos : 1 ≤ Fintype.card F), Nat.cast_one]
  by_cases he : u = v
  · subst v; simp only [ite_true]
    by_cases hz : (univ.filter fun z ↦ g z = u).card = 0
    · simp [s, hz]
    · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hz), Nat.cast_one]
      change s u * (s u - 1) / (q * (q - 1)) - _ = _
      field_simp [q0, sub_ne_zero.mpr hq.ne']; ring
  · simp only [he, ite_false, Nat.sub_zero, sub_zero]
    change s u * s v / (q * (q - 1)) - _ = _
    field_simp [q0, sub_ne_zero.mpr hq.ne']; ring

/-- **Comparison count for full permutations.** For $k$ specified distinct points and $k$
specified distinct images in a finite type of size $q$, exactly $(q-k)!$ permutations extend
the prescribed correspondence. No field structure or affine hypothesis is involved.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Proposition 3.24, p. 65, analyzes affine functions, not all permutations. This factorial
count is proved here for comparison of their finite laws. -/
public theorem completions {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I] (u v : I → A)
    (hu : Function.Injective u) (hv : Function.Injective v) :
    (univ.filter fun f : Equiv.Perm A ↦ ∀ i, f (u i) = v i).card =
      (Fintype.card A - Fintype.card I).factorial := by
  classical
  let e := (Equiv.ofInjective u hu).symm.trans (Equiv.ofInjective v hv)
  let w := e.extendSubtype
  have hw (i) : w (u i) = v i := by
    rw [show w = e.extendSubtype from rfl, extendSubtype_apply_of_mem e _ (Set.mem_range_self i)]
    change v ((Equiv.ofInjective u hu).symm ((Equiv.ofInjective u hu) i)) = _
    rw [Equiv.symm_apply_apply]
  let G := univ.image u
  have fixed (f : Equiv.Perm A) : f ∈ permsOfFinset Gᶜ ↔ ∀ i, f (u i) = u i := by
    rw [mem_perms_of_finset_iff]; constructor
    · intro h i; by_contra hn; have hh := h hn; simp [G] at hh
    · intro h z hz; rw [mem_compl]; intro he; obtain ⟨i, _, rfl⟩ := mem_image.mp he; exact hz (h i)
  have eqn : (univ.filter fun f : Equiv.Perm A ↦ ∀ i, f (u i) = v i) =
      (permsOfFinset Gᶜ).map (Equiv.mulLeft w).toEmbedding := by
    ext f; simp only [mem_filter, mem_univ, true_and, mem_map, fixed]
    constructor
    · intro h; refine ⟨w⁻¹ * f, fun i ↦ ?_, by simp⟩
      rw [Perm.mul_apply, h, ← hw]; simp
    · rintro ⟨g, hg, rfl⟩ i; change w (g (u i)) = _; rw [hg, hw]
  rw [eqn, card_map, card_perms_of_finset, card_compl, card_image_of_injective _ hu, card_univ]

/-- **The ordered pair law agrees with the uniform permutation law.**
For distinct inputs $x,y$ of a finite field, the fractions of affine seeds and of all
permutations yielding an ordered target pair $(u,v)$ are equal. The comparison includes $u=v$,
impossible under both laws.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Proposition 3.24, p. 65, uses all slopes, so includes collisions. Here the full
permutation group is the comparator for nonzero slopes. -/
public theorem same_pair_law {x y : F} (hxy : x ≠ y) (u v : F) :
    ((univ.filter fun s ↦ perm s x = u ∧ perm s y = v).card : ℚ) / Fintype.card (Fˣ × F) =
    ((univ.filter fun f : Equiv.Perm F ↦ f x = u ∧ f y = v).card : ℚ) /
      Fintype.card (Equiv.Perm F) := by
  rw [(pair_counts hxy u v).1, (pair_counts hxy u v).2, Fintype.card_perm]
  by_cases hb : u = v
  · subst v; have he : (univ.filter fun f : Equiv.Perm F ↦ f x = u ∧ f y = u) = ∅ :=
      filter_eq_empty_iff.mpr fun f _ hf ↦ (f.injective.ne hxy) (hf.1.trans hf.2.symm)
    simp [he]
  · have comp := completions ![x, y] ![u, v]
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hxy])
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hb])
    have count : (univ.filter fun f : Equiv.Perm F ↦ f x = u ∧ f y = v).card =
        (Fintype.card F - 2).factorial := by simpa [Fin.forall_fin_two] using comp
    rw [ite_eq_right hb, count]; have hq := Fintype.one_lt_card (α := F)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ Fintype.card F from hq)
    rw [hk]; simp [Nat.factorial_succ, Nat.add_comm 2 k, Nat.add_assoc, Nat.cast_mul]; field_simp

/-- **Distinct triples: affine orbit versus full permutations.**
In a field of order $q$, fix three distinct inputs $x,y,z$ and three distinct targets $u,v,w$.
Exactly $(q-3)!$ full permutations hit that triple, whereas the affine count is one for equal
ratios and zero for unequal ratios. Over a two-element field there are no such triples.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Proposition 3.24, p. 65, discusses two prescribed values. This comparison at three points
and the ratio criterion are proved here. -/
public theorem triple_comparison {x y z u v w : F} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    (univ.filter fun f : Equiv.Perm F ↦ f x = u ∧ f y = v ∧ f z = w).card =
      (Fintype.card F - 3).factorial ∧
    (univ.filter fun s ↦ perm s x = u ∧ perm s y = v ∧ perm s z = w).card =
      if (w - u) / (v - u) = (z - x) / (y - x) then 1 else 0 := by
  have inj {a b c : F} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      Function.Injective ![a, b, c] := by
    intro i j hh; fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hab, Ne.symm hac, Ne.symm hbc]
  refine ⟨by simpa [Fin.forall_fin_succ] using
    completions ![x, y, z] ![u, v, w] (inj hxy hxz hyz) (inj huv huw hvw), ?_⟩
  have H : u + (v - u) * ((z - x) / (y - x)) = w ↔ (w - u) / (v - u) = (z - x) / (y - x) := by
    rw [div_eq_iff (sub_ne_zero.mpr (Ne.symm huv))]
    constructor <;> intro h <;> linear_combination -h
  rw [triple_count hxy]; simp only [and_iff_right huv, H]

omit [DecidableEq F] in
/-- **Exactly the fields of order two and three give all permutations.** Over a finite field
of order $q$, every permutation is represented by a unique nonzero-slope affine seed if and
only if $q≤3$. For larger fields seeds still represent distinct functions, but not every one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23, p. 65, defines affine functions. The small-field equality with the
entire symmetric group is a counting consequence established here. -/
public theorem small_fields : Function.Bijective (@perm F _) ↔ Fintype.card F ≤ 3 := by
  classical
  have hi : Function.Injective (@perm F _) := by
    intro s t h; apply (pairEquiv (0 : F) 1 zero_ne_one).injective
    exact Subtype.ext (Prod.ext (Equiv.congr_fun h 0) (Equiv.congr_fun h 1))
  rw [Fintype.bijective_iff_injective_and_card, and_iff_right hi, Fintype.card_prod,
    Fintype.card_units, Fintype.card_perm]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ Fintype.card F from Fintype.one_lt_card)
  rw [hk, Nat.add_comm 2 k]; simp only [Nat.factorial_succ, Nat.add_succ_sub_one]
  constructor
  · intro h; by_contra! hn
    have hs : 1 < k.factorial := by
      simpa using (Nat.factorial_lt (n := 1) (by decide)).mpr (by omega : 1 < k)
    have hlt := Nat.mul_lt_mul_of_pos_left hs (by omega : 0 < k + 1)
    nlinarith
  · intro hn; have : k ≤ 1 := by omega
    interval_cases k <;> decide

end MathlibExt.InformationTheory.AffinePermutationSampling

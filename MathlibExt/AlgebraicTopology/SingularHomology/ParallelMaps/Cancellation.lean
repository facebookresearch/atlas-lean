/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Exact.Basic
import Mathlib.Tactic

/-!
# Removing the redundant interval summand from a Mayer–Vietoris sequence
-/

@[expose] public section
namespace HomotopyCoequalizer.Cancellation
variable {A B C A' B' : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable [AddCommGroup A'] [AddCommGroup B']

def sides (f g : A →+ B) : A × A →+ B × A :=
  (AddMonoidHom.coprod f g).prod (-(AddMonoidHom.coprod (.id A) (.id A)))
lemma sides_apply (f g : A →+ B) (a b : A) : sides f g (a,b) = (f a + g b, -(a+b)) := rfl

variable (f g : A →+ B) (k : B × A →+ C) (d : C →+ A' × A') (f' g' : A' →+ B')

private lemma ker_sides (a b : A) : sides f g (a,b) = 0 ↔ b = -a ∧ (f-g) a = 0 := by
  rw [sides_apply, Prod.mk_eq_zero]; simp only [neg_eq_zero, AddMonoidHom.sub_apply]
  constructor
  · rintro ⟨u,v⟩; have e : b = -a := eq_neg_of_add_eq_zero_right v
    rw [e,map_neg] at u; exact ⟨e,by simpa [sub_eq_add_neg] using u⟩
  · rintro ⟨rfl,u⟩; simp only [map_neg, add_neg_cancel, and_true]; simpa [sub_eq_add_neg] using u

abbrev inc : B →+ C := k.comp (AddMonoidHom.inl B A)
abbrev cut : C →+ A' := (AddMonoidHom.fst A' A').comp d

lemma exact_at_target (hk : Function.Exact (sides f g) k) :
    Function.Exact (f-g) (inc k) := by
  intro b; change k (b,0) = 0 ↔ _; rw [hk]; constructor
  · rintro ⟨⟨a,c⟩,h⟩
    have h₂ : -(a+c) = 0 := congrArg Prod.snd h
    have e : c = -a := eq_neg_of_add_eq_zero_right (neg_eq_zero.mp h₂)
    have h₁ : f a + g c = b := congrArg Prod.fst h
    exact ⟨a, by simpa [e,sub_eq_add_neg] using h₁⟩
  · rintro ⟨a,rfl⟩; exact ⟨(a,-a), by simp [sides_apply,sub_eq_add_neg]⟩

/-- **Cancelling the common cylinder summand preserves exactness at the union.** Suppose the
following sequence of abelian groups is exact at its three interior terms:
$$A^2 \xrightarrow{P} B\times A \xrightarrow{k} C \xrightarrow{d} (A')^2
\xrightarrow{P'} B'\times A'.$$
Here $P(a,b)=(f(a)+g(b),-a-b)$ and $P'(u,v)=(f'(u)+g'(v),-u-v)$. Then the pair
$B\to C\to A'$ given by $b\mapsto k(b,0)$ and $z\mapsto (d(z))_1$ is exact at $C$,
where the subscript denotes the first coordinate.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.48, printed p. 151, for the signed endpoint
difference. The abelian-group cancellation in this block presentation is derived here. -/
lemma exact_at_union (hk : Function.Exact (sides f g) k) (hd : Function.Exact k d)
    (hn : Function.Exact d (sides f' g')) : Function.Exact (inc k) (cut d) := by
  intro z; constructor
  · intro hz
    have ker := hn.apply_apply_eq_zero z
    rcases e : d z with ⟨v,w⟩; rw [e,ker_sides] at ker
    change (d z).1 = 0 at hz; rw [e] at hz; change v = 0 at hz
    have dz : d z = 0 := by rw [e,ker.1,hz]; simp
    obtain ⟨⟨b,a⟩,ha⟩ := (hd z).mp dz
    have k0 := hk.apply_apply_eq_zero (a,0)
    refine ⟨b+f a, ?_⟩; change k (b+f a,0) = z
    calc
      _ = k ((b,a) + sides f g (a,0)) := by congr 1; simp [sides_apply]
      _ = z := by rw [map_add,k0,add_zero,ha]
  · rintro ⟨b,rfl⟩; change (d (k (b,0))).1 = 0; rw [hd.apply_apply_eq_zero]; rfl

lemma exact_at_source (hn : Function.Exact d (sides f' g')) :
    Function.Exact (cut d) (f'-g') := by
  intro a; constructor
  · intro h; have hz : sides f' g' (a,-a) = 0 := (ker_sides ..).mpr ⟨rfl,h⟩
    obtain ⟨z,hz⟩ := (hn _).mp hz; exact ⟨z,congrArg Prod.fst hz⟩
  · rintro ⟨z,rfl⟩; have hz := hn.apply_apply_eq_zero z
    rcases e : d z with ⟨v,w⟩; rw [e,ker_sides] at hz
    change (f'-g') (d z).1 = 0; rw [e]; exact hz.2

end HomotopyCoequalizer.Cancellation

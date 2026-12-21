/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic

/-!
# Two prime-square congruence lattices without a common aligned basis

Each quotient is detected by a single surjective congruence. Any simultaneous
alignment would give a primitive basis direction in each lattice that survives
reduction modulo $p$. These directions cannot be different, by unimodularity;
they cannot be the same, by the two congruences modulo $p^2$.
-/

namespace MathlibExt.NumberTheory

private abbrev V := ℤ × ℤ
private def test (p : ℕ) (t : ℤ) : V →+ ZMod (p^2) where
  toFun v := ((v.2-t*v.1 : ℤ) : ZMod (p^2))
  map_zero' := by simp
  map_add' a b := by simp; ring
private abbrev combo (v w : V) (a b : ℤ) := (a*v.1+b*w.1,a*v.2+b*w.2)
private lemma memK {p : ℕ} (t : ℤ) (v : V) :
    v ∈ (test p t).ker ↔ (p:ℤ)^2 ∣ v.2-t*v.1 := by
  change ((v.2-t*v.1:ℤ):ZMod (p^2))=0 ↔ _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow]
private lemma axis {p : ℕ} (pr : Nat.Prime p) (t : ℤ) (v w : V) (r s : ℤ)
    (aligned : ∀ X, X ∈ (test p t).ker ↔ ∃ i j : ℤ, X = combo v w (r * i) (s * j)) :
    ∃ u : V, (u=v ∨ u=w) ∧ ¬(p:ℤ)∣u.1 ∧ (p:ℤ)^2∣u.2-t*u.1 := by
  have prime : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp pr
  have pick (u : V) (n : ℤ) (h : ¬(p:ℤ)∣n*u.1) (mem : (n*u.1,n*u.2)∈(test p t).ker) :
      ¬(p:ℤ)∣u.1 ∧ (p:ℤ)^2∣u.2-t*u.1 := by
    have nc : ¬(p:ℤ)∣n := fun d ↦ h (d.mul_right _)
    have cop := (prime.irreducible.isRelPrime_iff_not_dvd.mpr nc).isCoprime
    refine ⟨fun d ↦ h (d.mul_left _),cop.pow_left.dvd_of_dvd_mul_left ?_⟩
    rw [memK] at mem
    simpa [mul_sub,mul_left_comm,mul_comm,mul_assoc] using mem
  have base : ((1,t):V)∈(test p t).ker := by rw [memK]; simp
  obtain ⟨i,j,eq⟩ := (aligned _).mp base
  have x : 1=r*i*v.1+s*j*w.1 := congrArg Prod.fst eq
  by_cases h : (p:ℤ)∣r*v.1
  · have no : ¬(p:ℤ)∣s*w.1 := by
      intro hw; apply prime.not_dvd_one; rw [x]
      simpa [mul_right_comm] using dvd_add (h.mul_right i) (hw.mul_right j)
    refine ⟨w,Or.inr rfl,pick w s no ((aligned _).mpr ⟨0,1,by simp [combo]⟩)⟩
  · exact ⟨v,Or.inl rfl,pick v r h ((aligned _).mpr ⟨1,0,by simp [combo]⟩)⟩

/-- **Two index-prime-square lattices with cyclic quotients need not share a Smith basis.**
Let $p$ be a prime. There are subgroups $L_t$ of $\mathbb Z^2$, one for every integer $t$,
such that $(x,y)\in L_t$ exactly when $p^2\mid y-tx$, and for every integer $t$ the quotient
$\mathbb Z^2/L_t$ is isomorphic as an additive group to $\mathbb Z/p^2\mathbb Z$. For the two
slopes $t=0$ and $t=p$ there is no common basis: there are no $v,w\in\mathbb Z^2$ with
$v_1w_2-v_2w_1$ a unit (that is, $\pm1$) such that for each $t\in\{0,p\}$ some integers
$r,s$, which may differ between the two slopes, make $L_t$ exactly the set of the vectors
$i\,r\,v+j\,s\,w$ with $i,j\in\mathbb Z$.

Source: Keith Conrad, *Simultaneously aligned bases*, Example 1, pp. 1–2,
<https://kconrad.math.uconn.edu/blurbs/linmultialg/alignedbases.pdf>, for the pair of
lattices $L_0$, $L_p$ without a common aligned basis, here specialized from a principal
ideal domain to the integers. The membership and quotient clauses for an arbitrary integer
slope $t$ are derived here. -/
public theorem incompatible_prime_square_lattices (p : ℕ) (hp : p.Prime) :
    ∃ L : ℤ → AddSubgroup (ℤ × ℤ),
      (∀ t (x y : ℤ), (x,y) ∈ L t ↔ (p:ℤ)^2 ∣ y-t*x) ∧
      (∀ t, Nonempty (((ℤ × ℤ) ⧸ L t) ≃+ ZMod (p^2))) ∧
      ¬∃ v w : ℤ × ℤ, IsUnit (v.1*w.2-v.2*w.1) ∧ ∀ t ∈ ({0,(p:ℤ)} : Set ℤ),
        ∃ r s : ℤ, ∀ X : ℤ × ℤ, X ∈ L t ↔ ∃ i j : ℤ,
          X=(r*i*v.1+s*j*w.1,r*i*v.2+s*j*w.2) := by
  refine ⟨fun t ↦ (test p t).ker,fun t x y ↦ memK t (x,y),fun t ↦ ?_,?_⟩
  · apply Nonempty.intro; apply QuotientAddGroup.quotientKerEquivOfSurjective; intro z
    obtain ⟨n,hn⟩ := ZMod.intCast_surjective z
    exact ⟨(0,n),by simpa [test] using hn⟩
  · rintro ⟨v,w,det,H⟩; obtain ⟨r,s,h⟩ := H 0 (by simp)
    obtain ⟨r',s',h'⟩ := H (p:ℤ) (by simp)
    obtain ⟨u,hu,xu,yu⟩ := axis hp 0 v w r s h
    obtain ⟨l,hl,xl,yl⟩ := axis hp p v w r' s' h'
    simp only [zero_mul,sub_zero] at yu
    have pp : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
    have notdet : ¬(p:ℤ)∣v.1*w.2-v.2*w.1 := fun d ↦ pp.not_isUnit (isUnit_of_dvd_unit d det)
    have dy := (dvd_pow_self (p:ℤ) (by decide : 2≠0)).trans yu
    have dl : (p:ℤ)∣l.2 := by
      convert dvd_add ((dvd_pow_self (p:ℤ) (by decide : 2≠0)).trans yl)
        (dvd_mul_right (p:ℤ) l.1) using 1; ring
    have same : u≠l := by
      rintro rfl; obtain ⟨k,e⟩ := dvd_sub yu yl
      apply xu; refine ⟨k,?_⟩; apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero : (p:ℤ)≠0)
      linear_combination e
    rcases hu with rfl|rfl <;> rcases hl with rfl|rfl
    · exact same rfl
    · exact notdet (dvd_sub (dl.mul_left _) (dy.mul_right _))
    · exact notdet (dvd_sub (dy.mul_left _) (dl.mul_right _))
    · exact same rfl

end MathlibExt.NumberTheory

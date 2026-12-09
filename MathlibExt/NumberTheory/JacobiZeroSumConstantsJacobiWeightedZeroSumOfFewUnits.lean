/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.JacobiAgreementCoprimeLift
import MathlibExt.NumberTheory.JacobiKernelLift
import MathlibExt.NumberTheory.UnitWeightedZeroSumPrimePower

/-!
# Jacobi-weighted zero sums with at most one unit term

For an odd squarefree modulus, a sequence with at least two terms coprime to each prime
factor and at most one unit term has a Jacobi-symbol-one weighted zero sum using every term.
CRT combines unit weights, a common scaling normalizes the possible unit term's coefficient,
and a Jacobi-kernel lift adjusts each nonunit term's coefficient without changing its product.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to
the Jacobi Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7
(arXiv:2111.14477), Lemma 21.
-/

namespace MetaMathlibExt

private theorem unit_weights_crt (n k : ℕ) (hn : Odd n) (x : Fin k → ZMod n)
    (h2 : ∀ p ∈ n.primeFactors,
      2 ≤ (Finset.univ.filter fun i => Nat.Coprime (x i).val p).card) :
    ∃ a : Fin k → ZMod n, (∀ i, IsUnit (a i)) ∧ ∑ i, a i * x i = 0 := by
  classical
  have : NeZero n := ⟨hn.pos.ne'⟩
  let e := ZMod.equivPi n hn.pos.ne'
  have local_weights (p : n.primeFactors) :
      ∃ a : Fin k → ZMod (p.val ^ n.factorization p.val),
        (∀ i, IsUnit (a i)) ∧ ∑ i, a i * e (x i) p = 0 := by
    have hp := Nat.prime_of_mem_primeFactors p.property
    have hpn := Nat.dvd_of_mem_primeFactors p.property
    have hr := hp.factorization_pos_of_dvd hn.pos.ne' hpn
    let f := ZMod.castHom (Nat.ordProj_dvd n p.val) (ZMod (p.val ^ n.factorization p.val))
    have hef : ∀ z : ZMod n, e z p = f z := fun z ↦
      congrArg (fun g : ZMod n →+* ZMod (p.val ^ n.factorization p.val) => g z)
        (Subsingleton.elim
          ((Pi.evalRingHom (fun p : n.primeFactors => ZMod (p.val ^ n.factorization p.val)) p).comp
            e.toRingHom) f)
    have hcard : 2 ≤ (Finset.univ.filter fun i => Nat.Coprime (e (x i) p).val p.val).card := by
      refine (h2 p.val p.property).trans (Finset.card_mono ?_)
      intro i hi
      have hcop := (Finset.mem_filter.mp hi).2
      have hu : IsUnit (e (x i) p) := by
        rw [hef, ← ZMod.natCast_zmod_val (x i), map_natCast]
        exact (ZMod.isUnit_iff_coprime _ _).mpr (hcop.pow_right _)
      have hv : Nat.Coprime (e (x i) p).val (p.val ^ n.factorization p.val) := by
        simpa only [IsUnit.unit_spec] using ZMod.val_coe_unit_coprime hu.unit
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hv.coprime_dvd_right (dvd_pow_self p.val hr.ne')⟩
    exact unit_weighted_zero_sum_prime_power p.val (n.factorization p.val) k hp
      (hn.ne_two_of_dvd_nat hpn) (fun i => e (x i) p) hcard
  choose a ha hsum using local_weights
  refine ⟨fun i => e.symm (fun p => a p i), ?_, ?_⟩
  · intro i
    exact (Pi.isUnit_iff.mpr (fun p => ha p i)).map e.symm.toMonoidHom
  · apply e.injective
    ext p
    simpa only [map_sum, map_mul, RingEquiv.apply_symm_apply, Finset.sum_apply,
      Pi.mul_apply, map_zero, Pi.zero_apply] using hsum p

private theorem jacobi_weight_for_nonunit (n : ℕ) (hn : Odd n) (hsf : Squarefree n)
    (x u : ZMod n) (hx : ¬ IsUnit x) (hu : IsUnit u) :
    ∃ a ∈ jacobiOneSet n, a * x = u * x := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hcop : ¬ Nat.Coprime x.val n := by
    intro h
    apply hx
    simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime x.val n).mpr h
  obtain ⟨p, hp, hpx, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
  have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpn
  have hpm : Nat.Coprime p (n / p) := Nat.coprime_of_squarefree_mul (hmul.symm ▸ hsf)
  have hns : ¬ IsSquare p := by
    intro h
    have hd : p ∣ 1 := hp.squarefree.dvd_of_isSquare_mul (by simpa using h)
    exact hp.ne_one (Nat.dvd_one.mp hd)
  let e := ZMod.ringEquivCongr hmul
  let f := ZMod.castHom hpn (ZMod p)
  let g := ZMod.castHom (Nat.div_dvd_of_dvd hpn) (ZMod (n / p))
  obtain ⟨a, ha, hag⟩ := units_subset_image_jacobi_kernel p (n / p) (hmul.symm ▸ hn)
    hns hpm (g u) (hu.map g.toMonoidHom)
  have hge : ∀ z : ZMod (p * (n / p)), g (e z) =
      ZMod.castHom (dvd_mul_left (n / p) p) (ZMod (n / p)) z := fun z ↦
    congrArg (fun h : ZMod (p * (n / p)) →+* ZMod (n / p) => h z)
      (Subsingleton.elim (g.comp e.toRingHom)
        (ZMod.castHom (dvd_mul_left (n / p) p) (ZMod (n / p))))
  refine ⟨e a, ⟨ha.1.map e.toMonoidHom, ?_⟩, ?_⟩
  · simpa only [e, ZMod.ringEquivCongr_val, hmul] using ha.2
  · let crt := e.symm.trans (ZMod.chineseRemainder hpm)
    have hcrt : crt.toRingHom = f.prod g := Subsingleton.elim _ _
    apply crt.injective
    change crt.toRingHom (e a * x) = crt.toRingHom (u * x)
    rw [hcrt]
    apply Prod.ext
    · have hfx : f x = 0 := by
        rw [← ZMod.natCast_zmod_val x, map_natCast]
        exact (ZMod.natCast_eq_zero_iff x.val p).mpr hpx
      change f (e a * x) = f (u * x)
      simp only [map_mul, hfx, mul_zero]
    · change g (e a * x) = g (u * x)
      simp only [map_mul, hge, hag]

@[expose] public section

set_option quotPrecheck false in
/-- `x : Fin k → ZMod n` is an `A`-weighted zero-sum sequence. -/
local notation "IsWeightedZeroSum" n:max k:max A:max x:max =>
  ∃ a : Fin k → ZMod n, (∀ i, a i ∈ A) ∧ ∑ i, a i * x i = 0

open Classical in
/-- **Few unit terms force a Jacobi-weighted zero sum.** Let $n$ be an odd squarefree natural
number, $\mathbb{Z}_n = \mathbb{Z}/n\mathbb{Z}$, and $S(n)$ the set of units $u$ of $\mathbb{Z}_n$
whose Jacobi symbol $(a/n)$ is $1$, where $0 \le a < n$ is the representative of $u$. Let
$(x_1, \dots, x_k)$ be a sequence in $\mathbb{Z}_n$, and call $x_i$ coprime to a prime $p$ when its
representative in $\{0, \dots, n-1\}$ is. Suppose that for every prime divisor $p$ of $n$ at least
two indices $i$ have $x_i$ coprime to $p$, and that at most one index $i$ has $x_i$ a unit. Then
there are $a_1, \dots, a_k \in S(n)$ with $a_1 x_1 + \dots + a_k x_k = 0$, that is, the sequence
is an $S(n)$-weighted zero-sum sequence.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to
the Jacobi Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7, Lemma 21
(`jis-2024-24.1.7-lem-21`). -/
public theorem jacobi_weighted_zero_sum_of_few_units (n k : ℕ) (hn : Odd n)
    (hsf : Squarefree n) (x : Fin k → ZMod n)
    (h2 : ∀ p ∈ n.primeFactors, 2 ≤ (Finset.univ.filter fun i => Nat.Coprime (x i).val p).card)
    (h1 : (Finset.univ.filter fun i => IsUnit (x i)).card ≤ 1) :
    IsWeightedZeroSum n k (jacobiOneSet n) x := by
  obtain ⟨u, hu, hsum⟩ := unit_weights_crt n k hn x h2
  have normalized : ∃ b : Fin k → ZMod n, (∀ i, IsUnit (b i)) ∧
      (∑ i, b i * x i = 0) ∧ ∀ i, IsUnit (x i) → b i = 1 := by
    by_cases h : ∃ j, IsUnit (x j)
    · obtain ⟨j, hj⟩ := h
      let c := (hu j).unit⁻¹
      refine ⟨fun i => (c : ZMod n) * u i, fun i => c.isUnit.mul (hu i), ?_, ?_⟩
      · simp only [mul_assoc, ← Finset.mul_sum, hsum, mul_zero]
      · intro i hi
        have hij : i = j := Finset.card_le_one.mp h1 i
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩) j
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
        subst i
        simpa only [Units.val_mul, IsUnit.unit_spec, Units.val_one] using
          congrArg (Units.val : (ZMod n)ˣ → ZMod n) (inv_mul_cancel (hu j).unit)
    · exact ⟨u, hu, hsum, fun i hi => False.elim (h ⟨i, hi⟩)⟩
  obtain ⟨b, hb, hbsum, hbunit⟩ := normalized
  have weights (i : Fin k) : ∃ a ∈ jacobiOneSet n, a * x i = b i * x i := by
    by_cases hi : IsUnit (x i)
    · refine ⟨1, ⟨isUnit_one, ?_⟩, ?_⟩
      · rw [ZMod.val_one_eq_one_mod, Int.natCast_mod, ← jacobiSym.mod_left]
        exact jacobiSym.one_left n
      · rw [hbunit i hi]
    · exact jacobi_weight_for_nonunit n hn hsf (x i) (b i) hi (hb i)
  choose a ha hax using weights
  refine ⟨a, ha, ?_⟩
  simpa only [hax] using hbsum

end

end MetaMathlibExt

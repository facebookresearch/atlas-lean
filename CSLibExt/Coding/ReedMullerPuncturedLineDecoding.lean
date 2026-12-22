/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Coding.QaryReedMuller
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Probability.Distributions.Uniform
import Mathlib.RingTheory.Polynomial.Basic

/-! # Reed–Muller local decoding from punctured lines -/

public section

namespace Cslib.CodingTheory.ReedMuller

open MeasureTheory Finset

private theorem exists_line_restriction {F : Type*} [Field F] {m d : ℕ}
    {f : (Fin m → F) → F} (hf : f ∈ code F (Fin m) d) (x v : Fin m → F) :
    ∃ g : Polynomial F, g.natDegree ≤ d ∧ ∀ t : F, g.eval t = f (x + t • v) := by
  obtain ⟨p, hp, hval⟩ := mem_code_iff.mp hf
  let L (i : Fin m) := Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X
  have hL (i : Fin m) : (L i).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
  refine ⟨MvPolynomial.aeval L p, by simpa using MvPolynomial.aeval_natDegree_le p hp L hL, ?_⟩
  intro t
  rw [← hval]
  have hcomp : (Polynomial.evalRingHom t).comp (MvPolynomial.aeval L).toRingHom =
      MvPolynomial.eval (x + t • v) := by
    apply MvPolynomial.ringHom_ext
    · simp [Polynomial.algebraMap_eq]
    · intro i
      change Polynomial.eval t (MvPolynomial.aeval L (MvPolynomial.X i)) =
        MvPolynomial.eval (x + t • v) (MvPolynomial.X i)
      rw [MvPolynomial.aeval_X, MvPolynomial.eval_X]
      change Polynomial.eval t (Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) = _
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  exact RingHom.congr_fun hcomp p

/-- **Local decoding from a punctured line.** Let $F$ be a finite field of order $q$ and let
$m,d$ be natural numbers with $d<q-1$. At each $x\in F^m$, choose a direction $v$ uniformly
among all of $F^m$, including zero, with every event measurable. For any received word $w$,
the $q-1$ values $w(x+tv)$ at nonzero parameters $t$ determine a unique polynomial $h$ of
degree at most $q-2$ that agrees with these values. If $w$ differs on at most a fraction
$\delta$ of the points from an evaluation word $f$ of total degree at most $d$, then $h(0)=f(x)$
with probability at least $1-(q-1)\delta$.

Source: S. Yekhanin, [*Locally Decodable Codes*](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/LDC_now.pdf), Foundations and Trends in Theoretical Computer Science 6(3) (2012), §2.2.1, Proposition 2.4 and its proof, pp. 11–12; the version with all $q-1$ nonzero parameters, including the zero-dimensional and constant cases, is proved here. -/
theorem localDecodingFromPuncturedLines {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (m d : ℕ) (hd : d < Fintype.card F - 1) :
    letI : MeasurableSpace (Fin m → F) := ⊤
    let q := Fintype.card F
    let S := (Finset.univ : Finset F).erase 0
    let h := fun (w : (Fin m → F) → F) (x v : Fin m → F) =>
      Lagrange.interpolate S (fun t : F => t) (fun t => w (x + t • v))
    let decode := fun (w : (Fin m → F) → F) (x v : Fin m → F) => (h w x v).eval 0
    S.card = q - 1 ∧
    (∀ (w : (Fin m → F) → F) (x v : Fin m → F),
      (h w x v).degree ≤ (q - 2 : ℕ) ∧
      (∀ t : F, t ≠ 0 → (h w x v).eval t = w (x + t • v)) ∧
      (∀ g : Polynomial F, g.degree ≤ (q - 2 : ℕ) →
        (∀ t : F, t ≠ 0 → g.eval t = w (x + t • v)) → g = h w x v)) ∧
    (∀ f : (Fin m → F) → F, f ∈ code F (Fin m) d →
      ∀ (w : (Fin m → F) → F) (δ : ℝ), (hammingDist w f : ℝ) / (q : ℝ) ^ m ≤ δ →
        ∀ x : Fin m → F,
          1 - (q - 1 : ℕ) * δ ≤
            (Measure.uniformOfFinset (Finset.univ : Finset (Fin m → F))).real
              {v | decode w x v = f x}) := by
  classical
  let _ : MeasurableSpace (Fin m → F) := ⊤
  intro q S h decode
  have hS : S.card = q - 1 := by simp [S, q]
  have hinj : Set.InjOn (fun t : F ↦ t) S := Function.injective_id.injOn
  have hsmall : ((q - 2 : ℕ) : WithBot ℕ) < S.card := by
    exact_mod_cast (show q - 2 < S.card by rw [hS]; dsimp [q]; omega)
  have hinterp (w : (Fin m → F) → F) (x v : Fin m → F) :=
    Lagrange.degree_interpolate_le (fun t : F ↦ w (x + t • v)) hinj
  have huniq (w : (Fin m → F) → F) (x v : Fin m → F) (g : Polynomial F)
      (hg : g.degree ≤ (q - 2 : ℕ)) (he : ∀ t : F, t ≠ 0 → g.eval t = w (x + t • v)) :
      g = h w x v := Lagrange.eq_interpolate_of_eval_eq _ hinj (hg.trans_lt hsmall)
        (fun t ht ↦ he t (ne_of_mem_erase ht))
  refine ⟨hS, fun w x v ↦ ⟨?_, ?_, huniq w x v⟩, ?_⟩
  · simpa only [h, hS, Nat.sub_sub] using hinterp w x v
  · intro t ht
    exact Lagrange.eval_interpolate_at_node _ hinj (mem_erase.mpr ⟨ht, mem_univ _⟩)
  intro f hf w δ hδ x
  let err (t : F) := univ.filter fun v : Fin m → F ↦ w (x + t • v) ≠ f (x + t • v)
  let good (v : Fin m → F) := decode w x v = f x
  have hsub : (univ.filter fun v ↦ ¬good v) ⊆ S.biUnion err := by
    intro v hv
    by_contra hn
    apply (mem_filter.mp hv).2
    obtain ⟨g, hg, he⟩ := exists_line_restriction hf x v
    have hdeg : g.degree ≤ (q - 2 : ℕ) := by
      apply Polynomial.degree_le_of_natDegree_le
      exact hg.trans (by dsimp [q]; omega)
    have heq := huniq w x v g hdeg (fun t ht ↦ (he t).trans (by
      by_contra hne
      exact hn (mem_biUnion.mpr ⟨t, mem_erase.mpr ⟨ht, mem_univ _⟩,
        mem_filter.mpr ⟨mem_univ _, Ne.symm hne⟩⟩)))
    change (h w x v).eval 0 = f x
    simpa [← heq] using he 0
  have hcard (t : F) (ht : t ∈ S) : (err t).card = hammingDist w f := by
    let e := ((LinearEquiv.smulOfNeZero F (Fin m → F) t (ne_of_mem_erase ht)).toEquiv).trans
      (Equiv.addLeft x)
    exact Finset.card_equiv e fun v ↦ by simp [err, e]
  have hbad : (univ.filter fun v ↦ ¬good v).card ≤ S.card * hammingDist w f := calc
    _ ≤ (S.biUnion err).card := card_le_card hsub
    _ ≤ ∑ t ∈ S, (err t).card := card_biUnion_le
    _ = _ := (sum_congr rfl hcard).trans (by simp)
  have hall := card_filter_add_card_filter_not (s := univ) (p := good)
  have hn : Fintype.card (Fin m → F) = q ^ m := by simp [q]
  rw [card_univ, hn] at hall
  have htot : (q : ℝ) ^ m ≤ (univ.filter good).card + (q - 1 : ℕ) * (hammingDist w f : ℝ) := by
    rw [hS] at hbad
    exact_mod_cast (hall ▸ Nat.add_le_add_left hbad _ : q ^ m ≤ _)
  have hqpos : 0 < q := Fintype.card_pos
  have hpos : 0 < (q : ℝ) ^ m := pow_pos (by exact_mod_cast hqpos) _
  rw [Measure.real_def, Measure.uniformOfFinset_apply, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, card_univ, hn, Nat.cast_pow, le_div_iff₀ hpos]
  have hmul := mul_le_mul_of_nonneg_left ((div_le_iff₀ hpos).mp hδ) (Nat.cast_nonneg (q - 1))
  calc
    _ ≤ ((univ.filter good).card : ℝ) := by linarith only [htot, hmul]
    _ = _ := by
      congr 2
      ext v
      simp [good]

end Cslib.CodingTheory.ReedMuller

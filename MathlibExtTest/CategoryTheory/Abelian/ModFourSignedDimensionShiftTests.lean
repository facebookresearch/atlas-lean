/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.CategoryTheory.Abelian.ModFourAllPositiveExtTests
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# The native signed dimension shift on the original Mod Four Ext classes

Let $R=\mathbb Z/4$, $M=\mathbb Z/2$ with its quotient action, and let
$S=(M\xrightarrow{i}R\xrightarrow{\rho}M)$ be the proved short exact self-extension,
with $i(1)=2$. Its actual Yoneda class supplies nonzero classes
$e_{n+1}\in\operatorname{Ext}^{n+1}_R(M,M)$ in every positive degree.

The native contravariant connecting map includes $(-1)^{n+2}$, but this sign fixes
$e_{n+2}$ because the target module kills scalar two. Thus this same signed map
sends the actual $e_{n+1}$ to the actual nonzero $e_{n+2}$. The client retains the
original self-extension, native connecting map, and positive-degree input class.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MathlibExtTest.ModFourAllPositiveExt

namespace MathlibExtTest.ModFourSignedDimensionShift

/-- **Each original positive Mod Four Ext class equals its own negative.**
For $R=\mathbb Z/4$, quotient module $M=\mathbb Z/2$ with reduction action,
$n:\mathbb N$ and $e\in\operatorname{Ext}^n_R(M,M)$, one has $-e=e$.
This follows from the original target annihilator $2\cdot e=0$.

Source: derived here. -/
lemma ext_neg_eq_self (n : ℕ) (e : Ext M M n) : -e = e := by
  have h : e + e = 0 := by simpa only [two_smul] using two_ext_eq_zero n e
  exact (neg_eq_iff_add_eq_zero).2 h

/-- **The native signed connecting map sends the actual class to its next nonzero iterate.**
For $R=\mathbb Z/4$ and quotient module $M=\mathbb Z/2$, let $hS$ certify the
original short exact $S=(M\xrightarrow{i}R\xrightarrow{\rho}M)$ with $i(1)=2$.
Define $e_1=[S]$, $e_{r+2}=[S];e_{r+1}$. For every $n:\mathbb N$,
$\delta_S^{n+1,n+2}(e_{n+1})=e_{n+2}$, including the native sign $(-1)^{n+2}$.

Source: derived here. -/
lemma signed_delta_higherExtClass (n : ℕ) :
    Ext.δ hS (n + 1) (n + 2) (by omega) (higherExtClass n) = higherExtClass (n + 1) := by
  have hnext : hS.extClass.comp (higherExtClass n) (by omega) =
      higherExtClass (n + 1) := rfl
  rw [Ext.δ_apply, hnext]
  obtain h | h := Int.units_eq_one_or (Int.negOnePow (n + 2))
  · simp only [h, one_smul]
  · simpa only [h, Units.smul_def, neg_one_smul] using
      ext_neg_eq_self (n + 2) (higherExtClass (n + 1))

/-- **The original signed dimension shift has an actual nonzero value in every positive degree.**
For the same $R,M,S,hS$ and classes $e_{n+1}$, the actual native connecting value
$\delta_S^{n+1,n+2}(e_{n+1})$ is nonzero for all $n:\mathbb N$.
No exactness or injectivity of a derived comparison is assumed.

Here $R=\operatorname{ZMod}(4)$, $M=\operatorname{ZMod}(2)$ has the actual quotient $R$-action
through reduction $\rho$, and $hS$ certifies $S=(M\xrightarrow{i}R\xrightarrow{\rho}M)$ with
$i(1)=2$. Set $e_1=[S]$, $e_{r+2}=[S];e_{r+1}$ for $r:\mathbb N$. The connecting map is the
native signed $\delta_S^{n+1,n+2}$ with coefficient $(-1)^{n+2}$; integer scalar actions are on
its actual Ext group.

Source: derived here. -/
lemma signed_delta_higherExtClass_ne_zero (n : ℕ) :
    Ext.δ hS (n + 1) (n + 2) (by omega) (higherExtClass n) ≠ 0 := by
  rw [signed_delta_higherExtClass]
  exact higherExtClass_ne_zero (n + 1)

/-- **The same signed connecting value is killed by the original integer scalar two.**
For $R=\mathbb Z/4$, $M=\mathbb Z/2$, the original self-extension $S$ and
$n:\mathbb N$, $2\cdot\delta_S^{n+1,n+2}(e_{n+1})=0$ in the additive Ext group.

Here $R=\operatorname{ZMod}(4)$, $M=\operatorname{ZMod}(2)$ has the actual quotient $R$-action
through reduction $\rho$, and $hS$ certifies $S=(M\xrightarrow{i}R\xrightarrow{\rho}M)$ with
$i(1)=2$. Set $e_1=[S]$, $e_{r+2}=[S];e_{r+1}$ for $r:\mathbb N$. The connecting map is the
native signed $\delta_S^{n+1,n+2}$ with coefficient $(-1)^{n+2}$; integer scalar actions are on
its actual Ext group.

Source: derived here. -/
lemma two_signed_delta_higherExtClass (n : ℕ) :
    (2 : ℤ) • Ext.δ hS (n + 1) (n + 2) (by omega) (higherExtClass n) = 0 := by
  exact two_ext_eq_zero (n + 2) _

/-- **The same nonzero signed connecting value is fixed by the integer scalar three.**
For $R=\mathbb Z/4$, $M=\mathbb Z/2$, the original self-extension $S$ and
$n:\mathbb N$, $3\cdot\delta_S^{n+1,n+2}(e_{n+1})=\delta_S^{n+1,n+2}(e_{n+1})$.

Here $R=\operatorname{ZMod}(4)$, $M=\operatorname{ZMod}(2)$ has the actual quotient $R$-action
through reduction $\rho$, and $hS$ certifies $S=(M\xrightarrow{i}R\xrightarrow{\rho}M)$ with
$i(1)=2$. Set $e_1=[S]$, $e_{r+2}=[S];e_{r+1}$ for $r:\mathbb N$. The connecting map is the
native signed $\delta_S^{n+1,n+2}$ with coefficient $(-1)^{n+2}$; integer scalar actions are on
its actual Ext group.

Source: derived here. -/
lemma three_signed_delta_higherExtClass (n : ℕ) :
    (3 : ℤ) • Ext.δ hS (n + 1) (n + 2) (by omega) (higherExtClass n) =
      Ext.δ hS (n + 1) (n + 2) (by omega) (higherExtClass n) := by
  exact three_ext_eq_self (n + 2) _

end MathlibExtTest.ModFourSignedDimensionShift

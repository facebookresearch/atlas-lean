/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedCoyoneda
public import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Tactic

/-!
# Nonzero Ext in every positive degree over the original mod-four ring

Let $R=\mathbb Z/4$ and $M=\mathbb Z/2$ with its actual quotient $R$-module
structure. The original sequence $0\to M\xrightarrow{2}R\to M\to0$ is
short exact with projective middle object. Its native Ext class is nonzero:
a splitting would send the embedded two to the identity value one, whereas
every $R$-linear map $R\to M$ kills two.

Composition with this same Ext class preserves nonzeroness in every positive
degree, by native Ext exactness and vanishing for the projective middle
object. Thus $\operatorname{Ext}^{n+1}_R(M,M)$ has an actual nonzero class
for each $n$. The existing canonical all-degree derived-Coyoneda comparison
gives a nonzero class in the original $R^{n+1}\operatorname{Hom}_R(M,-)(M)$.
Scalar two kills these classes and scalar three fixes them.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace MathlibExtTest.ModFourAllPositiveExt

/-- **The original ring with a nonzero square-zero coefficient.**
The definition fixes $R=\operatorname{ZMod}(4)$; multiplication is that of this residue ring.

$R=\mathbb Z/4$ and $2^2=0$ in $R$.

Source: derived here. -/
abbrev R := ZMod 4

/-- **The actual quotient coefficient ring.**
Let $R=\mathbb Z/4$. The definition fixes $M_0=\operatorname{ZMod}(2)$, the quotient ring used
below.

$M_0=\mathbb Z/2$.

Source: derived here. -/
abbrev M₀ := ZMod 2

/-- **The original mod-two quotient of the mod-four ring.**
Let $R=\mathbb Z/4$, $M_0=\mathbb Z/2$, and $\rho:R\to M_0$ be reduction. The result is the ring
homomorphism $\rho:\operatorname{ZMod}(4)\to\operatorname{ZMod}(2)$.

$\rho:R\to M_0$ is the native quotient ring homomorphism.

Source: derived here. -/
def ringMap : R →+* M₀ := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

local instance originalQuotientAlgebra : Algebra R M₀ := ringMap.toAlgebra

/-- **The actual small module category.**
Let $R=\mathbb Z/4$, $M_0=\mathbb Z/2$, and $\rho:R\to M_0$ be reduction. Give $M_0$ its
quotient $R$-algebra structure. The definition is $C=\operatorname{ModuleCat}^{0}_R$.

$C=\operatorname{ModuleCat}_R$.

Source: derived here. -/
abbrev C := ModuleCat.{0} R

/-- **The original quotient module.**
Let $R=\mathbb Z/4$, $M_0=\mathbb Z/2$, and $\rho:R\to M_0$ be reduction. The action is through
$\rho$; put $C=\operatorname{ModuleCat}^{0}_R$, $M=\operatorname{ModuleCat.of}_R(M_0)$ and
$P=\operatorname{ModuleCat.of}_R(R)$. Thus the underlying module of $M$ is $M_0$ with action
$r\cdot m=\rho(r)m$.

$M$ is $M_0$ with its actual $R$-module structure.

Source: derived here. -/
abbrev M : C := ModuleCat.of R M₀

/-- **The original free middle object.**
Let $R=\mathbb Z/4$, $M_0=\mathbb Z/2$, and $\rho:R\to M_0$ be reduction. The action is through
$\rho$; put $C=\operatorname{ModuleCat}^{0}_R$, $M=\operatorname{ModuleCat.of}_R(M_0)$ and
$P=\operatorname{ModuleCat.of}_R(R)$. The object $P$ is the regular module with action $r\cdot
s=rs$.

$P=R$ is a rank-one free $R$-module.

Source: derived here. -/
abbrev P : C := ModuleCat.of R R

/-- **The original integer-to-mod-four double map.**
Let $R=\mathbb Z/4$. This is the additive map $\mathbb Z\to R$, $z\mapsto(2:R)(z:R)$; its value
at $2$ is $0$.

$z\mapsto2z$ is additive
and kills the integer two.

Source: derived here. -/
def integerDouble : ℤ →+ R where
  toFun z := (2 : R) * (z : R)
  map_zero' := by simp
  map_add' a b := by simp [mul_add]

/-- **The original double map descends through mod two.**
Let $R=\mathbb Z/4$, $M_0=\mathbb Z/2$, and $\rho:R\to M_0$ be reduction. The map $d:M_0\to_+R$
is induced by $z\mapsto2(z:R)$, which vanishes on $2\mathbb Z$.

$d:M_0\to R$ is the native additive lift with $d(1)=2$.

Source: derived here. -/
def doubleAdd : M₀ →+ R := ZMod.lift 2 ⟨integerDouble, by norm_num [integerDouble]⟩

/-- **The actual double map retains every original integer coordinate.**
Let $R=\mathbb Z/4$, $M_0=\mathbb Z/2$, and $\rho:R\to M_0$ be reduction. Let $d:M_0\to_+R$ be
induced by integer doubling and let $z:\mathbb Z$. The two bars in $d(\bar z)=2\bar z$ denote
residues in $M_0$ and $R$, respectively.

$d(\bar z)=2\bar z$ in the mod-four target.

Source: derived here. -/
lemma doubleAdd_intCast (z : ℤ) : doubleAdd (z : M₀) = (2 : R) * (z : R) :=
  ZMod.lift_coe _ _ _

/-- **The original double map is linear for the actual quotient action.**
Let $R=\mathbb Z/4$, $M_0=\mathbb Z/2$, and $\rho:R\to M_0$ be reduction. Use the quotient
$R$-action on $M_0$, and let $d:M_0\to_+R$ be induced by doubling. For $r:R$ and $m:M_0$, the
result is $d(r\cdot m)=r\cdot d(m)$.

$d(rm)=r d(m)$ for $r\in R,m\in M_0$.

Source: derived here. -/
lemma doubleAdd_smul (r : R) (m : M₀) : doubleAdd (r • m) = r • doubleAdd m := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective r
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective m
  change doubleAdd (ringMap (a : R) * (b : M₀)) = (a : R) * doubleAdd (b : M₀)
  rw [map_intCast, ← Int.cast_mul, doubleAdd_intCast, doubleAdd_intCast, Int.cast_mul]
  ring

/-- **The original injection of the quotient module.**
Let $R=\mathbb Z/4$, $M_0=\mathbb Z/2$, and $\rho:R\to M_0$ be reduction. The action is through
$\rho$; put $C=\operatorname{ModuleCat}^{0}_R$, $M=\operatorname{ModuleCat.of}_R(M_0)$ and
$P=\operatorname{ModuleCat.of}_R(R)$. With $d:M_0\to_+R$ induced by doubling, the result is
$i:M\to P$, $i(m)=d(m)$, with its proved $R$-linearity.

$i:M\to P$ is the
actual $R$-linear map represented by $d$.

Source: derived here. -/
def i : M ⟶ P := ModuleCat.ofHom
  { toFun := doubleAdd
    map_add' := doubleAdd.map_add
    map_smul' := doubleAdd_smul }

/-- **The actual injection takes one to the nonzero element two.**
Let $R=\mathbb Z/4$, $M_0=\mathbb Z/2$, and $\rho:R\to M_0$ be reduction. The action is through
$\rho$; put $C=\operatorname{ModuleCat}^{0}_R$, $M=\operatorname{ModuleCat.of}_R(M_0)$ and
$P=\operatorname{ModuleCat.of}_R(R)$. Use $i:M\to P$ with $i(1)=2$ and $p:P\to M$, $p=\rho$. The
displayed equality is in the underlying ring $R$.

$i(1)=2$.

Source: derived here. -/
@[simp]
lemma i_one : i (1 : M₀) = (2 : R) := doubleAdd_intCast 1

/-- **The actual quotient projection.**
Let $R=\mathbb Z/4$, $M_0=\mathbb Z/2$, and $\rho:R\to M_0$ be reduction. The action is through
$\rho$; put $C=\operatorname{ModuleCat}^{0}_R$, $M=\operatorname{ModuleCat.of}_R(M_0)$ and
$P=\operatorname{ModuleCat.of}_R(R)$. The result is the $R$-linear map $p:P\to M$ with
$p(r)=\rho(r)$.

$p:P\to M$ is the native linear
map underlying the original quotient algebra homomorphism.

Source: derived here. -/
def p : P ⟶ M := ModuleCat.ofHom (Algebra.linearMap R M₀)

/-- **The quotient retains the original integer residues.**
Let $R=\mathbb Z/4$, $M_0=\mathbb Z/2$, and $\rho:R\to M_0$ be reduction. The action is through
$\rho$; put $C=\operatorname{ModuleCat}^{0}_R$, $M=\operatorname{ModuleCat.of}_R(M_0)$ and
$P=\operatorname{ModuleCat.of}_R(R)$. Use $i:M\to P$ with $i(1)=2$ and $p:P\to M$, $p=\rho$. For
$z:\mathbb Z$, the result equates $p(z:R)$ with $(z:M_0)$.

$p(\bar z)=\bar z\pmod2$.

Source: derived here. -/
@[simp]
lemma p_intCast (z : ℤ) : p (z : R) = (z : M₀) := map_intCast ringMap z

/-- **The original injection is mono.**
Let $R=\mathbb Z/4$, $M_0=\mathbb Z/2$, and $\rho:R\to M_0$ be reduction. The action is through
$\rho$; put $C=\operatorname{ModuleCat}^{0}_R$, $M=\operatorname{ModuleCat.of}_R(M_0)$ and
$P=\operatorname{ModuleCat.of}_R(R)$. Use $i:M\to P$ with $i(1)=2$ and $p:P\to M$, $p=\rho$. The
result is $\operatorname{Mono}(i)$, earned from injectivity of the underlying two-element map.

Its actual mod-two values map to zero and two.

Source: derived here. -/
instance i_mono : Mono i := by
  apply (ModuleCat.mono_iff_injective i).2
  intro a b h
  fin_cases a <;> fin_cases b <;> norm_num at h ⊢

/-- **The original quotient projection is epi.**
Let $R=\mathbb Z/4$, $M_0=\mathbb Z/2$, and $\rho:R\to M_0$ be reduction. The action is through
$\rho$; put $C=\operatorname{ModuleCat}^{0}_R$, $M=\operatorname{ModuleCat.of}_R(M_0)$ and
$P=\operatorname{ModuleCat.of}_R(R)$. Use $i:M\to P$ with $i(1)=2$ and $p:P\to M$, $p=\rho$. The
result is $\operatorname{Epi}(p)$, earned from surjectivity of reduction.

The native quotient ring homomorphism
is surjective on the original underlying modules.

Source: derived here. -/
instance p_epi : Epi p :=
  (ModuleCat.epi_iff_surjective p).2 (ZMod.castHom_surjective (by decide : 2 ∣ 4))

/-- **The two original maps have zero composite.**
Let $R=\mathbb Z/4$, $M_0=\mathbb Z/2$, and $\rho:R\to M_0$ be reduction. The action is through
$\rho$; put $C=\operatorname{ModuleCat}^{0}_R$, $M=\operatorname{ModuleCat.of}_R(M_0)$ and
$P=\operatorname{ModuleCat.of}_R(R)$. Use $i:M\to P$ with $i(1)=2$ and $p:P\to M$, $p=\rho$. The
equation is equality of module morphisms $i;p=0:M\to M$.

$i;p=0$.

Source: derived here. -/
lemma i_p : i ≫ p = 0 := by
  ext m
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective m
  change ringMap (doubleAdd (z : M₀)) = 0
  rw [doubleAdd_intCast, map_mul, map_intCast]
  norm_num

/-- **The actual original self-extension.**
Let $R=\mathbb Z/4$, $M_0=\mathbb Z/2$, and $\rho:R\to M_0$ be reduction. The action is through
$\rho$; put $C=\operatorname{ModuleCat}^{0}_R$, $M=\operatorname{ModuleCat.of}_R(M_0)$ and
$P=\operatorname{ModuleCat.of}_R(R)$. Use $i:M\to P$ with $i(1)=2$ and $p:P\to M$, $p=\rho$. The
proved equation $i;p=0$ defines the short complex $S$.

$S=(M\xrightarrow{i}P\xrightarrow{p}M)$.

Source: derived here. -/
def S : ShortComplex C := ShortComplex.mk i p i_p

/-- **The original self-extension is exact.**
Let $R=\mathbb Z/4$, $M_0=\mathbb Z/2$, and $\rho:R\to M_0$ be reduction. The action is through
$\rho$; put $C=\operatorname{ModuleCat}^{0}_R$, $M=\operatorname{ModuleCat.of}_R(M_0)$ and
$P=\operatorname{ModuleCat.of}_R(R)$. Use $i:M\to P$ with $i(1)=2$ and $p:P\to M$, $p=\rho$. For
$S=(M\xrightarrow{i}P\xrightarrow{p}M)$, the result is $S.\operatorname{Exact}$, namely
$\operatorname{range}(i)=\ker(p)$.

The actual kernel of reduction
is exactly the two-element image of $i$.

Source: derived here. -/
lemma S_exact : S.Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro r hr
  change p r = 0 at hr
  fin_cases r
  · exact ⟨0, by simp [S]⟩
  · norm_num at hr
  · exact ⟨1, by simpa [S] using i_one⟩
  · norm_num at hr

/-- **The original self-extension is short exact.**
Let $R=\mathbb Z/4$, $M_0=\mathbb Z/2$, and $\rho:R\to M_0$ be reduction. The action is through
$\rho$; put $C=\operatorname{ModuleCat}^{0}_R$, $M=\operatorname{ModuleCat.of}_R(M_0)$ and
$P=\operatorname{ModuleCat.of}_R(R)$. Use $i:M\to P$ with $i(1)=2$ and $p:P\to M$, $p=\rho$. The
exactness and the mono/epi proofs give $hS:S.\operatorname{ShortExact}$. Its rank-one free
middle $P$ is projective.

Its middle object is the actual free module.

Here $S=(M\xrightarrow{i}P\xrightarrow{p}M)$.

Source: derived here. -/
def hS : S.ShortExact := { exact := S_exact, mono_f := inferInstance, epi_g := inferInstance }

/-- **Every original middle-to-quotient map kills the embedded two.**
Let $R=\mathbb Z/4$, $M_0=\mathbb Z/2$, and $\rho:R\to M_0$ be reduction. The action is through
$\rho$; put $C=\operatorname{ModuleCat}^{0}_R$, $M=\operatorname{ModuleCat.of}_R(M_0)$ and
$P=\operatorname{ModuleCat.of}_R(R)$. Use $i:M\to P$ with $i(1)=2$ and $p:P\to M$, $p=\rho$. Let
$f:P\to M$ be any $R$-linear map. The result $f(2:R)=0$ uses $2\cdot M=0$.

For actual $R$-linear $f:P\to M$, one has $f(2)=0$.

Source: derived here. -/
lemma map_two_zero (f : P ⟶ M) : f (2 : R) = 0 := by
  calc
    _ = f ((2 : R) • (1 : R)) := by simp
    _ = (2 : R) • f (1 : R) := f.hom.map_smul _ _
    _ = 0 := by
      change ringMap (2 : R) * f (1 : R) = 0
      norm_num

/-- **The actual native Ext-one class is nonzero.**
Let $R=\mathbb Z/4$, $M_0=\mathbb Z/2$, and $\rho:R\to M_0$ be reduction. The action is through
$\rho$; put $C=\operatorname{ModuleCat}^{0}_R$, $M=\operatorname{ModuleCat.of}_R(M_0)$ and
$P=\operatorname{ModuleCat.of}_R(R)$. Use $i:M\to P$ with $i(1)=2$ and $p:P\to M$, $p=\rho$. The
proved short exact sequence $hS$ is $S=(M\xrightarrow{i}P\xrightarrow{p}M)$, with free
projective middle $P$. Its class has type $[S]\in\operatorname{Ext}^1_C(M,M)$; the result is
$[S]\ne0$.

A zero extension class
would produce an actual splitting which sends the embedded two to one.

Source: derived here. -/
lemma extClass_ne_zero : hS.extClass ≠ (0 : Ext M M 1) := by
  intro h
  have hz : hS.extClass.comp (Ext.mk₀ (𝟙 M)) (add_zero 1) = 0 := by
    rw [h, Ext.zero_comp]
  obtain ⟨e, he⟩ := Ext.contravariant_sequence_exact₁ hS M (Ext.mk₀ (𝟙 M))
    (n₁ := 1) rfl hz
  let f : P ⟶ M := Ext.addEquiv₀ e
  have hf : i ≫ f = 𝟙 M := by
    apply (Ext.mk₀_bijective _ _).1
    rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply]
    exact he
  have h₁ := congrArg (fun g : M ⟶ M => g (1 : M₀)) hf
  change f (i (1 : M₀)) = (1 : M₀) at h₁
  rw [i_one, map_two_zero] at h₁
  exact (by decide : (0 : M₀) ≠ 1) h₁

/-- **The same actual Ext class is iterated in every positive degree.**
Let $R=\mathbb Z/4$, $M_0=\mathbb Z/2$, and $\rho:R\to M_0$ be reduction. The action is through
$\rho$; put $C=\operatorname{ModuleCat}^{0}_R$, $M=\operatorname{ModuleCat.of}_R(M_0)$ and
$P=\operatorname{ModuleCat.of}_R(R)$. Use $i:M\to P$ with $i(1)=2$ and $p:P\to M$, $p=\rho$. The
proved short exact sequence $hS$ is $S=(M\xrightarrow{i}P\xrightarrow{p}M)$, with free
projective middle $P$. For $n:\mathbb N$, define
$e_{n+1}=\operatorname{higherExtClass}(n)\in\operatorname{Ext}^{n+1}_C(M,M)$. The recursion uses
the same $[S]\in\operatorname{Ext}^1_C(M,M)$.

$e_1=[S]$ and $e_{n+2}=[S];e_{n+1}$ retain the native composition.

Source: derived here. -/
def higherExtClass : (n : ℕ) → Ext M M (n + 1)
  | 0 => hS.extClass
  | n + 1 => hS.extClass.comp (higherExtClass n) (by omega)

/-- **Every actual positive-degree class is nonzero.**
Let $R=\mathbb Z/4$, $M_0=\mathbb Z/2$, and $\rho:R\to M_0$ be reduction. The action is through
$\rho$; put $C=\operatorname{ModuleCat}^{0}_R$, $M=\operatorname{ModuleCat.of}_R(M_0)$ and
$P=\operatorname{ModuleCat.of}_R(R)$. Use $i:M\to P$ with $i(1)=2$ and $p:P\to M$, $p=\rho$. The
proved short exact sequence $hS$ is $S=(M\xrightarrow{i}P\xrightarrow{p}M)$, with free
projective middle $P$. For $n:\mathbb N$, put
$e_{n+1}=\operatorname{higherExtClass}(n)\in\operatorname{Ext}^{n+1}_C(M,M)$. The result is
$e_{n+1}\ne0$ in every positive degree.

Native exactness would
otherwise express the preceding class through positive Ext from the projective middle.

Source: derived here. -/
lemma higherExtClass_ne_zero (n : ℕ) : higherExtClass n ≠ 0 := by
  induction n with
  | zero => exact extClass_ne_zero
  | succ n ih =>
      intro h
      change hS.extClass.comp (higherExtClass n) (by omega) = 0 at h
      obtain ⟨e, he⟩ := Ext.contravariant_sequence_exact₁ hS M (higherExtClass n)
        (n₁ := n + 2) (by omega) h
      have hz : e = 0 := Ext.eq_zero_of_projective e
      rw [hz, Ext.comp_zero] at he
      exact ih he.symm

/-- **Scalar two kills every native Ext class of this target.**
Let $R=\mathbb Z/4$, $M_0=\mathbb Z/2$, and $\rho:R\to M_0$ be reduction. The action is through
$\rho$; put $C=\operatorname{ModuleCat}^{0}_R$, $M=\operatorname{ModuleCat.of}_R(M_0)$ and
$P=\operatorname{ModuleCat.of}_R(R)$. For $n:\mathbb N$ and $a\in\operatorname{Ext}^n_C(M,M)$,
the scalar in $2\cdot a=0$ is the integer $2$, acting through the additive Ext group.

The original
target module is killed by two, so $2a=a;\operatorname{Ext.mk}_0(2\mathrm{id}_M)=0$.

Source: derived here. -/
lemma two_ext_eq_zero (n : ℕ) (a : Ext M M n) : (2 : ℤ) • a = 0 := by
  have hM : (2 : R) • (𝟙 M) = 0 := by
    ext m
    change ringMap (2 : R) * m = 0
    norm_num
  have hR : (2 : R) • a = 0 := by
    rw [Ext.smul_eq_comp_mk₀, hM, Ext.mk₀_zero, Ext.comp_zero]
  simpa only [two_smul] using hR

/-- **Scalar three fixes every native Ext class of this target.**
Let $R=\mathbb Z/4$, $M_0=\mathbb Z/2$, and $\rho:R\to M_0$ be reduction. The action is through
$\rho$; put $C=\operatorname{ModuleCat}^{0}_R$, $M=\operatorname{ModuleCat.of}_R(M_0)$ and
$P=\operatorname{ModuleCat.of}_R(R)$. For $n:\mathbb N$ and $a\in\operatorname{Ext}^n_C(M,M)$,
the scalar in $3\cdot a=a$ is the integer $3$, acting through the additive Ext group.

$3a=a+2a=a$.

Source: derived here. -/
lemma three_ext_eq_self (n : ℕ) (a : Ext M M n) : (3 : ℤ) • a = a := by
  have h : (3 : ℤ) = 1 + 2 := rfl
  rw [h, add_smul, one_smul, two_ext_eq_zero, add_zero]

variable [HasInjectiveResolutions C]

/-- **The actual higher derived representable class.**
Let $R=\mathbb Z/4$, $M_0=\mathbb Z/2$, and $\rho:R\to M_0$ be reduction. The action is through
$\rho$; put $C=\operatorname{ModuleCat}^{0}_R$, $M=\operatorname{ModuleCat.of}_R(M_0)$ and
$P=\operatorname{ModuleCat.of}_R(R)$. Use $i:M\to P$ with $i(1)=2$ and $p:P\to M$, $p=\rho$. The
proved short exact sequence $hS$ is $S=(M\xrightarrow{i}P\xrightarrow{p}M)$, with free
projective middle $P$. Assume $\mathrm{HasInjectiveResolutions}\ C$. For $n:\mathbb N$, put
$e_{n+1}=\operatorname{higherExtClass}(n)$ and let $\kappa_M^{n+1}$ be the comparison. Define
$b_{n+1}=\kappa_M^{n+1}(M)^{-1}(e_{n+1})\in R^{n+1}\operatorname{Hom}_C(M,-)(M)$.

The existing canonical
comparison sends $b_{n+1}$ to the original nonzero $e_{n+1}$.

The self-extension uses $i(1)=2$, $p=\rho$, and $e_1=[S]$, $e_{r+2}=[S];e_{r+1}$ for $r:\mathbb
N$.

Source: derived here. -/
def higherDerivedClass (n : ℕ) :
    ((preadditiveCoyoneda.obj (Opposite.op M)).rightDerived (n + 1)).obj M :=
  ((rightDerivedCoyonedaIsoExtFunctorObj M (n + 1)).app M).inv (higherExtClass n)

/-- **The original higher derived representable class is nonzero in every positive degree.**
Let $R=\mathbb Z/4$, $M_0=\mathbb Z/2$, and $\rho:R\to M_0$ be reduction. The action is through
$\rho$; put $C=\operatorname{ModuleCat}^{0}_R$, $M=\operatorname{ModuleCat.of}_R(M_0)$ and
$P=\operatorname{ModuleCat.of}_R(R)$. Assume $\mathrm{HasInjectiveResolutions}\ C$. For
$n:\mathbb N$, let $b_{n+1}=\operatorname{higherDerivedClass}(n)\in
R^{n+1}\operatorname{Hom}_C(M,-)(M)$. Its canonical image is
$e_{n+1}=\operatorname{higherExtClass}(n)$; the result is $b_{n+1}\ne0$.

Its actual canonical image is the nonzero native Ext class.

Use $S=(M\xrightarrow{i}P\xrightarrow{p}M)$ with $i(1)=2$, $p=\rho$. Define $e_1=[S]$,
$e_{r+2}=[S];e_{r+1}$. Let
$\kappa_M^{n+1}(M):R^{n+1}\operatorname{Hom}_C(M,-)(M)\simeq\operatorname{Ext}^{n+1}_C(M,M)$ be
the canonical chart; then $b_{n+1}=\kappa_M^{n+1}(M)^{-1}(e_{n+1})$.

Source: derived here. -/
lemma higherDerivedClass_ne_zero (n : ℕ) : higherDerivedClass n ≠ 0 := by
  intro h
  let e := (rightDerivedCoyonedaIsoExtFunctorObj M (n + 1)).app M
  have hi := (AddCommGrpCat.mono_iff_injective e.inv).1 inferInstance
  exact higherExtClass_ne_zero n (hi (h.trans (map_zero e.inv).symm))

/-- **Scalar two kills the same actual higher derived class.**
Let $R=\mathbb Z/4$, $M_0=\mathbb Z/2$, and $\rho:R\to M_0$ be reduction. The action is through
$\rho$; put $C=\operatorname{ModuleCat}^{0}_R$, $M=\operatorname{ModuleCat.of}_R(M_0)$ and
$P=\operatorname{ModuleCat.of}_R(R)$. Assume $\mathrm{HasInjectiveResolutions}\ C$. For
$n:\mathbb N$, let $b_{n+1}=\operatorname{higherDerivedClass}(n)\in
R^{n+1}\operatorname{Hom}_C(M,-)(M)$. The integer scalar action satisfies $2\cdot b_{n+1}=0$.

$2b_{n+1}=0$.

Use $S=(M\xrightarrow{i}P\xrightarrow{p}M)$ with $i(1)=2$, $p=\rho$. Define $e_1=[S]$,
$e_{r+2}=[S];e_{r+1}$. Let
$\kappa_M^{n+1}(M):R^{n+1}\operatorname{Hom}_C(M,-)(M)\simeq\operatorname{Ext}^{n+1}_C(M,M)$ be
the canonical chart; then $b_{n+1}=\kappa_M^{n+1}(M)^{-1}(e_{n+1})$.

Source: derived here. -/
lemma two_higherDerivedClass (n : ℕ) : (2 : ℤ) • higherDerivedClass n = 0 := by
  rw [higherDerivedClass, ← map_zsmul, two_ext_eq_zero, map_zero]

/-- **Scalar three fixes the same nonzero higher derived class.**
Let $R=\mathbb Z/4$, $M_0=\mathbb Z/2$, and $\rho:R\to M_0$ be reduction. The action is through
$\rho$; put $C=\operatorname{ModuleCat}^{0}_R$, $M=\operatorname{ModuleCat.of}_R(M_0)$ and
$P=\operatorname{ModuleCat.of}_R(R)$. Assume $\mathrm{HasInjectiveResolutions}\ C$. For
$n:\mathbb N$, let $b_{n+1}=\operatorname{higherDerivedClass}(n)\in
R^{n+1}\operatorname{Hom}_C(M,-)(M)$. The integer scalar action satisfies $3\cdot
b_{n+1}=b_{n+1}$.

$3b_{n+1}=b_{n+1}$.

Use $S=(M\xrightarrow{i}P\xrightarrow{p}M)$ with $i(1)=2$, $p=\rho$. Define $e_1=[S]$,
$e_{r+2}=[S];e_{r+1}$. Let
$\kappa_M^{n+1}(M):R^{n+1}\operatorname{Hom}_C(M,-)(M)\simeq\operatorname{Ext}^{n+1}_C(M,M)$ be
the canonical chart; then $b_{n+1}=\kappa_M^{n+1}(M)^{-1}(e_{n+1})$.

Source: derived here. -/
lemma three_higherDerivedClass (n : ℕ) : (3 : ℤ) • higherDerivedClass n =
    higherDerivedClass n := by
  rw [higherDerivedClass, ← map_zsmul, three_ext_eq_self]

end MathlibExtTest.ModFourAllPositiveExt
